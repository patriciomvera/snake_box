import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862999529118679597084) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 130852622024736) (lf 33538124849165) (lf 33538124849165)) (lf 68725987057693) (lf 70926084087873)) (node (node (lf 148436083138566) (lf 1144013269855240244) (lf 148436083138566) (lf 148436083138566)) (node (lf 134153036562613) (lf 103364428267546) (lf 134153036562613) (lf 134153036562613)) (lf 13134604255219359170596) (lf 3424567)) (node (node (lf 121508719763613) (lf 90169080578056) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 120958896275516) (lf 103916399599773) (lf 103916399599773)) (lf 138554371768492) (lf 3219847)) (node (node (lf 125906229502117) (lf 8781587004781436207116) (lf 125906229502117) (lf 125906229502117)) (lf 114912455614601) (lf 136905574121656) (lf 102266661453876))) (node (node (node (lf 1335443) (lf 9298275991627431346204) (lf 1335443) (lf 1335443)) (node (lf 1062946280693858444) (lf 120958090969136) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12913153249393756520478) (lf 3383707)) (node (node (lf 14429642899) (lf 125357748256868) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 7674638256163890004000) (lf 3825541145) (lf 3825541145)) (lf 131407277777123) (lf 3293511)) (node (node (lf 105014166282383) (lf 8560280116893024223240) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 129756331606096) (lf 8523341871) (lf 8523341871)) (lf 62129856946257) (lf 864785690951942188)) (node (node (lf 8486285992611741450374) (lf 120955809267726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1827015) (lf 68726792364093) (lf 12885819456))) (node (node (node (lf 4764917767) (lf 8265096200508301541416) (lf 4764917767) (lf 4764917767)) (node (lf 131404458762415) (lf 1802332) (lf 131404458762415) (lf 131404458762415)) (lf 53332689952801) (lf 3326223)) (node (node (lf 32437673631771) (lf 1117019159479058534) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 8191147092427720228900) (lf 138001394393243) (lf 138001394393243)) (lf 62129454227497) (lf 3277149)) (node (node (lf 88521357631641) (lf 103363488743436) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567473) (lf 140753461313646) (lf 70922862567473) (lf 70922862567473)) (lf 2056437) (lf 123155906297886)) (node (node (lf 101716168319113) (lf 8560081961807954444302) (lf 101716168319113) (lf 101716168319113)) (lf 14430150867) (lf 9445872513899808129212) (lf 123159664394326))) (node (node (node (lf 756688309476966532) (lf 9298023798844391161900) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333678124) (lf 129757136912476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 123709890896033) (lf 3162411)) (node (node (lf 33537051025421) (lf 90169080578056) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 108863462883376) (lf 35738221977645) (lf 35738221977645)) (lf 893035) (lf 3309933)) (node (node (lf 319523) (lf 8191093036038052151308) (lf 319523) (lf 319523)) (node (lf 141300197630113) (lf 9445804950002544263272) (lf 141300197630113) (lf 141300197630113)) (lf 16712114405) (lf 95669054717996)) (node (node (lf 3288703013) (lf 90170288537626) (lf 3288703013) (lf 3288703013)) (lf 6510272537) (lf 70927023841393) (lf 138555109113976)))) (node (node (node (node (lf 155655) (lf 954873082634993692) (lf 155655) (lf 155655)) (node (lf 103915728511141) (lf 108862657576996) (lf 103915728511141) (lf 103915728511141)) (lf 12839492372788973043740) (lf 141304359002305)) (node (node (lf 11745353871) (lf 1008916280579457088) (lf 11745353871) (lf 11745353871)) (node (lf 1564857) (lf 120956614574106) (lf 1564857) (lf 1564857)) (lf 134706081112293) (lf 3522875)) (node (node (lf 1302559) (lf 8191147077034557440008) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 140750105870396) (lf 139101174472885) (lf 139101174472885)) (lf 62129856929895) (lf 3441021)) (node (node (lf 8412490009117514285188) (lf 8707854071681992327180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114362699792520) (lf 8389615675) (lf 12080513076))) (node (node (node (lf 2483101701) (lf 900822190659158046) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 130853695766576) (lf 4228259887) (lf 4228259887)) (lf 140202833862815) (lf 3326217)) (node (node (lf 18143619768329) (lf 136352864600176) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 8560136014899087638560) (lf 12416622745) (lf 12416622745)) (lf 1071984270166999238) (lf 3244363)) (node (node (lf 8191210140627843104910) (lf 6051171644292049518604) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 127558113624156) (lf 12953575583) (lf 12953575583)) (lf 62129856913457) (lf 92369177608216)) (node (node (lf 31338833158153) (lf 130851414065166) (lf 31338833158153) (lf 31338833158153)) (lf 1826959) (lf 139105067180253) (lf 14362935382))) (node (node (node (lf 13355786375) (lf 9150593959243499175976) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 1949806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510321697) (lf 3293467)) (node (node (lf 10404368998033204142098) (lf 5239505895649074839560) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451705688218) (lf 114360215797796) (lf 137451705688218) (lf 137451705688218)) (lf 13282196226605860028456) (lf 3211615)) (node (node (lf 123708011454623) (lf 120955675049996) (lf 123708011454623) (lf 123708011454623)) (node (lf 96716463925156082222497824) (lf 8191345275000580702288) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 2056403) (lf 138549069316126)) (node (node (lf 128104984289417) (lf 120955809267726) (lf 128104984289417) (lf 128104984289417)) (lf 14765695186) (lf 14093889002893577404478) (lf 15033303136))) (node (node (node (lf 900812294652502148) (lf 9298167914032467279916) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 106114751766697) (lf 140752387571806) (lf 106114751766697) (lf 106114751766697)) (lf 1013431976714698912) (lf 3326251)) (node (node (lf 51129505521677) (lf 108860778528776) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 127555160834096) (lf 68723839311917) (lf 68723839311917)) (lf 68727060930667) (lf 3244399)) (node (node (lf 88253503491431971867082756) (lf 8191147079233580695564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602264933595480224) (lf 16980549845) (lf 13423181868)) (node (node (lf 4094009381) (lf 120956614574106) (lf 4094009381) (lf 4094009381)) (lf 6376104027) (lf 70927023808609) (lf 1008916277895102488)))) (node (node (node (node (lf 548883) (lf 1135017067730141212) (lf 548883) (lf 548883)) (node (lf 130304812916909) (lf 127554355527716) (lf 130304812916909) (lf 130304812916909)) (lf 123160135106716) (lf 1157564759124410560)) (node (node (lf 14161240211) (lf 9298167925027583557696) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 130852219371546) (lf 1564823) (lf 1564823)) (lf 1062977070778040484) (lf 3350935)) (node (node (lf 52229017165839) (lf 108860778528776) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401632412) (lf 122059079008326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 69826438291503) (lf 3211649)) (node (node (lf 6912548903) (lf 8781695091172493295628) (lf 6912548903) (lf 6912548903)) (lf 745539) (lf 17114816699) (lf 116560715481146))) (node (node (node (lf 11074117765) (lf 7822257249148155150376) (lf 11074117765) (lf 11074117765)) (node (lf 3154436111) (lf 120958896275516) (lf 3154436111) (lf 3154436111)) (lf 6510338141) (lf 3260685)) (node (node (lf 101715631349897) (lf 9371954913417183887446) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 122056528871456) (lf 16711688377) (lf 16711688377)) (lf 1908841) (lf 3178833)) (node (node (lf 18144022470681) (lf 8190993956846249820172) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 127558247841886) (lf 17114325179) (lf 17114325179)) (lf 62129722695761) (lf 13423050780)) (node (node (lf 89464347826477860678582280) (lf 6493992582353198022670) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 184725470445649) (lf 141304224653533) (lf 1638512))) (node (node (node (lf 9740061028098481635332) (lf 1035920280788975656) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688749) (lf 120960238452816) (lf 62125695688749) (lf 62125695688749)) (lf 6510223393) (lf 3178785)) (node (node (lf 86871888846994) (lf 8781280757807751200776) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738222026781) (lf 130852890460196) (lf 35738222026781) (lf 35738222026781)) (lf 136904835899561) (lf 3514795)) (node (node (lf 123708011454617) (lf 130851279847436) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 8781650092559614853200) (lf 106115691323553) (lf 106115691323553)) (lf 8389599349) (lf 13423149096)) (node (node (lf 8560118009301034107016) (lf 130851414065166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5839052823) (lf 140203773386943) (lf 126459138850916))) (node (node (node (lf 147337511141389) (lf 9371810776238875213870) (lf 147337511141389) (lf 147337511141389)) (node (lf 105564995961004) (lf 140753461313646) (lf 105564995961004) (lf 105564995961004)) (lf 7181492323) (lf 3309873)) (node (node (lf 88521223397517) (lf 127552476479496) (lf 88521223397517) (lf 88521223397517)) (node (lf 95507501207548606221221916) (lf 8191246178216592326704) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 68726792429613) (lf 3482023)) (node (node (lf 125905424130211) (lf 108861046964236) (lf 125905424130211) (lf 125905424130211)) (lf 1468229559387742274) (lf 16443416757) (lf 11543642156)) (node (node (lf 7315365933) (lf 130852219371546) (lf 7315365933) (lf 7315365933)) (lf 8255168603) (lf 70927023611969) (lf 9150341751067296202780)))) (node (node (node (node (lf 1204357) (lf 1035913683719208988) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 103365904662576) (lf 130303739076749) (lf 130303739076749)) (lf 53332690001951) (lf 3162371)) (node (node (lf 5838675991) (lf 1008923977697722454) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 8781587012478017601562) (lf 3825639449) (lf 3825639449)) (lf 61029942616135) (lf 3162439)) (node (node (lf 88521357615247) (lf 127552476479496) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 140750776959046) (lf 8523358271) (lf 8523358271)) (lf 17114718383) (lf 11677491246)) (node (node (lf 15503515811) (lf 96766553096206) (lf 15503515811) (lf 15503515811)) (lf 1712327) (lf 70926889492573) (lf 138550948364346))) (node (node (node (lf 4764803079) (lf 1035937876733116456) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 130854501072956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510338129) (lf 3211535)) (node (node (lf 101165338640520) (lf 9298276029010826690656) (lf 101165338640520) (lf 101165338640520)) (node (lf 9150449853405299277976) (lf 140748226822176) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 66528037642343) (lf 3293521)) (node (node (lf 10625612834976808796184) (lf 84671790792716) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9371810785588751483038) (lf 129757942218856) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 70926084153393) (lf 136349911810076)) (node (node (lf 97318121824393) (lf 8191093037137563779086) (lf 97318121824393) (lf 97318121824393)) (lf 184725470445649) (lf 139104664395965) (lf 123159530176596))) (node (node (node (lf 1188972293469052932) (lf 7084360466799689891884) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 35737416605737) (lf 130855843250256) (lf 35737416605737) (lf 35737416605737)) (lf 123710025212065) (lf 3227941)) (node (node (lf 1286173) (lf 8190993954647226564616) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8707854084876131860516) (lf 68723570860085) (lf 68723570860085)) (lf 1117020816129196200) (lf 3539303)) (node (node (lf 1008911880453079192) (lf 8560009903114404757516) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728433) (lf 8781650099156684619868) (lf 141300197728433) (lf 141300197728433)) (lf 8389566549) (lf 11275206696)) (node (node (lf 1342130966965370924) (lf 8707854072781503954958) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 122060220711062) (lf 1153061708313116862) (lf 136354877866086))) (node (node (node (lf 11543879812) (lf 7084387492795500675124) (lf 11543879812) (lf 11543879812)) (node (lf 11363716799950966136868) (lf 7305649328194964455450) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1876069) (lf 3506485)) (node (node (lf 121506572230797) (lf 84671522357256) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187757) (lf 8707854091473201627184) (lf 106115557187757) (lf 106115557187757)) (lf 13429788191944845590572) (lf 3408249)) (node (node (lf 125905692598437) (lf 127552744914956) (lf 125905692598437) (lf 125905692598437)) (lf 127008023060679) (lf 141303956185273) (lf 105564793733166)) (node (node (lf 59926672416805) (lf 1310752) (lf 59926672416805) (lf 59926672416805)) (lf 53332555816989) (lf 70926889525313) (lf 900814493943431196))))) (node (node (node (node (node (lf 155653) (lf 7084360458003596869660) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 96768029491236) (lf 59927477723173) (lf 59927477723173)) (lf 68725718556701) (lf 116061638510497148659695712)) (node (node (lf 148437156880390) (lf 9298023806540972556346) (lf 148437156880390) (lf 148437156880390)) (node (lf 134152768102564) (lf 8560136011600552755226) (lf 134152768102564) (lf 134152768102564)) (lf 130307766132963) (lf 3473719)) (node (node (lf 121508719730829) (lf 8191093033839028895752) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 127555966140476) (lf 139100906021037) (lf 139100906021037)) (lf 15906668716) (lf 3375485)) (node (node (lf 125906229436549) (lf 9445669791436188024844) (lf 125906229436549) (lf 125906229436549)) (lf 128106595147913) (lf 140754200363192) (lf 105565196386356))) (node (node (node (lf 89070240841860) (lf 7822176178857304195102) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062952877965025420) (lf 122057602613296) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 12913288357932669026334) (lf 3178761)) (node (node (lf 14429708439) (lf 1117018065336205412) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 8117360113933724549152) (lf 8120639529) (lf 8120639529)) (lf 128108608643271) (lf 3342663)) (node (node (lf 122606352326799) (lf 9445777875628221857800) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 130855843250256) (lf 8523341855) (lf 8523341855)) (lf 62129856946225) (lf 1144008871808360492)) (node (node (lf 1384489) (lf 122055320911886) (lf 1384489) (lf 1384489)) (lf 1958087) (lf 114852675792889672658419772) (lf 136352327729216))) (node (node (node (lf 9597689991) (lf 9150539916047970631720) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 1818718) (lf 855780697969049742) (lf 855780697969049742)) (lf 70925010329633) (lf 3162395)) (node (node (lf 50031738724379) (lf 1135043453861691504) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637210) (lf 103365099356196) (lf 104466222637210) (lf 104466222637210)) (lf 66527500738601) (lf 3293533)) (node (node (lf 123705863954589) (lf 1146892) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 8707800060372300988486) (lf 70922862567457) (lf 70922862567457)) (lf 2007267) (lf 125354929586206)) (node (node (lf 128105521160357) (lf 103363622961166) (lf 128105521160357) (lf 128105521160357)) (lf 14295916691) (lf 9445872510601273245884) (lf 14362214486))) (node (node (node (lf 900803497552822404) (lf 1008916279237279788) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11216124835161333661736) (lf 130856648556636) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 141302345474209) (lf 3195179)) (node (node (lf 51129237069837) (lf 96766150443016) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 114361021104176) (lf 35738221977629) (lf 35738221977629)) (lf 909419) (lf 3342701)) (node (node (lf 11208532131) (lf 8781388846397831544844) (lf 11208532131) (lf 11208532131)) (lf 7121298999747529801888) (lf 16712114389) (lf 98967589650476)) (node (node (lf 4094042157) (lf 103364428267546) (lf 4094042157) (lf 4094042157)) (lf 8120885273) (lf 70927023841377) (lf 139654620758136)))) (node (node (node (node (lf 286727) (lf 1008916278163537948) (lf 286727) (lf 286727)) (node (lf 97318390243469) (lf 114360215797796) (lf 97318390243469) (lf 97318390243469)) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 95668115988614) (lf 109964048597056) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515687) (lf 122056126218266) (lf 1515687) (lf 1515687)) (lf 130307766132901) (lf 3195197)) (node (node (lf 18144022454287) (lf 8707655911099364409352) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 8560181066288524214332) (lf 139100905971885) (lf 139100905971885)) (lf 69826572574827) (lf 3539325)) (node (node (lf 8412526037914533249156) (lf 8781641047976964751372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1044949476249747592) (lf 8523833435) (lf 138550545711156))) (node (node (node (lf 2483134469) (lf 109961766895646) (lf 2483134469) (lf 2483134469)) (node (lf 3288719375) (lf 140749300564016) (lf 3288719375) (lf 3288719375)) (lf 17114587351) (lf 3178765)) (node (node (lf 31338296188937) (lf 138551887888496) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622837) (lf 108862389141536) (lf 16711622837) (lf 16711622837)) (lf 1071984270166999206) (lf 3260747)) (node (node (lf 8191210140627843072142) (lf 6493893502061884063756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 129757136912476) (lf 17114341567) (lf 17114341567)) (lf 70926084202577) (lf 94568200896536)) (node (node (lf 57727112224777) (lf 140747018862606) (lf 57727112224777) (lf 57727112224777)) (lf 1958031) (lf 139105067180221) (lf 15034024032))) (node (node (node (lf 10134610055) (lf 8486529186987256873000) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 2097280) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 70925010313297) (lf 3326235)) (node (node (lf 10404369013426501156891) (lf 76974940848136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 120957285662756) (lf 1548349) (lf 1548349)) (lf 128108608659657) (lf 3244383)) (node (node (lf 106113677893785) (lf 122055186694156) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268019740704) (lf 8781641085360360095824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1859795) (lf 94569274638376)) (node (node (lf 6789194545579406164104) (lf 122055320911886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16376307922) (lf 14093889002893577273406) (lf 136354475212896))) (node (node (node (lf 1155085) (lf 1144008871808729132) (lf 1155085) (lf 1155085)) (node (lf 864788446912544936) (lf 129757942218856) (lf 864788446912544936) (lf 864788446912544936)) (lf 9445746397716005126304) (lf 3440943)) (node (node (lf 51131384602653) (lf 114358336749576) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 129754184122416) (lf 33538661785629) (lf 33538661785629)) (lf 68726792478765) (lf 3285391)) (node (node (lf 88255274414894044227608610) (lf 8781442889593360089100) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 9445602263833815416992) (lf 16980549813) (lf 116559775957036)) (node (node (lf 3020201997) (lf 122056126218266) (lf 3020201997) (lf 3020201997)) (lf 6241869907) (lf 70927023808577) (lf 1117002668952191000)))) (node (node (node (node (lf 548899) (lf 1008892085954936860) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 129753378816036) (lf 130304007577741) (lf 130304007577741)) (lf 1135030266232471708) (lf 1157564759124213952)) (node (node (lf 115459056910483) (lf 1116998268758130752) (lf 115459056910483) (lf 115459056910483)) (node (lf 1368215) (lf 140747824168986) (lf 1368215) (lf 1368215)) (lf 1099005867797004452) (lf 3375425)) (node (node (lf 52228882915343) (lf 114358336749576) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 127556637229126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13503521126143666995246) (lf 3277185)) (node (node (lf 6912598055) (lf 8781713105571002810380) (lf 6912598055) (lf 6912598055)) (lf 876611) (lf 139654890217658) (lf 123157785346106))) (node (node (node (lf 1006706695) (lf 954873083440300072) (lf 1006706695) (lf 1006706695)) (node (lf 4228243471) (lf 122058407919676) (lf 4228243471) (lf 4228243471)) (lf 53332690051153) (lf 3293453)) (node (node (lf 828750302635278472) (lf 1117015860944175200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 127554087092256) (lf 12416524441) (lf 12416524441)) (lf 62129454243941) (lf 3211601)) (node (node (lf 53328528793629) (lf 8559928838321111941132) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 129757271130206) (lf 12819226783) (lf 12819226783)) (lf 70926084186193) (lf 116558702215196)) (node (node (lf 97318121824421) (lf 6936714440123032567822) (lf 97318121824421) (lf 97318121824421)) (lf 22549364817) (lf 141304224653501) (lf 16644636792))) (node (node (node (lf 1188963496369373188) (lf 9150620980841263448104) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416622121) (lf 122059750096976) (lf 35737416622121) (lf 35737416622121)) (lf 70925010214945) (lf 3277089)) (node (node (lf 102265185861787) (lf 78074452492296) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723839311931) (lf 140748495257636) (lf 68723839311931) (lf 68723839311931)) (lf 128108474212521) (lf 3391845)) (node (node (lf 864779649745649816) (lf 84671790792716) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744801) (lf 9445732879214366670928) (lf 141300197744801) (lf 141300197744801)) (lf 8121131109) (lf 123156577386536)) (node (node (lf 3959808045) (lf 140747018862606) (lf 3959808045) (lf 3959808045)) (lf 122060220809414) (lf 1153061709118554334) (lf 15301738596))) (node (node (node (lf 1206988891270258692) (lf 963865985285799982) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105564995961000) (lf 8560009910810986151962) (lf 105564995961000) (lf 105564995961000)) (lf 15504023779) (lf 3326257)) (node (node (lf 103914654638235) (lf 129751499767816) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899919622172) (lf 8707800048277673082928) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 13429788193594314408036) (lf 3391859)) (node (node (lf 99517413499043) (lf 114358605185036) (lf 99517413499043) (lf 99517413499043)) (lf 1468220762288046086) (lf 8658034793) (lf 136350985551916)) (node (node (lf 7315234829) (lf 140747824168986) (lf 7315234829) (lf 7315234829)) (lf 6376087579) (lf 70926889590897) (lf 6641602571436743295004)))) (node (node (node (node (lf 1335429) (lf 9150620974244193681436) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 1441840) (lf 130304812884109) (lf 130304812884109)) (lf 69825364451415) (lf 3318163)) (node (node (lf 5838725143) (lf 1117010368754810966) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 9445777885523826507802) (lf 8120639541) (lf 8120639541)) (lf 57731273252903) (lf 3211591)) (node (node (lf 105014166282395) (lf 129751499767816) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 120960238452816) (lf 4228341807) (lf 4228341807)) (lf 139654017630382) (lf 15033172035)) (node (node (lf 11745419399) (lf 1163278) (lf 11745419399) (lf 11745419399)) (lf 1827025) (lf 70926889492541) (lf 139650460008506))) (node (node (node (lf 1543626759) (lf 109962437984296) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 140750105870396) (lf 97318524477583) (lf 97318524477583)) (lf 8657838175) (lf 3244303)) (node (node (lf 828750302635278472) (lf 1035953266137808996) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 8191345248612301635616) (lf 1531963) (lf 1531963)) (lf 62129454243881) (lf 3342673)) (node (node (lf 10625756950164884652056) (lf 87970325725196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 130857453863016) (lf 1581121) (lf 1581121)) (lf 62129454063665) (lf 138548935098396)) (node (node (lf 101716705222821) (lf 96766553096206) (lf 101716705222821) (lf 101716705222821)) (lf 184725470445649) (lf 139104127525053) (lf 125358553464916))) (node (node (node (lf 110511187370119) (lf 9297969755648862617644) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695672361) (lf 140751448047696) (lf 62125695672361) (lf 62125695672361)) (lf 141302345490641) (lf 3309861)) (node (node (lf 18143888236557) (lf 8559928836122088685576) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 8781641061171104284708) (lf 33539064438813) (lf 33539064438813)) (lf 1117020815994978472) (lf 3309929)) (node (node (lf 1008911880453062808) (lf 6493992581253686394892) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197728417) (lf 9445732885811436437596) (lf 141300197728417) (lf 141300197728417)) (lf 8389566517) (lf 136350717116456)) (node (node (lf 1342130966965354530) (lf 8781695092272004923406) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 6510272597) (lf 1148555359906676926) (lf 16643981424))) (node (node (node (lf 11544002701) (lf 9297996781644673400884) (lf 11544002701) (lf 11544002701)) (node (lf 1387172460931514421) (lf 8781388854094412939290) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 59930162520101) (lf 3522869)) (node (node (lf 121508719730843) (lf 8559982879317617229832) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187741) (lf 8781650074967428808752) (lf 106115557187741) (lf 106115557187741)) (lf 13429788193594314358828) (lf 3424633)) (node (node (lf 125906229469349) (lf 129751768203276) (lf 125906229469349) (lf 125906229469349)) (lf 15503909063) (lf 140754200461544) (lf 13423198254)) (node (node (lf 33538393350157) (lf 114359947362336) (lf 33538393350157) (lf 33538393350157)) (lf 68725718605853) (lf 70926889394241) (lf 7822194192156302082076))))) (node (node (node (node (node (lf 286725) (lf 900818891990007836) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 103365099356196) (lf 59926403915789) (lf 59926403915789)) (lf 12839492374438441861204) (lf 116061638510497148122693696)) (node (node (lf 148437157003279) (lf 109963645943866) (lf 148437157003279) (lf 148437157003279)) (node (lf 134153036538020) (lf 108861986488346) (lf 134153036538020) (lf 134153036538020)) (lf 128108474425509) (lf 3522871)) (node (node (lf 990895282651873420) (lf 96766150443016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138605) (lf 129754989428796) (lf 106115557138605) (lf 106115557138605)) (lf 16913375404) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 8191345237617185357836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128107132035209) (lf 8523849851) (lf 13423247412))) (node (node (node (lf 1089541) (lf 8264898036627138740254) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 127555160834096) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 12913288357932668993566) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 126457259884646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 8191147090228696973344) (lf 12953526453) (lf 12953526453)) (lf 128108608413863) (lf 3162443)) (node (node (lf 7010483411371519295630) (lf 8781713103371979554824) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 140751448047696) (lf 12953575611) (lf 12953575611)) (lf 70926084202601) (lf 123152819290179)) (node (node (lf 26940786647049) (lf 127552879132686) (lf 26940786647049) (lf 26940786647049)) (lf 1630351) (lf 114852675792889672658288700) (lf 138551351017536))) (node (node (node (lf 10134560903) (lf 8265105207707556298792) (lf 10134560903) (lf 10134560903)) (node (lf 1071953480082833550) (lf 1900648) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6510321745) (lf 3195163)) (node (node (lf 50031738740763) (lf 1144050653250650224) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451705696443) (lf 7305757420083579682852) (lf 137451705696443) (lf 137451705696443)) (lf 66528037642281) (lf 3342685)) (node (node (lf 106113677910169) (lf 108861046964236) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862534705) (lf 8191345269503022563398) (lf 70922862534705) (lf 70922862534705)) (lf 2007251) (lf 10604118046)) (node (node (lf 128104447385737) (lf 108861181181966) (lf 128104447385737) (lf 128104447385737)) (lf 14430134419) (lf 2089087) (lf 136353804124246))) (node (node (node (lf 900812293645844612) (lf 8265096202707324796972) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524526761) (lf 129757271130206) (lf 97318524526761) (lf 97318524526761)) (lf 141302345375905) (lf 3244331)) (node (node (lf 51131384569883) (lf 103363220307976) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 120958090969136) (lf 68723839311925) (lf 68723839311925)) (lf 1007723) (lf 3162479)) (node (node (lf 15235063971) (lf 96766418878476) (lf 15235063971) (lf 15235063971)) (lf 9445602264933595545776) (lf 16712114357) (lf 102266124582956)) (node (node (lf 3288702989) (lf 1261594) (lf 3288702989) (lf 3288702989)) (lf 8120967253) (lf 70927023841345) (lf 139654889193596)))) (node (node (node (node (lf 548871) (lf 109961632677916) (lf 548871) (lf 548871)) (node (lf 130304007577765) (lf 120957285662756) (lf 130304007577765) (lf 130304007577765)) (lf 139103322218653) (lf 141304224751809)) (node (node (lf 10403111059) (lf 1008911877164236864) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 127553684439066) (lf 1515671) (lf 1515671)) (lf 134705812644005) (lf 3277117)) (node (node (lf 52229017165851) (lf 103363220307976) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971869) (lf 8707908141265799938108) (lf 139100905971869) (lf 139100905971869)) (lf 62129856897071) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 8781650055176219508748) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 127556839325832) (lf 17114833147) (lf 105565599039546))) (node (node (node (lf 9463472261) (lf 9150539910550412492830) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 1540156) (lf 7449485359) (lf 7449485359)) (lf 1144037465621446814) (lf 3195149)) (node (node (lf 2214797321) (lf 1026937270790029396) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 114359947362336) (lf 12953526441) (lf 12953526441)) (lf 1044962122311188646) (lf 3293515)) (node (node (lf 8191210140077751713934) (lf 78074720927756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 130856648556636) (lf 12819325103) (lf 12819325103)) (lf 70926084202545) (lf 10201464856)) (node (node (lf 57727649128457) (lf 84671925010446) (lf 57727649128457) (lf 57727649128457)) (lf 1071978771065127054) (lf 141304224719069) (lf 15302459492))) (node (node (node (lf 11208351879) (lf 1026913081534218280) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 114362497499206) (lf 1450033) (lf 1450033)) (lf 53332555735073) (lf 3490077)) (node (node (lf 10404369013426366930962) (lf 6493884492663606050824) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 122056797306916) (lf 35738222026805) (lf 35738222026805)) (lf 128108608659625) (lf 3277151)) (node (node (lf 123705863938201) (lf 127552744914956) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421873) (lf 9445723872015111913552) (lf 106115691421873) (lf 106115691421873)) (lf 137455329886418) (lf 95668786282536)) (node (node (lf 8560081976655523119240) (lf 127552879132686) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16376365269) (lf 141304358887647) (lf 138553498501216))) (node (node (node (lf 147336437276676) (lf 864786793483468846) (lf 147336437276676) (lf 147336437276676)) (node (lf 864788446912544936) (lf 140753058660456) (lf 864788446912544936) (lf 864788446912544936)) (lf 1153045214564843680) (lf 3178801)) (node (node (lf 51131384569869) (lf 120955406614536) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 130853695766576) (lf 68723570810925) (lf 68723570810925)) (lf 68727060930661) (lf 3309935)) (node (node (lf 88255274378863047984037892) (lf 103363488743436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 581699) (lf 16443547861) (lf 123156845821996)) (node (node (lf 7315234853) (lf 127553684439066) (lf 7315234853) (lf 7315234853)) (lf 6241869851) (lf 70927023743073) (lf 8486258964412544385052)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298167905236374257692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103915460010125) (lf 130852890460196) (lf 103915460010125) (lf 103915460010125)) (lf 138553499295900) (lf 1157564758855778496)) (node (node (lf 1677910035) (lf 1144019866925006912) (lf 1677910035) (lf 1677910035)) (node (lf 104465954029718) (lf 8560181047596826542106) (lf 104465954029718) (lf 104465954029718)) (lf 1099008067021611172) (lf 3440961)) (node (node (lf 86441664369572614550798358) (lf 120955406614536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 129755660517446) (lf 4362592303) (lf 4362592303)) (lf 13503584177088541573166) (lf 3309953)) (node (node (lf 15503532199) (lf 84671925010446) (lf 15503532199) (lf 15503532199)) (lf 876635) (lf 2072701) (lf 12483166266))) (node (node (node (lf 1543577607) (lf 1008916278968844328) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 127555966140476) (lf 7449468943) (lf 7449468943)) (lf 70925010329693) (lf 3326221)) (node (node (lf 87971199107208) (lf 1135030259722092640) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622825) (lf 129753110380576) (lf 16711622825) (lf 16711622825)) (lf 66527500755045) (lf 3244369)) (node (node (lf 53328528793625) (lf 8707502790911056789516) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 130856782774366) (lf 17114325167) (lf 17114325167)) (lf 62129722499121) (lf 123155772080156)) (node (node (lf 92919941079177) (lf 90169483231246) (lf 92919941079177) (lf 92919941079177)) (lf 22549495889) (lf 141304224522429) (lf 16913072252))) (node (node (node (lf 1188972292462395396) (lf 1116985074618597416) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62125695688745) (lf 127557308317776) (lf 62125695688745) (lf 62125695688745)) (lf 123710025212113) (lf 3326241)) (node (node (lf 102265051635858) (lf 6936615357632695353352) (lf 102265051635858) (lf 102265051635858)) (node (lf 33539064504365) (lf 8707800041680603316260) (lf 33539064504365) (lf 33539064504365)) (lf 1117020816129425576) (lf 3408231)) (node (node (lf 1008894837821505688) (lf 8559982881516640485388) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171377) (lf 9445777915210640457808) (lf 106115557171377) (lf 106115557171377)) (lf 8121131061) (lf 125355600674856)) (node (node (lf 1342104577880981538) (lf 8191345238716696985614) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 122060220809366) (lf 1153061709118554302) (lf 136354743648356))) (node (node (node (lf 94568470126724) (lf 1135002771931398190) (lf 94568470126724) (lf 94568470126724)) (node (lf 105564995944616) (lf 6936714446720102334490) (lf 105564995944616) (lf 105564995944616)) (lf 15504007331) (lf 3375413)) (node (node (lf 121506840682651) (lf 130851011411976) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714816837451367415836) (lf 8781587024572645507120) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 13429734148749317144620) (lf 3539315)) (node (node (lf 125906229436579) (lf 120955675049996) (lf 125906229436579) (lf 125906229436579)) (lf 1468229558381068294) (lf 13872528070710125199416) (lf 138550008840236)) (node (node (lf 33538393350181) (lf 90170691190816) (lf 33538393350181) (lf 33538393350181)) (lf 1810525) (lf 70926889590849) (lf 6862963500321660567580)))) (node (node (node (node (lf 1204359) (lf 1116978477548830748) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 108863462883376) (lf 846773498580074636) (lf 846773498580074636)) (lf 69825364451359) (lf 3416479)) (node (node (lf 10671562903) (lf 123158725001312) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 90170691190816) (lf 4362543145) (lf 4362543145)) (lf 13208364209916567371814) (lf 3227975)) (node (node (lf 122606352326811) (lf 130851011411976) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 122059750096976) (lf 4228341791) (lf 4228341791)) (lf 62129856946281) (lf 917571)) (node (node (lf 15503581351) (lf 108861181181966) (lf 15503581351) (lf 15503581351)) (lf 1958097) (lf 70926889361469) (lf 13423345728))) (node (node (node (lf 2617368583) (lf 1117002670025932840) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 1622086) (lf 131403519221927) (lf 131403519221927)) (lf 6510338081) (lf 3260687)) (node (node (lf 101165808427144) (lf 9150621013826612281444) (lf 101165808427144) (lf 101165808427144)) (node (lf 4094124059) (lf 96768029491236) (lf 4094124059) (lf 4094124059)) (lf 66527500754985) (lf 3178845)) (node (node (lf 10625756967207516225564) (lf 90169349013516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010401) (lf 140753058660456) (lf 35738222010401) (lf 35738222010401)) (lf 70926083956785) (lf 139648446742556)) (node (node (lf 97318121808009) (lf 7674638246268285353998) (lf 97318121808009) (lf 97318121808009)) (lf 15101206729) (lf 9445872513900345131196) (lf 14227996756))) (node (node (node (lf 110511187370117) (lf 7084387488397454164012) (lf 110511187370117) (lf 110511187370117)) (node (lf 62126769446953) (lf 122060555403356) (lf 62126769446953) (lf 62126769446953)) (lf 141302345490593) (lf 3375401)) (node (node (lf 33537319477275) (lf 84671522357256) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 8781650068370359042084) (lf 68723570860077) (lf 68723570860077)) (lf 7449976939) (lf 3178861)) (node (node (lf 1335331) (lf 90169349013516) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 8781695135152958406748) (lf 106115288670369) (lf 106115288670369)) (lf 7852564533) (lf 138549740404776)) (node (node (lf 1342130966965370914) (lf 9445777878926756741134) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 8120885333) (lf 2105473) (lf 16912449648))) (node (node (node (lf 94568470126724) (lf 9298023803242437673012) (lf 94568470126724) (lf 94568470126724)) (node (lf 103366442524836) (lf 96767358402586) (lf 103366442524836) (lf 103366442524836)) (lf 59930430971941) (lf 3359031)) (node (node (lf 103914654638221) (lf 87970057289736) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 8781695110963702595632) (lf 139101174472891) (lf 139101174472891)) (lf 139104127590573) (lf 3449251)) (node (node (lf 125905424130181) (lf 130851279847436) (lf 125905424130181) (lf 125905424130181)) (lf 1035945575462789254) (lf 1153058410180968632) (lf 123156980039726)) (node (node (lf 59927477755949) (lf 127554087092256) (lf 59927477755949) (lf 59927477755949)) (lf 68725987057749) (lf 70926621089889) (lf 8264916049926136627228))))) (node (node (node (node (node (lf 548869) (lf 7084387479601361141788) (lf 548869) (lf 548869)) (node (lf 59927477723149) (lf 1343524) (lf 59927477723149) (lf 59927477723149)) (lf 12839492374438441861148) (lf 141304359002361)) (node (node (lf 1215997190170861574) (lf 9150539925943575281722) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1396149973103722518) (lf 114359544709146) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 130307497681061) (lf 3359035)) (node (node (lf 990895282853224588) (lf 7305703361494888349704) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557138589) (lf 130854501072956) (lf 106115557138589) (lf 106115557138589)) (lf 1957999) (lf 3416479)) (node (node (lf 8412526040113757855906) (lf 8560280119092047478796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 127557309112518) (lf 8389615707) (lf 123157382692916))) (node (node (node (lf 872488965) (lf 7084333437505344225310) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 129754184122416) (lf 1433647) (lf 1433647)) (lf 17114603743) (lf 3227913)) (node (node (lf 1253401) (lf 1117019164847833190) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 103364830920736) (lf 12416622761) (lf 12416622761)) (lf 131407143297191) (lf 3195211)) (node (node (lf 8191075032088930599054) (lf 78074720927756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 122060555403356) (lf 12953575599) (lf 12953575599)) (lf 62129856913489) (lf 86871619387416)) (node (node (lf 57727649128485) (lf 129751902421006) (lf 57727649128485) (lf 57727649128485)) (lf 1958111) (lf 141304224768237) (lf 139650862661696))) (node (node (node (lf 11208302727) (lf 9150548923247225389096) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410574) (lf 1933420) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8657838173) (lf 3277083)) (node (node (lf 10404224882845128286226) (lf 1144052852273938544) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 137451571470490) (lf 108862657576996) (lf 137451571470490) (lf 137451571470490)) (lf 13282160193960349040680) (lf 3162463)) (node (node (lf 123705863954585) (lf 114358605185036) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862469153) (lf 8560280150977884684358) (lf 70922862469153) (lf 70922862469153)) (lf 2056419) (lf 136350046027806)) (node (node (lf 101716705222793) (lf 114358739402766) (lf 101716705222793) (lf 101716705222793)) (lf 117661972979858) (lf 70927023726687) (lf 125359358771296))) (node (node (node (lf 900812294652502150) (lf 9298113870836938735660) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751783085) (lf 130856782774366) (lf 106114751783085) (lf 106114751783085)) (lf 1153045214564942032) (lf 3309867)) (node (node (lf 33537319477261) (lf 1114120) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221912093) (lf 122057602613296) (lf 35738221912093) (lf 35738221912093)) (lf 1941613) (lf 3211631)) (node (node (lf 1351717) (lf 8117360102938608271372) (lf 1351717) (lf 1351717)) (lf 9445602264933595545760) (lf 16980549861) (lf 105564659515436)) (node (node (lf 7315267629) (lf 114359544709146) (lf 7315267629) (lf 7315267629)) (lf 8120967193) (lf 70927023808625) (lf 963880281621315608)))) (node (node (node (node (lf 286739) (lf 1117002669220626460) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 122056797306916) (lf 103915728511117) (lf 103915728511117)) (lf 138553499295956) (lf 141303956119745)) (node (node (lf 14161207443) (lf 9150593972437638709312) (lf 14161207443) (lf 14161207443)) (node (lf 1564839) (lf 129752707727386) (lf 1564839) (lf 1564839)) (lf 134706081079461) (lf 3309885)) (node (node (lf 18144022421519) (lf 8560136001704948105224) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905906333) (lf 120959567364166) (lf 139100905906333) (lf 139100905906333)) (lf 69826438324327) (lf 3441023)) (node (node (lf 3154452519) (lf 8707908114877520871436) (lf 3154452519) (lf 3154452519)) (lf 127557309112456) (lf 16980598971) (lf 13423296570))) (node (node (node (lf 11074084997) (lf 8412724190796216795166) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 114361826410556) (lf 61026184060943) (lf 61026184060943)) (lf 1843297) (lf 3244301)) (node (node (lf 88520954929289) (lf 1008923971792142422) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 120957017227296) (lf 12953526425) (lf 12953526425)) (lf 1071983720075411622) (lf 3342667)) (node (node (lf 1318945) (lf 8117206980551277395980) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 140752253354076) (lf 12819325087) (lf 12819325087)) (lf 62129856716849) (lf 105563585773596)) (node (node (lf 89464347826477860678582308) (lf 87970459942926) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1712209) (lf 141304224719037) (lf 15436677222))) (node (node (node (lf 1122313) (lf 9150611973642008690728) (lf 1122313) (lf 1122313)) (node (lf 26941189365801) (lf 130855172161606) (lf 26941189365801) (lf 26941189365801)) (lf 8657838161) (lf 3440927)) (node (node (lf 837756402579759250) (lf 76974940848136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 129753378816036) (lf 35738222026797) (lf 35738222026797)) (lf 136904835899593) (lf 3318163)) (node (node (lf 123708011454621) (lf 129751768203276) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 8707863116264642429008) (lf 106115691421857) (lf 106115691421857)) (lf 2007157) (lf 105564391079976)) (node (node (lf 8560118009301034123400) (lf 129751902421006) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6376054855) (lf 141304358887615) (lf 139653010145376))) (node (node (node (lf 147337511018500) (lf 9298023799943902789678) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318457409704) (lf 130857722298476) (lf 97318457409704) (lf 97318457409704)) (lf 6913040483) (lf 3211569)) (node (node (lf 10478164998020239958042) (lf 122054918258696) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570745373) (lf 8117459201921619902512) (lf 68723570745373) (lf 68723570745373)) (lf 68727060930605) (lf 3342703)) (node (node (lf 88255274414894044227608580) (lf 8560136003903971360780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1630279) (lf 16443547829) (lf 125355869110316)) (node (node (lf 4094009357) (lf 129752707727386) (lf 4094009357) (lf 4094009357)) (lf 6376087635) (lf 70927023743041) (lf 756690506821730332)))) (node (node (node (node (lf 1106053) (lf 9371954881531346681884) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 140748495257636) (lf 130304812884133) (lf 130304812884133)) (lf 138553297895580) (lf 1157563659344150720)) (node (node (lf 2080579607) (lf 9298276011418640646208) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 8707800036183045177370) (lf 4362543157) (lf 4362543157)) (lf 1892455) (lf 3547567)) (node (node (lf 88521357615255) (lf 122054918258696) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 130855172161606) (lf 4362592287) (lf 4362592287)) (lf 17114718439) (lf 11543273516)) (node (node (lf 11745419427) (lf 90169483231246) (lf 11745419427) (lf 11745419427)) (lf 181426532859970) (lf 68727732019293) (lf 136351925076026))) (node (node (node (lf 2617319431) (lf 1026930677478359080) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 129754989428796) (lf 61026049777679) (lf 61026049777679)) (lf 53332690051105) (lf 3162383)) (node (node (lf 101165808427158) (lf 1144037459111051360) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622809) (lf 130852622024736) (lf 16711622809) (lf 16711622809)) (lf 57731273498665) (lf 3260753)) (node (node (lf 53328528777241) (lf 8781289767206029213708) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 140752387571806) (lf 17114325151) (lf 17114325151)) (lf 70926084153425) (lf 10469900316)) (node (node (lf 128104447402149) (lf 7305649321597894688782) (lf 128104447402149) (lf 128104447402149)) (lf 184725470445649) (lf 139104664527069) (lf 17047289982))) (node (node (node (lf 1188972293469052934) (lf 6862999537914772619308) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 62126769446959) (lf 129756331606096) (lf 62126769446959) (lf 62126769446959)) (lf 141302345490653) (lf 3195173)) (node (node (lf 102265185853586) (lf 78074452492296) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064504349) (lf 8191345250811324891172) (lf 33539064504349) (lf 33539064504349)) (lf 1049465172316979368) (lf 3457383)) (node (node (lf 1008911880453079196) (lf 87970325725196) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 8560289170271767347292) (lf 106115557105825) (lf 106115557105825)) (lf 8389566565) (lf 126455112319016)) (node (node (lf 1342130966160048162) (lf 8560280120191559106574) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 118211594469526) (lf 1153061709118423230) (lf 15435956326))) (node (node (node (lf 10470137988) (lf 1144009971320356910) (lf 10470137988) (lf 10470137988)) (node (lf 1482805) (lf 90170288537626) (lf 1482805) (lf 1482805)) (lf 126459139874978) (lf 3391797)) (node (node (lf 103914386186381) (lf 140746616209416) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 8191345257408394657840) (lf 106115557187765) (lf 106115557187765)) (lf 13429788193594314407980) (lf 3252619)) (node (node (lf 99517413531813) (lf 122055186694156) (lf 99517413531813) (lf 99517413531813)) (lf 12027736550504384708614) (lf 141303956283625) (lf 139649520484396)) (node (node (lf 26941055082509) (lf 96767761055776) (lf 26941055082509) (lf 26941055082509)) (lf 68725987057755) (lf 70926889525345) (lf 7084324429206577840156)))) (node (node (node (node (lf 1335431) (lf 1144000075715706908) (lf 1335431) (lf 1335431)) (node (lf 1062952877965025444) (lf 114361021104176) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 12913288357932669026390) (lf 3547567)) (node (node (lf 14429659287) (lf 1117015866312949856) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 96767761055776) (lf 4362543129) (lf 4362543129)) (lf 13208337187768711561254) (lf 3260743)) (node (node (lf 88521357582479) (lf 140746616209416) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228243487) (lf 127557308317776) (lf 4228243487) (lf 4228243487)) (lf 70926084202605) (lf 16643981379)) (node (node (lf 15503515783) (lf 114358739402766) (lf 15503515783) (lf 15503515783)) (lf 1712271) (lf 68727329366109) (lf 123158187999296))) (node (node (node (lf 4764852231) (lf 7896161319033439420456) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155279) (lf 1704016) (lf 105015240155279) (lf 105015240155279)) (lf 70925010329681) (lf 3293455)) (node (node (lf 1269787) (lf 1117018059967430756) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091610) (lf 7305703376888051138596) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 66528037642341) (lf 3195229)) (node (node (lf 10625756967207516209176) (lf 96766418878476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 130857722298476) (lf 35738221944865) (lf 35738221944865)) (lf 1666398940121808978) (lf 95668115193886)) (node (node (lf 128104984289445) (lf 8191147080333092323342) (lf 128104984289445) (lf 128104984289445)) (lf 15034097864) (lf 9445872513900345000124) (lf 138552693194836))) (node (node (node (lf 110512261243017) (lf 9297996777246626889772) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124826914795126824) (lf 127558113624156) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 141302345474257) (lf 3424553)) (node (node (lf 51129505521691) (lf 87970057289736) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860061) (lf 103365904662576) (lf 68723570860061) (lf 68723570860061)) (lf 8255283307) (lf 3195245)) (node (node (lf 303139) (lf 8117306059743079727116) (lf 303139) (lf 303139)) (node (lf 141300197695649) (lf 8781713149551467921500) (lf 141300197695649) (lf 141300197695649)) (lf 16980582645) (lf 139649252048936)) (node (node (lf 1417261) (lf 87971265249306) (lf 1417261) (lf 1417261)) (lf 8120967255) (lf 70927023841401) (lf 17046683760))) (node (node (node (lf 1171471) (lf 1008916279774150708) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 8191147086930162090010) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 64328745918501) (lf 3408183)) (node (node (lf 121506840682637) (lf 6493992579054663139336) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 108864268189756) (lf 139100906021045) (lf 139100906021045)) (lf 16913375460) (lf 3187075)) (node (node (lf 99517413499013) (lf 140746884644876) (lf 99517413499013) (lf 99517413499013)) (lf 128107132035271) (lf 140754200461496) (lf 11677859886)) (node (node (lf 59926672416781) (lf 129753110380576) (lf 59926672416781) (lf 59926672416781)) (lf 53332555767837) (lf 70926621089857) (lf 9297933718055750565916))))))
set_option maxRecDepth 524288 in
private def p20502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31140644c478c321c3a622c0110cb9310e24c837498830dd428986a18dda1a8238ac02f0e2930e601980528e2b06f40304713804e01b2383c3cf0da11c1601980808e0330e403044a1890a128423b46ff8066020a37ec06f0def000404146f58b220cc416246f382262ec4375c00901011b9626e822f0a291b4601f83728d2f00cc3158b7301051a46041800b03ad0a8601382a086ef0db41bb437186da0dc21bac36d06e90dce1b683728d131a5c34446198dfa1862334c6910cd1192e348864a8c831a4432046838e021a0a32bc7010cad1936368864c8da71c1c37946cf8e0e1c12363c7070da51ab636787148d1f1b3c34746ab8dd61c4a34ec6f70d39197637f865c802b1bfc00a46a98dfe1b92353c6ff0d8d14fe37a853e872f1aac1cb46a58d520e5a341c6a7072d1a0635683968cbb1a941cb42878d060a1a30cc681050d005630c801489a303c403b42b5856a19721b5c4d106d51b3637586cc8923071c0dc8490987f0f3c1cb83730d4e1c0434d4c3d823203440ab801d011a0d441ae808b04760a52376c6cf0dd930ee2e3851489f711f427d4c3986ba30d204cc03f06da189431c869b00a60154040808306e6026418f818f054130de312863900a60204053810902a930d60228c3484830d441208272986b011c14a4c3389ba1452150cbdf00a606be15081ae986303fc5ff46298d2218a231ac6350d221aec1da40698392019e033801700d130be2d08406985b00e45ef4c2b815a112409f4c29807230520c6c1c30529061e0c6801b030d309e33386488d0b0a1c34b86848c8b1c043224c2589b6136423984ae8aef15dc30b4c238712135a610c02f038a063260fc1ad00ad3076312862d8e0218b260dc34714752c265808599161130662d084f6982f18b43808625182b02b40294c138f4e1e7c2f487a2982300140eb41398ca604e2607c33f04c129464a380ed14a119ce3488672981b11742e686128de71bcc29f4c0b819a003c0ed467f8cfe0a1a604c01f0311301e00f818497ab11e427a46df813a2f52328c6bf0d65189e36f87010d65016637b862700af016400080568c87190c37f86508cab1a4432a4c05867e04f2601c02f016207040344c018b1e0b125ffc02d00ed1a2e380868a97fb0abc1b14bfb886a101a111c2230ee11a36375868c97f31a4431a46538dd6194a330c6610dfe19b235fc7010d7d2fde22883ba97eb114c1dd4bf38ad216f25f8c0eb080d2fbe22783ba97db18d434886bb07752fae07f807697d3009c0374be78776098c5f2c6710d712f8e080815a97c309dc0c54bdf804e0152323c6eb0c8d255e228895697bb11445574bdb969a01ba5ecc20904d52d6e2d0820701da13dc5b4807096a713dc1afc6e10d850d4e1a9835f05292d365b484f6957711142288aba969311144e446718d9e19c2223c447169210e42228b5a9693111c5a6843116a5111e21d844f088e2d225ebc01900f92f560328063056602da08fc11f02420a525e9c44d07751b8636786e08cfb0cc433e4bd185520a0232cc15f0cb12f3e02986378c6e1bfc3114bcd851a0a240964bcb88b210525e4c033178f01bc31687010c4a014a357c6af072d2f160378bc387662f0631a86910d752efe37b8626977b18e45ddc7010dbd2ee615b8b8a976f030415f4bb5851a0a240924bb3856a15f25d8c3f3022603225d7c14f06d12eb634c86dc8e1b1a7437b863a8d0f1c343434bab81c627925d4c567055a0c240bd827e8cef27e44a180db13c9187630e867704f52e9e241854c97030ad4461465d89a215f20d7c1af050e2e0432e467b81da28d230fc61f0cf528c62c685d2932b04344ca49e386120a944efc56b05011bee08989de8d2b1bf437d41298d2a1be2093c127052204a2378c9e301c628c236bc6f10dad23162b282ab0af91a5638386768cfb16442eb46218c4219f4143465f8d2a1bf432f48c38abe15f2349c56f05050d2634983488b8716442a645c183e6138427b42478b1a1752122c245051e091a24ac1630341124608d8117052911d62e185410b810b1e2c782c686d715844214199833211d425540bd8922150c24a40b5817a0a3405a436986d60a241b448938b62185c20782b50ac61602424c8931186179446246db8656175a30dc61b0db5211e10c803100f1211615681cf0cd70a3c1b245838562160a11cc239050e19ac37e8680879b0ad42c143c9879215141e641d1841601e20e6c1cd05160742421c2b50b01210615b8580907f20fc423884907b6210a41fc83f108a0f74420483f87be0f9441f4ba5833a2e8e23984aa974315842bd4b9f84be18b4380866e973b1bfc3304b9b8c621b0637586c08ccf186c3334b99855a072a32dc6cf0cb5198e3808662972f00fc5cac22f01052e4e0418b6b96d6198a32cc02b0cb201ba5c8c1a5171f00e402a4b8d89c608b40eb4b8b8abe15fa5c4c01f00362e1e0e480648d331bfc34c4b858a4613d25c1c4e109e92e06386867c96ff0c9c1254b7d837a01925bdc6610dfe18aa5bcc03f01052dde0e2806496eb18ac5b9c6ff0c6d2dc6057829496df1bfc3214b6d8c8a2dae380863896d31b8436786328cb305b431786f70cb12d9e23e84f4832b065414a417182e205f401148c1855e052c05b4855833a12ba429c855118213044294855896612dc42a4b65832a12aa5b1c46f0939) (ReplayFast.packedGroup 6 0x79c29a84e11a670edc31384f496c734cc5b1437580720dd26c0c1a500a935fe0ff806e9afb07940374d7b8916140263ac40718ea1b126b9c451015a35cc1dd4d798b66140211cc23903b535de07083e6806f00dc3104c858c5a32126bac53d077535ce680805681770a4414480ba9a4700cc661cd2300a532ee00b8cc2979f14bc1da4bc78066009c5e34b0d8e720f9439a48a781aa32ec068489b88a20eca44cc0210315218622083b290bf0b3c3c1485d840201ca42cc0ff00f510a621483370bb11fde4da89cf08fa27321ebc10300f90f561eb83a107a91fce3c487a1059a1e52175c2e705d60b6c43c42e385c60b443f982cd0fed0b4617182d105ae216241cc8a7107a12e441c4857841a1412414c1f303de2c323fac113057a20a22d6c43907650b8e3fa885705c621722bbc5ad0aed216e44c886110b60b3442f48999132217416c885891330b4c17288568fd72bfc0fe8ae08fcf00cc5e780828de71d5426287d28ae304042da841287cf2dbc5b986f287c700fc6a241b18ae20a0a0c7c31504a6063c0d843e187ce0f843f483df0fd50f861f183e1113d0f9e44c87e707ce226a043c03f010d35c621c83b899b7155466d461f8c3e1c2a40cc4bd103133fe3438702914f131425d88a6920f00fc0198906976300cc02a4b6d81c201c2451c2610ce233fa442c26119ee2de2415cb7316f12036442880d018220aa450cb6d176120de41b88a31142130c45448a3898213144514837907620f425f88369adf14ec1da4d6d89ba19726b5c535076d35a63598d629acf0fa43414d65807e0dd26b1c445076535860168cd49abf040c6aec20f00f5356e00c8076969b2d340394d5986ae09c26abc0f501a135562718c3a9aa7022c11d8b7098cf319c0684d51804e00cc37f808117be014c18f8097049e063c1504d4f89c2076a6a6c03906e506c614e81b09a9717642e982890a8215fa32fc19d09550d2e14984ac836306c432f834a8b930c842e44d49845a0762421c6150c26157c4214b69805611f45b44d478a6a0ed26a2c3b51a26020a2ebc58d0bad2fee1f48bfa9a8700ac102806e9a83149c1da4d0986da342269fc0391a7b310c2938d03076934ee19b85da9a73112c29583b09a6f16542824d358cba1b7427b41d180620742699c1610326075a61ec0f5187934c607a84109a5f089c5bc4d2d88a2348c60a4d2b9a562f046854d2b804e34a6074806c9a4f2efc6144d1b804e346a692c4511852348e68083b29a4303fc6544c6b98d6188a061c6630c5a13840f9868300e201bc061800503b5347e0df820d04e9347607a8d1c8247048c0ab4d1d823a055a68dc06f1a2f18b468b86b3076534665ba86d69a2f00e4315862f0d322efc02983e106e534561b082749a1f343c1d94d138c821aea688cd0b07da19743584d0f8d622dcc3824d0d82160202685c44d076534162988d049a13310c26e86a49a0f1ac41d84d05805232d41da8d018c521aea32cc1eb0cb112ce319862b0cb61a641ba84bb096605b264ec02719fa32746804d038d3a1ad2680c0390c4a1a6c1ba84bb185933fe35c83b496d313d45b4806e99fb009c67dc3b5178201ba67cc3ed0d0533de5b9866c99eb115c20a4cf384562dcc5ce8b9519e3002c6704cef855202da676c6410d5d0c6e0148c5a84730c6c11c4ceb834609ba674c03f01011a9634e86a499cf190465e4ce589c21a0a671c22f0109338627081e703ad337e27081d6996f035465b80d099bb03e403b4cdb853615d22c8c23516f10cc62c883310ba93366084870499af0cec1394cd5842601e2669c23518c1334632086c48dbf312c5b58b7880c71b7c0314ccf87b60dca666c10b0e09028e05183d8970b13745c24ccb847e022a664c02f00862df2663c3c507ad316e6148039079e316a29fc2bf0d1214fa662c4e303ad31a61f6810b18d20322661c01f031533065b58084997f044409d4cbd8222020265dc32f058932e60408b7500d932de1978c00996b06ac5c74cb3855202ea658c0ad187132be1158082995b0864655c03100f932a6109807a994f07dc0374c8d8aca3232636c02f18d932962b28280993f0f3c64f4ca382260212650c4630829327e24c8370993b18b40374c9b830a06242478280993316c42824c9783d6312a64ac3cf06e5312e271815f1895324e0f28be89923138c3414c8f98aa18dc028447782ca128c23b4c8d855615fa645c1cd0ea132260108188990f0aac1404c1d97d230745ef4c8583be01ba641c20d0a05320608980808dd318ac5b98c788dcf144c37386e90cc61a745c6800b06e931fe2d884fe8d2318cc315866716e61a42380c20d0e0131f663c86390c5a01c263dc62b00e52e9e19885910bb512262448ba698f308ac5bc46d7846a1bfa143c6d7050d31de2b88bd08e0300bc0de826f048209d411e870116e302c45b84c7597f201b2639c4210d9a1a7a638c6990c4531be018820b00e931b60e2806098d72dcc0404c698c8e18f40404c6782360354632c2c51802318e2a485410796105a630c08718bf2dac0eb4c5d82be075a62dc6230d320dca62bcc5703ad316661a806098af19a43574c5580662e52629c22504e918462ed8610894305942504c5186c2054a627c36102b11b4e36986d4989b07241394c4b846a075a624c4f7094f0e542034495894e1252622cb6f07da)) (q (ReplayFast.packedGroup 6 0x3a7e5b88c589d3b082413a4b4d81da2d32150c48d0ad6061a11bc097063e08dc15040cd857a03840668c7a9d370a2c05c4bef8a662fba74cc52119f5395621e8e549d2f0e3c3d84e9581ea034a17ec32505fa30025cfcb9f1afd0a9615282949d1f07cc0374b77805e2dda6d1c0311b45134674784d09d27002c66f4c2d857a30b2748c4dd0a253a3e00c811901e2034272fc4451cbe341e2908d069d1b35c4745cd0319293a0e74183b09d1302f43e94da3842a368a743c22d09c6057c62b4e858b4203942034e8399ca1aca740c6b51ae139fe63b82810ad6104a717c4390f91070601780b1038130161d4894a97c305745f0464381ba38bc3218c049cfb148c7304e7b971a19847304e798ce2398269ac1fd0b4234d273bc32b0bb1393e27081f11c9d39d6113851a9ce70374717c2bd1c5d39c629a81fd1b1539be27081e709ed39b619f8e609cd7078c5c64e69845a391a733c5c70c09399626e84f69cc707f42d08c4981d63122730c22d03c60982693cd270d69397e1f68d6c9cbb113457b4e5b805a2ffc03c8103043d39661da8be504bd385e29e8e169caf0a4c14580b680c70e1c0314e55879e1082607c1fd181d30160868c049ca713840f68c5c8c8f0fb407286469c93110455d4e4783c639220c2c4e31c8d008601081849ca30fcc6b64c0581ba3012727c59b09ed2e0e0f38b829a6b13742918d349c9b37e435e8d84836f0fb45e98d6d0d6106360db818c811b023406b4421821a0fcc2104b539b0a16845a94e4b81ba191a724c33f01ba0af413080cd0cd9391e11685129c8b0ca41b14e43868604f2644c01919111f463e887d309721f52189c357062539062958bee9c7f08fc090808a9c7b084471dc5bb0a0138e61c380649c6f08446ee4cc582be331271ac3f30cb938ce1f484e30cb938c601c8c429c5f0fcc08680ca8383070403043b988820ee2716c6b31b3138ae33486ba9c532fb4036427f8ade09fa2a3c5410a8e124a713c5bb02022f2a6fac5251bab171c3ef4da9870e332217ac1ef05e92d361038b4c98d3037c6344da1946237d2660c23519810bae0f18dd485a30bac1684b69840a2da2372c5230dc92e1e1c28b8682530a6c094439187da36a2009c01307212db61038b6c97130e145c44d93805e368225bc4b71b2515c623185709c4b182c5dc41b1855206c215ac5610569388e27181da9c4310bc20a47e58fc61e9c2fa87e49c3f0d5c13a4e1d8502061a1c0c04907022df2641c48b1905386e07a84149c33051c6ab4e17868e0982124c32704913856359889a9bd707140334b65805e37aa19ac38500d2072419a83be899b046c1a8815688e711cc2668b649c27112c1db4e11843601e2386c03f0e1a2e5a5bec02f16f9383e2bf85430ac212bc26b4e0d8a760f8a705c4511a4533c63588b730d66198c1158cf1195d30de0198c369c1310cc1d94e078a420ed2702c22719d537e61b68df89c072efc35a8d629c0300e464a4dff8e2635a63168d689bfb06ac0148c708a230694019802900aa0e5e3118b73195d0dde1e7803f06da13741f484310d5e0e5c34186410d9a1a6c20f83770a22020a684c03f1a1137ee1e083d29bf30fa432e4df789ba147427a4df18a620ed266dc3a1074e12a2094cdf10252336a6fac5d90cfa0cac1884df38b1216922bac55309860a8e151857484870cb41214df18aaa09e26f7c56b04fd37b630682b1171537ae0de81889bd3157c2bd433582a209d20ecc589057d075619a85d8819b2e745b781d903aa0e5400780cc998333046254ca39a26328a6f3c5b508293796149824a85070a9c2b7817b05050aae2b282aa9bc700ec01e86188d1b0ca41b342ab8556160217ac0e1057a01cc17a868d0c61346668c87129bc316cc2824ddf83d62f126eec5bb0a0931f60f28c7c9bb711446ecc52f0775375e2b188408e1b1c346214dd587da0af46d48c271859374e0428cf704c137461a0859d0c09373e07480709b9b00b46d1429d84be0a741304b05960a07ec4bd4dcb820635226e4c0f900f9371e22283b6994f057c5c640378056329a01ac035006d37160fa8d8a9b8732bc67b825e9a9300c46a44c2b867e03ac6154d49842a01f2616c4e31a9119fe68083ba8c3b00e4616427d855209f22aec67f0aba18726d8cdb10105370602480649b7f00fc621414180862ffc0a0808a9b7b19442034dbb8a9215041e54db9879e1f02087c03b021e02026dbc56517a131ae63580529b6b25ec0f78b049b67042c5474c09802e30226d8c63f0dda145265ac029196936be28986ef8cd21bba6d6c473095131c60198c2d876a340402a4be38d660eda5c7c3b51a0230b2324c02d00f1071e01c8b8f18e2310a0dcc043038e06e408f808a87270d5c5f14391872200441c98da9057a192433381da9b5703f410780749b530af407280cc9b4f03e45ff4da5811a045c0684da381fa01d26d0c1b502c606126cfcb9b00e136760de82749b37123c243854c9b3310cc1dc4d97871e0e641c64b4d8b4213745a64d95855202e26c9c191093f11bc24f4d918a420eda691c53b07751c3e22880ad1a45172e38785ca9b1f122c10c85028c8f13840f882bd072e1a043238667019a003c6a74d8d843601ea6c5c33f04c5339e383803f19ce1a8a6c4c039079e31cc1b94d8787da037c0644d8581d610dc1f48c2e9b07) (q (ReplayFast.packedGroup 6 0x15e44ff8c8314ae07cc60b806e93f727ec4ffc94300c627fc47380271a4927fe5558c27004e3b2c4ff4c279a7e15e46418ab296a716c42804aab80c6237a2bcca070d9228fc4a1857913e7345c7794959879e38042e3869f0d9a107a457c1e9114906ae01481aa914b0af40d041c79d922cda0d5c1ab038d21761b683e90d4a3802214c7df08521d12365cc43175a13d2364c8e700c7018c2844627908e291a2dec3a512e1018e2de806303a2250a2dec5bd0c230e9451e45bd8b7a18441b783af00c633241c38c83148d184630883a9148518462de852103e635c43588699192a000467d45bd8b7a018c51f838114790cf619e8c468b7b0dbc2de84b1073e36a403145bd948a018c0178043170e28fa2a4c1ed09c211f42988d3280c7018c284c3ab149110962e3843b079e1092180c0e1037300ac42e414188d236e2031c04300c638fc180802d03720504030410d881a1412044c3710a1235c2031ca07073e018c1808d61148d018e044830100c611f428e8d611d11018e6b08b39163e1374290802d1566018c0af81ed044e114408681d686030e7c4a18a0703d60c0215cc2b9193d132e70a806e8603022451f89430af22fcc52242fb89c636bc66242b98d3a3a02132c1ed03e6257204ec5490b79022602181c9011200b4030809d1c7e05065b8823b02810276044802d013a077c03c409d811235845238089005a02741078078813b02241d4809c821b38ac1d8409d808600b45c381c91b82018451f852109ba027c04e82651b4e27e451e8a2d021a279204ec52109ba07245668ab108a20ec435986631dc60272132c46904ca2aac57f8b53161d099621c83cf115d027e04f83d88113010c04484dd04ca0ea41cf83a505f625744b9897712e214841b68d710d661ac43318e3512a60464180808b12da080c15c42fb811207cc0448265073e0ea41d284dd05f60c0451f8521148628f44f2843906da3b341d8430186ae010c71f81191aa6029217dc2650112139c17d839f147e28b43138a4a85f707241b08c528343057c711411f88da22da044c265148e250c1cf8a3f00863bb417983ab075238fc2bc81c90342089c11d8b710112047c17d8300823f010c71f823b16e2089c17985790756047c62883018c2228b20d0c1c904e60d740d042f383de07ac56141a19dda010c0e4808b060209bc08f811900d201840ef801b0342132c27f8595145a0bcc4f24265928615e4132839f147d15e64a184218056281a132c9f911361acc316806f03d6281a086c45101930f3c086842107e6037436486cb0c8a1a7477a80c8837300b40dc826500f1133e0f88ed2818f309c06343d3841e09ba031c043074a018c04542fb86c215e2044c0430232022c0448068820f0bec08380d08573089c66242af92de03744ac4267855e36ec20840a582323b3a044c23b0392010c03080191dda0e0c6418e3f0752046404488a5180215242a0850509fe0f4c1428267099e029415c82948c23361c30880730c6618b433386b313e531466288c4f08c604126c3c0cd13e127ce7208cc5142d184607089e113e627c46628e2b1c8115e62bc82b9050a15042b5861093d30d84231815a8de31bc407080ed13d1022604480d697e7149c67d48a581ae034407982c48603010c045814504e50b2619782c885f7035c06882fb060209d241dcbed00dd0abe2088bf308290276021808b04e6027415780b6907320e445488a5097a20ea397c7370e5e17bc39e40cb818e032c007839503b506ee0dd81b305291bae08586eb1b0d199634e866499eb16c467a485589fe389426d448384de140c28284831c4a215426c4ef580123252779c1eb00dd3bc61368eef85163bba17fc18719120bfa5dccbb91bda056a777c28904953bb60e482111c3d3bae2ce8bfa9dd338f460084fe91630f3c21d85c711613b9e1088d789dcb0c941394e0f877e117c1ce8e0f18493b8e1138c5c8c53115420841378c523052099c133026e31aa702c033176238140414ee1822233a276fc2b7016d189e73286271c8139d624b8e74831732342bf8561031538563168e1488b7116c1df4edd86b209d276dcb790a1a359276cc0910a992f263148c388e0b02b4635413580de18b4359862b16e62f24382813507653b5e10480fb1912034276ac6990c553b4e15e8d4f001e031a609c35904d904c635986b10d6a18b45b98bbf0e261c140988c388b8b171460985eb0be21f2a768c36118993b3e07981529d9b38d4358437d8a420df2138c36104e139962cd8e649d9707cc74c4bd986ae2f62764c5991cc93b1e11386909d8b0424069437d8a3a147c5aa433980920df208dc11b067136c62e38db09d8708241ab8d9c9d83118420a467b8cf6297a635c03318d510161f484049aa32dcc5df8d5085ff0bfc06a4ebf8a3e16643ee4ebd96e61b5a66bc51f0fb92d3628f8b4c8d1f14cc67d42f381c201cc319868f019a0af41138cd705e53aee33181d69ccb147c7324eb9844e09aa75bc6b317763ab274ec3571d393ad60f98be8846f00cc315862f16e62efc0408083046e014a759ceb302b5125611e84949d6702740ab4eb185ca1d8a757c3851d4d3ab626e852109ed3aae26e852109e93aa611a86918d2201ba753c465077d3a9603786330c56199c5b98e929d4718ec34e87069d273a4c0414ea18516092a6e0c3831b81) (ReplayFast.packedGroup 6 0xa565468b2901ca2c0a0bfc4b1055605fa0cfc19f052a1fb425c87ee852b131440c419f8fe2207425d881a824b0ca409240bb833e0a942568351009202ea0cac32b054905fe3ab827d032a09bc0bf81810de60a523abc295032a06743ab84c5097b12f43eb47578eae1d620cec327033a0a923e8c4bb0fb1049606a8124852b05fc5e8856f0fa9065613e81bd196609f40bd817f05520d440ca87d082ff09f40bf81b312720d4414a493982fe09f40de8cb282ff05fc67748bf83e225b245ec6f1127203944a44853855202e45b8816316c905fe0a5814506a211e413e82c5055212d4152819d02c6067c137817f0046034c14085450125212e0768a40896b12d442988bf109622f25e3cbc7139908ee20184010f710136026823b01150b161548325050215041624efd960a1cd41fe8732960b1cec3df83ff0f991ffe3ff8aed0a422b8a3ffc5350a462c8a3fecb0503fa07fc4b647fb8ffa1ffc1fe87fa9df700c403b4bfb8b322fea77cc11118d53bde01f8d3c9deb15ec5d0855f09fd3b966788d6a98d303e41098bd7196e1412274c10b18d20204008863916e61ac42744ee38222338a0b7c17710f50146014805082d705bc002816a99a711f45944c6189c6334a54dc2350226318245dc2350d41214615e8a8c909f2a6c55944a78d7e2eec253484d9b2e0efa425c4bb109d12d642588bb109a12d442848bb898612f445d484b898a12e425f884a95372ad423e8a9c865b28ec15e8a9a85870b0c1968ee49adb0a3c14481ca9a0f35b46834cc38072330a769c3c301a91fd63fa8a3a9bdf33fc15f487b854e37ba14ac2a7052921e63038a3085bb0bb416e8878859f0b3c17482e110f53b3e01f8ecd90c2344c65e4ec9997a344c1dc4b9180522e4275bc1a5035a2842724c12f1c9132461b68c90994f07846534cc7841a35ea050c0a1198d183e08983f30872183a755c0271a2e1c4a216c6f50859355e0848d569d4b10e45194e9b807238b621c8e2c9d230dfc1df4e8b96e619740068cbc9d130db46b64c4581c6042c622862b1a5200040018c689b8f1acc6e34e87844e3b42740c04916ed1bae35986eb0d6136060148d809cff009c68b4d73834a35ca731c22f1a890fde35983f71b21351e2948d4694bf081428f84dd14bd307e31b8c1e827304e431e4e3f83e63aa23b7c7710eea13b43b74e1781da06e2350cdbf0d42147424c8e9097570fb421881130c1d2b6653e8ae7022626ea44bcbab1481007e00c801d00c9006e00f801b00c921260fb81ff15b10566193833302b11f963f28897109238fc70b48978bce17bc2f088969c7f17fc2f585f5118d38d64b8803f125938c610281ff157938b674583b29c4710e41d98d030e0d32862d88ca09a9307fc1158ea498e72dac0ee481f84360f5a375c64516e61baa409c67104c1201e31c869b0d66201a11bc62b16e6315411b48079db60ed2401c11d1aad2006226853517a61acc35f8bbb1cc519e607b8d4889f3042c67444a7894e13e2326c1e11d0d183e1e78c730da103be13d80ef0c9a19e22b0c2b10ac2183c2bf42e3903e20742f4881285a30b8c168880710020b3c401480785c20b544034e178bbe1e922e2c5c50f9d302e1498e9a94bf16645ed49fd8a5e2e5468983ba8e9f27f452f80e9129904d6019810b18d2000c6354131804e04c40ef8134878b0f1405080928cd31d643a782570e99192e3258669181538360158cfa818718b4747800701853816298802b040a33ea6ddc00517192fce0138bf29b7317fc0944daf841a06fc24581869b53344c2c84d8781fa36323c3cbcf1a26315216cc7930f0e0b643e64d5381e22ffa259c4b319f51d5e25c84c50ead09ae125826a9a8f2e3411686618cc2097a37ec6b30d6218b45b986fc9a672f9470b46518ca2342a610c21709163082688ccf11a8d33de5b58e52999314ec0d6861c8f071e0c3c682d90f49331667b8c0e98a708ac7064133804e14c467d4131804e04c462983b302661c4a5b7cb6f0d62342a274c6bf089a037c1f68bd30d0613a42034c9f8d62226a5b7cb7316de1baa632cb730d62358a629c0270c5618bc5b98bbf1c092f0e2288bc30e253146228879e988f1e4c3c382cd0f3d01f610d807c984f08440df848b1af60c340c34c23841216ec6bd4c17801a35b260ac20719f52d6e28e8b5a955b081c73249ff8ade15324fdc6e10d72371a4f6ce1500e122961028e988d571aac35b432f83e222920d0c0f919ba006406880d5065e319209bc9f913f628fc09b8063034227fc4f688e69557359c71649ed940e06ac1b6836f071629ac10984e300f61da40f48a351abe03dc52f8d1113d9295e3598e06834327ec51f80630342239c50380291482349c68549ff80c628fc4fd88e70a4200e41da86b5177e27fc50348a58a4211342d08eb70761068603188e7026e27ec51f88a514ae337407c83a9003201ec06a81df04260aec5098a65034238ac4304a57826e28fc4fd8d5f11361acc3318a07145a22bc4f248a586de018c2908e070d661ac45dd869906ea125c452807b00ee077c0128eab0c3a11e40d18c22914b381c35986631abe03e445249ff80523052452ca0713ca28b410188a493f7074409bc9ff026e251a2bcc2a91cfd04de4ff806311d6009c01c857913fe2ab452a8e31026e1a8a2bcc9ff00c623ac4fd80270072)))) (q (q (ReplayFast.packedGroup 6 0xca6194812a8b17218c43f82e1111116261a081f504c115e635f8d37080d15d60148d248adf08d40f686de8ad713740f982350d2200140008b9319bd12ee26e84ba8acb07fc5c286dd0dc62dcc5fc8b95000235fa2acc1f9143115467158bce8a9f33a46898df085f7126411682fa8a871984653450f80662ec431b8b948a1708bc29a86dd0dc61b840a286a90ce61ae437282610be23642278c4451789136e27081f1183112f626e851d0d9512ee28e8b68890307946dd8d7c88df0ac42be42798ab60b9413c43d58aca321a1e0c3c107a9104e5188504880700b4200c1c91b810ffe0818d8c87b700640684089879e0e5421c80890d9a107c285850f1ae2340c1b84089879e1a7c35b8088878b10ec4ac437d86c230321a9c4e30d5d0d3e25f87b2863b13743574319805607ac348430f96e63332184c3e9086631d2183c7250d050c1628f8bda85ef325c5b586d685c7089c34b8be8857f1b745ce8c4a855300cc141c2351a8908ee65386670c7e2e5a0bac22f1b85058e187815a828b1b7435486e30ce62dcc11786e5172a0214130829d0632305c20e8de30b16172a049cb73045e1b945ca808504c20a742c28319182e10746f185ca80cb11bc36a86c7090101763318c5c80b71e2c1668798809b08ac67b8c7880473654049804d060e0c2420a83c9009a0c1c677809306ae0c24011805b04762882011c2a9009a0bdc1838cef028a0d3c02e869302ea060c0b1809300460a0c41f4023986a008a02dc04d060a024c0b182bf009a01740b1809319de0aa4349817503060a0c1a78145060e0bdc02d8c3500c9016e02d87bd0f920f6c1f287c50047008c06983c4857f096c15f42df897a1f6a155caa505562a8a162c50501790a962ef875e84fb042404541b18336250a02ecd95009a0c1402e81b1055206d413e80b6836b00bc0da40df93f2037c4f242819dca273211ecaf303c22b5203ac02d00e9066e52080e913f10176049805c832b0ca4193808a80bb058c0268305057e013418383090476058c02e804d06121eac3da819509e20b143ea41958502066c53041638aca0134154816280bb0134154805d0aca058e171857e80bf0e841c5405d80ba0134182830706120aa402f819502c5017e02e805f0502066c0268305061208f43b78af880bb365402f8093054a0a040cd804d060a0c1c02e8075047a2be40f98966847b0aa411e42c587ca1eea152c04d060e0c2411d405f8552017c05c41638ff6058c162886882c7100c200886480bf0134677834f060a017c02e82df02c60a9216fc04d060a33bc6e681510502066c1838309057e08ec42482de85c70d6c05b42df931207e44af42c587fe219a15fc76d0ee60f943b542a3805a0f5a140c0931b2a01341838309082606c4182802f050206d60da816285030134677827d869e2dc211ec04d06ae02da11dc23b1df9066e0268309060a1402026c2a9047a013413e81b5017101364f182a9194a0a8c0cd82c50f2e0aa4026823d051e0d8c0a882c507ca1e4a0cdc2a30552013411e828f06c6054417183650bba05140cd84030ab20b7c2c4837d0e121c0c34a8687050215bc15f831d07ca20942ba882e863b0134154823d051e0d8c0a28746857f0c745db419b8552013411e828f06c605443e6819b054731dc3df82a9009a08f4147836302a231dc3dc82e30552013411e828f06ca17741b18145058a31dc20082a3105a221c18e80c105be162415f86890e160a042a7837c85470b8c20082a9009a08f414783650bba0d8c0a282c518ee15441a982a309861314140856f11590a8e2ee84010aa20a8c37c86cf0f220df616f8df286a7208c418831d01820b7c2c48def1be50b8e6db804d047a0aa414783630296054463b82e30e69022e021808a85c70b8c39942af8e761cf42ef8738847b08f40268c77055e0da40a8814b0e66323458642e387ca1ce2157c2a906a602da155c43708662a8211ec2a9032a08f214ac439157508f606c82a506520b1406980d90af209f477d817e8477036411d8b0483370f943f04173947628cc21f8a2e819b07bc066409385520652026c2a90172066c15482810a8a024c2b7804d04fa017402d80b706a2214c0b9802283370aa40cd80b6833b018c4e6419b858a05140a580d2832b054405b416382c606220bfc6f1117a2502092c0d901a5036e4258a2c81771dcc16d87968167137471f404d84fa2f442b2817f016606744608c6f009a0544092404d97a21594154819d016605fc0ca83510376013400f80b8809b31dc162817f17a215ac2b280b3033a06540a28351054a0d844608541014e033c05d8b7d009a0a5406d404d8baa08f402640bb858a2f442b7856b0aca230463b817f016606740ca8145019e0d4415281bb06c20efc2a180a7008e066c05d8c09041a01341574195918231bc092c74f0e61036e1718a6c816705fc16282a9033a23042bc8c6f02a202cc03181bd003e049406880db0e61013663781950376013413781df06fa2ca44aa896f01ca0aaa157c19d0a3631bc1578829054a01341becbc712310abe4aa898f13220df4406419d837e136c26c8181033a09ba06dc0db055e255206dc0db1506039c53940db81c2036c55443fd8916136a195c32b161228da195c59d0b362caa171c2e3065617dc2f08816865720842fe88148557202440883fd1015) (q (ReplayFast.packedGroup 6 0x329c5654799940e1ad45df86b30cc61e623d4ce6d15851e665c88797994e24723c9c3a712c11e461048edc8e9f00fc3a7478b89c21cea259c02b02be07ac259806e87ef1374290802b040a350c5ed862b0c5a0fdc74447738c96381a3b7c2171af5023e0478d9a8ed735a4038475f979e1d5e35984818c5a198c240474f846a138c62046e783c608b427186e68e9706f4031820d0916347c13781b516fd1d1e0f48c4a8e7714c45b34735973a1a6462e8e751ac91cce2978e628e63228464047258a621b62385c5911a26381a384c43f0b122f941db45c3807e0ed46a286b1044e2dcc34c8ce91aca042424b80d101a6146c04885c28507148414147038d662eec26d46db8d661ac43318b73171a002c5ca42eb8d661ac43318b73172a002c735400f85d60fb4009800f18ad1b664fd84da8d0b0fa421984068c9f004c323427d844e09f2325c6b30c33198c65346098aa2329a1a9c4e307da0af43258352893b026c6b14471841e0f5a18fc02913e506a60f58c9c832707a40d741158832353204dc02900720db435986b10d6a2dcc34c8bbf16f233a41ba8d4d00aa064c18f809b03521864342864f0db2127423886831ace0fb408a451980721ac435a8703177e0e9c28c858d00aa068c13686090db51c0e01c8b730d32020c73a83748df3009c278423982be07b427082391ca51bce0148cc88de3380c5c846eb8a5e11da2a1c0ed185d06be11a8b931895025e01986b10d6a2dcc5df808301022ec461c82330462025c0d74477845a06940f08542843b11dc10e46e38a6e2fd236fc03f09d10b5e08980e319710a9e6898ee284ff1e5439b82d70f1105ee153817b04fd092614b82488dab20e45d2883689871f4c26187da8d3f0db41f48c3e8cfb069c480427985ca09e2335c527167118d628e8b028c3f0d6c30b460d8ab22af40fe8ac28ab3080c2ac460b81ce081c038460586f62de22d1cda91ac5156e356860484f3156c13c861f0b4501f607b807c8c0f08b411a89bc8bb7078c61645d782021a7a2eac2111bc10d4e1b6835285bb0ba416e44858bba175223bc48508ed060e2af81828133009c04c4237804e08da0dbc521036d17561d78446869300ac452430b86160d222e8ca2d13ca03844a145cf948e286c51f8ee51335169e0f68abc84cb099452345939b6a07cc45f458b912e250a2b3c569079512262c984888a8b39e435c437b86f608d411689ba8a2f145c56f8347154d145e1a08343153d0a5e145866a84f30a5c13c450f895a2b42267c1eb107512b60f58e0c8957009c5f4862d013111be3228663099d10f65b986991db510ae01387e6884f1134365440b8346029c03043e584560f8a1f0c53b0a5e2d821efc1ad0a1d0ef607e8076869708d4042409d8a8a0272168c3c9078d0a3e08b88a6851b10f4064417d972e344c5e741178122366a046c1170119017e017848b02fa213402f42478a6e28aa02fc05f005e122c1c7417d80be00bc24583bd071d017e0be828f00be091c305819e848f122c147817d0f621d442628ef50f65017e02f828e83071834237405f80be122c2b383c9048e160477a828d0b4e366c0c18a3f00320e6c1cc83d9078d060e24582471dea16cc6f6805f030613f45208a2d088a162a123c05f02fa122c41c83e1147e0f2452083e5088a2274262889e833f1d441ef87b080bf05f4123819f00be20e4243848b19b60d2c16843e187320e746d642d182fa091c0cf805f10720b44017848709160f841d1840a87c30f84256440b97460f8660583e080bf067c16882470b62017c2458a6d0f561edc2f487b286f72bb411589d085a316c42458ef50916121c0be85b1048e0a3c168840b0b520dec41c43df898a1eca1bdc019090e122c1a583c71b350d2e1bd834b07b10b4666d8ba110710a3e2458a44848f122c0178d96833f16c42458ef482531dc43a582550ec1017e0948183005e05f4243848b09fa017c0cf83a3073a0e2a0cfc58d006200641238a311a76176c5d385b30b62182406b84ab020a05fc168819f1605017e1cd805e82530a3c0c1817d090e122c27e8128851f163414785d10b9a1752147c4270916091c21583df0f55091e30388c30512091a094c58d006200640b3828f10f228c469d85db174e17742d985b10c12035c255810502fe20e4094428f82ce0e8c14785dd0b66173c30385170bad04a640782d1025220122ebc83902ce30043c2878f0f661da416a8128851f16342ea867d0db60a3c14484ad118620e43c2878f0f661e743b487b105aa36e22eac5d7074e17521f2c83d10660f9441a44ab851e173c25543639c022f2435141758a4607fc0ba822f00022e7a12ec33b04ba19a20a2c523028a3ab218bc1f318223a3a185c097062e18820b7c30b02dd0ab60a58bfc84d30ab413483628ac718d403840ef8ac611ba060c0c101dd1b3e5da8e448d9b00ac100806e8d971bac1db46c79656334c56546b78682078c73d41d783fe08ac6a484e1000a00040eb8b6b195d1abe6518d988d5322cc45a85f511191a7e2318de68d2b2fb401b46898a6a07fc67d46879afe2f046b5467380de18b435985ac8cc32dcc26e865d001a2e5231bc1571d6617c65e680b887bf1ea41ef87b28bc307dc67d44f5851a0a2409544f389c207b427a4395872a13ca2e5c1a50052143a0e7c28f0512073a2cdc1eb1981) (ReplayFast.packedGroup 6 0x2a602a845314921c2c524853f01510f5e0ef83d70ab114fe4fc85750a42239c2288d910d721aec3388655005a0ebc4cd813717fe010c50d80d90206102c51640a9949227e4273853f075e02a472d89008a7f14841d783b50d66198c4cb8d25026e1b4a253c4a71135114e02a89f908a600fc3218a6f14261e4c6af853e8f271c0c513464380aa114c4fc8a490c861e4c3ddcd6111cd1e4e01f87930f7e00b440f845113fa1eea3dfc70312091e4e55e87038a5e2e5c6898bf68c8727e450380291962340440744d39ac223d2253cd1309f1114e4fc8453094e20744e783af09a6018c3c944d389a62cfc10f810317fe1fbc48544d38c9223ca253ca1308a727e450384530b62129c109821b103a1144473802d0e06369c02183a90f7e134c5748b311606190c54644d389fe290c1e784d30a5e28641468a7c89a71ec43e184d3013e01823dfc7bf160d1bae2208642894f1924253467f8cc61baa253c3af0cfe1f5c33f80b513f20ebc0148c5b094e2cd409b89ca8cff239c4fc87d90052316c33f8b348fb302d44fc84a788ae0ebc1c48451015a1fa21a1c7d914560d0c50c4453894e084c10d836913f20ebc3f6846d101628ac50c845306861e7a405c7d918a11fb610983a90e0726a444d86b30cc6329c4cc44a7894e0ebc3818d610faf1cd409b891c8e6b358446b4703894e1c0c15188e68e07129c324891d123e2434482852b02be1ada375c9c1194e276a253c03913f20ebc253899b0dbf04dc524467f8dd62b9a134c19504d119463778c3a8b4f3604297867e8a331f5c6c044a79436146422984a708ee2d0228ccd81177e1ad41dd8d75094f28ac0dbc52f14e102ae53d8e6114e902a63f68ad080ab27e428c81b700aa202c02a85a70a3206dc05580a88473080c2d080eb094d02ae2b7895081531c2c4b140558a3206dc4968519036e01544fc8651089a169c03186df12c901564fc8519036e01544648575125101564fc86510b4e14640db83ab089a0ebc381824d026e23444b180391a1600a435986b10d6a330c3318699177e02ac054837500aa064411c47038e0623342ba895a8e07113436fc801104224f2328c519036e25d22d3c519036e25ea1accedf184906de5238735103227e40db8a110b4e2a341ac89cd07a62ba44128b03040620543818b310a66148459e8b3b0b9a138440b45a786b21b7c4e64359889a018c5748801104106de52389f90e6a20640db83eb140e0d642d3865104061c0c2998521102a290c10184e11492206c52547038b4211345e986b30d7e2eec62445a781ee20942d3815f1ac61acc358866316e6353c67482bb1d8919460db84e10b2e28cc2b784e9874e2c1a1acc9f9036e00fc2748a7d06b22a04101856f09c2194454885331526206c2cb8a8a86b307244fc803f09d2083c0f6877104ea14cc1ac8a928ca31c0c5e943eb93f20f4e2268ee4836f0fac41681b707a620d44dd8825138619446c2483580c613847268a1901ee2ffa1e9c831133506de1b683d300c629f40db883387562bb21e9c36d137626b40e483ed02be07b42708e4b18ae270c11383d29063018c417c3a915cd20b64da806315790fae22688011ad61acc503853506da0faa414c3e919c901760f0822b00ba18e2412c20f00eb03dc03a440b867e3714205813e9047273c0318aea8e6b27e44118a61141a2094299852103da1384596873519ce2c9a39acb2f0b9a1cd464f4825807e3b24593856f074e2cb2411c819159627240318ae507561824596482186da14d46b583eb0d6520762ba89f8903327e440c88e69037173440bcd630e6a1ac240acee119a236122cbc36d07d233b4770453f832628da23dc5a117e10fae3318bbb03f2057c2708b831cde394c6728d4f19f211ec23f859704520fac29f47ed826e265a369c0050f2e280a2c3cb97045e33121f7c36d19ca0fbc3318bbb0a6a07e41b68d831cde13846728b6308f611fc2c386d28f2f08b46704793826e2492272c4e50d0514663cb87ed0a32018c6b089f9125a202c0318d61125a168c4be45198f2e1fb428c89f9102a232c01c8d0b0d6215d434c8c950f2520561d7881511a204dc6858da9119120561d78d0b0d622dcc2ba8963026e16444944519902a0eac4fc83a70a32245c67388d6902b27e440b8819102a247240cc575140d205e1d78137123a15d45684519842614141d58d0b140e00a428c899a902b235c3fdcda91a151fb63cb89f90ff63584031892f007e1fb44c588119b52226a3fdc79713f21fec1d38acb122a0c6c59347fb93f20ebc3fd89a111da28340148d27165a203e2288c29101a0eea3f6c3ab0fda24ba406c43d0c451fee09b8a628f2f1e5c3fd8a409017339c404c3a712ed1fee4fc87fb10120eac4dd480999ce20161d38ae68ff7342c3588b73075631e44cd47b9935a0a344e547998d6a2efc5038b9111cd1e5e4fc87b90f2e11344be895d12ca192c6ec479793f21e5c68586b90ce21e6450d8d0b0d661fc63318ca714911efe59a828d15211e660168abd15a214bc70887a88f2f27e43cc87970aea238a3cbc9f91a161acc33187bf0f2d1e6650189f90f32342a3f7c64b1bb51ee65968ae50f72376a3f6cecd074e26123ecc33f18351f5e6808d748f8b14f452547bf9a1634045c847bd8c960eda3ddc1931431181630289d08f731acc3318b2d15ca))) (q (ReplayFast.packedGroup 6 0xe5a23cc12f075e11e44d38137075629ba23cc4f90c7218ec3228bbf0d3a32d46df8a1314de372c1d38a371ce62992205c3731ac20bc40d6812f075e102c29f86df11a634fc4d4440b875e0bc425883731ac20dbc1c58213035a04bc26484f90c762dcc34e86b11b7e1b8c524807f074e141464c8e37024e0b1c3fa8a6886e702ac50d42f1835a0bc41b7812f00d607441f742f1835a04bc1b7806b07de02ac4238aea835b27e40d680ab09920bc450c8d87144d0bc66af8d21146d06b64fc80ab09920dcc0d682f10752266469089a6835b13240558e9b03590dce26480ab06de27e416580ff18620ebc15e83890c1e0bc45e582c70f1d0bc65118d2114c906b661888e31a4223ca020c535076a1ac434c86b90c3619c4359865703f20102055c0ab0a6a0ed435c86710d661a2c3318bbb0aa213240d689e51b9600c429a89f9145a0cfc73880dd034607f45c182bd08f2353c5f082f0835b15441b7806b00aa0ebc0d6855106de01ac02a80ab0a6a0ed435886990d72186c33886b30cae27e43248647140d06b6258824d0c8502ae31380ab0aa2013c1d7836f00d60154258838b035a093402784b11915032e0818bfe815702ac065884713dd02ae06588f9151e00b42a8836f00d601544fc84c9103e0dcc4d6804317fe0eac06c8a81015611041d48a8a815714ec69186b90d7619c432a833f081602aa1b9c03f0e1a0dcc54583a71521126624c86e68197032c2a8862711ce266c32481df06de01ac02a853b0756281c17d8a4881970dbc2a889f909f22dcc35886390cc6191401f84c900d635bc1f78dcb0196218439984e91465032e0f180ca8aa315442648c310aaa00c45f545558a6a1e641da45518aa227bc264855501fe32b42a88c3113c20eac3044555899203fc65685548aa3132407f8551195a291a2a8ca47099215546188d87075618245028a150aa2176a304c60917221fc43124555899203fc61885550d92269c6508bbf13561ad429e83b48aab13246188555140e1444304c60911e915562648c31074e31e431d8bbf0d3a1c1c2aa464783be01022bcc4990e9d132652080df81be13244fc89e507da342c37986b28993279426480df06da191c6d18579148d191e1b68a07148e397c24e88e7005a36ac2bcc64714591276524812f1a0a0eac24e899a81bf279426481d107da132410987350ea227e406f844d1a1615e43594751875e35841b784b10716084c6c38769140e07a451647358992084c035836f0282361c5038a2d03d20af43b282c70a091c0e1b687028e6311344fc4703944e33943598df08de70db4378cce5148d1b264cb8b9111a5132626489e507da358c3598c910c4314fc524455591de2e4450744c998ca31e450d44c793ae018c490449b981238e21fdc03f0e610f465308d6111d90e5e08584f9057a1b4c31c40cb82160af406e80ca86e732f42208b730d62348a12fc06b06de05041b6809b09a2239c2848a1b09c614bc5e784770d6633e453b409b8136235c4dd86f11369026e097836d11ce026c2c8823509c618e45b98d6719f2198c3588bcf157a2b9c53e8c5d01e204740ef8bd701a1026e04d839715d9079e4e788d71a0a26d20b5cbbb03ce339473783fb0ff1010623e853b034e362c263816b0992098c12f849b0aaa0a6c13d83150cea188402083d106e519f61d7836f0c870e2c0e68751035a19f223dc53b0d7219c40d38dc51386078417d83ab160d0d4e4da89bb0de6235a04dc507013638241d38acd0a222b9a04dc6b101362dcc63c8abc86570cac59740e581ca0d4a1cbc03915a227441cb8b9082fb05f4537441b80c6249a0a0c3ef0282250c0e8847b13f2106c29f8d0b19e2286a2d1c3ab139914fe1d5899a88f7106c23d81d11a22288223dc3ab1391106e29f8d8f148d05060a0841b13f2266c23d844d149236a46c8447b93361c2c531441b82820fbc4fc841b08f6261c4c887fb126511ee23d89931312168c49a447b93f2320c23d8d0b0d622dcc493859118f225aa23dc98b125e1c0c4b3441b883627e44238a6f1a161ac45b98591134d106e4fc884716be20444ec414193f211ec1f783a902820ebc4be813712960fa422689650836376223dc3ef075225240a0c9f90282189c1b68d0b0d6211ec7198a4288f7342c359836d10522cd220dcc910d65050623d89f9075e2ca45968521026e2c9c22083b90d661ae435886ed0d32106c48a804318da027c0a0441b95ca14841b68d4d045a339420d8c3288f7211c59543958b420e5423d453f908e2ce21f7c05512850dc64bb8ce712590c6e6538964815302a402a89f911361ac45b9859112a102a602a892700aa24f41d78951026e24fc3f789f880ab01544fc80a9074e0c6c1b88ce7113615d43588b7309f223bc6d389ea86e3339c507431b86360e9c4fc853f09ce11442ba83b30d621a9c1b88a431caa1f0c3648e5a86e311441d986b10d321acc2ba8507122e235c1e786c906e20fbc482453f874e27e4566845107661ac434c86a71c0239544808da714ed0c6e1d389f90636339c521431b874e27e429f87c50636190c12687bf07561cd2321c7c506361e4c1d588d7005a207c4e187b901f2190a3e2c3ab1395017602e8c788f87369c4d647bf9046246a3c9ce5b12351b4e32286630195190e5ff88e68ab31f1450d453f875626d2229c3a7141d) (q (ReplayFast.packedGroup 6 0x33ec315842f16e61a640ce836b087a2cea0cec3af06de27340ce8c3d071624643b48039183a08440d18b03058621443c74375819a00ac59c82051a860d243158b3b16e61a642d1836b978a33a41d386d108322cc2066c089019a0c7c01581eb02fb01bc5e28cfb0c5610f45b9869916f233a43688227083205f4768844f16820e9c59b417d978a01bc3158b7319d21a64368841919f610f40be891c850b081452340cd81120e5c06683ab00c60ebc1b7828500720e243d88d1b03be0dac21683ef07661eac35886b50d322efc1ba8bdf092e068c26b84d90ac209d2216ce2705e50fbe1f78e9b166d0dae1b085b108c62d4c68a836b0c2d0fbe295843f16690a161d58063075e24741c487b10a56247c1b08ca10b62118c2bb879d02021ed4142890d05ca1e12066c0cd11ae346c74d82011396389c4e140cd80563bb44e18201178a113c4e98ca11da203d411380cd13590e5e0448397063e0fba212c04104ca346a1f7c3ab00c623cc031834911e90e5e044831f11ae0934015882307de08141cb43ef93a20d244e743e588c638ba13ec02b099502ae0f584ca8113286c044827d015600ac0fb83e4815702ac52443e58a5e33ea13ec08901561d7c50a4089815601041b783ef02d60f944be852f0ee625ec216844b119e0ea44bb83cf087202241dd840b0d721ac44bf86ed0d4e30ec13e84248897010401c8e8d180910b6020836f125a38d4399440b88c616c43e08dfb081d0f960b580ab008225f44ba836d08160ea41f289768817010411d892c87cb0fa432643e38c3218e2055c3ab01550d4e01584451bbd02ae1a980ab13750f46278891486a70eac1a980ab136a00ac0fb83978ce60e9c4e54353815601041d5892c85e314f470941e7804e1a22055c1e70156388c40240ab874e388c0558acc83cf01040d6ce23101105f61d3891682d7010449e414181da3baa08ec1f7005614f4225883a81571ba401b40a9807e02a46b186b30d6a18b45df8be904b62f7a054c027171e0ed467d86b1049e20aa02ac8cb008301040548055006202aa02ac0410152050408e805502d6083c6ee8a4682d731a45234141808203e402a411d86de01ac08e83ef09ce05040548bff075e079c1d58137123a3414568414180aa153c0848d5b01a10476054804100aa037e5f580191abe319a055c20b1b920152054ca1b008201546d3804100aa03e477d80df01560154035836f035a02a4258867c81bf0eac4cd80ab9436314c020805501f202ac656836f00d60fbc6508c3107ca14f450b851111ed02ae0558a270156037c0be40f78c7e08ac40940df81be02ac1d38041186227e47678a64815702ac1d3804101be30c44fc803f1d9a344451140df8082015407c8efb148e155450d40a19006116408e80d3014210b203ac0f118dd0106520807503a2010203ac0750c4e010203ac0f7008201ac1b782f113f2050406f853109ce05ac03a89bb0e060fa4418407586da20041a9821500e90d4e4e183a909c22aac519416b9be21ac45b9853100fe3b841f1837b1a22201207bc04103a20104313804100d60dbc178814101be0dbc4fc8d0b0d660ebc258838b0a620db41a98a2d042a03dc0b58a1a86a7200450d42f181be134411c899a8157344405542399a22286a04dc3e9086636f46cc40419482026c02a83af0082281c17884b106a627e42268d0b0d661ad45df8cb50472018c09b83958756247211cc8d71ac220943fb89cf0472270a1a9c09b035a0152020c09b00aa0bc45038353005a06b44fc8d0b0d6601041ca839710620eac1f48c9115d90e5e0168a4700fa11ea1cac44d0a91010668586b90ce201544dd853b034e01046e289cf00fa270a1a9ca0700aa0d4c26889f91a161ad45df8cb511cd0bc604d805500d60dbc0a081ad89a2266a04dc06b06de026c4fc8141035a0bc41e8840b072e0e52205cae50e1a2cb21e8c06b06de026c0a081ad13f20bc401f83a71d9a2972178c03f1a7a29241e8803f1a7a3b341788575148e0e9c6b0891687a3342c3588b73007e34f403f86051a161ac45b9803f1d9a0e9c63c8ae685e300fc76682f0872f298c0d583d0872b00fc7668d3d15ae0e9c56d437389a629ba178c453142906b6035836f013605044fc81ad148214c46f886b317761afc02a844d05e2281c23e839511ce209451642f1889a15241e98a0284bf152450241ad80d60dbc04d83970281026e0d6809b00aa03c46548a46835b06b43858a48835b281c0d680551aa6239a0d6ca410a0e1272055c70b1451026e04d80ab143614ec6fe8a068157026c02a8d5318a6241204dc09b035a026c0558a20835b02ac2888aca8157013c12f409b80fe01546a9809b11d901564f281ad05e202ac1b981d1025e01ac1b78055072f341450340ab815606b4178839703a204bc035836f00aa37c43598bbb081600b4031807903be1e2c4cb440b825e0dbc03580551be21acc5dd853111c211f427940c989c207b439d40ab872e0bc405584c911c626645ff810314321144064882e872f129c178c2f1035a139c1b6899b07520eac52183f314921bc452b42f1899227e407f8c31035a2fac03d802503be239c1788a4308b22f2c1d38c370b2a2eec7568a4885e300fc273836d07e632043788638835b102c1b982f1035a132423c88f3005a018c5ff847100f2269c06c8a3703be) (ReplayFast.packedGroup 6 0x28607e8ca8813303dc657409785be13143e840558eb21d5425f875a808328fc00ec01d019a39fc050401d819a028475a80cd0142009c68b80a1019a01043898be9012e02642c981df003a036402a80410ba2140c42b85a9051d026652380a1019a2fa40ef8ddd0039025e50d80a11926033201cc209037e09ba00ec0cd00aa059c01c80a1012e007459581e70151007602a801d041a093404b8039014203340b380a51652026425581bf198e122c38981ef01b22c0417f8896814b00e4050809700aa0074066813113f208340138c9d03de2c041ab819d0a6e17545974097814a093404b80cd0072028402a8167148e02a60f98c9d095502960da80cd01420c6c0b2409781520934066803901420594013805502ce02945248ef7100e025c0558c90814b033401c80a102ca225c02a80a9041a036405286b11c120e52054c0cd007202840b280ed01c602a450c40e389ce0622052c6991aca125c5b98ce902122de4113851b0a0614142c6811701a100e606680a1004e00e44e481fb16560eac7658b2c8073266c066801d014205940fd8d2b13f2009c01c804101c61ad45df8d1b00a6029c2c98357014a225a071c0e301b20ecc704842f06360d5c091815702322a2a0fdc99b01420eac0fd8d3f149107ee00e80551906291200ec01d019a06d413e8ae5160224540fd8d1a84fb03340da831b02ca06d400e80cd120a245448681fb0ed506d600e80cd0312239c0f38a1a8313033402a80a1148e286c0138217199229140f2848b1af2156467d41659d560332050c8e7003b0dbc0c489f9036a007406680411c46290c0b280d90ba20c6c0508a4082cb03340b281b51c46290c00e8a2d040e158c29083a71491062600e80cd02ca28b470a860a803b01540c48209037a0f4402080cd02ca062415c812f0cee06c40da8055041200740de856b03e6138452483ef044e304c525853304f90fbe066869116f2001462f42b980aa062410481bd05720f4670f89f8872f06f45ec401d819a05940c48055037a00bc02083af06de06d41e883ef072e38e451685d1003a03b45228a411aae153a1f7c3d1036a03340b2818900aa06f402089f9036219dc0738a45145a14c46f8854f0d6604240f984e117762f5476b43d1819a059415c89f9072e28b410380710c5a1acc6f88a44872f06247618054857303340b281f313d906d61f781899436062468881648313286c0b280cd0d1200044cd83a91c5a290a0b2ca4706de015415c850702ca0ae4066875f143505960b28063148a3bdc4cd4165841a018c0de802f091636bc6638189036a0a844f1816504da12bc12584d505120f54773857e85730ae45238a4907de015438089f9007e3b341cac3a714850c365ba8d7c8573291c18682b91436188402a848b0a06077c63f83950ab20ed21cac0cd04561bf21b8c2170a090c365238a1b14920ae43108395019a0c3463e831b81da28b2186c05509160714066821718421dbc18682ff112e31f215cca451436314c310427d80aa06fc25083b50d622dcc67481091dae03ec24685c2835b085c71d41a987e213920b5c433080904561f68e848113006444c405580aa06a40b5405580aa06a40208809035901560448055196a188c13e8bbf0d6a04541d9427d80aa022465a86230d3206a402081ad1c020eac1d38930835b022402a81ab04f901560d48041057206b402a42b981120ae422283b30d621a6402a8dbf04fb01040d4895080ab01541fc81a9008209f449f8c53011109f613e82b9088a0ecc35986630352010418d897c80ab06a402a42b98352010446783d105720dc40d4804107ee262c1d38e2313090dc62058089083214dc03f81a900820dbc4bf83a706e225dc1cb89f88833102c01f81a900823a34404440b83520224020840b0a4e2542205c1a9011201042bc897c85730ae41fcc0410352106a15cc1a90112010415c85270a7624ac1d5896a85730ae413ec3ab035209f215cc3f903520224020892b12d60ea415c896887f30fe41d481a9011201044be82b912ed0fe61da86b30cc606a40208ca7126d0f461e880410352253a1fbc03f1a7a02221e8c0890a6237c423e83758d662eec27941a9940e02240d4835306e90e5e21c83cf08150e2e4218d1486eb02241cb84ad0a6e0dd41e8838b122a018c4e483959c460e9c593438b80560e2c4fc84cb03be08041ca438b9c6e28b4366862d0d660e2c2d683ef123e245c2d8837c87df018c4cd43d18a4e2474031838b13a10dd604484ad0a6e149c1cb8375005628ac1e88ae50d66321464c439781120dd40158e05095a149c59f8ef30c561a643df8707072d0f4657685ad10090e5e1d38b32872b326471b8a3a871700fc2594375805614ec2f0411596e61a6408a8ce886d7179c3db431f88ce1f2213ec041124d022604480cd8082250a055c3f90765026631680988113281c06680ab03d60224015827d09e201bc3168673100e2d5c1d38b5c84fb13c468d84c682fb08446ac40ab811202ac18f817c833b0ed430e86b103462dcc697826c82fb00ac0f584cb02fa27e2055c0cd0056022405589f9033a0c7c015827d00c607ac1e8427d8056272446b84451dda2f1410089c2833b1094015824d0f7e0674102806316922f120cec91511ae246c1fb8394819b07ac066827d13f103361ba80cd005602240f5806f178a))))) (q (q (q (ReplayFast.packedGroup 6 0xd7410688390332326a0bdc02305ca04642dd819f147608340d682d9167a06dc0bd82cc836f08346ce81ad04da0e3c25c419f804608341b28183033e0ae40db8b1f071e0d3a0dbc20d057206da0cfc02306ca060c1a882e50b76083402f8189036e28bc0cf8ba90531067e58f838f033d03864c080e1153106de0d681b71d2d0d96011820d035a28c416c82d2866309b47778e1c823316ec2d48119058d0ae60de82b9092d074e3bf877103a61e520c4c35106ba0622172c2e514950bc6233818308490b9601182e5035a0bc2192c7390e6e179c39e42f183060bb6518805a85cb008c0d68a31041a094c16ccb811de2230a12ecb4b086a2d4212ccb1f0a4a2c8a129c44708ce17120dbc5370a562cea011c48d004506062958aec82f328ac5928177968206dc116877e8287007457040ef8cd203bc12e814281df1e84129877e8047008c07780ff195903be0c0802305b203bc0d6817902ee39dc1c341798302215c0d68e770046160c282817905ca09620bcc049005e05e4030814b02a210520bcc17909fd0b961c782f085b3103c0a7841685730d4402484790e2906060c08857055f06b412c42a5846e2fa212ccb2514562d043af897e8303060416a418f980e07020c4c1bd097d05de592801d1631016e23384248047008c02d40998a4a14e457a40978a7a06242958afc80b706b41d64023908e0dc40d6805b1cee160c04b80490a0a08340e0844708ce0d941ca8291064a008c0bb82d8804700bc030802305b1025e0d6837100b6160c28281df041a211404c809700a9026673b833b031e28ac5aa8b6113ba248c29780330131063e15c83ef055d025e282820d00b60dc44228297035a09142c18e771746025c1c788390ef61ec43d7850d16c1025e15282b9055e025c1f7405b89fe06b412c805b0302013c1068245025e05e42238467079e1df43cf87530836063a0c0cba109fd016e12c820d06e2016c0bb83cd07ee0b545368a5b03120b3c3ee405b84b208340d6824500b6060416a805514562d545b089dd0a5e08bc3bf418182ce06b4273818104f317642e982890a8215f20c0c8c504f1016e12c820d035a0dc40b384e70302130c1fb805b066209e61c78278859f1e84172878884b30b3c280848f06e209641768bb302f60b541fc42ed8a02123c176857b05a90bb616781ad1456091409442cf8a02123c1b881ad05da2ecc0bd8a4b0fca2e9c167817308ce0f3a176cd9d0a02123c24381ad04da075432f844b051215f43f282ed1679112e0d6850104da075424784c108950ae60a782b88987123c2bd44c19d4215f225fc47918b1109625f84250fb617a43ef44bf8f9e1f2c2f387c886d71ec41b587b281bf03c406f44b989621b5217dc1e105f510ce5d084328127148c04944b38a6a228a17dc52905f50c5e270831684ab14b435b414d829a019a0a1c2550ef102261ea80890fe6041406a80d70286311c0bfc6010bda1e9a082c17f020a1cba256cc8d1716070c0c344ab82a638940ab44a7805e23144618cbb056e0182250c7b10f6612e43d7449d9976070224dc3d500b5033e04480ce892f00bc24d4387870e0bc2067c0cf02fd09e63da87850f6e1e742c285e504f1123624584fe87cf05cc1f386b30c5a25b42e8807088f721bc2f1887081c7038c4e58ab102162a2a071c0e3132a26ba128c251145511e605780231b262dc216ac2d508f217e42ff87e088f31e8c2f987a4886723141e6818684a31db4128877c883323145d9818682531064094424f8cd204a4127825b0efd106620c8759049e1dfa155c2ab0882397215cc4330571114e3ed87df0bbe1f72225c7e51495110e45b88b50bca223221ec79f0f9217bc3e74433884a1f7c2f187dc884b17f42f687e288371f243e584c50ea5106612d82510e990ae615c87cc88173a9451740218032008212cca2f143228ec1fb853d056a1e843b882590eb10e565178a19147605cc29e83951166177c45b42d385a60fee1fd85ff0bde1f8a202ca51145d0fee3ed85eb0fbd0fe60f187671d621dd21fbca2f143228ec29e82d58fba1f6c2fa87a0859b0b54166434f8f620d3c3d643f195ca03b44b243ef8cf625321f3ca2f1aea28621e8ca2f17ce28621e7c6a9079e22e42ff8890879f17e42fb85f3111d0e565178a1902e614f445a42a58eba0a943ad41e39456078c51d42f18f6a1ecc2ef87b685ab0bc416a885e85e31e04170878c85a71e843d185e70f4d015602a84c3098a13043ea405b8f06016c16982e50f010bb61c7883885bb173422e8614859f0b3c42d82dd10fa0b5444142cf86760b3c42d4299871e1da43c282ed05aa1ed4600878e84670d0429e8be6812b1bac5424015859600cc014815f03d62fa4319862b0c5e1a5c32d8015177e089c119823119d607ac0af80290cb205a40288299012a1572166c7630eca0b343b341178222039c08b42df83d62fa215cc7c90be61f2a147c3a9162109f60318a1a848f113436589e483f708045e241e79a660bc20dac02d00f901060208ae0835b0e8c0cec0411479062629d824682cb10e441d4131879e245a091c0f518cd03360d680f5019a13fa08cc0f5051d02a601f801d150e244c0548b1c822f110c72140f796e201a2001c3fb07ce000c63d40e382221bea066c5b70b523b6465b40ab807e3a8c64040a9804e0b5a052c02b1de5) (ReplayFast.packedGroup 6 0x78436d8e40806f01042ee802300b602940d680bb15ce03044dc80370c66199c65340c18a5617740d6822f159a07dc01b86950c6619c42c4826102e617ec2dd824510e902ee57d8add131a14f42278694814b17740118041035a10fc05280bb018214ac3de40c1808224fc05d81ad0082177401180a50b8e26ec2958088817706b402085dd00460294501893d0a5610fc3ab83b6814b2b4421f8aed0a7a1a544be40998c9634e202dc5dd004601040d6848500b614ac1db86b30c5a02645738977006e2b3204cc485035a01042ee802300b614ac1db86b90dda01040d6837b1aa9016e576897d165a047456840418bba008c02080a119523584078805b145e282c52981ad14b2267c475803313ce057c27181e91535016e02085dd035a084c2098ca90142008c02d80991466299c29581e90ee102662ee81ad0426104c65480f11a4210fc052852b0131029621f89a909ce0dcc687811313e1016e5028a0f087e285429585c7116e21ac0a7889500b60ba446340418082250a046c0330325017e2e3808c80ab06b452c4041947e06b40208e370bba008c05d81ad008238dc2ee8023087e0154052805f005607ec5834055887e030429585c700aa00ac295843f05e620ea060c91d15a22c1c01481fa8177272c5198b35159a080436686330cce312a052cad100bf14ac2e3805e80ab2b0c4808027076a38a441d86b905de0b9c2ad404180aa25cc02a804116390236292808989c608d464b86ef0a29017e05287de808301542ee802316362b24020805f145d015602a81ad0112023202dc86b04ea016c44a408d814a25dc054897c811301542ee8023035a0104052808d166a14ac2428b27159a0c6c044408d811a02a62958dd4814b177473b85d314620754626854105aa2ecc139408d965a2b44583805f8d9a2e6c0a0404180aa1774776804080b70b8443d888080ab016c2ee8023035a015202dc5dd004606b402d833b06ae1214046852b076e1acc35c86bf0d5a017c052896d12ea25dc2ce8e6680b7177401181ad090a016c046852b076e1acc35c86b10d7e1ab4353805f014a25b44ba89770b3a0fa42e3816b0c060f7420f40a5876e1acc316802b05e601ba046cb35160e2cb448e897d15a2167407680290611016e0d68485011a0edc3588b7300b6233c49686d712f9016e0d685dd0046121404683b70d6618b43588b73014a016a04cc5c7012f119c45b408d842206b42ee80230a562cd459689d1123a25f4568802900660b5c54880f31b4200540f587210bde1c8a044c02b1c51017e5618acd159605044ae405592e6244c56489c705ee2c8a020c04100aa0d5c0d68a3104a5016e56889b50dae240202ac357042201040d682d88083008c02081ad00b60b5473b805508a5016e2c181ad0046010402a827900b6119c221405b80aa0914242825d0c0e21d42fd847a808306b410883570a02151c2e98ba10fc9008e423802300be0aba011c041005e06b401181c51b820eb2011c09700460234020805b00be06b4518808913c60bf41fa812f035a10942068149064a01543ed87890f2a1f4c13f87450aa60a6c06040978046023402f81ad048a122c27e811900aa074a046c0230082016c0d682ec811306b40118a3100820b4c02dc05b011207145c58c8d093902265c084a680b700bc24584fd056a230c462818e80ab025c12c404180be06b412281790046016c2dd805f035a28c404481df0082278c17e8ded084a10340a483251d2a01541f3827f0a7a14b407040559432287c0c0827e8083022402a802300b616ec02f81ad048a28c416983d5008203bc0e18b8a808306b40118a3100be0b4c245805b0b762864020821d019a0b1c3f9817f087a10345c58bcd0955022602a848b0046016c2dd805f035a28c40bb89e305fa12b4212840d011228bc5198a190a7a1f7c2e38a3881130c9405d827f0bce1ddc16d879a80ab008c02d85bb00be06b41228a31011213f40468a2b164a28ec1f080990306278c17e88450f2a09fc02a80f506590266077816f039e30043f9408d835a28c40468098811316ec0448a2b03c604a43b88761108a095c3b340898b6e16ec044841905a6278c4228186811316ec08c8089011b060c1c7836a81130b4c5c088c5049e0b3450c405b804602a410b81df00b6122c02f81ad048a05e45188089084a0fec169842f029e05244f182fd064a101406781a3011a14f413f83d0811b0fc450c4089848a28c42af85bf0b1e37b4082808d0236063407780888153016c02f81ad048a02a40114177895a0b4a054c48b035a28c42338447095a1f24212825081333bd4169405b80be06b4011805b042e13f41228a3101320bc4169855f170216fc077858f0113022450c405b80be06b402d8022813309140bc405b848a28c404c80a90306016c0bb4099848a295452d80990efe181c52c40a9848a02a40bbc177145502a6518843305a5017e01181ad00be36bc05489e3041a122c2dd81bf05420cc2054c02300be08340df8daf035a278c1368eef13be06b4011820d00be122c6d789e302f606fc64482a10e9616ac61382ff01522c6425684d507fa128c1bc82d10a9902a600e80a9130505ee02f820d091606b40118a31095a094a054c9c701522c6a02fc20d0a06008c02f82e5033e16ec10681ad02f6060c0c48b3d071e066423984a08333)) (q (ReplayFast.packedGroup 6 0x33f201cc9430072239c18d8dfe8073250c01c8d2b11cd012e61381908073250c025801d00721844523856b133500e600e80f3009600e2079c3a507562c5a01cc0f3148e266c47384e103e600e40138ec681e7291c473811d1489012e1fa81170082012c0d8818c809703cc02581911336239c52281938dae344c6a041918412331c24581bf05fd063e36b8d411399045e1fa858b0082045c0c6c8fd0e2618b43598d391a822ae455985b3198d045e025899b1a32239a020c3af0081010e0218269022e01820c4c5dd000d061e291858683070ce41e08410830310e459a417f80ce007c70c403b83fe01bc319803b0c5505f60d680ba82f708bc35041798a922b2a05dc37b0175003e00783a1033904f622285ce811f16841b683ed19f2197434d86bd011d02261b68088801f06b409e8d5317fe00b461880fd00f2077c5208a1b1492279451684e3045a003a0b9c01d149d04f64a1813d025a28fa0b5c02315a504f650d81ad027a272c0998b34827b28fc0d6843914921d5c6ec4133845e138c0f284810d2218e40b5410f8d46190404340eb874628a2003c007143500f621b83e91b0a00f435e84dd1d1500f608883e91b0a03ac35e86c516e61a9c7458655197a043c042842309be04f401e85c906420cf208ec1f30265001e0038a4681df35cc563408b874a2442003ca3f02f6001c045811d01de04b600e8610822b045435940ef947e14d40778174817f2a147288b16812b040423185b506b6055c7598613066e04b201dc6710dda2dcc01d408b947e04740038c310116372c521801d02f2369c1d289f9012a2bfa003ca3f148604740b9817b0872001c4a18d6b0d6618b40ff867700e1001e21c8943017e35ac3598663177618b4165853507ea07fc3438005000e360c2e081a9062e353c2ab85a5045233fc0ec417b947e007429a811d148605e41d283e5163105e651f8a430872173a0b9c173147d05de4e28aff02e22a120b9c7fd0a6a088a045c11d1cb628fc29a8173011505d609380e30e8905ce0fc81ff12b905c66bb862b16d904ae2208ee481df33740188cdd01f2006403d80d501a213d409582930396087c17c824301dd04ae09583291ada0ccc077416f9862251a08ec11d148d05ae0008b94823b0474520414f9dca271208eca4307d228fc29a811c82930e941d189d0828b18e400386828253007451e408981122e5a08ecd99023a1aca090c6610dca1074671411f803a251208ec71d19c90466231810106b604642b88dd702b5046e0768d9f0a85046623185b50c3d045e0ca82ac81c30384598411580163aea082cee51395038623e8acc819f0e0c74040cd9a22272a049c6b901261ac2060c4511dc902a61e98b5881330e8c57d4093828a19c43768092812f11a414a87c8807707fc29184dd045e15940ba8b950dca2e5c671829d0a26064425b803b06460a1a047c115199e1022045c2210ee10226320831c80b710ec3e44017802e290a01bc0f900f5005e51f8037002e14f402d4017806e005c02dc5dd08da022a00bc05b011200dc0d6852b145214ac21f81ad011e025c10983ff00f6043466a80170bba084c20985dd084a10f4158868d19960d9a04bc1ad12a1023e0d6852b1402023c29589a91ac214ac21f81111a1e23d2047c1ad0a56254202dc0370bba11ac02d808b887e1f22044c05b0112022c00e83a515c1022e21f80370bba06b40318a490b8e04dc4fc83b70d6618b404583a515fe24440738712811300dc02d80410b8e10fc2ee81ad011226ec54f87c9022210a2044c5c7087e00dc2ee808f01120edc35d86551336045c5164089835a2a9c1db86b30c5a1b3454e820d03de0222047c5c7087e00dc2ee808b835a0844209811e80b714ac0204037948628fc02080370bba06b4295808b1cee28c402d83a51a960e2445488ab0bea222a045c0a900810226209886a80b717640ea8121011501562ee831e809705f411f821106ae09d40dd804b0a0614140b885ab011d01060d68a48806f00dc58e80370082022402a805b0a5a171c30385dd035a361c5178341012e07541248894812f21dc73b886c8113015402d852d0b8e00dc2ee8973138e008c0448ac880b7010401b8ae280ab015401bc0410bba06b4011803700b6025c6188d8714662cd42958099068203044dc88d903ea06941318be5179d0306295822f0f0e240c2c486190cdd026656089bf011a242204bc05b0bba008c0d68b35012e03044ea80991371030604b81ad0082016c59a852b045e02ee122877e812f0104573805b806e1774011843f00b614ac04b8c311b0e02ec06080cd068214ac2a283b6819b26cc23b88d48183171c295843f045e0edc35c86ed09c6145205dc041133201042ee8023006e025c02d8d87143230c4295843f076e1ac45b980bb0dae23fa04bc05b006e177401180970182361c295843f076e1acc35c86630ce203341a08e60819b329c4d940c19b0e08bc2e3852b01821c241178b010d5e366454086b11aa62dcc62a890c818310fc5658ac31b321aac6e840978082025c4dd40bb89c608d43288746812f01042ee8023006e016c55e852b087e0edc3598663012e02963a38a18812f171c295843f0bba06b410d8413012d016e01b85dd004601040d68a29142a14f46c38b0706f61c2201bc5dd004601040d680a501762b9c01b893112c2) (q (ReplayFast.packedGroup 6 0xe62288038817f020c1ab837d08ba058a041c3610b9a11741c540558b62118c207403587ae2afc0fe8ac4806300c46b8400b8016239a018c6b90d621bb45b9812080233994049400b8016004408d853501e5005602a8006801b2d1c00a8a948017020c0c98011003a046c12684e7075e00340058b1103122c6421f814e80170e8c005800d032612c408d8011006234440b38011003a046c29a89d100ca35c2018c01113961e1c59a400b801a064c008811b0a6a093427383af0312064401481a5006231c400881a50052046c0fc853513a610e46b8851904662f9c72c86b300160c541a2865702da05a401a847f0cea09ea018c011034a00a408d853518e2272a006c1290746064c00e8161074a2c4458b800d0062372c0c28beb13f1003608d8011003a14d46b886b108722c5c56380ef0b4e27e400684d1017d0586258801d033a0e9458b8161161d06760c98011003a046c29a83a516222c5c5638b0f087235c41f485a7182e1ac20c9c3a1025104f61d7813c8323004408d8d111369019635986b91776198c3768064830b004400e8aff067e046c12687eb045a12ca032cb831cde155c3cb806503090586008801d049a046c0b3816109a2368c5428aff0fd6193a0b0c7311ac61acc35c8bbb0cc61bb400e811b002214d46c1822d1cde33840c2859f00cb0584032849e82b3069c0ac418f83c21b6c5e7415982be07846a3411b8236239a08eceb302ae17c40ad411b948e04744238083875e0044126811b035a020c29780ba810709341bd89d112fa00cc04180270619046e08d83af035a00440ac897d004e35f431686b3075206041db415980221d7c4a1411b875e046c008411d940e004408e8011075e06b423b8a48823b0ebc08dc1ad0a5e2922063c0f907b63372004c2bd02161b4c31c8d0d0016002406381da822f092c14880b902b103f6056872c81e70ebc74b40118022286a073cec9000220ea008c01111cd036e0ce8300818b042c660404b846a148426e8e071a8a1acc358800b0cc62dcc60b81dd018a0212008c1910021005e4fc8a2d13ca03740858d0d08de18e2008c129074a005c008804b1482266c07380f3004a028406d89f881e727e40568c6b0fce0424085823515222cfc07c80d104262f5a073cd21148d012e025899a81b7082c6e4889b0d620c3c4f240a18052281a025c1a91491008e29883ba802f064409680111286005c02580231336009c387804b03262aca025c0270239008e4cd80231286009c025870f155e308c17b8a9c8047250c01189af1386039c5e140239286036c0198027004602846968aa6814300cc01380f30a560bdc6968ab901422a7206dc0270096273c4e185211829012e25880270066012c1a480da809734b455a40239a5a2aba00bca49002e0ebc008804b1286009c1c780fd004627342938d4119f61acc0ef862d0e26036465089d30ae6063c4da84330f65008e07e818f075e046c50381170e2603646508022823700741d0811a82d73bbc2c0411b83262c4a07ec027023603f41da86b116e6009c67d81df18e2068c37f822702d60d5c136416b81fa164c67d40fd8a4219aa00bc0111492012c4a180fd004e0ebc0b58017136a083461181bf1b5e331c24589c304ee16542d88c8905ea008c40189ac802f009c0b3801713a616c42318ca11c36036408089ad0e26270c0cecb7b115d005e1d7844f002e10b45e2416b804e0ebc17b819d002e05ac2d88ca1198e040409b419d804e389c09b820d037e36bc66389e31de2277a09bc2f309c63aa207ec943004e03f408dcecb139d03f64a182f70962291c06dc0271d32381c3588d510d69012e4e48b2d0096064c594404b9392250c59680fd0962272417b8acb046e1c4c2c5804b01b503f6596856b165503b64ab83ba814316c4663408d8a4e2842008c0111435022e1d78533000d01d62d08051840613ea01cc02b099d005601c8b0a8027081c08d401191ce010400a8051002201d40458627011a28b450383ed09c622bc0f4866700261a02046c4d113c9022e290801100ea134407686d9150101d610780fd00f50046046808b00ea0284423899b0dae18e43318137002228b209bca770e8e2a02050c9cf151e004451b408b811a01d429082a9011626b2046c0a10362291a03ac07501e232a40ce8137139e28dc0468ace826f148403a899b006606bc36b8bbd036d00461f684e30dae18e4322868300220e42028c04100a20ebc09b861080a301444cd41b789b62b0a0d7c1ed035d06c64cd81a980660a0a0cfc3e91d1506760788d5c823b047455b402181a2034c048802119120b044ff40ed807228b2045c9c3007307c43274015928600e400a819d121a240407681b90c66199c0c8891d01161d1c46b419d802a00e417986f883330e94563401580720054480808b11ae064448e819580563bcc3198667192d06461d781ac8117007404540158072064400a81951ac61acc31682de832b26d4028c0511ac5063e17b81eb17e62732028cebd0d610056695819100720ebc0c781ad042227445688ab706ae00cc165801503d61c845f48697062a18ac317822704622dcc5df826d0102068c028829f0615064601c8509003a063c10883a5158e00740f58be90e2e18ac719828e831f099437c418d9c0a2aca08ec70f13a1045e315862d16e61acc0c740f383de) (ReplayFast.packedGroup 6 0xebc0d6808d15a10146776801d035a2b445638401004a04da025c02300960ebc0d6850e8097008c024c195140d010e3328746807b056454f403183be312a011c9f900160ebc0078021800235844a1401181f60082000ca47000204b44cd400784fa002a000c00703ae286c003801103e61384228889b178a1acc3588005000218b433180c316e6076c040807113ca0aec0848124802300440948023149227e400581bd04820582011c56b000d00461d7800b0022003c0948007153e2af4718802b07461ffc228883a802304a4003803d0062010c0118011003a2b3404984410a42039a011c04b1a8618b435986330dc200ac00583a300fe1a3c02880231b22012455b4023801610e409e8b371562008c04a40518d1e2f14005838307460ebc2178439027a102c0c08b371562148475683610aee01a45e882ce8097007456680930a4210840b24043800e00f401880430056350c31686b31be219cc5984043959a284421c8531084220ea01ec007006200f42288421178900f60188129000e00f41d18043084201bc31686b317de0074005856b012601265a084e11d0e0c62021c56b156d00f60038043007a1084037862d0d661a3c6f88b3d017e15ac59d4043831a2a7201ec00700d61084347806f0c5a1acc6f88a11167a020c1a48b3a8063001c0358264802338546a140078062010c008803d01160ebc005800f000e012409483a3074a26a41d2836f02ce12c406689a300ca0ee2024c03d143500c600583af007a003c008808b0092012c01889f9025627e402883a3015100c60188e491dc9014600e83eb1689012e0248043002200f44a181630256058c6e58a3303fa012a018c3af0016003c0188ab08093010c008803d0116250c024809900a203ac008803d011601241d7800b001e026415583b70d6200740778aee80a30ebc005800f05560edc3588b7300a22bdc2138a7f065e19e45194099809200740218011007a022c4a18dcb1432026c04c83b90d662eec008803d01160ebc0c48e4f1455026604c8af0813700f44a180cb0087004401e808b0086026c1d7800b001e27e400e80c101920074057864b077103361d289ae8137026c0218011007a0ebc005800f05562b9c4dd8ae510660e94570836d07d2341a064c01d02922c5c1d589c4818306644da40af93960e94588409b928600f472d800a81272b1c1d18ad080eb0ebc090405182220d2a024c00b007a0ebc0794043802200f4045804302520e8c0248441076e01fc1d181110d622dcc1bd808480930ebc005800f153e00c455b4043802200f40458943008601fc1d7800b001e2b345738ab103f2007458883a3166a142c1178ead0b2a012459381e701262f4a024c1031c420412021c011007a28cc1d7800b001e2b9c558860d009500f64a18075000d008e1c18069015e072407a817f0306133425280f6802b2c045fd8a3a800f004400583af0046093429a800f1286005401e800b005a0ebc126800f0a6a372c0218649000e2ffa021c0cd009211041d7824d0b9d00f61d7800b049a003c29a803d002b0a5400a403d801600b41d7824d001e14d401e864917fe040c003c043000e145c3d0403d807a10e414084391dca05a2024c00b075e09340b9403d80160ebc126800f15622b345988e0b0d662eec06440238022002c1d781291286008c01e800f0556022c5738a9f15ca11a41db86b30d7e2eec6c28a190092085438d8cab0eda036404d404982da2ba201ec023001601241d7806300a20a54234871b007a31bc105871501b21db405383b30d661aec35f865501c2030404d84ef0d09026e55584eb0135030600580631562272c5b78a8b104a030451940e193922c9c65f8aae807b0ebc234800b052a1c6c03180bd0f8e1b1c42787f701c204443a08127029620942988533007a2c0a0a5c3e91d050146005802300920144637820b0e2a052c6ce4051948a14c409e800b005a36ac1d886b302f2014412f413d888a10e459340239436002c618806317fe07446d380bd024e038c3a1884f08a21d04206874909da05d2008c3a90022008c09e8a4082e7003c68889ae82db032455e41698a9226d20b1c3af0016048600789f88047250c0e8802281831c9452240239286008c03ac00b005a100409440239286004406080750046291400580630a620484412899b048e27e2090c44504bd008e2228a4500a21acc01140518a6216841658bbb00a206da03ac0c10242111403a8521074e2cea03ac07517c504862988dc700eb002c0168dab177601d2060c6c716522b2c29883751be101d65228a2d00ea281a025c5350456058a008c3a70242012c0b480110181058e60781630cd9030655b8aed075203044e84115961639b4679866c819704546e581f1143100460088dcb0a420ea450d8239135e270c2288dd90d7219c41bd8c0e80230044065800a806b03e420a401187420074005802d006a2bfc00e8ae113f20ea422889c51bb2142c00841698742047a030c1bd005e018405b8209037a018c145828906aa09aa025c3a10095058e5b98b9d1d25045611a852109ba381c08a8d448097002c031811f1b4e05cc00e89c500962a120b0c049005e06f40e084951d3d053e1488de48243002c61889428237116468e40f3801e27da077c01d15e213840cf4083844a020a05fc35706fa0b7405f85af1081)))) (q (q (ReplayFast.packedGroup 6 0x330412a8111011a33d4049400180220004052881f013602a4062808280030cfc16580010a0e091409787790d9e01e439f4041806e01d400881f9009a330404081110742024a01bcd610806025403a856f01010026004899b006e07440208dcb12322ba45818c55015a0cfc31f867100862a3407c8cad1cfa2ce2021c33f021603740214041806e074450d807b11cd00de6e581d10072369c4238399006e289453585230082045201bca1b0a5208bc3868036808704e4671404194d6061c51a40098a0e0024020805900e228444e088db034a02b4021805680e301640e689b51332069c09780b50e5202b44694059934a01c45ff8399020601644cc82fb133901664d889b7136614a424c40438cfe1892020c0090082010c5088ae90b962462021c04302b22414056802903563be457083a115cd010e55e8901015a3adc02c8c548083002401680c1103e030c6d383990082284451286190c722e5c671810b1529010602081591432010c50e4041940614a4386804081870084008815900e903060048e5a8017280c3868a08801300244cd8d610182365c00540c19ac2084c03a804b0052030407c8bd701a2042438240c180521c1403cc10b011500264cd8079002e357c09780b50012281a00bcd5f034100260608b39025e137406181df001200cc00b40098012243a060c0c711e602b401480c0818f147407e88e6818723c4056872b04062c0a060cdb318d5002600488fa80f300b403c81df19ba11c401c8399046a03045088b130ade2ce2060c4e3018228dc0048a8e81831a8451e404988260122057c96512f625dc057897e817f0e040de802f070a2e1c6f580470145002606e80088147309415b8e0e80f731540568c1e80b3016431d4077807e12f2036c0071481014e5ff8385039205341df4007800e27e2005c213001601ea022c02d03922e1c0338035808e01141ac4007800e141c036894301fe00e423080771df60e641cd8859003200d46908ca11b0e048c2088ec10ad213f45dc83cb0a96047414b84af1732135201ac99b10b2077c07f8077004a3bec2308035045e028c0198c550b9618ec5df8053014e05540ad81090676374c2918a12814700d41178507073602fc1cc80c1018e028c12288f3045e148c439813112210306488891711f21c1c089810e806b03fc1cd80bf10b2077c03b801907323bec23089071406087c06080d5060600d2060cad902be318205fc46101fe357c06f826701fe0d8431b89e8815f08bc26e8db08003000430340a9800208f2052c001145d026e0008ad4813300045a1409780022d3a04ac0011641024e0008a52811b000452d408b8002279a041c001152d02060008a4c80eb000450540718002267a036c06d00df0e1423083be80db00040b74007948227e401c89430732001a032c43b0f55018e01f8c430d4619042c84043808636fa025c00111d5012621980228073000451f402180022c7a00ec97b02f624b2008c001143d002e08683be800f1184618838d077d00061d781ad149200841d7800b0022018c00780010752001c297809680030124005801100c60004025802d074a207c6d38a1b0a5e007401c404b802200742de40498022002c031807480832b147348a7880431d7c0104039845a00da010c0211435008e2b985c70fc5008600580630023266c02080390266002c01180210022033c0a140398002008c423800b00460084067811e806f2bfc7238a8480430084008803702662ba201bc011007200dc0248ae912f22ca4297804b17a5012601c80490096250a024c52700920eea025c07f00220ebc00081ad06f600e400586b116e60214085804b036a2792025ca1b05d628b2024c12f089a2f7201bc0110072002c011802f000200845748979045e14bc10c82a31b922c0c7238a8c8043149c008807f006d00460118001190600e4010801100ca012c11a804880cb04bc0cd404b913600e2024c6b30d6218b45b986f700d900465228039004600040248487113600840008023041a002c0de80390d622dcc11a834b0dfa042408581ef13ca004451640498072149c0008023041a002c0de8b65191205741da86b30d62198c5b984e3046a0d2c0ee810902160aec06b89e4807327e400083af0016003c011820d037a34540d6874b0866292c52285730a561f6a018c8471285008e1d781ad1492008c29780651435008e02080490062012c01c8023031e00040058ae512ca109c5e9802d14fa1acc03e86630149012e01c80230002002c4ae8acb157a00b42138bd314ee1ae403e86710f5100c60248039004600c45034037875e05f2018c04b08a201bc1dd86b30cc600c4097807f006e038c3588b7319c6286a037c12f12ca03b4153897680971144097807f075e06b4122837b00de012c076406f825e0004005802d103e01bc1b4834310d901be22b877c8073008c1d781ad00ca2b441d78001035a002c6b0803912f90196024802080971ac45b986b30cc6138c11a815f0e8e0d2c0ee896d0212042c15d895301f6034a010c0210015008e0258023075e06b455b8051832a2a72025c3af0046012c0d68051032a2922028c3af0016003c032805100010196032806f075e06b40388353165901c60ca806480df00041d7800b001e06b40328195167614dc5a083610b62118c30b81190c262c1c37a849a80cb) (q (ReplayFast.packedGroup 6 0x11940284015928600e4005800700aa00542188017001a007648f890d02820d7c556401787d211943e480130c69005626e8b3116b628ca005c007025e01fc036800b11ce00a450d400b80720e6401c801500fe04bc0018007002e0824005838d1d4e2c3c00e8b1880171c1c351864100162902016c027186d0076230806480372eec3168207155a2fa448f4017947a00e426e850706da1c1c34d868307e6279400b8a40802b01fc097806d000e015448b800d804e02ca003ca470072001c5ff80d9005a0ef46a9807f025e01ac0368c3100aa13740068eaf0732014c00d8a1b147a0fa426e836d1bf234d435e801480372c44545803f1465003603f812f000e01ac0368039005a0ef46a98c3100aa0e6426e864903be2ffc06c801b07d210c403b85a1080e1b0c35e86e11bf213dc28e800c80372c4454580e51465001e5238007003604bc03f800300aa00740678a4307d2286c0448a3c803b00e41cc801b000e01fc02a801d00e60fa402c806e803b25c44bc801d12c9001e00d812f00fe000c01c80550a0e0e0402f804b16662c5459c83e909c6001a02fc1bd070200bc757838500bd012e01c812f00fe000c1c0804b072e089c034404b8072006c03884dd025e01fc001838100aa012c1f4807500ef2bfc6848b0280eb10c41f485430d7a37e451e404b94662c445988dbf175a012a038c4dd025e01fc001838100aa25dc4b88e350d3d017e5c38b8900e1006e02f801b007101ce0eb8ae6803704bc03f8003073200bc2838021038a3abc1c28b77003601c6601804703163092037cae91a122b8202fca47025e01fc00180390702017c1cb8209044e0cd4034ca3d0d42291202fc07f025e00e400183810a0e017c5808aff017e2c0c0398d0880bf00e403f812f00060e04283807100de00e4097807f00da017c0b8806880e700e402f812f00fe000c1c083f300d201be11a806e80e302fc520406f8072141c00b8b0f0d422ca2034c12f00fe000c1c0850715122a1405f88bb1519017e097807f00060e0402a8507164e2c4405f88bb166101760cb824a8053009c1ef8028807f00fc04740098012120a02cca3d0e1a291202ac39b00710146138879103663bbc08b404d846a10aa025c4dd0a3a081c60c404180060144001893a8023004450d40038006004609989428007286c01c8003128600441cd8a410a0e012c1cc804d00aa010417b8399122200fc271869e80ab2b344808ac707d210c401383c51b120d8c5698109014e1194627404d87320e1419a8eaf1dda0724034801f07920efc0a68151028e215404f8c4d01a213f41e381d505861222025c04b0842281c52188e7009a28f45238e9114be1194525404d90ba1374523404b870a0cd475781c900d2007c21083bf03be05340a3842f01a2225c03986330c621b84360804b07d2101c52385991495012e0e38b3280830bdc48b40379b2e3a9a008c39b002200dc5038041148a292c02f8a4280830e642ea8a45147a28b46df8ed51c2d00461cc8a0d165200445874037940e00dc522403d8fb637a43ee400786da1a946df4003807a000c1fa8007008227e421084611d220e6c4738a43147a02ac1b18e0113ca029c35180f50c8233640aa404187ea001c01e804b05ee01d201ec003007a048403789f8807b000c2838039007707241c2839900ce0efc05184611cad000e0018a0707ea001c01d800f05ee237a01dc2f7009500de25d8a46801f1184426400b88c204041ab839302ae3acc05c810905663ae404340038006002c007803d1565003e007802180422912014c03b1671008650d870d147900466df869b0cc6325a005ca11001627d4007c399001d000e5038003002200842dd8211058a38f2010c3f5000e02f4010884f15660fd400380291569008607d850706ae369408d8037004211841cc8ec10bae2c4c1ec8a31167a22c4598403786ae03ec283803708c20e647608d3102ae175c2dc8de909220f2c2a584a9096900de04a820508fa37dc36e8b9d192d00a610282bf1bed0046001802913f200e407a84611d8234c426685b7002100a64fc85070072005e07a84611d8234c42b483cb07863b4c04e8803174e0d844f48dd70c29000e5038003002e27e410885bb06ae0404189831118c60b240a980b10d2638f200bc3f5000e291400b8019873200e200bc285002d000e50383f5000e27e4283801908c20e64014839b0082291400180371465000e10085d113ca28f40018a42808316c41b08055112631fc30b82730ada05aa01bcef5147614942b9843b116500a65228a2d0402005e51e8017148d006604580db0149005e23e807680230f2c2a58ed309263ba2004c39d0359000603689430002004400b8a07005200e450380f90012042408880d111de024422a86290ace1052004c0f9198200240ef82bb1b92006406a4011800200e409780b50022281c014890511ba042c1f18ce2805302b450d8029006606946474011825e0e641cd8d5f024e004405680e30e4d004646e88e511d20a34477400989c608d40af8c7301090006004812f0a0e00041cc838517fe369c022839b0206049c1df824508be2ebc1a18011045e1de2008c0110222042c53f4011846a209a000c009005a00dc0208011000237240ef804d014a207c04d84e31982017408880990742025a026c1df01f20b2c10f807502be) (ReplayFast.packedGroup 5 0x18c4329813b02222b3200fc3850392019c053801f000e004c00184dd188a009a010c021000d006e003801315960e6c00d8b26804f1124074806b084234a431886530276042408389e08047141c01c80230076239a011c0390032284400380130736006c5984021832a284200ec1951201006600c801d032a001a00ec063158d006e088859a800f250c0e8800700260056056804f000600e405a80a10e5a00541cc8a3c802b20346144013800627e2005c3271dde002a007c381037a00bc1c28b87006a37aa003c03911ce000c28389431ac20e640038a47046a01a2003c399000d00361398eef029e02da003c3850089000e001801b0019000e003812f00fe00340358003041a0154283800f009e00e46418037082601545218a451bea292a007c507000e0034097807f00d6000c00988e6801b001c0188015001e01fc2838245001a0fa450d822f0e3219345034015800e01542838015009e00e400e81d1041a320c01b8433082625dc4bc802312fd00760038039001e0154097807f008232a40788399148628f45d589e4802b001c03f801d03a20054467401d800e04bc03f87bb0081005e023824a801f01fc003812f00da01ac0018055002e00e4006800f003704cc50d400f8a0e0834641800f006e2ca40248b2e801f320c0074017800e04bc03f806d00d6000c01c80171d5e0e1424581c518060ff45c584fe802f01fc003812f00da01ac0018039002a0e6401040158a0e004e10681bd1b3a3a74137835d06a2002e0de820d005e017464d4007948e002c01c8007073201fc097806b00da1374473800d10ba28f2006c0551485002e52380130016001c006401380161374097807f000e00e402a806d12ee233c4b283e9086200cc62a8523015e18e423283068017002c097807f0006001c01c8055037e3a7400a801707ea006c013802908ea00741f4843100263afc51d401d94662d3459b401b80aa245c00e846506ee3a444884017802a00e4097807f0006002c0df8e9d096213740b3800700aa005c47380270052006c5808b2f0656081c182401b88c20e64016801b1476147c02d402d80fe1a6c0168e0101ea05da014c3611a2a09cc0ef82e2802f245c51982070549005601c812f00fe000c00581bf1d3a1374003805500da25dc467896d07ea21742d0897106fe3a9c4bf847519ad002e26e800700aa002c00a8029001b003400b402992ee233c4b2897907d231540a283de802f04cc4824015801604bc03f8003000e00e402a8507128600541048017086600a4006843107d2137448c891f0a3a16642e385730c061c4438f868280532cc459b851d0b3215cc01e40178412))) (q (ReplayFast.packedGroup 3 0x32b40068a411b9603e4516804313c900360568135185628b403e89e480170024056804f000602d452385230e5900260038a1a800b02b400580070a0e01fc4b28c550c7218ec3318bbf1962015c0028b8d04b602ea003c00911ce001c005c013015a0132004c04f0012000c03f850700720e04006800b0032003c59c400b837a083413782750016053c1a6801700c100660318b14801b15ac0034009800e00640118039003a001c009800300fe141c00d80e9089200840e4838500ce029c004802b1a5218c4329813f06760032004c01b000e004c01083850392019c05383bf089203a400f8acf07320e6c00481df1b9e) (q (ReplayFast.packedGroup 2 0x2447383990c9228f410c823b140d000601c80070012002c1fa806b00fe00046e58a47145a0e640c38a3c801700241178007007200144738a4714820e6432484dd0a4601a451e81df110a165c1c283471486116c5254007800e0042002c00313f202b4002800918aa18ec31e8bbf0ca632c4012800b002a) (ReplayFast.packedGroup 0 0x39073e266c01c8001073a2922000c00313f2001401c80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20502 : (runProg 6 (evenMask 217) (s20502,get4 s20502 0) p20502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5115,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1112,(R (R Z7200 u10 10) u74 74),Z1112,Z1112⟩,Z2345,Z3284⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z5649 u120 120),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7343 u34 34) u98 98),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2565 u34 34),Z3575⟩,⟨⟨Z713,(R (R Z6796 u34 34) u98 98),Z713,Z713⟩,⟨Z1534,(R (R Z7691 u34 34) u98 98),Z1534,Z1534⟩,(R (R Z2801 u117 117) u120 120),Z3868⟩,⟨⟨Z927,Z7014,Z927,Z927⟩,Z1851,(R (R Z3102 u108 108) u123 123),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5190,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1144 u85 85),(R (R Z7232 u10 10) u74 74),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2404 u39 39),Z3341⟩,⟨⟨(R u91 Z554 91),(R (R Z5775 u36 36) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),Z7426,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2621,Z3649⟩,⟨⟨Z758,Z6870,Z758,Z758⟩,⟨(R u27 Z1571 27),(R (R Z7745 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2862,Z4327⟩,⟨⟨Z985,(R (R Z7047 u10 10) u74 74),Z985,Z985⟩,(R u103 (R u101 Z1995 101) 103),Z3178,(R (R (R Z4855 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5383,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1183,(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),Z1183,Z1183⟩,Z2444,Z3390⟩,⟨⟨Z621,(R Z5863 u120 120),Z621,Z621⟩,⟨Z1483,Z7507,Z1483,Z1483⟩,Z2660,Z3746⟩,⟨⟨Z804,(R (R Z6906 u10 10) u74 74),Z804,Z804⟩,⟨Z1621,(R (R Z7768 u34 34) u98 98),Z1621,Z1621⟩,(R u121 Z2931 121),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z1029,Z7114,Z1029,Z1029⟩,(R u121 Z2093 121),Z3208,(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5462,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1225 u8 8),(R (R Z7280 u10 10) u74 74),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2476,Z3517⟩,⟨⟨Z679,(R (R Z6750 u10 10) u74 74),Z679,Z679⟩,⟨Z1511,(R (R Z7643 u34 34) u98 98),Z1511,Z1511⟩,(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6954,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1652,Z7851,Z1652,Z1652⟩,(R u121 Z2974 121),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u21 Z1096 21),(R (R Z7174 u10 10) u74 74),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 Z2230 44),Z3266,(R (R Z4901 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5148 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1132,(R (R Z7206 u10 10) u74 74),Z1132,Z1132⟩,(R Z2354 u38 38),Z3294⟩,⟨⟨(R u103 Z346 103),(R Z5710 u36 36),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1379 91),(R (R Z7356 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2578,Z3596⟩,⟨⟨Z724,Z6824,Z724,Z724⟩,⟨Z1539,(R (R Z7696 u34 34) u98 98),Z1539,Z1539⟩,Z2807,Z3876⟩,⟨⟨Z932,Z7024,Z932,Z932⟩,(R (R Z1866 u98 98) u108 108),(R u57 Z3112 57),(R (R (R Z4834 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5248 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1150 21),(R (R Z7236 u10 10) u74 74),(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2418,Z3359⟩,⟨⟨Z570,(R (R Z5783 u36 36) u120 120),Z570,Z570⟩,⟨(R u91 Z1423 91),Z7440,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2641 u123 123),Z3665⟩,⟨⟨Z774,Z6887,Z774,Z774⟩,⟨(R u91 Z1585 91),(R (R Z7755 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2866,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1003,(R (R Z7051 u10 10) u74 74),Z1003,Z1003⟩,(R u103 (R u101 Z1999 101) 103),Z3192,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5400,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),Z1199,Z1199⟩,(R u44 Z2448 44),Z3447⟩,⟨⟨(R Z640 u5 5),Z6713,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7523 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2673 u36 36),Z3752⟩,⟨⟨Z813,(R (R Z6911 u10 10) u74 74),Z813,Z813⟩,⟨Z1627,Z7803,Z1627,Z1627⟩,(R u121 Z2940 121),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z1034,(R (R Z7131 u34 34) u98 98),Z1034,Z1034⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z3233 u59 59),(R (R (R Z4885 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5492,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1238,(R (R Z7286 u10 10) u74 74),Z1238,Z1238⟩,(R Z2483 u108 108),Z3525⟩,⟨⟨Z686,(R (R Z6755 u10 10) u74 74),Z686,Z686⟩,⟨Z1515,(R (R Z7648 u34 34) u98 98),Z1515,Z1515⟩,Z2755,Z3821⟩,⟨⟨Z904,Z6977,Z904,Z904⟩,Z1656,(R u121 Z2978 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨(R u21 Z1100 21),(R (R Z7182 u10 10) u74 74),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u37 Z2278 37),Z3270,(R Z5014 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5155 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1136,(R (R Z7211 u10 10) u74 74),Z1136,Z1136⟩,(R (R Z2377 u102 102) u109 109),(R Z3312 u120 120)⟩,⟨⟨(R u65 Z450 65),Z5736,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),(R (R Z7360 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2590 u98 98),Z3613⟩,⟨⟨Z733,(R (R Z6839 u34 34) u98 98),Z733,Z733⟩,⟨Z1550,(R (R Z7736 u34 34) u98 98),Z1550,Z1550⟩,Z2824,Z3888⟩,⟨⟨(R u27 Z945 27),Z7032,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1882 37),(R u121 Z3144 121),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5354,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1160 21),(R (R Z7242 u10 10) u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u44 Z2436 44),Z3376⟩,⟨⟨Z608,Z5822,Z608,Z608⟩,⟨(R u91 Z1427 91),(R (R Z7448 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2647,Z3689⟩,⟨⟨Z778,Z6896,Z778,Z778⟩,⟨(R u91 Z1592 91),(R (R Z7759 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2871,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z1014,Z7083,Z1014,Z1014⟩,(R (R (R Z2032 u36 36) u38 38) u39 39),Z3198,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5408 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1205,(R (R Z7266 u10 10) u74 74),Z1205,Z1205⟩,(R u44 Z2453 44),Z3469⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6729,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1503,(R (R Z7529 u34 34) u98 98),Z1503,Z1503⟩,Z2688,Z3763⟩,⟨⟨Z822,(R (R Z6915 u10 10) u74 74),Z822,Z822⟩,⟨Z1640,Z7810,Z1640,Z1640⟩,(R u57 Z2947 57),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z1041,(R (R Z7135 u34 34) u98 98),Z1041,Z1041⟩,(R u44 Z2179 44),Z3257,(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5541,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7292 u10 10) u74 74),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u57 Z2499 57),Z3550⟩,⟨⟨Z699,(R (R Z6760 u10 10) u74 74),Z699,Z699⟩,⟨Z1521,Z7655,Z1521,Z1521⟩,Z2771,Z3830⟩,⟨⟨Z913,(R (R Z6992 u34 34) u98 98),Z913,Z913⟩,(R (R Z1786 u36 36) u39 39),(R u121 Z2982 121),(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨(R u21 Z1104 21),(R (R Z7186 u10 10) u74 74),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u37 Z2290 37),Z3274,Z5085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5183 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z7227 u10 10) u74 74),Z1140,Z1140⟩,Z2389,Z3317⟩,⟨⟨(R u27 Z522 27),(R Z5761 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z7375,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2600,Z3642⟩,⟨⟨Z752,(R (R Z6844 u34 34) u98 98),Z752,Z752⟩,⟨(R u27 Z1560 27),(R (R Z7740 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u103 Z2852 103),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z7041 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u103 (R u101 Z1985 101) 103),Z3172,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5377 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1173,(R (R Z7246 u10 10) u74 74),Z1173,Z1173⟩,(R u44 Z2440 44),Z3384⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5850,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1446,(R (R Z7452 u34 34) u98 98),Z1446,Z1446⟩,Z2652,Z3694⟩,⟨⟨(R Z798 u8 8),(R (R Z6901 u10 10) u74 74),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1603,(R (R Z7763 u34 34) u98 98),Z1603,Z1603⟩,Z2877,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1021,Z7090,Z1021,Z1021⟩,(R (R (R Z2036 u8 8) u36 36) u39 39),Z3203,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5432,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1212,(R (R Z7270 u10 10) u74 74),Z1212,Z1212⟩,Z2465,Z3491⟩,⟨⟨Z671,Z6743,Z671,Z671⟩,⟨Z1507,Z7554,Z1507,Z1507⟩,(R Z2698 u120 120),Z3792⟩,⟨⟨(R Z828 u72 72),Z6942,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1647,Z7835,Z1647,Z1647⟩,(R u57 Z2952 57),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z7160,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R (R Z2221 u108 108) u123 123),(R Z3262 u123 123),(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5587,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1329 u25 25),Z7311,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2541,Z3569⟩,⟨⟨Z706,(R (R Z6769 u34 34) u98 98),Z706,Z706⟩,⟨Z1528,Z7675,Z1528,Z1528⟩,(R Z2778 u38 38),Z3859⟩,⟨⟨Z922,(R (R Z6997 u34 34) u98 98),Z922,Z922⟩,Z1799,Z3096,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1108,(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),Z1108,Z1108⟩,Z2333,Z3279,(R Z5092 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5116,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,(R (R Z7203 u10 10) u74 74),Z1113,Z1113⟩,Z2348,Z3285⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5661,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7349,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2568,Z3577⟩,⟨⟨Z717,Z6801,Z717,Z717⟩,⟨Z1535,(R (R Z7693 u34 34) u98 98),Z1535,Z1535⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3873⟩,⟨⟨Z929,Z7015,Z929,Z929⟩,Z1854,(R (R Z3103 u108 108) u123 123),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5199,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1145 u85 85),(R (R Z7233 u10 10) u74 74),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2406 u39 39),Z3351⟩,⟨⟨(R u91 Z557 91),(R Z5776 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z7428,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2623,Z3651⟩,⟨⟨Z759,Z6880,Z759,Z759⟩,⟨(R u27 Z1572 27),(R (R Z7746 u34 34) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2863,Z4367⟩,⟨⟨Z989,(R (R Z7048 u10 10) u74 74),Z989,Z989⟩,(R u103 (R u101 Z1996 101) 103),Z3180,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5387,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u85 85),(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2445,Z3441⟩,⟨⟨Z628,(R Z5869 u120 120),Z628,Z628⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7512 u34 34) u98 98),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2662,Z3747⟩,⟨⟨Z807,(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),Z807,Z807⟩,⟨Z1622,Z7773,Z1622,Z1622⟩,(R u121 Z2932 121),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z1030,(R (R Z7118 u34 34) u98 98),Z1030,Z1030⟩,(R u121 Z2100 121),Z3210,(R (R (R Z4879 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5466 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1227 u8 8),(R (R Z7281 u10 10) u74 74),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2477,Z3519⟩,⟨⟨Z680,(R (R Z6752 u10 10) u74 74),Z680,Z680⟩,⟨Z1512,(R (R Z7644 u34 34) u98 98),Z1512,Z1512⟩,(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨⟨(R u65 Z859 65),Z6957,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1653,(R u121 Z2975 121),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u21 Z1097 21),(R (R Z7177 u10 10) u74 74),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 Z2233 44),Z3267,(R (R Z4902 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5150 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1133,(R (R Z7207 u10 10) u74 74),Z1133,Z1133⟩,Z2367,Z3302⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z5713 u36 36) u120 120),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),(R (R Z7357 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2580,Z3599⟩,⟨⟨Z726,Z6826,Z726,Z726⟩,⟨Z1544,Z7701,Z1544,Z1544⟩,Z2808,Z3879⟩,⟨⟨Z933,Z7025,Z933,Z933⟩,(R Z1867 u98 98),(R u57 Z3117 57),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5273 u36 36) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1151 21),(R (R Z7237 u10 10) u74 74),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u103 Z2425 103),Z3372⟩,⟨⟨Z582,(R (R Z5784 u36 36) u120 120),Z582,Z582⟩,⟨(R u91 Z1424 91),(R (R Z7444 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2642 u123 123),Z3666⟩,⟨⟨Z775,Z6889,Z775,Z775⟩,⟨(R u91 Z1586 91),(R (R Z7756 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2867,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1005,(R (R Z7052 u10 10) u74 74),Z1005,Z1005⟩,(R u103 (R u101 Z2000 101) 103),Z3193,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5403,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1200 u85 85),(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2449,Z3449⟩,⟨⟨(R Z642 u5 5),(R (R Z6714 u10 10) u74 74),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R (R Z7525 u34 34) u98 98),Z1500,Z1500⟩,Z2676,Z3753⟩,⟨⟨Z815,(R (R Z6912 u10 10) u74 74),Z815,Z815⟩,⟨Z1631,Z7806,Z1631,Z1631⟩,(R u121 Z2942 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z1036,(R (R Z7132 u34 34) u98 98),Z1036,Z1036⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z3234 u59 59),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R Z5505 u120 120),Z247,Z247⟩,⟨(R Z1248 u72 72),(R (R Z7287 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2485,Z3539⟩,⟨⟨Z687,(R (R Z6756 u10 10) u74 74),Z687,Z687⟩,⟨Z1517,(R (R Z7649 u34 34) u98 98),Z1517,Z1517⟩,Z2762,Z3823⟩,⟨⟨Z905,Z6980,Z905,Z905⟩,Z1658,(R u121 Z2979 121),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7183 u10 10) u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u37 Z2281 37),Z3271,(R Z5018 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5174 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1137,(R (R Z7212 u10 10) u74 74),Z1137,Z1137⟩,(R Z2378 u109 109),(R Z3314 u120 120)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5747 u120 120),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1390 91),(R (R Z7361 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2591 u98 98),Z3614⟩,⟨⟨Z739,(R (R Z6840 u34 34) u98 98),Z739,Z739⟩,⟨Z1552,(R (R Z7737 u34 34) u98 98),Z1552,Z1552⟩,(R Z2829 u39 39),Z3890⟩,⟨⟨(R u27 Z954 27),Z7034,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1883 37),(R (R Z3155 u109 109) u117 117),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5373 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1162 21),(R (R Z7243 u10 10) u74 74),(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2437,Z3378⟩,⟨⟨(R Z612 u74 74),(R Z5847 u120 120),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1428 91),(R (R Z7449 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2648,Z3690⟩,⟨⟨Z781,Z6897,Z781,Z781⟩,⟨(R u91 Z1596 91),(R (R Z7760 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2873,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1016,Z7084,Z1016,Z1016⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3199,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5409,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1206,(R (R Z7267 u10 10) u74 74),Z1206,Z1206⟩,Z2455,Z3472⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6731 u10 10) u74 74),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1504,(R (R Z7530 u34 34) u98 98),Z1504,Z1504⟩,Z2689,Z3776⟩,⟨⟨(R Z824 u72 72),(R (R Z6922 u34 34) u98 98),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1642,Z7811,Z1642,Z1642⟩,(R u57 Z2948 57),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨(R u21 Z1044 21),(R (R Z7136 u34 34) u98 98),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2217 u108 108) u123 123),(R Z3258 u123 123),(R (R (R Z4890 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5562 u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7303,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u121 Z2516 121),Z3551⟩,⟨⟨Z700,(R (R Z6761 u10 10) u74 74),Z700,Z700⟩,⟨Z1524,Z7664,Z1524,Z1524⟩,(R Z2774 u38 38),Z3835⟩,⟨⟨Z914,(R (R Z6993 u34 34) u98 98),Z914,Z914⟩,(R (R Z1787 u36 36) u39 39),(R u44 Z3069 44),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7187 u10 10) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u37 Z2291 37),Z3275,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5184,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),Z1141,Z1141⟩,Z2394,Z3326⟩,⟨⟨(R u27 Z531 27),(R Z5765 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),Z7394,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2604,Z3644⟩,⟨⟨Z753,(R (R Z6845 u34 34) u98 98),Z753,Z753⟩,⟨(R u27 Z1564 27),(R (R Z7742 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2854 u117 117) u120 120),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R (R (R Z7043 u10 10) u34 34) u74 74) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u103 (R u101 Z1986 101) 103),Z3173,(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5378 u36 36) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,(R (R Z7247 u10 10) u74 74),Z1180,Z1180⟩,(R u44 Z2441 44),Z3385⟩,⟨⟨(R Z616 u108 108),(R Z5853 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1447,Z7474,Z1447,Z1447⟩,Z2654,Z3696⟩,⟨⟨(R Z799 u8 8),(R (R Z6902 u10 10) u74 74),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,(R (R Z7764 u34 34) u98 98),Z1606,Z1606⟩,Z2878,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R Z7108 u34 34) u98 98),Z1026,Z1026⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3204,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5441,Z176,Z176⟩,⟨Z1214,(R (R Z7271 u10 10) u74 74),Z1214,Z1214⟩,Z2469,Z3495⟩,⟨⟨Z673,Z6744,Z673,Z673⟩,⟨Z1508,Z7555,Z1508,Z1508⟩,(R Z2699 u120 120),Z3799⟩,⟨⟨(R Z829 u72 72),Z6947,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1648,Z7836,Z1648,Z1648⟩,(R u57 Z2953 57),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7168,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u44 Z2224 44),(R Z3263 u123 123),(R (R (R Z4898 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5596,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1330 u10 10) u25 25),Z7318,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2548,Z3570⟩,⟨⟨Z707,Z6775,Z707,Z707⟩,⟨Z1529,Z7680,Z1529,Z1529⟩,(R Z2779 u38 38),Z3860⟩,⟨⟨Z924,(R (R Z6998 u34 34) u98 98),Z924,Z924⟩,(R u103 Z1808 103),(R (R Z3099 u108 108) u123 123),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z1109,(R (R Z7194 u10 10) u74 74),Z1109,Z1109⟩,Z2339,Z3280,Z5093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5117 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R (R Z7204 u10 10) u74 74),Z1114,Z1114⟩,(R Z2350 u38 38),Z3288⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z5668 u36 36) u120 120),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7353 u34 34) u98 98),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2571,Z3579⟩,⟨⟨(R Z722 u74 74),(R (R Z6819 u34 34) u98 98),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1537,(R (R Z7694 u34 34) u98 98),Z1537,Z1537⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3874⟩,⟨⟨Z930,Z7022,Z930,Z930⟩,Z1863,(R u57 Z3106 57),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z35,Z5201,Z35,Z35⟩,⟨(R Z1146 u85 85),(R (R Z7234 u10 10) u74 74),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R Z2407 u39 39),Z3352⟩,⟨⟨Z560,(R (R Z5779 u36 36) u120 120),Z560,Z560⟩,⟨(R u91 Z1421 91),Z7429,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2630,Z3661⟩,⟨⟨Z771,Z6881,Z771,Z771⟩,⟨(R u91 Z1580 91),(R (R Z7747 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2864,(R Z4659 u120 120)⟩,⟨⟨Z1001,(R (R Z7049 u10 10) u74 74),Z1001,Z1001⟩,(R u103 (R u101 Z1997 101) 103),Z3181,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5390,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1197 u85 85),(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u44 Z2446 44),Z3443⟩,⟨⟨Z634,(R Z5870 u120 120),Z634,Z634⟩,⟨(R (R Z1495 u85 85) u89 89),Z7513,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2665,Z3749⟩,⟨⟨Z809,(R (R Z6908 u10 10) u74 74),Z809,Z809⟩,⟨Z1624,Z7782,Z1624,Z1624⟩,(R u121 Z2933 121),(R (R (R Z4780 u8 8) u72 72) u120 120)⟩,⟨⟨Z1031,(R (R Z7128 u34 34) u98 98),Z1031,Z1031⟩,(R u121 Z2106 121),Z3211,(R (R Z4880 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5474,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1228,(R (R Z7284 u10 10) u74 74),Z1228,Z1228⟩,Z2481,Z3521⟩,⟨⟨Z681,(R (R Z6753 u10 10) u74 74),Z681,Z681⟩,⟨Z1513,(R (R Z7646 u34 34) u98 98),Z1513,Z1513⟩,(R u37 (R u21 Z2720 21) 37),Z3818⟩,⟨⟨(R u65 Z866 65),(R (R Z6972 u34 34) u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1654,(R u121 Z2976 121),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u44 Z2235 44),Z3268,(R (R Z4903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5153 u36 36) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1134,(R (R Z7209 u10 10) u74 74),Z1134,Z1134⟩,Z2371,Z3303⟩,⟨⟨(R u65 Z443 65),(R Z5734 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),(R (R Z7358 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2582,Z3602⟩,⟨⟨Z728,(R (R Z6829 u34 34) u98 98),Z728,Z728⟩,⟨Z1545,Z7727,Z1545,Z1545⟩,Z2813,Z3881⟩,⟨⟨Z935,Z7029,Z935,Z935⟩,(R (R Z1868 u98 98) u108 108),(R u121 Z3132 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5282,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1152 21),(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2431 u109 109),Z3373⟩,⟨⟨(R u44 Z583 44),(R Z5803 u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1425 91),(R (R Z7445 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2644 u123 123),Z3668⟩,⟨⟨Z776,(R (R Z6891 u34 34) u98 98),Z776,Z776⟩,⟨(R u91 Z1590 91),(R (R Z7757 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2868,(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨Z1008,(R (R Z7058 u34 34) u98 98),Z1008,Z1008⟩,(R u103 Z2009 103),Z3196,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5404 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R (R Z7257 u10 10) u74 74),Z1201,Z1201⟩,Z2450,Z3456⟩,⟨⟨(R Z643 u5 5),Z6719,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R (R Z7526 u34 34) u98 98),Z1501,Z1501⟩,Z2677,Z3754⟩,⟨⟨Z816,(R (R Z6913 u10 10) u74 74),Z816,Z816⟩,⟨Z1634,Z7807,Z1634,Z1634⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z1038,(R (R Z7133 u34 34) u98 98),Z1038,Z1038⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3245,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5538 u120 120),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1249 u120 120),(R (R Z7289 u10 10) u74 74),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R Z2486 u108 108),Z3545⟩,⟨⟨Z691,(R (R Z6758 u10 10) u74 74),Z691,Z691⟩,⟨Z1518,(R (R Z7650 u34 34) u98 98),Z1518,Z1518⟩,Z2764,Z3824⟩,⟨⟨Z906,(R (R Z6982 u34 34) u98 98),Z906,Z906⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2980 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u21 Z1102 21),(R (R Z7184 u10 10) u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 Z2285 37),Z3272,Z5083⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5176,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1138,(R (R Z7213 u10 10) u74 74),Z1138,Z1138⟩,(R (R Z2379 u102 102) u109 109),(R Z3315 u120 120)⟩,⟨⟨(R u27 Z515 27),(R Z5749 u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7366,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2593 u98 98),Z3616⟩,⟨⟨Z747,(R (R Z6842 u34 34) u98 98),Z747,Z747⟩,⟨(R u27 Z1558 27),(R (R Z7738 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2830 u39 39),Z3891⟩,⟨⟨(R u91 Z971 91),(R (R Z7037 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1885 37),Z3158,(R (R (R Z4845 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5375 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1164 21),(R (R Z7244 u10 10) u74 74),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2438,Z3380⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5848 u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R (R Z7450 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2649,Z3691⟩,⟨⟨Z784,Z6898,Z784,Z784⟩,⟨(R u91 Z1597 91),(R (R Z7761 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2875,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z7085 u34 34) u98 98),Z1018,Z1018⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z3200,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5412 u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1208,(R (R Z7268 u10 10) u74 74),Z1208,Z1208⟩,Z2463,Z3475⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6737,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1505,Z7543,Z1505,Z1505⟩,(R Z2695 u120 120),Z3786⟩,⟨⟨(R Z825 u72 72),Z6928,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1643,Z7814,Z1643,Z1643⟩,(R u57 Z2950 57),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z7158,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R (R Z2219 u108 108) u123 123),(R Z3259 u123 123),(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5582 u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7309,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u121 Z2529 121),Z3563⟩,⟨⟨Z701,(R (R Z6762 u10 10) u74 74),Z701,Z701⟩,⟨Z1525,Z7665,Z1525,Z1525⟩,(R Z2776 u38 38),Z3841⟩,⟨⟨Z918,(R (R Z6995 u34 34) u98 98),Z918,Z918⟩,(R (R Z1788 u36 36) u39 39),(R Z3074 u59 59),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1106,(R (R Z7188 u10 10) u74 74),Z1106,Z1106⟩,Z2329,Z3277,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5187 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u85 85),(R (R Z7229 u10 10) u74 74),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2398,Z3331⟩,⟨⟨(R u91 Z544 91),(R (R Z5770 u36 36) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R (R Z7401 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2616 u59 59),Z3645⟩,⟨⟨Z754,(R (R Z6846 u34 34) u98 98),Z754,Z754⟩,⟨(R u27 Z1565 27),(R (R Z7743 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2860,(R (R (R Z4035 u8 8) u72 72) u120 120)⟩,⟨⟨(R u91 Z980 91),(R (R Z7044 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u103 (R u101 Z1987 101) 103),Z3174,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5379 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),Z1181,Z1181⟩,(R u44 Z2442 44),Z3386⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5854,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u21 Z1455 21),(R (R Z7502 u34 34) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2656,Z3742⟩,⟨⟨(R Z801 u8 8),(R (R Z6903 u10 10) u74 74),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1618,(R (R Z7765 u34 34) u98 98),Z1618,Z1618⟩,Z2879,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1027,Z7110,Z1027,Z1027⟩,(R u103 Z2042 103),Z3206,(R (R (R Z4872 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z182,Z5443,Z182,Z182⟩,⟨Z1219,(R (R Z7278 u10 10) u74 74),Z1219,Z1219⟩,Z2471,Z3508⟩,⟨⟨Z674,(R (R Z6748 u10 10) u74 74),Z674,Z674⟩,⟨Z1509,Z7559,Z1509,Z1509⟩,(R u37 Z2703 37),Z3810⟩,⟨⟨Z830,(R (R Z6949 u34 34) u98 98),Z830,Z830⟩,⟨Z1649,Z7838,Z1649,Z1649⟩,(R u57 Z2955 57),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z7169,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u44 Z2226 44),Z3264,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5606,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7333 u34 34) u98 98),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,Z2554,Z3572⟩,⟨⟨Z711,(R (R Z6783 u34 34) u98 98),Z711,Z711⟩,⟨Z1530,Z7683,Z1530,Z1530⟩,Z2797,Z3861⟩,⟨⟨Z925,(R (R Z6999 u34 34) u98 98),Z925,Z925⟩,(R Z1815 u97 97),(R Z3100 u123 123),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1110,(R (R Z7198 u10 10) u74 74),Z1110,Z1110⟩,Z2341,Z3281,Z5095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5127,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),Z1115,Z1115⟩,(R Z2353 u38 38),Z3291⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z5677,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7354 u34 34) u98 98),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2574,Z3589⟩,⟨⟨(R Z723 u74 74),Z6820,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1538,(R (R Z7695 u34 34) u98 98),Z1538,Z1538⟩,Z2806,Z3875⟩,⟨⟨Z931,Z7023,Z931,Z931⟩,(R (R Z1865 u98 98) u108 108),(R u57 Z3111 57),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5224,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R (R Z7235 u10 10) u74 74),Z1148,Z1148⟩,(R u103 Z2416 103),Z3353⟩,⟨⟨Z565,(R Z5780 u36 36),Z565,Z565⟩,⟨(R u91 Z1422 91),(R (R Z7434 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2639,Z3663⟩,⟨⟨Z772,(R (R Z6884 u10 10) u74 74),Z772,Z772⟩,⟨(R u91 Z1584 91),(R (R Z7754 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2865,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z1002,(R (R Z7050 u10 10) u74 74),Z1002,Z1002⟩,(R u103 (R u101 Z1998 101) 103),Z3186,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5394,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u85 85),(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u44 Z2447 44),Z3446⟩,⟨⟨(R Z639 u5 5),(R Z5871 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7522 u34 34) u98 98),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2670 u36 36),Z3750⟩,⟨⟨Z810,(R (R Z6909 u10 10) u74 74),Z810,Z810⟩,⟨Z1626,Z7783,Z1626,Z1626⟩,(R u121 Z2939 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z7129 u34 34) u98 98),Z1032,Z1032⟩,(R (R Z2112 u97 97) u109 109),Z3219,(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5479,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1229,(R (R Z7285 u10 10) u74 74),Z1229,Z1229⟩,(R Z2482 u108 108),Z3524⟩,⟨⟨Z685,(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),Z685,Z685⟩,⟨Z1514,(R (R Z7647 u34 34) u98 98),Z1514,Z1514⟩,Z2753,Z3820⟩,⟨⟨Z883,Z6976,Z883,Z883⟩,Z1655,(R u121 Z2977 121),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u21 Z1099 21),(R (R Z7180 u10 10) u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u44 Z2242 44),Z3269,(R Z5013 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5154 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R (R Z7210 u10 10) u74 74),Z1135,Z1135⟩,(R (R Z2376 u102 102) u109 109),Z3309⟩,⟨⟨(R u65 Z447 65),Z5735,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1387 91),(R (R Z7359 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2585,Z3603⟩,⟨⟨Z729,Z6835,Z729,Z729⟩,⟨Z1546,(R (R Z7735 u34 34) u98 98),Z1546,Z1546⟩,Z2817,Z3883⟩,⟨⟨(R u27 Z941 27),Z7031,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z1870 u98 98) u108 108),(R u121 Z3138 121),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5292,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R (R Z7240 u10 10) u74 74),Z1158,Z1158⟩,Z2435,Z3375⟩,⟨⟨Z596,(R Z5819 u120 120),Z596,Z596⟩,⟨(R u91 Z1426 91),(R (R Z7447 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2646 u123 123),Z3670⟩,⟨⟨Z777,Z6895,Z777,Z777⟩,⟨(R u91 Z1591 91),(R (R Z7758 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2869,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1011,(R (R Z7072 u34 34) u98 98),Z1011,Z1011⟩,Z2011,Z3197,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z141,Z5405,Z141,Z141⟩,⟨Z1202,(R (R Z7263 u10 10) u74 74),Z1202,Z1202⟩,(R u44 Z2452 44),Z3463⟩,⟨⟨(R Z665 u69 69),(R (R Z6721 u34 34) u98 98),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1502,(R (R Z7528 u34 34) u98 98),Z1502,Z1502⟩,Z2687,Z3756⟩,⟨⟨Z819,(R (R Z6914 u10 10) u74 74),Z819,Z819⟩,⟨Z1635,Z7809,Z1635,Z1635⟩,Z2946,(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z1040,(R (R Z7134 u34 34) u98 98),Z1040,Z1040⟩,(R u44 Z2175 44),Z3246,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5540,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7290 u10 10) u74 74),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u57 Z2490 57),Z3546⟩,⟨⟨(R Z694 u10 10),(R (R Z6759 u10 10) u74 74),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1520,Z7654,Z1520,Z1520⟩,Z2768,Z3825⟩,⟨⟨Z909,Z6988,Z909,Z909⟩,Z1765,(R u121 Z2981 121),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),(R (R Z7185 u10 10) u74 74),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u37 Z2287 37),Z3273,(R Z5084 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5177,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,(R (R Z7214 u10 10) u74 74),Z1139,Z1139⟩,(R (R Z2380 u102 102) u109 109),(R Z3316 u120 120)⟩,⟨⟨(R u27 Z518 27),Z5750,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z7374,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2594,Z3620⟩,⟨⟨Z751,(R (R Z6843 u34 34) u98 98),Z751,Z751⟩,⟨(R u27 Z1559 27),(R (R Z7739 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u103 Z2849 103),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z7039 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3166,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5376 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z7245 u10 10) u74 74),Z1167,Z1167⟩,Z2439,Z3382⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5849 u120 120),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),(R (R Z7451 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2651,Z3692⟩,⟨⟨Z790,Z6899,Z790,Z790⟩,⟨(R u91 Z1598 91),(R (R Z7762 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2876,(R (R (R Z4764 u8 8) u72 72) u120 120)⟩,⟨⟨Z1019,Z7086,Z1019,Z1019⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3201,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5431,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1210,(R (R Z7269 u10 10) u74 74),Z1210,Z1210⟩,Z2464,Z3489⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6738 u34 34) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1506,Z7552,Z1506,Z1506⟩,(R Z2696 u120 120),Z3789⟩,⟨⟨(R Z827 u72 72),(R (R Z6936 u34 34) u98 98),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1646,Z7833,Z1646,Z1646⟩,(R u57 Z2951 57),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7159,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R (R Z2220 u108 108) u123 123),(R Z3260 u123 123),(R (R (R Z4894 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5583 u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1307,(R (R Z7310 u34 34) u98 98),Z1307,Z1307⟩,(R (R Z2537 u97 97) u117 117),Z3564⟩,⟨⟨Z705,(R (R Z6763 u10 10) u74 74),Z705,Z705⟩,⟨Z1527,Z7673,Z1527,Z1527⟩,(R Z2777 u38 38),Z3854⟩,⟨⟨Z920,(R (R Z6996 u34 34) u98 98),Z920,Z920⟩,(R Z1791 u39 39),Z3089,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1107,(R (R Z7190 u10 10) u74 74),Z1107,Z1107⟩,Z2332,Z3278,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5189 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u85 85),(R (R Z7230 u10 10) u74 74),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2403 u39 39),Z3339⟩,⟨⟨(R u91 Z548 91),(R Z5771 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),(R (R Z7424 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2618 u59 59),Z3647⟩,⟨⟨Z755,(R (R Z6847 u34 34) u98 98),Z755,Z755⟩,⟨(R u27 Z1570 27),(R (R Z7744 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2861,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z7045 u10 10) u74 74),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u103 (R u101 Z1988 101) 103),Z3175,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5382,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1182,(R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98),Z1182,Z1182⟩,Z2443,Z3388⟩,⟨⟨Z618,(R Z5857 u120 120),Z618,Z618⟩,⟨(R Z1470 u25 25),Z7503,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2658,Z3743⟩,⟨⟨(R Z803 u8 8),(R (R Z6905 u10 10) u74 74),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,(R (R Z7766 u34 34) u98 98),Z1620,Z1620⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z1028,Z7113,Z1028,Z1028⟩,(R (R (R Z2063 u72 72) u102 102) u120 120),Z3207,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5452,Z187,Z187⟩,⟨(R Z1224 u8 8),(R (R Z7279 u10 10) u74 74),(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2475,Z3510⟩,⟨⟨Z675,(R (R Z6749 u10 10) u74 74),Z675,Z675⟩,⟨Z1510,(R (R Z7633 u34 34) u98 98),Z1510,Z1510⟩,(R u37 Z2708 37),Z3811⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6953,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1651,Z7840,Z1651,Z1651⟩,(R u121 Z2973 121),(R (R Z4798 u8 8) u72 72)⟩,⟨⟨Z1095,(R (R Z7173 u10 10) u74 74),Z1095,Z1095⟩,(R u44 Z2229 44),Z3265,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z300,(R Z5610 u36 36),Z300,Z300⟩,⟨(R Z1355 u89 89),Z7338,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2559,Z3574⟩,⟨⟨Z712,Z6794,Z712,Z712⟩,⟨Z1533,(R (R Z7688 u34 34) u98 98),Z1533,Z1533⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3866⟩,⟨⟨Z926,(R (R Z7000 u34 34) u98 98),Z926,Z926⟩,Z1850,(R (R Z3101 u108 108) u123 123),(R (R (R Z4822 u8 8) u72 72) u120 120)⟩,⟨⟨Z1111,(R (R Z7199 u10 10) u74 74),Z1111,Z1111⟩,Z2342,Z3282,Z5100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20502 ok20502)
