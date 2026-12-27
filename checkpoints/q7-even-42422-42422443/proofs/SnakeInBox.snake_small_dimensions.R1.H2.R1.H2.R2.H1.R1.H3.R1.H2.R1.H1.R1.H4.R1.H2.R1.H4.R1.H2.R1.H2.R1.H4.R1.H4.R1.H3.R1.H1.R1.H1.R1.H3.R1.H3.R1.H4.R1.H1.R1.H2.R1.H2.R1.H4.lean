import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s22274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (node (lf 15772115107) (lf 1071964475467087940) (lf 15772115107) (lf 15772115107)) (lf 2056411) (lf 70926621089889)) (node (node (lf 900812294652502148) (lf 9150539916047970631720) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1482931) (lf 9445723832432693313544) (lf 1482931) (lf 1482931)) (lf 130307497681061) (lf 3408193)) (node (node (lf 88520954929289) (lf 1135043458961997944) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570745373) (lf 7231862345302922264590) (lf 68723570745373) (lf 68723570745373)) (lf 1957999) (lf 109964250251288)) (node (node (lf 35736342732825) (lf 806232303625043980) (lf 35736342732825) (lf 35736342732825)) (node (lf 179227241070598) (lf 8781713116566119088160) (lf 179227241070598) (lf 179227241070598)) (lf 2023655) (lf 123155503644696))) (node (node (node (lf 1089541) (lf 9150620972045170425880) (lf 1089541) (lf 1089541)) (node (lf 11611185293) (lf 6051162634893771505672) (lf 11611185293) (lf 11611185293)) (lf 123709890978005) (lf 141303956250849)) (node (node (lf 9961593105863866925062) (lf 8412580083304722071596) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564857) (lf 7231817308207136849932) (lf 1564857) (lf 1564857)) (lf 1108016365720846502) (lf 3260747)) (node (node (lf 981886983952621714) (lf 9150666047623862812768) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9298023808194401697964) (lf 9445723835731228196878) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1144045712696983726) (lf 1080971124227833896)) (node (node (lf 15235063971) (lf 1153019920293822476) (lf 15235063971) (lf 15235063971)) (node (lf 1966280) (lf 9445804912619148918820) (lf 1966280) (lf 1966280)) (lf 16980598971) (lf 139648580960286))) (node (node (node (lf 13221798021) (lf 1117002669220626460) (lf 13221798021) (lf 13221798021)) (node (lf 1360121175480778766) (lf 5903651732698609958920) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 139653010899102) (lf 3195149)) (node (node (lf 10537345157) (lf 9298276000423524368428) (lf 10537345157) (lf 10537345157)) (node (lf 12416622745) (lf 8781388846397831544844) (lf 12416622745) (lf 12416622745)) (lf 1621361844068073512) (lf 3260781)) (node (node (lf 12684861595) (lf 9298276037806919712880) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 9445471640749164757018) (lf 12819226783) (lf 12819226783)) (lf 2056437) (lf 126457260564582)) (node (node (lf 6641602578041397330052) (lf 1112479278249050138) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295916741) (lf 9445804930211334963268) (lf 14295916741) (lf 14295916741)) (lf 141304224522429) (lf 126455917625396))) (node (node (node (lf 1188963496369373188) (lf 8412490009113151242280) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16174669997) (lf 7231862342004387381256) (lf 16174669997) (lf 16174669997)) (lf 17248821409) (lf 3211553)) (node (node (lf 10268893331) (lf 9150593972437638709312) (lf 10268893331) (lf 10268893331)) (node (lf 12819325083) (lf 9445804899425009385484) (lf 12819325083) (lf 12819325083)) (lf 68726792429613) (lf 3309953)) (node (node (lf 88521357615247) (lf 1112510063367127048) (lf 88521357615247) (lf 88521357615247)) (node (lf 9445602264933595545760) (lf 8117306070738196004896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8389566549) (lf 1080987068958376032)) (node (node (lf 15503515783) (lf 882803944261713956) (lf 15503515783) (lf 15503515783)) (lf 8120885273) (lf 17114718399) (lf 16913072252)))) (node (node (node (node (lf 286727) (lf 9150287705672744402968) (lf 286727) (lf 286727)) (node (lf 128655344107682) (lf 1062970470351863900) (lf 128655344107682) (lf 128655344107682)) (lf 1810525) (lf 116061638501487749844697152)) (node (node (lf 1155085) (lf 9150611973642008690728) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 5682236762817187397644) (lf 1482805) (lf 1482805)) (lf 130307497435301) (lf 3260741)) (node (node (lf 101715631349897) (lf 8486511196778003169364) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399665309) (lf 9445471634152094990350) (lf 103916399665309) (lf 103916399665309)) (lf 69826438291503) (lf 1026927927625547800)) (node (node (lf 10625756967207516209176) (lf 846775145632071692) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 876635) (lf 8117414159328276348964) (lf 876635) (lf 876635)) (lf 1056889) (lf 105563585773596))) (node (node (node (lf 2483134469) (lf 900812294920142876) (lf 2483134469) (lf 2483134469)) (node (lf 12684992677) (lf 8707493781512778776584) (lf 12684992677) (lf 12684992677)) (lf 1135030266232520916) (lf 9482770504547611443392)) (node (node (lf 1204243) (lf 1117002670294368300) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 9445426597056309575692) (lf 1466535) (lf 1466535)) (lf 7584145509) (lf 3195229)) (node (node (lf 51129505521691) (lf 8855473108646722584676) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592303) (lf 6051252716781923729434) (lf 4362592303) (lf 4362592303)) (lf 8657969263) (lf 1116999922052169780)) (node (node (lf 55528357437477) (lf 806234502782550030) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839167571) (lf 9445615774628938547260) (lf 5839167571) (lf 5839167571)) (lf 16846119099) (lf 126455112319016))) (node (node (node (lf 1543626759) (lf 8855446047466539712540) (lf 1543626759) (lf 1543626759)) (node (lf 1958063) (lf 8117261021547782684680) (lf 1958063) (lf 1958063)) (lf 8657838173) (lf 3326221)) (node (node (lf 14295441541) (lf 8486367063997741006900) (lf 14295441541) (lf 14295441541)) (node (lf 16711688377) (lf 8707709956493916209164) (lf 16711688377) (lf 16711688377)) (lf 7315742819) (lf 3211631)) (node (node (lf 12684894365) (lf 806222407751811080) (lf 12684894365) (lf 12684894365)) (node (lf 70922862567457) (lf 8781496940485470027802) (lf 70922862567457) (lf 70922862567457)) (lf 2056439) (lf 963886881576763476)) (node (node (lf 8412526040113556504708) (lf 806234503990509600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16443416773) (lf 139104127525053) (lf 123158187999296))) (node (node (node (lf 1188972293469052932) (lf 6862999535715749363752) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12953428137) (lf 9445471630853560107016) (lf 12953428137) (lf 12953428137)) (lf 15772459235) (lf 3375401)) (node (node (lf 10671546515) (lf 8855473088855513284672) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 7231817309306648477710) (lf 35738222026805) (lf 35738222026805)) (lf 13429788191944845590572) (lf 13087637548)) (node (node (lf 10805829775) (lf 1112518859460280328) (lf 10805829775) (lf 10805829775)) (node (lf 1613893) (lf 7231970441589584003104) (lf 1613893) (lf 1613893)) (lf 16712114389) (lf 1035953271707844708)) (node (node (lf 2751766537) (lf 1112518861339328548) (lf 2751766537) (lf 2751766537)) (lf 8120967193) (lf 70927023841377) (lf 138552693194836)))) (node (node (node (node (lf 1597573) (lf 1035937875659374616) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 1071986465699643500) (lf 59927477723173) (lf 59927477723173)) (lf 53332555767837) (lf 141304359002305)) (node (node (lf 9887652997285959254020) (lf 9371981909726180720680) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12685090997) (lf 7231763265011608305676) (lf 12685090997) (lf 12685090997)) (lf 1062975421309026468) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 9150593984532266614870) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557138605) (lf 8781496933888400261134) (lf 106115557138605) (lf 106115557138605)) (lf 140203907735783) (lf 1116999920441557020)) (node (node (lf 123708011454617) (lf 990868890009886732) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925339) (lf 8117450188125295378468) (lf 1925339) (lf 1925339)) (lf 1153058410315284664) (lf 123155772080156))) (node (node (node (lf 1122437) (lf 9150341751067296202780) (lf 1122437) (lf 1122437)) (node (lf 15906349229) (lf 5903597689503081414664) (lf 15906349229) (lf 15906349229)) (lf 1135030266232471708) (lf 3383707)) (node (node (lf 10403111059) (lf 9298167914032467279916) (lf 10403111059) (lf 10403111059)) (node (lf 1368215) (lf 8117288045344570212364) (lf 1368215) (lf 1368215)) (lf 7584145449) (lf 3342685)) (node (node (lf 33537319477261) (lf 9150666049822886068324) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341871) (lf 8707583863400931000346) (lf 8523341871) (lf 8523341871)) (lf 17248952559) (lf 109964250579008)) (node (node (lf 88255274414894044227608580) (lf 990890333842407438) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698569875) (lf 8781713131959281877052) (lf 14698569875) (lf 14698569875)) (lf 70926889361469) (lf 116559775957036))) (node (node (node (lf 9597689991) (lf 8855464061865049227292) (lf 9597689991) (lf 9597689991)) (node (lf 16040583343) (lf 6051252706886319079432) (lf 16040583343) (lf 16040583343)) (lf 1843421) (lf 3260687)) (node (node (lf 954848893111255172) (lf 9298239976024551850036) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1531963) (lf 8707745985290935238668) (lf 1531963) (lf 1531963)) (lf 16846266603) (lf 3391859)) (node (node (lf 12684861581) (lf 806232303356608520) (lf 12684861581) (lf 12684861581)) (node (lf 12953575585) (lf 9445615755937240875034) (lf 12953575585) (lf 12953575585)) (lf 2056419) (lf 1080980471888609364)) (node (node (lf 11342766243) (lf 1112510064977739808) (lf 11342766243) (lf 11342766243)) (lf 712727) (lf 9445872513899808129212) (lf 138551351017536))) (node (node (node (lf 92919001325701) (lf 9297996775047603634216) (lf 92919001325701) (lf 92919001325701)) (node (lf 105564794618024) (lf 8781496930589865377800) (lf 105564794618024) (lf 105564794618024)) (lf 15772442787) (lf 3359031)) (node (node (lf 14429642887) (lf 1026943873765376096) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 6051252710184853962766) (lf 68723570860077) (lf 68723570860077)) (lf 139104127639781) (lf 14362894422)) (node (node (lf 12819095707) (lf 1153057303420731400) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 9445579730438756728864) (lf 125908377215173) (lf 125908377215173)) (lf 16980549813) (lf 1117019164512288870)) (node (node (lf 11342766217) (lf 1112510066856788028) (lf 11342766217) (lf 11342766217)) (lf 6241869907) (lf 70927023808577) (lf 138553498501216)))) (node (node (node (node (lf 1335443) (lf 8265105198911463276568) (lf 1335443) (lf 1335443)) (node (lf 1548461) (lf 1153057310265835630) (lf 1548461) (lf 1548461)) (lf 12839366271999406669852) (lf 141304224751809)) (node (node (lf 11544002701) (lf 8412499018511429255212) (lf 11544002701) (lf 11544002701)) (node (lf 16443154597) (lf 9445372553860781031436) (lf 16443154597) (lf 16443154597)) (lf 1892455) (lf 3342663)) (node (node (lf 837756402579759250) (lf 9298185957018279116896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472877) (lf 8781532962685419290638) (lf 139101174472877) (lf 139101174472877)) (lf 1144046262788374758) (lf 109964250382376)) (node (node (lf 1008911880453079192) (lf 1062947927746248716) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7449731087) (lf 8707854084876131860516) (lf 7449731087) (lf 7449731087)) (lf 8389615675) (lf 138548935098396))) (node (node (node (lf 11074117765) (lf 9150359765465805717532) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 8117206978352254140424) (lf 130304812884109) (lf 130304812884109)) (lf 15101255839) (lf 3260681)) (node (node (lf 12147957907) (lf 8855473077860397006892) (lf 12147957907) (lf 12147957907)) (node (lf 4362543157) (lf 6936714439023520940044) (lf 4362543157) (lf 4362543157)) (lf 8120999977) (lf 3309929)) (node (node (lf 10478164998020239958042) (lf 9372081021903331885156) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114341567) (lf 7231862351899992031258) (lf 17114341567) (lf 17114341567)) (lf 1974509) (lf 1135014321366990912)) (node (node (lf 125905692598437) (lf 1112519959374577678) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241820741) (lf 8781641078763290329156) (lf 6241820741) (lf 6241820741)) (lf 139105067180221) (lf 131952938975276))) (node (node (node (lf 11208351879) (lf 9298239962830412316700) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 8707583853505326350344) (lf 12819226767) (lf 12819226767)) (lf 1843361) (lf 3195163)) (node (node (lf 954862087519273092) (lf 8486529196882861523002) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 138001528627387) (lf 8781641047976964751372) (lf 138001528627387) (lf 138001528627387)) (lf 1958123) (lf 3219847)) (node (node (lf 1302559) (lf 846751500763291656) (lf 1302559) (lf 1302559)) (node (lf 17248559293) (lf 8781713113267584204826) (lf 17248559293) (lf 17248559293)) (lf 1859763) (lf 1080981571400237142)) (node (node (lf 11745419427) (lf 1112519960582537248) (lf 11745419427) (lf 11745419427)) (lf 8120885333) (lf 17249067247) (lf 15034024032))) (node (node (node (lf 756688309476966532) (lf 1026930677478359080) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131954281660584) (lf 8781532959386884407304) (lf 131954281660584) (lf 131954281660584)) (lf 7315693605) (lf 3506491)) (node (node (lf 2214797321) (lf 1080990367828803686) (lf 2214797321) (lf 2214797321)) (node (lf 35738221912093) (lf 8707583856803861233678) (lf 35738221912093) (lf 35738221912093)) (lf 1135039063399416036) (lf 16107724912)) (node (node (lf 1318945) (lf 1112467182681440268) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 9445615759235775758368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 991351) (lf 1135043458626453624)) (node (node (lf 12416524425) (lf 1112519962461585468) (lf 12416524425) (lf 12416524425)) (lf 14832853203) (lf 70926889590881) (lf 136354743648356))))) (node (node (node (node (node (lf 155653) (lf 136355548954736) (lf 155653) (lf 155653)) (node (lf 102266259734690) (lf 1112519962998456388) (lf 102266259734690) (lf 102266259734690)) (lf 1794203) (lf 70926621089857)) (node (node (lf 106507) (lf 9298167911833444024360) (lf 106507) (lf 106507)) (node (lf 1532083) (lf 8781713103371979554824) (lf 1532083) (lf 1532083)) (lf 125909316706469) (lf 3178821)) (node (node (lf 10805780617) (lf 8265105231896812109908) (lf 10805780617) (lf 10805780617)) (node (lf 95509714816837451367415836) (lf 8117306060842591354894) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 69826572574823) (lf 954870333587488792)) (node (node (lf 53328528777241) (lf 1112477078286237708) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495625) (lf 9445795903220870905888) (lf 13490495625) (lf 13490495625)) (lf 2023639) (lf 125354526933016))) (node (node (node (lf 872488965) (lf 9150666008041444212760) (lf 872488965) (lf 872488965)) (node (lf 15906218149) (lf 6936606350433440595976) (lf 15906218149) (lf 15906218149)) (lf 139103322218709) (lf 141303956250817)) (node (node (lf 10604372102) (lf 1026930677746794540) (lf 10604372102) (lf 10604372102)) (node (lf 1515687) (lf 8117261023746805940236) (lf 1515687) (lf 1515687)) (lf 135255434215590) (lf 3227993)) (node (node (lf 1286173) (lf 9298276029010826690656) (lf 1286173) (lf 1286173)) (node (lf 9298010295745849426076) (lf 8781713106670514438158) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1974385) (lf 1116999921246863400)) (node (node (lf 1368227) (lf 1153057303689166860) (lf 1368227) (lf 1368227)) (node (lf 1966304) (lf 8117450201319434911804) (lf 1966304) (lf 1966304)) (lf 17114816747) (lf 94569274638376))) (node (node (node (lf 1105927) (lf 1135017067730141212) (lf 1105927) (lf 1105927)) (node (lf 1433767) (lf 6051225685288554807304) (lf 1433767) (lf 1433767)) (lf 139653010866334) (lf 3244301)) (node (node (lf 12147990681) (lf 9150666020136072118318) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 9445471633052583362572) (lf 16711622837) (lf 16711622837)) (lf 1621361844068057128) (lf 3309933)) (node (node (lf 14832345243) (lf 9372063014101892137072) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 7231970438291049119770) (lf 17114325167) (lf 17114325167)) (lf 2007267) (lf 136352865214584)) (node (node (lf 8412526040113757855906) (lf 1112496870435356698) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 134705007206597) (lf 8781713149551467921500) (lf 134705007206597) (lf 134705007206597)) (lf 139104664527069) (lf 105565599039546))) (node (node (node (lf 1188972292462395396) (lf 8486276985408123666472) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953444521) (lf 8117306057544056471560) (lf 12953444521) (lf 12953444521)) (lf 6913040483) (lf 3277089)) (node (node (lf 10671562903) (lf 9298167925027583557696) (lf 10671562903) (lf 10671562903)) (node (lf 16845856923) (lf 5903651735997144842254) (lf 16845856923) (lf 16845856923)) (lf 13429788193594314408036) (lf 13087473688)) (node (node (lf 105014166282395) (lf 1062924286098300936) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 8707601881097975398432) (lf 1614019) (lf 1614019)) (lf 8389566517) (lf 1117015865977405536)) (node (node (lf 8486285992611741450374) (lf 1112496871106445348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8120967253) (lf 9445881521099734106302) (lf 17047289982)))) (node (node (node (node (lf 1106053) (lf 9150341748868272947224) (lf 1106053) (lf 1106053)) (node (lf 128655344124066) (lf 1112518865097424988) (lf 128655344124066) (lf 128655344124066)) (lf 53332555816989) (lf 141304359002361)) (node (node (lf 1206980094170578948) (lf 8855473075661373751336) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93091568025198314593337380) (lf 5903597691702104670220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134705543946405) (lf 3293509)) (node (node (lf 828750302635278472) (lf 9150593983432754987092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100906021045) (lf 7231970431693979353102) (lf 139100906021045) (lf 139100906021045)) (lf 110621361578709332567834702) (lf 1035935126880305176)) (node (node (lf 106113677910169) (lf 1112492471449255948) (lf 106113677910169) (lf 106113677910169)) (node (lf 1486246157188972554) (lf 8707709969688055742500) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 991289) (lf 13423050780))) (node (node (node (lf 4630618117) (lf 8412471988117571960860) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 8781280757807751200776) (lf 11611185293) (lf 11611185293)) (lf 1008927827197329564) (lf 9482761497348356702400)) (node (node (lf 1237139) (lf 8412724198492798189612) (lf 1237139) (lf 1237139)) (node (lf 1466519) (lf 6051252709085342334988) (lf 1466519) (lf 1466519)) (lf 8121016421) (lf 3244381)) (node (node (lf 33537051025421) (lf 9150621013826612281444) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592287) (lf 6936696432321592819738) (lf 4362592287) (lf 4362592287)) (lf 8657969261) (lf 109964250529850)) (node (node (lf 55528894308389) (lf 1112479277443743758) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430150867) (lf 8707854098070271393852) (lf 14430150867) (lf 14430150867)) (lf 2072701) (lf 131952670539816))) (node (node (node (lf 122887) (lf 9150593952646429409308) (lf 122887) (lf 122887)) (node (lf 11745419407) (lf 8707556831907562078216) (lf 11745419407) (lf 11745419407)) (lf 6510321697) (lf 3162383)) (node (node (lf 14295670937) (lf 8855301945472603127860) (lf 14295670937) (lf 14295670937)) (node (lf 12416524441) (lf 8781496932788888633356) (lf 12416524441) (lf 12416524441)) (lf 8255283307) (lf 3244399)) (node (node (lf 14832378013) (lf 1112467182413004808) (lf 14832378013) (lf 14832378013)) (node (lf 11806208975238779568160) (lf 9445579727140221845530) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2023651) (lf 1008922877850550356)) (node (node (lf 8412526040113757855876) (lf 1112479278651703328) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1098999269653364932) (lf 9445872513900345131228) (lf 125357211287616))) (node (node (node (lf 92919001325703) (lf 7084360464600666636328) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174653609) (lf 7231970428395444469768) (lf 16174653609) (lf 16174653609)) (lf 15369789603) (lf 3440943)) (node (node (lf 14429642899) (lf 9150620994035402981440) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 8117261024846317568014) (lf 68723839311931) (lf 68723839311931)) (lf 13429788193594314358828) (lf 13087801408)) (node (node (lf 12819112095) (lf 1071955126732570632) (lf 12819112095) (lf 12819112095)) (node (lf 178127595274309) (lf 8117414157129253093408) (lf 178127595274309) (lf 178127595274309)) (lf 16712114357) (lf 1080989267981631588)) (node (node (lf 10920724715757726105608) (lf 1071955128611618852) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1549304248956272664) (lf 70927023841345) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 7896161310237346398232) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1112519965682810988) (lf 59926403915789) (lf 59926403915789)) (lf 68725987057693) (lf 141304358969585)) (node (node (lf 94568470126724) (lf 9150666016837537234984) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416622757) (lf 8117206980551277395980) (lf 12416622757) (lf 12416622757)) (lf 1099004218327990436) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 9298167937122211463254) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557138589) (lf 9445579720543152078862) (lf 106115557138589) (lf 106115557138589)) (lf 132507192058031) (lf 1135014318951071772)) (node (node (lf 864779649745649816) (lf 990890333708189708) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15705260226) (lf 8707745998485074772004) (lf 15705260226) (lf 15705260226)) (lf 136905708437688) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 9297915703657241051164) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 6051171642093026263048) (lf 15906218125) (lf 15906218125)) (lf 17114603739) (lf 3178761)) (node (node (lf 14161207443) (lf 8486529189186280128556) (lf 14161207443) (lf 14161207443)) (node (lf 2023591) (lf 8707583855704349605900) (lf 2023591) (lf 2023591)) (lf 8121016361) (lf 3318163)) (node (node (lf 51129505521677) (lf 9298240002412830916708) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575611) (lf 8781370839695903424538) (lf 12953575611) (lf 12953575611)) (lf 17248952559) (lf 1008913531800387648)) (node (node (lf 99517145063587) (lf 1112510063769780238) (lf 99517145063587) (lf 99517145063587)) (node (lf 8043744303020015894674) (lf 9445795918614033694780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68726792364093) (lf 123156845821996))) (node (node (node (lf 10134560903) (lf 9150611967044938924060) (lf 10134560903) (lf 10134560903)) (node (lf 16040452239) (lf 6936696422425988169736) (lf 16040452239) (lf 16040452239)) (lf 17248821469) (lf 3293455)) (node (node (lf 954862087519273106) (lf 8855301948771138011194) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 94905178124558541550665754) (lf 8781532961585907662860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1941739) (lf 3252619)) (node (node (lf 14832345229) (lf 1112477078017802248) (lf 14832345229) (lf 14832345229)) (node (lf 17248559295) (lf 8707854079378573721626) (lf 17248559295) (lf 17248559295)) (lf 2056403) (lf 1117009268907638868)) (node (node (lf 11745435815) (lf 1062947929088426016) (lf 11745435815) (lf 11745435815)) (lf 14430134423) (lf 9335178535360133824700) (lf 139650862661696))) (node (node (node (lf 110511187370117) (lf 8265006128515753967656) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080969475363537064) (lf 9445579717244617195528) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 8634112179769926238370) (lf 3408183)) (node (node (lf 7895918115861830975622) (lf 1035953272043389028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 6936696425724523053070) (lf 68723570860061) (lf 68723570860061)) (lf 139104396091621) (lf 15033983072)) (node (node (lf 10671546511) (lf 639588116323221516) (lf 10671546511) (lf 10671546511)) (node (lf 125907571875973) (lf 8117450185926272122912) (lf 125907571875973) (lf 125907571875973)) (lf 16443547861) (lf 1117024662070427760)) (node (node (lf 12416524453) (lf 1062952878165819452) (lf 12416524453) (lf 12416524453)) (lf 8255152219) (lf 70927023743041) (lf 139653010145376)))) (node (node (node (node (lf 1597587) (lf 9150548914451132366872) (lf 1597587) (lf 1597587)) (node (lf 1417357) (lf 5239505895649074839560) (lf 1417357) (lf 1417357)) (lf 12839492374438441861148) (lf 141304224686305)) (node (node (lf 1171471) (lf 8264952087519248678956) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 5903651734897633214476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 909415) (lf 3162443)) (node (node (lf 981871590655615122) (lf 8855473106447699329120) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996946589) (lf 9445615749340171108366) (lf 103915996946589) (lf 103915996946589)) (lf 1080995317913796782) (lf 1008913530189774888)) (node (node (lf 1008911880453062808) (lf 1112518859728715788) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 16175079625) (lf 8781641061171104284708) (lf 16175079625) (lf 16175079625)) (lf 17114833147) (lf 13423067166))) (node (node (node (lf 13221601413) (lf 9150422815860589019164) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8707502788712033533960) (lf 1433647) (lf 1433647)) (lf 17114603679) (lf 3293449)) (node (node (lf 14295441555) (lf 9150620983040286703660) (lf 14295441555) (lf 14295441555)) (node (lf 4362543145) (lf 7231862344203410636812) (lf 4362543145) (lf 4362543145)) (lf 8121098281) (lf 3178861)) (node (node (lf 10805813403) (lf 9150666050922397696102) (lf 10805813403) (lf 10805813403)) (node (lf 12819325103) (lf 8117306067439661121562) (lf 12819325103) (lf 12819325103)) (lf 2105585) (lf 116561655914580)) (node (node (lf 125906229469349) (lf 806232304564568090) (lf 125906229469349) (lf 125906229469349)) (node (lf 7852499029) (lf 9445723865418042146884) (lf 7852499029) (lf 7852499029)) (lf 139105067049149) (lf 136350985551916))) (node (node (node (lf 747680011046158471) (lf 9298275991627431346204) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 16040583343) (lf 8781370829800298774536) (lf 16040583343) (lf 16040583343)) (lf 17248821469) (lf 3277083)) (node (node (lf 2080579607) (lf 9298194943326812946490) (lf 2080579607) (lf 2080579607)) (node (lf 12685107355) (lf 9445723834631716569100) (lf 12685107355) (lf 12685107355)) (lf 1925347) (lf 3375485)) (node (node (lf 18144022454287) (lf 846751504722788360) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526433) (lf 9445795899922336022554) (lf 12953526433) (lf 12953526433)) (lf 1728691) (lf 1117010368419266646)) (node (node (lf 15503515811) (lf 1153019921635999776) (lf 15503515811) (lf 15503515811)) (lf 5839167513) (lf 141304358887615) (lf 15302459492))) (node (node (node (lf 900803497552822404) (lf 1035937876733116456) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131954281644200) (lf 9445615746041636225032) (lf 131954281644200) (lf 131954281644200)) (lf 6778560549) (lf 3309885)) (node (node (lf 3825475609) (lf 1117019164847833190) (lf 3825475609) (lf 3825475609)) (node (lf 68723839311917) (lf 8781370833098833657870) (lf 68723839311917) (lf 68723839311917)) (lf 1080994218402152620) (lf 16644595832)) (node (node (lf 18144022470681) (lf 806229005090111500) (lf 18144022470681) (lf 18144022470681)) (node (lf 1026937276495052932) (lf 8707854082677108604960) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 974935) (lf 1144050657881211000)) (node (node (lf 828755251310133384) (lf 1153024870713393212) (lf 828755251310133384) (lf 828755251310133384)) (lf 16846135515) (lf 70926889590849) (lf 139653278580836))))) (node (node (node (node (node (lf 286725) (lf 138555109113976) (lf 286725) (lf 286725)) (node (lf 128654538801314) (lf 1153029268759904324) (lf 128654538801314) (lf 128654538801314)) (lf 14698569883) (lf 70926620958785)) (node (node (lf 122891) (lf 8486529186987256873000) (lf 122891) (lf 122891)) (node (lf 1466531) (lf 9445795890026731372552) (lf 1466531) (lf 1466531)) (lf 134706081079493) (lf 3195205)) (node (node (lf 12416458905) (lf 9150548947436481200212) (lf 12416458905) (lf 12416458905)) (node (lf 106115557187765) (lf 8707601871202370748430) (lf 106115557187765) (lf 106115557187765)) (lf 62129856897071) (lf 963877532842246168)) (node (node (lf 53330676293661) (lf 806234502648332300) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490487432) (lf 9445804910420125663264) (lf 13490487432) (lf 13490487432)) (lf 2039929) (lf 131951596797976))) (node (node (node (lf 2483101701) (lf 8412426952121298173980) (lf 2483101701) (lf 2483101701)) (node (lf 15906349229) (lf 7231754255613330292744) (lf 15906349229) (lf 15906349229)) (lf 123709890928797) (lf 9482770506747171569856)) (node (node (lf 11678113926) (lf 1035937877001551916) (lf 11678113926) (lf 11678113926)) (node (lf 2023609) (lf 8707556834106585333772) (lf 2023609) (lf 2023609)) (lf 135255904018598) (lf 3277145)) (node (node (lf 18143888236557) (lf 9372063005305799114848) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808193998979228) (lf 9445795893325266255886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7584211053) (lf 1080971124630487086)) (node (node (lf 1859747) (lf 806232303759261710) (lf 1859747) (lf 1859747)) (node (lf 16107962568) (lf 8707746011679214305340) (lf 16107962568) (lf 16107962568)) (lf 17114816699) (lf 13423149096))) (node (node (node (lf 1006706695) (lf 8412670146501176623132) (lf 1006706695) (lf 1006706695)) (node (lf 1564847) (lf 6936669400828223897608) (lf 1564847) (lf 1564847)) (lf 139652608213150) (lf 3260685)) (node (node (lf 14295474329) (lf 8855274923874838855732) (lf 14295474329) (lf 14295474329)) (node (lf 12953526441) (lf 7231970430594467725324) (lf 12953526441) (lf 12953526441)) (lf 1925227) (lf 3342701)) (node (node (lf 121508719730843) (lf 806221308240166920) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 8117414153830718210074) (lf 17114325151) (lf 17114325151)) (lf 2007251) (lf 138551888470140)) (node (node (lf 8412490009117514285188) (lf 1153019921233346586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832804037) (lf 9445795936206219739228) (lf 14832804037) (lf 14832804037)) (lf 139104664527037) (lf 125356808634426))) (node (node (node (lf 9740061028098481635332) (lf 9150359772062875484200) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174669993) (lf 8707601867903835865096) (lf 16174669993) (lf 16174669993)) (lf 13060772241828668530722) (lf 3227941)) (node (node (lf 10268893319) (lf 9371954901322555981888) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 6051225688587089690638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13429734148749317144620) (lf 13087506460)) (node (node (lf 10805829787) (lf 1062947927477813256) (lf 10805829787) (lf 10805829787)) (node (lf 1728707) (lf 8781388857392947822624) (lf 1728707) (lf 1728707)) (lf 16980582645) (lf 1135030264486920288)) (node (node (lf 1384489) (lf 1112510065246175268) (lf 1384489) (lf 1384489)) (lf 6510256153) (lf 2105473) (lf 123159530176596)))) (node (node (node (node (lf 1204357) (lf 9297915701458217795608) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1071977669606621276) (lf 1417261) (lf 1417261)) (lf 68725718605853) (lf 141304359002353)) (node (node (lf 1206988890263601156) (lf 9150620980841263448104) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11363716799950966136882) (lf 6051171644292049518604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1099008066820260036) (lf 3342661)) (node (node (lf 32437673631771) (lf 9298167936022699835476) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399599773) (lf 8117414147233648443406) (lf 103916399599773) (lf 103916399599773)) (lf 110620845065368920025317422) (lf 1080971123154092056)) (node (node (lf 123708011454623) (lf 882803942651101196) (lf 123708011454623) (lf 123708011454623)) (node (lf 1794243) (lf 8781496945983028166692) (lf 1794243) (lf 1794243)) (lf 140754200477940) (lf 116558702215196))) (node (node (node (lf 4630814725) (lf 8486258964412544385052) (lf 4630814725) (lf 4630814725)) (node (lf 15906218149) (lf 9445363544462503018504) (lf 15906218149) (lf 15906218149)) (lf 1135030266232520860) (lf 3252619)) (node (node (lf 1269907) (lf 8486511174787770613804) (lf 1269907) (lf 1269907)) (node (lf 1564839) (lf 6936696424625011425292) (lf 1564839) (lf 1564839)) (lf 6913040425) (lf 3277149)) (node (node (lf 51129237069837) (lf 9298194966416557129828) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 7231844337501482516506) (lf 4228341791) (lf 4228341791)) (lf 16175194349) (lf 1080971125435793466)) (node (node (lf 55528894341157) (lf 1112492471583473678) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698586323) (lf 8781641074365243818044) (lf 14698586323) (lf 14698586323)) (lf 70926889492573) (lf 136350717116456))) (node (node (node (lf 188423) (lf 9298167905236374257692) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 8781343808202534502408) (lf 16040452263) (lf 16040452263)) (lf 70925010313249) (lf 3211535)) (node (node (lf 14295670941) (lf 8486511179185817124916) (lf 14295670941) (lf 14295670941)) (node (lf 16711622825) (lf 9445579719443640451084) (lf 16711622825) (lf 16711622825)) (lf 16040960235) (lf 3285391)) (node (node (lf 103914654638221) (lf 806229004821676040) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575613) (lf 8117450182627737239578) (lf 12953575613) (lf 12953575613)) (lf 2023635) (lf 1026937276360065108)) (node (node (lf 3154452519) (lf 1112492472791433248) (lf 3154452519) (lf 3154452519)) (lf 1761367) (lf 9445872513900345131196) (lf 126456722931776))) (node (node (node (lf 110511187370119) (lf 9297969753449839362088) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174817453) (lf 8117414143935113560072) (lf 16174817453) (lf 16174817453)) (lf 15772475619) (lf 3375413)) (node (node (lf 10671546503) (lf 9298239982621621616704) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 8707556835206096961550) (lf 68723570860085) (lf 68723570860085)) (lf 132507057873125) (lf 1638595)) (node (node (lf 10671579287) (lf 1112519958971924488) (lf 10671579287) (lf 10671579287)) (node (lf 178126521409540) (lf 8707709967489032486944) (lf 178126521409540) (lf 178126521409540)) (lf 16980549861) (lf 1117018065000661092)) (node (node (lf 11342766245) (lf 1153019921904435236) (lf 11342766245) (lf 11342766245)) (lf 1549304248956256280) (lf 70927023808625) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 8265096191712208519192) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 1153051258992459884) (lf 59927477723149) (lf 59927477723149)) (lf 68725718556701) (lf 141304224751857)) (node (node (lf 10470137988) (lf 9298275998224501112872) (lf 10470137988) (lf 10470137988)) (node (lf 12685058213) (lf 8707502790911056789516) (lf 12685058213) (lf 12685058213)) (lf 9003074083391570215076) (lf 3260743)) (node (node (lf 102815008792731) (lf 8486529217773582450784) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 8117450176030667472910) (lf 139101174472885) (lf 139101174472885)) (lf 140203907735727) (lf 1080971123556745246)) (node (node (lf 1008894837821505688) (lf 990868891822161932) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 909391) (lf 8781532974780047196196) (lf 909391) (lf 909391)) (lf 140754200477880) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 8412490002516081475612) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 6936615357632695353352) (lf 130304812884133) (lf 130304812884133)) (lf 15101288607) (lf 3211529)) (node (node (lf 14161240211) (lf 9150611975841031946284) (lf 14161240211) (lf 14161240211)) (node (lf 2023575) (lf 8781370831999322030092) (lf 2023575) (lf 2023575)) (lf 8121098341) (lf 3514795)) (node (node (lf 51131384602653) (lf 9298276031209849946212) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575599) (lf 9445453626350655242266) (lf 12953575599) (lf 12953575599)) (lf 1974511) (lf 1080971125838446656)) (node (node (lf 125905424130211) (lf 1062947927880466446) (lf 125905424130211) (lf 125905424130211)) (node (lf 1744981) (lf 9445804925813288452156) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700) (lf 125355869110316))) (node (node (node (lf 11208302727) (lf 9298185919634883772444) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 7231844327605877866504) (lf 11745419407) (lf 11745419407)) (lf 15101304993) (lf 3326223)) (node (node (lf 954862087250788484) (lf 9298023806540972556346) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12819341499) (lf 9445615748240659480588) (lf 12819341499) (lf 12819341499)) (lf 16040943843) (lf 3449251)) (node (node (lf 14832607389) (lf 806234502379896840) (lf 14832607389) (lf 14832607389)) (node (lf 12953559225) (lf 8781641055673546145818) (lf 12953559225) (lf 12953559225)) (lf 2056371) (lf 1008923977362178134)) (node (node (lf 11342766215) (lf 1112518861070893088) (lf 11342766215) (lf 11342766215)) (lf 135254360342678) (lf 9445872510601273245884) (lf 14228717652))) (node (node (node (lf 110512261111941) (lf 9150449844055423057960) (lf 110512261111941) (lf 110512261111941)) (node (lf 131953073684648) (lf 8117450172732132589576) (lf 131953073684648) (lf 131953073684648)) (lf 1876069) (lf 3424567)) (node (node (lf 1253401) (lf 1080989268317175908) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 7231844330904412749838) (lf 35738221977645) (lf 35738221977645)) (lf 132507057823917) (lf 15302418532)) (node (node (lf 12819095695) (lf 806222408020246540) (lf 12819095695) (lf 12819095695)) (node (lf 954873085387358340) (lf 8707745996286051516448) (lf 954873085387358340) (lf 954873085387358340)) (lf 16443547829) (lf 1135039060579942512)) (node (node (lf 11342749833) (lf 1112518862949941308) (lf 11342749833) (lf 11342749833)) (lf 6241869851) (lf 70927023611969) (lf 126459138850916)))) (node (node (node (node (lf 1597603) (lf 8486511163792654336024) (lf 1597603) (lf 1597603)) (node (lf 1941677) (lf 5682227753418909384712) (lf 1941677) (lf 1941677)) (lf 12839492372788973043740) (lf 141304224686273)) (node (node (lf 9961448981879698046982) (lf 9150422824656682041388) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123072213014) (lf 6051225687487578062860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 843815) (lf 3195211)) (node (node (lf 981886983952629915) (lf 9150621011627589025888) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100905906333) (lf 8707854072781503954958) (lf 139100905906333) (lf 139100905906333)) (lf 1144046262788374702) (lf 1026927928699289640)) (node (node (lf 11208532131) (lf 1071955127001006092) (lf 11208532131) (lf 11208532131)) (node (lf 16107962568) (lf 9445723847825856102436) (lf 16107962568) (lf 16107962568)) (lf 16980599019) (lf 125354929586206))) (node (node (node (lf 1351813) (lf 1026930676673052700) (lf 1351813) (lf 1351813)) (node (lf 61026049777679) (lf 8781289765007005958152) (lf 61026049777679) (lf 61026049777679)) (lf 139653010899158) (lf 3326217)) (node (node (lf 12147990675) (lf 9298194935630231552044) (lf 12147990675) (lf 12147990675)) (node (lf 12953526453) (lf 8117306059743079727116) (lf 12953526453) (lf 12953526453)) (lf 1621361844068073572) (lf 3195245)) (node (node (lf 103914654638235) (lf 9298240003512342544486) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325087) (lf 8707601877799440515098) (lf 12819325087) (lf 12819325087)) (lf 111830139851395718072385586) (lf 117661167542358)) (node (node (lf 125905424130181) (lf 1112477079225761818) (lf 125905424130181) (lf 125905424130181)) (node (lf 121510330785989) (lf 8781713136357328388164) (lf 121510330785989) (lf 121510330785989)) (lf 141304224653533) (lf 138550008840236))) (node (node (node (lf 1122313) (lf 8412670147600688250910) (lf 1122313) (lf 1122313)) (node (lf 16040452239) (lf 9445453616455050592264) (lf 16040452239) (lf 16040452239)) (lf 15101304993) (lf 3490077)) (node (node (lf 5838675991) (lf 9298239979323086733370) (lf 5838675991) (lf 5838675991)) (node (lf 16845873339) (lf 8781713105571002810380) (lf 16845873339) (lf 16845873339)) (lf 2056427) (lf 3416479)) (node (node (lf 18144022421519) (lf 1112492471180820488) (lf 18144022421519) (lf 18144022421519)) (node (lf 17248559289) (lf 6936714450018637217824) (lf 17248559289) (lf 17248559289)) (lf 9224480056518695862450) (lf 1026943873429831776)) (node (node (lf 11745419399) (lf 846775147242684452) (lf 11745419399) (lf 11745419399)) (lf 8120967255) (lf 17249067199) (lf 15436677222))) (node (node (node (lf 900812293645844612) (lf 1080973873006903336) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 434227) (lf 8707854069482969071624) (lf 434227) (lf 434227)) (lf 59930162274341) (lf 3350935)) (node (node (lf 10805780631) (lf 1135033563357347942) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311901) (lf 9445453619753585475598) (lf 68723839311901) (lf 68723839311901)) (lf 1135039063399415980) (lf 16913031292)) (node (node (lf 35736342749213) (lf 1112473779751305228) (lf 35736342749213) (lf 35736342749213)) (node (lf 179227241136206) (lf 8781641058972081029152) (lf 179227241136206) (lf 179227241136206)) (lf 2040055) (lf 1144052856904466556)) (node (node (lf 15772000419) (lf 1153057306910392380) (lf 15772000419) (lf 15772000419)) (lf 14832853147) (lf 70926889525313) (lf 131956831289446))))) (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (node (lf 128655344124076) (lf 1153057307447263300) (lf 128655344124076) (lf 128655344124076)) (lf 16846119067) (lf 70926084087873)) (node (node (lf 221195) (lf 8855464068462118993960) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 9445804897225986129928) (lf 1466515) (lf 1466515)) (lf 134706081079461) (lf 3227973)) (node (node (lf 12416393353) (lf 8412724220483030745172) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187741) (lf 8781388847497343172622) (lf 106115557187741) (lf 106115557187741)) (lf 61030076833839) (lf 1008913529116033048)) (node (node (lf 10625756950164884652056) (lf 1112479277309526028) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 745551) (lf 7231970443788607258660) (lf 745551) (lf 745551)) (lf 991349) (lf 94568469331996))) (node (node (node (lf 4630585349) (lf 6862945485923151052828) (lf 4630585349) (lf 4630585349)) (node (lf 15906218125) (lf 8117197971152999383048) (lf 15906218125) (lf 15906218125)) (lf 139103322218653) (lf 9482770506746634698944)) (node (node (lf 11678236815) (lf 1080973873275338796) (lf 11678236815) (lf 11678236815)) (node (lf 1564851) (lf 8781343810401557757964) (lf 1564851) (lf 1564851)) (lf 1108016365720846502) (lf 3178845)) (node (node (lf 33537319477275) (lf 9372081019704308629600) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592315) (lf 9445804900524521013262) (lf 4362592315) (lf 4362592315)) (lf 70926084202605) (lf 1080971125033140276)) (node (node (lf 1351717) (lf 1112477078420455438) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 8781532987974186729532) (lf 1728595) (lf 1728595)) (lf 16846250171) (lf 125355600674856))) (node (node (node (lf 73735) (lf 8412724189696705167388) (lf 73735) (lf 73735)) (node (lf 1433743) (lf 7231817306008113594376) (lf 1433743) (lf 1433743)) (lf 1843297) (lf 3293453)) (node (node (lf 12147957893) (lf 8265006135112823734324) (lf 12147957893) (lf 12147957893)) (node (lf 12953526425) (lf 8117414146134136815628) (lf 12953526425) (lf 12953526425)) (lf 7449976939) (lf 3162479)) (node (node (lf 10805813389) (lf 1112466082901360648) (lf 10805813389) (lf 10805813389)) (node (lf 1581121) (lf 8707709964190497603610) (lf 1581121) (lf 1581121)) (lf 2007219) (lf 139651400097918)) (node (node (lf 8412526037914533249156) (lf 1153057304628690970) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16443482325) (lf 9445804952201567518828) (lf 16443482325) (lf 16443482325)) (lf 139104664395965) (lf 136351925076026))) (node (node (node (lf 1188972293469052934) (lf 9371720700947792756776) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16174817455) (lf 8781388844198808289288) (lf 16174817455) (lf 16174817455)) (lf 15504023779) (lf 3309861)) (node (node (lf 14429659287) (lf 9298185939426093072448) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 6936669404126758780942) (lf 1548349) (lf 1548349)) (lf 13429788193594314407980) (lf 13087604776)) (node (node (lf 10805829783) (lf 1062924286836965384) (lf 10805829783) (lf 10805829783)) (node (lf 1859779) (lf 9445471644047699640352) (lf 1859779) (lf 1859779)) (lf 16712114405) (lf 1144037463741677664)) (node (node (lf 3825541157) (lf 1062947929356861476) (lf 3825541157) (lf 3825541157)) (lf 8120868889) (lf 70927023841401) (lf 125358553464916)))) (node (node (node (node (lf 1335429) (lf 8264925054926368129048) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 1153057309057876060) (lf 33538124849165) (lf 33538124849165)) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 1206988891270258698) (lf 9298194933431208296488) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103916265447589) (lf 6936615359831718608908) (lf 103916265447589) (lf 103916265447589)) (lf 1099008066820260004) (lf 3162439)) (node (node (lf 50029859676187) (lf 9298185950421209350228) (lf 50029859676187) (lf 50029859676187)) (node (lf 139100906021021) (lf 8707709957593427836942) (lf 139100906021021) (lf 139100906021021)) (lf 140203907735787) (lf 1116999920173121560)) (node (node (lf 123708011454621) (lf 1112496869495832588) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925315) (lf 9445579732637779984420) (lf 1925315) (lf 1925315)) (lf 1153058410315284664) (lf 117658213859356))) (node (node (node (lf 9463472261) (lf 8855193845887406506012) (lf 9463472261) (lf 9463472261)) (node (lf 12684992653) (lf 5682236760618164142088) (lf 12684992653) (lf 12684992653)) (lf 1135028616763703452) (lf 3318163)) (node (node (lf 1728659) (lf 9150593961442522431532) (lf 1728659) (lf 1728659)) (node (lf 1564823) (lf 7231844329804901122060) (lf 1564823) (lf 1564823)) (lf 8121098343) (lf 3293533)) (node (node (lf 51131384569883) (lf 9371981942711529554020) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 8117288053041151606810) (lf 4228243487) (lf 4228243487)) (lf 16175194349) (lf 1116999922454822970)) (node (node (lf 88255274378863047984037892) (lf 882803942785318926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430134419) (lf 9445723861019995635772) (lf 14430134419) (lf 14430134419)) (lf 70926889492541) (lf 13423181868))) (node (node (node (lf 319495) (lf 8486529180390187106332) (lf 319495) (lf 319495)) (node (lf 12819226767) (lf 9445426594857286320136) (lf 12819226767) (lf 12819226767)) (lf 8657838113) (lf 3244303)) (node (node (lf 810733705035399300) (lf 9298167918430513791028) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711622809) (lf 8117450174931155845132) (lf 16711622809) (lf 16711622809)) (lf 15906726115) (lf 3309935)) (node (node (lf 121508719763613) (lf 1112473779482869768) (lf 121508719763613) (lf 121508719763613)) (node (lf 141300197744829) (lf 8781532969282489057306) (lf 141300197744829) (lf 141300197744829)) (lf 2023603) (lf 1035944475614822484)) (node (node (lf 6912548903) (lf 1112496870838009888) (lf 6912548903) (lf 6912548903)) (lf 712787) (lf 9445872513900345000124) (lf 136352327729216))) (node (node (node (lf 110512261111943) (lf 7084387486198430908456) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174817449) (lf 8707709954294892953608) (lf 16174817449) (lf 16174817449)) (lf 15504007331) (lf 3391797)) (node (node (lf 14429708439) (lf 1035945575461994582) (lf 14429708439) (lf 14429708439)) (node (lf 33539064438813) (lf 8781343811501069385742) (lf 33539064438813) (lf 33539064438813)) (lf 139104396091627) (lf 14228676692)) (node (node (lf 10671579279) (lf 1153019920025387016) (lf 10671579279) (lf 10671579279)) (node (lf 178127595151364) (lf 8781496943784004911136) (lf 178127595151364) (lf 178127595151364)) (lf 16980549845) (lf 1080990367493259366)) (node (node (lf 92919941079177) (lf 882808893070671932) (lf 92919941079177) (lf 92919941079177)) (lf 1794139) (lf 70927023808609) (lf 136354475212896)))) (node (node (node (node (lf 1597575) (lf 9150539907251877609496) (lf 1597575) (lf 1597575)) (node (lf 1417381) (lf 1153052358504087662) (lf 1417381) (lf 1417381)) (lf 12839492374438441861204) (lf 141304224751841)) (node (node (lf 11543879812) (lf 9372080988917983051816) (lf 11543879812) (lf 11543879812)) (node (lf 16443220149) (lf 8781289767206029213708) (lf 16443220149) (lf 16443220149)) (lf 1099008066820014244) (lf 3293511)) (node (node (lf 120409073901723) (lf 9150612004428334268512) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557073053) (lf 8707745986390446866446) (lf 106115557073053) (lf 106115557073053)) (lf 140203773452463) (lf 1116999920575774750)) (node (node (lf 1008911880453079196) (lf 1112510063635562508) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 647183) (lf 9445615761434799013924) (lf 647183) (lf 647183)) (lf 2056315) (lf 136349911810076))) (node (node (node (lf 1155205) (lf 8486276978811053899804) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 7231763262812585050120) (lf 130303739076749) (lf 130303739076749)) (lf 17114603735) (lf 3227913)) (node (node (lf 10537345171) (lf 9371972904725949218860) (lf 10537345171) (lf 10537345171)) (node (lf 9076653869361316282518) (lf 9445453618654073847820) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 7584129065) (lf 3195235)) (node (node (lf 51131384569869) (lf 9372063007504822370404) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575583) (lf 6936714446720102334490) (lf 12953575583) (lf 12953575583)) (lf 17248952557) (lf 1116999922857476160)) (node (node (lf 99517413531813) (lf 1112518859862933518) (lf 99517413531813) (lf 99517413531813)) (node (lf 6241820755) (lf 8707854102468317904964) (lf 6241820755) (lf 6241820755)) (lf 139105067180253) (lf 126455380754476))) (node (node (node (lf 10134610055) (lf 9150666010240467468316) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 8117288043145546956808) (lf 16040452263) (lf 16040452263)) (lf 2105569) (lf 3162395)) (node (node (lf 954862087519223940) (lf 8412670162993851039802) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105016045559963) (lf 8707854071681992327180) (lf 105016045559963) (lf 105016045559963)) (lf 16846282987) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 1112479277041090568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559201) (lf 9445723842328297963546) (lf 12953559201) (lf 12953559201)) (lf 1859795) (lf 1026938375871692886)) (node (node (lf 15503532199) (lf 1071955128343183392) (lf 15503532199) (lf 15503532199)) (lf 6510272597) (lf 2089087) (lf 14362935382))) (node (node (node (lf 110512261243017) (lf 9371810772940340330536) (lf 110512261243017) (lf 110512261243017)) (node (lf 131954281660588) (lf 8707745983091911983112) (lf 131954281660588) (lf 131954281660588)) (lf 7315693637) (lf 3359035)) (node (node (lf 2214797335) (lf 1117018065336205412) (lf 2214797335) (lf 2214797335)) (node (lf 68723839311925) (lf 8117288046444081840142) (lf 68723839311925) (lf 68723839311925)) (lf 139104396091565) (lf 15436636262)) (node (node (lf 7010483411371519295630) (lf 639588120886624268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026930679425286276) (lf 8781532972581023940640) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16443416757) (lf 1144046259834699888)) (node (node (lf 101716168319113) (lf 1071960077420576828) (lf 101716168319113) (lf 101716168319113)) (lf 1810651) (lf 70926889590897) (lf 131956697071716)))) (node (node (node (node (lf 873787397950718084) (lf 9150593950447406153752) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12684992677) (lf 5903588682303826657288) (lf 12684992677) (lf 12684992677)) (lf 12839492374438441811996) (lf 141304224555201)) (node (node (lf 9961593097067773902854) (lf 8265006130714777223212) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515699) (lf 6936669403027247153164) (lf 1515699) (lf 1515699)) (lf 135255904018658) (lf 3244363)) (node (node (lf 981886983818403986) (lf 9298194964217533874272) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7084401006900703232156) (lf 8781641049076476379150) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1144046262788341934) (lf 1035935127954047016)) (node (node (lf 1351843) (lf 1112519959240359948) (lf 1351843) (lf 1351843)) (node (lf 1835208) (lf 8781713118765142343716) (lf 1835208) (lf 1835208)) (lf 16980599003) (lf 136350046027806))) (node (node (node (lf 1613957) (lf 1035937875927810076) (lf 1613957) (lf 1613957)) (node (lf 61027123585039) (lf 9445372551661757775880) (lf 61027123585039) (lf 61027123585039)) (lf 123159933796510) (lf 3178765)) (node (node (lf 14295670931) (lf 9371981911925203976236) (lf 14295670931) (lf 14295670931)) (node (lf 12416622761) (lf 8707601870102859120652) (lf 12416622761) (lf 12416622761)) (lf 1621357445350457384) (lf 3244397)) (node (node (lf 10537361549) (lf 9298276032309361573990) (lf 10537361549) (lf 10537361549)) (node (lf 17114325179) (lf 8781388854094412939290) (lf 17114325179) (lf 17114325179)) (lf 2023669) (lf 125357748936804)) (node (node (lf 125906229502117) (lf 806234503587856410) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832804051) (lf 9445795923012080205892) (lf 14832804051) (lf 14832804051)) (lf 141304224653501) (lf 105565196386356))) (node (node (node (lf 9740061028098481635332) (lf 8264916056523206393896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745468585) (lf 6936714436824497684488) (lf 11745468585) (lf 11745468585)) (lf 141302345474209) (lf 3178785)) (node (node (lf 5838725143) (lf 8412724209487914467392) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 9445795892225754628108) (lf 138001394393243) (lf 138001394393243)) (lf 1941613) (lf 3383707)) (node (node (lf 88521357615255) (lf 882803942382665736) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559265) (lf 7231862355198526914592) (lf 17248559265) (lf 17248559265)) (lf 8389599349) (lf 1035951072684589152)) (node (node (lf 15503581351) (lf 1112492473059868708) (lf 15503581351) (lf 15503581351)) (lf 6510272537) (lf 17114816751) (lf 16644636792))) (node (node (node (lf 900812294652502150) (lf 1117002670025932840) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 483379) (lf 8781641045777941495816) (lf 483379) (lf 483379)) (lf 130307497681093) (lf 3375425)) (node (node (lf 10268893321) (lf 1117024662405972080) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810925) (lf 6936714440123032567822) (lf 68723570810925) (lf 68723570810925)) (lf 1135039063399366828) (lf 17047249022)) (node (node (lf 35736342749209) (lf 720652909616037900) (lf 35736342749209) (lf 35736342749209)) (node (lf 179226167328774) (lf 9445723845626832846880) (lf 179226167328774) (lf 179226167328774)) (lf 2089207) (lf 13423018008)) (node (node (lf 15772115117) (lf 1062957276212330564) (lf 15772115117) (lf 15772115117)) (lf 1794259) (lf 70926889394241) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p22274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdee1b1837a8a9f153c6374c238446308a68ac24702c2029a689c3b50855344610b8c209a1f16242614d0d856e041414980ce9a171a1431a47d3842e0712320c08d0c821b643e9437b80820f0c245837a87f30fec1fc4d09848a0b8464f4d07842e0702125c24b056d1b3e35986ce9a0b085c123819f0406308426e812f014d34060918d009a07052c680c103033533fe1ad8cf899fb067c01e81c497f700ac109847d17f533ee2d08208832b021431a864d00c2027c07a8159032933e60298055056d33de24d84bc99eb0dbc60784e4812b00bc04a463d87b60182040c67d0c7901fe03f800b010133ce2b685cc99e31364124820499df116c1d14ced8b66106a5edc04718d114f60238cd283970a7429e8bdb0ce5070e0e5800f038533ae15f80ce87f30fe42ae4ce980562fea331c2bd01a9196636c86588c7318e43314ce78032035264fc4db193d0dd61b18374953f33945568a9f02522b1a672cce5024a04cc5a24ce596d604b45954ce38c6a338636c864099bf0d941c94cdd86c601041bb4bcb85062f2a356c6ad0d9a1a2266dc3f7085521662d88858998b0f9420e48978b66139a44ac895110617bc44b425984b20ada629c03100f11f4e31a806085cb10b421585a10ade3312097c283067a0b92093c12f0262049c09a8aa2825f1f4c09b812f15351f4e558812b165d1f3e22b8c528a43154426b84a30a411f263e987c90bde1f3a66cc44d0835335e14182e487ab160c1ea4cd58c821b6431a8cd381f201820ffc1ff072533460cf8208999f13641034ccd85260702665c00b198d1b46368853c999300540e24cc7802a0702662c3bf198732cc2ae46398d9a18e2660c02b08ee2fea65fc36306f532f62258418997703e4033463782de31e2034c6d30c6e019e034800100cd32e61dc8c4a996f0f1465ac36319690d76071835c996b00fc1bd4cb386ce136c1c94cb189ba136c2ae46578cae1b5c32f4caf802a080a656c3f718a132ae65483929893160c6244ca989ae13542ae4c83829610b261cc3f7190630e42204ca78892105a652c3b90839328e00d83929943100c08e4c9f834a082a60ec5310bb2147222ac455183932761b3855c99370fdc6434c998032033a64bc19f0405315e0cf81c090db21c4174886c98270d8c1c18c56844308846094c9588ae0e8a649c0510149192633e864899230a2407a80ce991f00540524c8d8d9a198a354c6d90d51322e26c851c99132fd420d4c8789b20e4a642c3f70881320e1fb85d908a61102640c135083531fe05685d498fb01440514c7b89b2082a63cc0ad18ef100c08d4c7580460232639c5830afe10f2638c19f003d31be1548559094131b6013847b03d21ae635c836e98d7053c0cd4c698046018a32dc6cd0cb5319e0cf81c498cb316c0464c63845209c2630c5b3042a04dc2738665011d317e36186ae98bb0a1c142801e98b719942734c5984ba029262bc03f078a0dd2361c6b30d8531561c8843e8a1f143c1c94c538a620e8a325c64b0dae18ca628c4550859313e3698636981b15f460645958afa165235ec6d90d791646167859085a709fc08682d28b1f09fc16942cd8afa0b342c74c45988a0232342c6d90d09313634786ba989700ac623808a98930eac1ea4c4786da3116324867d0d191b7e34986d30c9d19de36f8676988704b45204c4183ae128a61fc57d0b1d30f62be8590987715b427985ca986f15b461b428d84fa0a3227bc4f70ba130e62cd85cc986f13cc2e64c35830e30ce32086d90cc130c62b684f3091a15442e54c2f8afa15ac161858e8ce3119c251466f8dba19ba318c6310ce20a72616c1df0a261292615c555056d19fe33f834a985308c42e74c27850615fc2d2855c85370a0414d4c258b36178a611c4d31843067c10245d587fa046a2e8c5d50a82174240bc57d0ace205a43bc551091d21d62be8c20903315f440c44978b02076c23784a0892312442a1849690e721dc43985ef10e9308616685690b25307e165810b056207ea60ec14b078a10aa60dc165183302b408d4c178076025260ac5730919051e0a3803701290d76163818b02150d4e1ae8353056d1ae634584bf0c5f18bc35c4237846e304e01c809698232fe45fe8c0f8d7e1a1e369868682a700dc0a98094981b0b242ca4c098afa3022605c03b012d30261668594980f15042a983ca903f176422b851d072210f240dc1d70949205e1668592902b205440b881b07ae207a602c2cf0b2920661678592902b204c40c83d91029204e1ee83e31025300e0ef8467094130062b3858c97ff092428d4bfd88ee009c1b74bfb811a18b6321862d0d0e0dba5fcc47709c92fde3228bf58d9a1ab25f9c47d005a0dba5f8c02503d2018a5f7c4d307252fb608180ce97d714e41d146678d160b5e359866682c70b5c0b1811897d314b426684fa97cf100c1c940c180520304046c08301192f960078bde97c7011c03145918aca16425f0c227012d028604280a097bf086c04b4bdd848e02925edc6dd0da11a3e36b868e8cdb0a7433686df0ce12f660fa807c97af012c0504bd58c7e2f4e36b864a97a3040415b4bcf8dae195a332c6c30d66191a060c1af0c861b4c33240b7816e030400f4bcd8b02075c15b4bcb867e169417245178afe145c253c1df094d224e449893b096e2232449c4a9095a224a5e4c4a911fd) (ReplayFast.packedGroup 6 0xfd40884e5197ee106271fc04b070119861af862a8cbf04cc0c386610cbe33845e98e3f0115393e07680e300f539360158e109c972fd420f4be1805e2f8262dcc5b012139262018165087d391e1138e4589a60822356c36d0d5a1062721c10300620d441ab835b1b2e33e40558d6682c305840514e41820e0a440674e3f8002027a71ec019041138ee023837e9c7304b471bc02b011538d605682db023d38ce61781c083b3007c62e81d9056d167e2ce859f072538c600580150391381e01484791c0d38be26c8d109c5b11741d14e2b8666335a0c7c18f06260d8219dc5710b42335c150833b18460a6a287c50f0bc504be08a812e90f338ac43f887b095621e2715ce2b097212cc4794e2b91f612b447b4e29899a13f2713c3f7072538960148213011935e604680091af1030610984790181388e25f8d158c5e1a5a682cd151a09388610b819f07220ff41fd8c211a9a082270fc20d01213876025809e9c3716ac2144d9b8766366a62acc55087a0d161a285e29bd737ac60c4e19872213ea70bc23b17ad38562298d449a470f246914e1380463846099808a9a7f34fc3194c1b8276306a267c4ff09f616742674e0f82d2028a706c35f04f5382e68d84c71be9371e2448dc69c13008c703c4e51c0b19940464e039b461572700cbd31bed37fe0138d269b1713646c546678b42335a0d7c667035d37f601383b9197a1ab41b64dfb83ca09d20b9c173014537e600980d49bc710046f1447f88020ffc23f4df780960e5c04f4df58d261a726f9cbf5197937c62d6844d083d37be216842b0ade16742ae433f8b4a0cfc2f14ded82b21b626f5c33d023d37a60b78c7c9bcf101c202847f88fe12142ae4de597ea0e2a6f1c4dd072537860ad86d89bbf0fd465ec3b9197937760ac8c189bb701445ee4dd98ada123a6ebc3f717dd092e051824b0149375631680909ba704cc3634259877e366a12ac25504b137460b98175056d092e1a0824a875f0ebc1ea4dcf847602926e6c143015a047a6e5cbc90a7937261fb8428979318d46708bc887a70f4c1d94d1b872a346a6e3c22d038537166cd83929b8708b40e2465787ea056c0888657030d37060228cd49a7b0fd40ad8d3d022136fe0838cf89b7b00540e34ca999522f9a646cce30a7919460c38c8d0ca136ee025839702b604945eac09f17aa022a6dcc19f0fa536de2e183c7085d36d62668be69b6712246af4db183d22f8a6d7c2c1021536b607c86d69b5700ac23b8da98c5a022a6d3c4d917cd11ce0d284729b3b36745eb48ef893623ba6d2c2430409368e067857701a136860b48c7c857f0afc14d437d872a126c1be4d9f84c6064a6cec64d19c202326cdc4d1099f133c2ae4d99988a355a6cbc0cf01a215dc14d4d95820632e26aac6851aa9364e0d284929b230e0411d84990a35363e34986aa9b1b190c6278bda9b1709741054d8986c60e4a6c3c3951aa50b8e20382e3023d361610e84fa9b0700640e24d81873235fe6a780a09afb122466e4d7b8702036636f8bd681a7036400680d29af3338c6344cfd83ca33f26bbc4d3043a08126bac02303d2355c6858c689ae713c41c94c67845a319a6b8cce3011935be2db8cdf87f2337c2ae4d6d807a071400c80d09abf13341168d5e9ad7122465b4d6997aa2f5a6b3c6d300f135963268ce1011d08ce1198c0a9ac701140314d618082122465f4d5f8a5e13ea5e8c247184504260848bd09abb1a346adc6490115354e23d8d529ab31a3c3414d5788f60dba6aac47506dd354e1b7849b0d061a3c1c04d51818a0dd26a7c23b1845353619d8cd69a9713040d484bc9a931a446a3cce1011508ae3478632807300e411580929a8b176421e4d438b5204ba6a0c2b701d203b400f4d3f97a6027a69ec65b0ca2027a69dc01300f534e610d8cf09a6f0dd469ac573091d34ce3538418992333e403c41b18436302a02fc1e900be32440d84d3186be0662697c13b183134b62a983d49a57091c0534d298056349e1dc836c9a4b04ec6864d2387821572690c3890835347e241848b0ab9040608086d29a1b00f46864d1d87ea19d268dc49b070134662868d178d9e1a5a65cc033197133fe0f28062997307d403c4c5388922132625c35119fd2f26011808a9027040c62946e180560db236ec10503351b66022809e820b03f408282b68daf011403046d5808a0282369c1f103f20ada368c04b06fd1b36022863f17a60282172c28305c914862a485208d8f020c65c46b78106312a35ac3e91025044e04381128cfb12ac5e44111810e0442145c27d05150276042809c813f021404f408b8106022a047c083011d02460418090853b1b5414e46558cfa1952232c6d908c91a6e36c869a8cbb1ad432e46b38dba1b42352c6b30dc119ee359867a8d471b3435246a18da61a8a349c6d30d2519d636b86748d3f1b5c36344658d6e11921c5c6a107151a7634f838a8d371a741c546758d360e2a14ec675053919ce339829c97af0e5c0428bd698df00d41bb45918afa1642311c623181931062c08c40984b15fc6124c2d8b0230b2338c5810ce130162be8c04980315f46004c038b02300a40dc5811035178e2bf85e287670d941d945938afa164a2c6c57d0b19128e2c084a2894f1604253449f8b02127a250c581094112962c084a488e70d9c239437986c60de21bbc36306ed)) (q (ReplayFast.packedGroup 6 0x1a34779c0810a7900260d880089de315a42c64dfb9db618ca655c363190d10861b183bd084232aa633c23b1bf500265668c671bae319c0048b8f19ba120c5da849f1ddf126c3ee4dd78a6a0e82633c009171e067c020804718ce2ecc01189fd13f6085c7178bb5098e346c24d852517c61a4434c8d1903ca3384040823b038a022c030820306e2048c07a80d1015e34442d38c448013319c5d981e9001136c621d851e9837100c60d4c6798ce08cc5664c6798ce2ebc1b18dd698cf00fc6d88c67176936c60118363099a2f9c5a5812d0116190c6278db11b662e3a633c02317c607940f48b8f0912319a776c4d30409350e29c83a0822f045c6a141af835e0dba775c0ad02413ba60118dac9dcf051c5664ee5810a012c705400988f2084c014808d0c8e1b0c0048bb50183131c29284e4801303041098029011a190c3438c4f00123b940318a729dcb355c5d48e4f8a6a335e1c183a08a43148466b45d580a231f47278c9281fb04ec07e815f0ba938be1248e2e8b6b16642da4a9f824e2a7a146c563051930f615e857105350b2630c82c918793b8e07181769dc315942c6458f8b32163a76fc16702d6359a5e4c023008a2f2403148a98a5e22a2161c56b0586164a76ec2c30ad60a6a76dc3971b213b6629a8e2c8b7f16fc27e4ed788ba10aa76ac5c909f93b4e1b282ae9da31bcc00f4ecf81e23122305c60b1879393e1a0807b00fa393c08381d3056d3b361c88e349bf316346048c2f0ad237e2765c58908921fba764c56910313b1e3ef8ec5980a302403f4ec39812301403c4ec18266023a75fc033051e07dc0e045c78b8e157275bc3f71d6d3af6092808a9d770a540e14255856e095416a82029d732f2c2214e35828238d275bc45108813ad622c839e9d6712ac3d64eb185c2080a757c04b1a353a461c7801e82bb086c74840498092057404f4eab808a03d40ac8d3f9a7e0182752c20d04e1188e081807e8bab02b469784050baa16166d183cb01a1008675285850c4629dc29d8bbf00423aac13687a503d22e4c75787c09d5709c475587a49d5f30bc60081c29993002c66445858a762efc2c485849d5b00946d845858a6a2ef424d85849d5707a410b8b928b0b161456887d3843600da329c395070116161cd862314ee14d45de853b177e148c01187d3162e0e640228eab0476098413386d50c9a194c3278ce10c5e313c260806103d203d40458b93024616140cd8ea916e93aae3118a770fa62c5c29a853b0a462ef41cc802307022f8c34b81e90c5e2e4c10b8d110b0a136c24f87fe8fa7188c53b8535177a00842918247014a002c00a80431a361a5c31784c1097a07a423a87d3172534661ca8d1907013aa622787ee8c47188c752c535177a091c58b88cd873208ec0258d1b0d32195405046238a6a2ef424d853b177e00842918c93162e0e647538ad11d4a01fc2c4804b1a361a4434b8ce10d9e18bc25e84751d52142c3118b93119300cc6dc46238a4612f4260839b0a6a14ec6a581ab0c4609b410c8c9f1d4230bc46685f511913a8647585f51239327e24f84a50aa2327c65982ad0806335a311c53504e2188c45d8ea1093d3aa629184c51a222e4c0148d4b01193a9e0178bde9d4b14ec5df8c050b12040c5ba844f0fbe1f361cd87ee88cf119c24f47c18b121f7a3dbc22b00c906b674a82db015a0e4408f409787ea056c089402184de09ac0f2853b0a6a2efc5de881b09361f343db802114ee07d45c984910fea06b43e08c2f0ffe18143f6839b0fb900865f180210046025c5684ea3805e025a750c49708da081201bc037012d2f8e0238be30456346a635c35718d53a7e058815f02353a7614a81c097ef2fdc0474e9b83ea09ea11ac23509a63a2274cc487090215722c2c585185e130425e81e508ea070a74bc5b3098e316a74ac2db040d328e20382df19451b461cb86d09d27088c6684d9180962f4c3478d9101413a4612380970016029211cc23901313a3e1fa812902213a3609880909cab009c1b646d18d1e2f4c02586d1013e0f3472a4e8b808a35d2744c19f05b608221c0c04707013a1e2d584e29d0b11441cf4d138246344a741c12301153a0601181331b9539fe36184e29ab7106c6ad86b09ca339440484e7d8d5639ee343836a9cf339440474e7787ee10fa01dc03b197d339e01e8ce7039139d60cf81c89ce7009c6d6446388c6072a163c2c706c10abe07383d485430abc150810a9947328c08f478f8f2e1e341ec878e81cb01140724e718f2e0f8c3c84dbd9b7a01e26fcc0311bf201e2737c3970da101a603486429cdb07940334e6b841e0242734c4230ade172a733ce67160211dc5824e6788f611e458b40c9819202ec00f4c459a3e21fe0208cbe90f7311443f84af10f522a61168e28914f011469f80628c83229c45184b511510396011864081c30394070801e9ccb33e400f4e638056023212dc7a709761fda12bc25704b60ada730c47706dd04be0978e2b0331397e23a8da9805636a272ec0eb003d396e25987de9cb3011404e4e5786820cf463d46db894621e233bc6770db5311625d84b111f524460158c4506d9242e2c0857f0a31241601e80ce92070aac40ac05b18b91ad623b847913c10f9e40a83e70d6a0f7c1ed890a8d6b24141f2891087cf0f9c35a83e1120539560ac843e9be737cc3224e53825a) (q (ReplayFast.packedGroup 6 0x370a77bc11704153bae1fa812908313b960cf8ee49dcf0ff42174ee585b63b1610f82029d3f02b40a089049d3b100c7754dcd9bde0e4a6c1c3fd1b9901460288384849f093c053833704ed33fe0068d8299cb010c67f8cc8824f02240938ce49d2f1fd43fb84af0ff105ce02b817288370fd4096841a9d270a540a48e8d86ae0c92744c39109f9092e02c824a9d07093c0534e759cea04ac09b8b549ceb2d240968bac9cdb2dbc09b8b7c988f311c0484e558462172427f4d8589a63612720c2311da9339e14a8ce7038603d47364e3f838638c413280a4851f07cc147432385020a0c1914e37850e0a0c08f40e981d2038c4824e1d96c204b45944d0b807a070c0e481e50032241406b80f5076a019c6858e549c0f067c6a64df38936194a6f4c3fd1c69373e0568141007a0a5406b4d4d841235341024dc3807a0a5473a43ed8b120fb26d0c169014d361e24d8d18851f0a3c0e14d818aea0a6a6bac0431b9d359e2c180ef056d357613a82771aaf0b140fd4d5389f6124c2b684fc9a7b134c1048b4b1b2534761aa827a818b14a406241af805a06ba689c3951dc933f610a8e9699df04a469e46578252195a654c0871a39324e1098e06991b00b46c34c7f804e334a630c08318c1025e0948096987b008c7464bd9806239025dac53b19dd063e15e818e976700b46ab481f8a62207a5d7c3971c7d2ea610f8e8886770c2c19d4b71862a30f25a5c4d31d2511ce26d84729627159c166429188b22faa0ecc0451b01057e6f98e4c822302b40888357027638d416d821907223284104831f040e057c00a800f05220762566c575091929ce1248e9493fb0fdc76b49fb815a047c60c833d0062040c74f8d668cbf00f474e45d58dc2344c71b42bf828631fa0dac38318dd058e1fe8145085d044609e81628203044403d810100f9044602a805302121b4c03f402f84320b54122820280130024539811117520e0c637803506ea15cc1b1802f13fa27ec75a839f08a22ebc15f81b500aa19c43c587dd02ae126c1e08ca9176906d65d9802f159a04445d4800914e60e0c1cf8451175e111c75a8b71074227ec4fe80350baa2c4c63783750ae60d8c03d807d01ea197c0ad8b4b08060e4c2768469091e06d40644bb382222ea40048a73070627ec4fe80350baa2c4c1cc8e4f17690afe0048a7302222ea41c18c6f006a0dd42b9802f159a048c099812d16e22d2c08180ad00fe033c0dd82be971f084c048443988f636a2088cb8f02220e241c3800914e604fc5b8802f159a00ac21c8b4b024a36ec1fa8b13175e324c228823b0746148c0458dab0c8e2ecc367852d176a126c2864439971e04441c3800914e610e46f4868316262f4c70e4b8f801229cc09f8b71005e2b34015815918fa2c4c6dd8b4b0872100c3468c190c923a0a088c00914e604445a584390d062f4c6f48df7162510e60178acd0dc20ed41dc8baf02860ff4228842a822304fc5b8802f159a00ac092843906de1b8423b83b917662ebc045863f179e1a3c08880071a362ed43ebc52d0fab11441d14439805e2b3409f8b71005604946ae413f801229cc09f8da1162504fe02587d5171e04fc21c47d580960e5c0178acd0056354c5da879b8a6a18f622c83a2887300245398033087200546ca457180662f6221cc02f159a00ac0048a731aae0dbc5c7847508ee07d46e18bb2827f1a0c717868f027d0b3e1678c3e846f126c35c413f9a362ed2062c49b0ff900be017800914e60e0c5d48153027e2ebc35583b90d0e0dac23b847b018904fe017800914e60e0c5d48095024604fc5a5814702a62dc46ef8bae818b2ecc11b8b8e805f3ad45b8813f16960024539802f13fa27ec04a8ec50baa1f7c589815b0f360e7c21c87d707b20f843ea80c50efd04fe09f8009012a29ca1fdc63d06fd00266468b711dce32345b8845917d60022034c385073d00260048ba9191a2dc40138bb317f62e3c67e81231aea3bec5d78069076a3bdc3704069807a10c421583fb0b9a15b42b880d301ae03d400c81c9038e08340f2806901193bee5d98d7519fa048c0048ba917f62e3c6468b71004e349c77bc6851c5e34145da8b13073239c602281949aeb323422c8b7099fb00245d48c8d16e21adc67e845d1ae933f66468b7100122ea467e8d7587722eba67ec3b5029610c421583fb0b9a15947384cdf8172007a646c00917523bdc5668027191a337c5d9800917523bdc56680271aea02343218687189e00245d48ef7159a009c07c8bfb06de019c5c7847519f935d666f8bb300122ea477b8acd13fa084c5c78d7508ea36a40918133024a2ebc5a58e211de702b408f82e588a20b926baccdf17663bdc5668213171e067c77980091752009c01e81c503ca2f8a66fc00917523bdc5668cdf171e011c6ba4cdf89a63bec4fe89fb04463a4c27d84fd0ada12042d08cdf0b9d3bee29c800917522ecc77d8ef3098e148c6084efb9de6131c291800917523bdc56689fd13f6084c5c78dab17fa11dc0918133024a1a2c5d78b4b0d86388405684e305c616ac21783bf078e330a779cbb50a6a3bca77cc393193b0d9464e4ef3976a3be45d984cd00122ea477b8acd004e3bcc346836f08ea13ec646c20d19193bce0048ba9004e3bca77cc00917523bdc5668bfb1c5e2e3a646cc8d18e93bde0048ba9004e054c5d78ef59a4e) (ReplayFast.packedGroup 6 0x8346d5812309be0da40d04ee582462bcc7178d111dca2bec1c88ae305aa04b42d58af7064b1144216409d88ee2ff4341868d010236ac660820d042a06b4091868f17a6137c015823b064a02747a98e2f1be62c427a9c3691e7f3c440d0432588ee2ff4341868d010236ac660820d042a06b40918bd30d161b0c09f83690476137c19280450daa31a41cc81e5034238bc5b7432589be2bcc0d082951c5e098c57d83250b560b520d6cbfb17a604fc7a981ad1ce63cfa0d6c12315e22d7402281ad01062ca470e810f16ca33c426c801d1c4d043e5e984c70732027c08786749ea72fec09f802b04763d4c79f809d808a1b5c0bd809c9e7f2fec7a48f3e9ea708ec57886d504920e645b24f51870a0e827a7ccbb1e9b07946dc4c258502309272cc24918f524160158ebb052a197c23a801906de241434680f501021b5a5a4c133024a048c0cf8e2f005600f432f8db908ea0dbc341868d17a6020436b817b0db239641cc823b13f22d245d6820305cb0ff41724f4b81f2320a66accd501153d26092813315ca37a45814ce78452339a645c2491915068601e82951d76197c00c81a1182a035a7a3c305060e033a7a2c68f0c7d3a5671a83911d2930ce619808a9e5f04fc5fd8a509e5b0d641394e8d81ea3a7a702c5d70f9217c42fa87ee9c03131c23b852519e936861af8d958a7609da69fc3851bad04fe687813e9a5f091c05280431a350a3e114828e981f11f46074c6386ae318a687c2471b41239e48c89350c0a239a11bc219046d34362d684e6999338142754cb9843233c25a2c281056d277e2b685ca919307d4464459d833e388422e8c51085615bc2e6859d0b42380211bc24304e104fe09f8cc083ef07d46648d94827f277c11b820d042a07dc6878e2f027d06366258cb8827f04fc7968d3f06b60d44015847706de1a0c01e818d1d1a27dc4fc8a71020607d4648418d86a200ac23b836f0d1a020434586c30d0a1a0c01e84df01060da40228c691b5607940c689f713f2067c0e081c5053212342a884691a9a344405680fd048634320c6c04517a6131c1cc82d50cea065404f85ad07de063422e810f1a5e2d12796c02b08ee0dbc34680810d0634fc5e98ce91d1a29c474d810303ea066c1cd807e9d1b1a3c7574d0f83ee277c11b8e2f08ee083414a81491d1a16ac015836f0d161b0c16a868d01021a0c5e9862f06ae33a46638a870a56343a663c03d020607d46638cb89a1f343c77e4b8d898e149c27141f7842a277c11b802b08ee0dbc34586c303ee04fc7178b1105aa16ac2d68b0d1c422e320fbc02b13be085423b836f0d161b0c106835702920a54746831f0b560b5471781f685ab131c29284e283ef0a0c14a81491e5e26e40f981ed05aa04140fb82b69a7f048c6d54ce9808a1b5c63480f503ca064c79682709907011469f49df846e277c6744ba18afe147a4efccc109be0da42488213042a2e8409f84770a56277a5c6c45d1905277e015836f0d1a020434289dd13be36a43ed87f702460e6c29a8f45171a390c1cc8e7114bd2e86015847706de1a34040814906ae084c10684df06d212443e58f451e8e148c13d827718121fe430182490a4a2e827a3c4df06d212443ed839b0fed343e0f28d0e9e8b1f2c0cd87eb01ea040c36b8c0514d23d0e30287f8822338d41c6811099d3137c1b48e6719d23d141ab802b09be0da4733836f0d161b0c24882371e853d1626f83691cce3cfa7a1c213161214ac3ed87cb0fee0e6c29a87eb160e17fc26384e29e83003c00a8019020601e40fc8d9695ff084c57f4f3f97f633a457fc21515fd3cee00c800f01ad0c2e0cf8203061610ba798c28105060c7a783c21904e1380610b82088da30fdc3684d9d88b20e926b4c47d1e0e2fca273c52709cd34c623a8db8846f3cec1af853b08c23cd411b8d31041a09ec13b80770476066c091802b1ad2022a698cf3508c214ec1af802b1a6201dc13c823b1b3918a62be857f0c5134c61af802b033634c4091815901223406700863e846f3cec29d835f09be0da4680820d04263a6c13d82771cce07941248237160d340679d846106be137c01583691e62399c1b7868d0c9234040484f319e7614ec7984f3d8a96123275dc2291d753cc61af8f309e6b14ec79a4f3b86d23ce629d83851e693cde1148e929e6b11841d24f338212324267ec13719f93cc610b8e9a9e5f3bf458845db84a2176c28f4f2d82b208ec72c4f2b99c21a142ea4f29826633662d68cd8988f00ac214842d076a048c6234e9f852a3a7a1fdc04707f53b9e0a18ee69b9311446e4462d812211d43164f279bd22cf2792c12b024a2db2791c4c70a4a2fe2790c477046d39860158e60846f00ac29282369e3f0d9c0d0801e90a312e44284f1d83be129278dc47519cd3c6626e8204984b0af415b46118c223092607c36f181e13a278bc4c7072a19d278ac4c7072a1a6a725ce4b0d113c4e239855c9e23079465d44e7898e139a787c0d700320722786c3b914f93c2e23a8dc29d9b3b345d44293820e0a4a05ec0bd003d3c260018bcf1d1d3c1e34586c309d502c6058801e9e0b0a0414285470ab212340e341f7815624120f7c1f703de0ada781c141023d3c0607182b685270a4c4824efd833e3bf277fc68f1a3503ce07f80ab01e53bf610f865e9df705542154ccd806607dc6664dc3843e)))) (q (q (ReplayFast.packedGroup 6 0x2c942e885b1068a04ec57683f5025e11d41b7868917ea3292097c13b033e00f40e48db9018609941018d1109ba11640974345961e14ec59285b110860e6c62942559d2616ac1dc8dff0d122fd420e83f518362bb205ec05f017a2c7412a8dd315f1095602f80bd163a083412a8345147607dc6638475052a36a409b8b0e868b095402f80bd163a08341a2805f06d2052414a81a103ca2ffc015836f1b521a34096808115da3a3403343459e7e2c3a12ac0bd00be0da45828e67041e36a457f8b0e817b083402f8369017a2be46218255020e05543c4425580be02f457c8c43007a00ac51d8255161e04c46d4808b08ea190c6dc8c4f1e2102f602f89b7136a3cbc05e83691de502f6106805f0a6a14ec5918b25068a2be405e8031188607d424d844f0b123b1c1cd87ed0fde125c7194c4386d2399c6218da88f1307d40d040bd80be14d429d834515f22c94106802b14760954587820f02620d245828da90116067c01e84750c8607140e48c4f04de33943c486eb0179095602f83691e8e36a435b83b504a93d1e6218af8868b052c1a28b0f041e16745824345829611745928cad06ae397c2dd8197180a38142c48345100d095623a82551ccd3cfe09b86c69b5713fc7448dab08590b6e16d812099f733ec6a645918b220b240cd4f3d88ea3612797c103029611740c6819a9e43087427e4ef388ba0e141d24ee587ee052c76b4e65826604dc5794e5f82920d5c0cd4e4388a22faa701c391085d37a6135826504090636081818d1c851b4622886d08dbb091412186dc988704c46218b0e9b0b14e46c24c4b8062040c6254ddf8b62107a6dfce5f119136ae0918e5e9b2336ec5254cdb88a2336a3c1c6850f0535b61cd819a9aaf2dec0968b309a7f056c74741a5806204940998b531412282c0568e351d2a0b6c1718bd907221014122824304120adc0d280ff1c05342e2018e3499ff03fc6484c4b80f2312c13d4cc18102334a633c1250266292c6f48a7c988704940998aed1bd22c725fcc6830d1a2f4c0408bf897ff11d46854905805624140f28d6297f3358c63386d4971315341e54b6b9886295a5a2c9690222292a57fc9b7163a04440968aec80bf017c6604107842e2daa02fc05f1bb6017c083802b027e084c10a8b4515fe083426f836916d707d401983031192067c0e08ccd0aea12342a583670aa211a46a68205015a09147324aff805611dc1b7868d0c921a0c5e9821504262bfc6d58e4d024a2e240bd8b36968b2bcc5ae84771c5e0dbc0258b6f13833bfc34149ab806201f46df807e907b0adc12b8279067214723c1c36f06da11d41da8d6c8c5b08a4015836903423aec091862c8deb050460c435588ae0e92083c10719810c0e14082850381041e02f8ddb00be0c0c083417b857e05646fb410786aa11dc26f83690922017c015836f0d1a19243418bd30426083441e8dab1c9a1f6c37a8123024a26ac08380770f0605ec6fb410780622d24083801300da01540298bd9168a033a083c03118ba041a4d5c9c11bd2279241ec35509be0da4248802b08ee0dbc3448bf504263d244d5883d028205545728ddf160526ae10989a91356017c018802b08ee0dbc341868f041a2dac08381e500ee3c84583853509b233c41248277040e00647a3410780622d24083807896d700540218cf11a362c1a083c10701fe01b415b81a3048633c410281e309b6127a5a4c245069a09c21aac02b08ee0dbc3418213027e0d5457849ad89b22ffa1aac68f072e012c68d8b650a6a13646c8430383ea3bf202fc05f198103a6074810a85af0dbc1b68475076a095204ec3b51b91017e16b805f060602740ff8daa813b0c0c16b802b08ee0dbc3468649013a017c7178efd03ca39347908a7e8607027416b821500be0c0c4ae8e211b56048c0928ef314890c0e16b820d013a137c1b48155034207946d58125013a017c7178de91e42293216bc21500be04fc529813f00be02747178a5b1dfa0794790428997ae14145d74255807a08a414a81551e1d07fe098813314d906b614483028307086474a409d830602746d5418589b23b6a04ec05f027e04c45fd809d14bd060e02f8f2e813b29440928133148637a4531405f89be00ac1b48bfd0d1a020404e805f1982083412380a7014a002c00a804300b2015c6728c6903ca09c40e08337184a15d479e405f813a2ff4346808108ee137c01583690922017c6d58cc1041a060c12380a504ee09d402c8d5683071f6c1cd87eb0306061403087cb0086099c052405f813a2ff434680810c921a2c16b86c308ee04fc0158369035a3804048824704aa0294009800b002a005c021835500be04ac69f8e6d1666360c1fe81fe80bf048c02f8b5c86ab0da410284c51ea2148c5fc4255848e0864052801500b2015c678820513ae2764262825517f20d542918276835b2ff4341868f027e08341098247014a00546f98cf116c902765fe868d01021924341847709be0da46d58cc10246083410a81ad013a384c09289ad008a31a40f28b48935b3cfc4d68ae7161a043e1fe8ef2813b027423b8bfd0d061a340408dab1982083410a81ad02462f4c34586c3027e137c04183691dca011463481e51ea638bc6888b6f098a0e4426d82d50732043c2d5809f0cea2cac0ac840d02362dac67f8c15085d3d4e5fe868d0102011463481e51982) (q (ReplayFast.packedGroup 6 0x28460238a09872a382a4fac1e917c527ce0b78d2a90fb009443e49e997fa274e6ac8df2936f16b45c64653893614940f484791c46194a3dbc04703d21edc68d497b9a36313427249058b66107a47fcddb00d123566548d3290fb14f41098d7090f7162425e4861805239aa42ccc051239210e2c488fa8fdb11e42e347cb8aa617323c4c21504262e1a365c2311a391a4e36486cb0d0a1a4c1b780011a351e0e4be897b056d1b761238d768cf70d9c1c78d528cc300cc181462d893617562c485291275171e4598861096622d22ddc1331c3916760928b548a93091c783445f9422284c15b441d86be117c0cd434593a6275415b42558d9e142a0d7c5bb0b8d06b610c8204832b1524615412f88ae2faa088ce6515ee04c4586410f877e02bc068410596d604cc0928a48813f21ec47f88f9096621f200cc09f020a0064015808d0c861a1c1b784751766244402f85d511921b72074c4a9175d00660828019013e244402f811101d204bc78640e9822200f4015808d0c8e19ec48883b500be03a40978a6f14b2043c6dd8a4b028602b46c18ee701ae0b442d581ac825f00f4015808d0c861a1c1b78475189e3d346b140e981d22442088c02b011a190c3438bb3189e338402f8b8b14ca10745b181111e7e2e62088c0450296117476c819507322e7a082c3690056027c082808d0c861a1c088836e820b0da402f810500322c3c57c81311b52399c01e8475013e00ac0468643189e3d3c51d4105835e085c015809f00be00645878105163a04dc04886430d0e0dbc23a81af147638bc0978b2304aa0d12082c1af00320412074c3b51dc9006604f859d0c5a19842ce822901d219842ce8229003119862ce809f0cc218b60fa862c8cc3017c04f859d045228ec015808d1222190c1da8c4f0d0e3c6c1b7459d813e00ac2ce8d990cc11ade201811e8cc3017c48885d50db90c6e18d80d48bab00ac04686d10c7d167604f805f0056366458241af813e017c015836914762c1473381e91af206ba2a6c53b0c790be60258c8c83ef1b44228863f0d0617520d2c8c91aaa1a42088c4751192399a07ec399190502f60f981ed056d027e088809f1b7e08341b481230f12041a04fc0fd022200f405e805f013e1adc0d281f71e190b5e1228eb083ef36a423a82f8834b00ac04586470d4a1adc1da820d01d2017c2a68a5914de38847178a83034a050c6c841a5885610bc223845b0b562a141a485890a52182204fc20d017a044407e80e900be043c04f81a1834204c409b8b7a83432db40998baa821f29640988a6e813f017c07e8f250246044405e820d005601140878131166238bc15f8b8102b20e6404f410f93ea043c5a3409f914e320c04f81e501ea1e0c32640e980be00ac07481a11b52022c35b84750c860ed46278ce71e19068614a803d00be00ac09181a1120a18d4342836f06da11d41da8f0e834329640998a7c81d30a5402f802b06d2055416b81a10d1a07940f986490102358c0458a59024a292c15f80e91d3d03f6088803d041a0da407e810303ea07dc663830300fe11d414c8da9091a048c2a58c4b031a35b207ec20d017a044400c805f034a03f435b8f0d0a9b36a423a803d05f33d345e440fd80be03f453e813714dd03f602f854d008a048c01e820d00be00ac1b4813706020be4177812b1412282c5a98e2f015a03f45e182e30732167423a836f0d0a2fe40ca853b186e0e6c3f0459d815a067c01e81c5039207b414c8d250ba60d4417088d48a9b2eac0968c1b168d069605e8111041a0064082c36902963bcc29d859c80330da40a483571d260a543c481a11e620c7c0f685a1034a00f41b4854d003202bc0e4856d091a172c1e5854b08c2368408280d28a9b033c06b856f0796172c2a684611b4204160828341032d06960a48357052a0c7c798805f00560b5c3468081120a25a422e819718d60cf40824111817a04440d2805f0cc22ecc23d820f0d0636a45b68bd31e4a04cc5a3817b1755198602f802b16c62e2c09887ca883b00ac6d641a580be02f40888661041a10745d9847b0d061a346d48bd30c921b440d28e391c9a2cc470b8e94834b048c10681a516f5107602f80bd005610743e5c08b0d6e18fc36886dc883b017c088841d16c519863308e8b08f629646338da88cc300ac5328b63008a335420ec133024a3c9c5cc4111817a083402f8111083a19843f6847b041e36a4091804b191a1f2a3f6c05f1e7e2e2a3e5cf4119e22ec2330c41d00be198410789f513e63cbc5d5466193d2279c7978b98883b017c20e86610246052c35b86dd87722e62330c05f083a2e2c79f805f083a29940228b8b00562e6422e8ed9173e0e640ca8ce10d0a022c2ea812b07fa2cf220ece8b041e29ba088c1110206116472f411186ae052405e820d00be00ac0888da9011611ec31f864314ca2f4c6278ce8822302f402f841d025a2d14096805f1d1627a40888b3c883b02f402f841d14fa3a2c5cc441d86ae05241b48491017a017c20e8a6508f6117479c8cad0fd61f2c54285911e85107602f802b1d160d5c76c845d173e31ac0cb83991d55095609d8aed07ea067c51d8255161e00f40e482c3077237fc3448bf5083a10642d585b1088e19845924345936e26d41a284611b420d7c36e4345961e2c7459285d10a522162097c05f163a0954587802b0a76) (ReplayFast.packedGroup 6 0x20ea2e1c5c305de20cc25c885a8b87236c25688708b6f24dc49a85e9122d114e25987a68667076c22941e3803a0e3c0f182630415078e00e80170666078c13381f08667077c1c7801d041507c62db88931262170c495403986660b0401c829b0a7e30942a081a3048638ac2a1828118360b1c08581f119f207440f1838f183a127a229c1e103a10d7609a82110b66221214cc41508261f920cac4150826242208bc82d10c60c04447403985820ccc0cf8217007206541218f1880730ccc60c82c70532045c06580c308a600e44c5857d0b061e3a14cc2c10666067c14c80c30fe20a0464e81d119f20d7208bc0c30fe2045c63947f193e2067c10b82431e321fc471549f185820ccc0ca8e2b018631e24e6c2150b660a4a4c5c9cd1306265c09a898a939b27344f8813113a127360998137139930660c8818b19bd1fc61598299050230641c685a9080a1fc40e8855d037e07842394cdf9836337c6968e2a99bf306c75c47f1871a0e440e881dd18411fa62c489228f230f5c378478d8f321e44207878c8f331e643f484110fe107460638cde836f07540e8400d80fe003467581b69c43008c71049438a5216244a14d219a421ac2711c3df083133161fa8cc50835381e22485ad083535161cb8e6f1af60f341c88d4499f70dec2e641f787ee07da243c4d304462d2c0cf84fb09fa121c2408cfb0b4232742ae8405072535262668253014e10ec28e4ca980960e5c6544ccf8492333a0e8c1d1003d15de020819f1a22085c78c84db1a3e31142ae85770391322629282d50bce12f2607c4d3040d222e23c8b5c91130d8c1c2488787ea021c50848778a8221da0f7c6a90d7a07ba20fc3b91cfa107a442cbf3110a1a241c48c88910b00b460746398aae150c1e545c3896222222dbc5b70b86221c255888a8b8712e425989288b6f12ec25784b5110908e611c8b6308f62dd211cc47708f22d7a0a8c1510471061e094865702b6000c0c386391b59154e1e083c9099d11fe23f8e1889df16dc27785c31df110fe0f48bc882d311640b48173014e0e8c21f855307a92ebe0118d49175d371601f8363070606d41ba857308fe0f046e24ce98a3a14640ef84a289e30fdc65b83c506c633a46e48d890ada167c27885cc85b7056416d4def88a20e726f5c4d31c0d23561fa812911a9154e2a983ff0a2a110221fc43f0886100428a4d9785460ac40854d538be2354a33dc3630cf52d2610c8b48986f02b46f54a73808230da079c05301e50ebe26c8a7281d703ac1d749fb827627ea65ec3911bdd2ec62d18392975718bc31d4ba5889639e25c5c15b16db112c1dc83f5197a1ab478486a6959302b46f580fe94df162476348ff9b2e2e9447f8a6f1bb600647538ac891ff011c02e8d97174a23fc00c8ac904422e2c1c28c8d1bae2ec247fcd9711fe11645b68bab02ba2b226cbcd9716da388c5378bab03622b225d5c0230a7a18d43198ce10d1e384c6f98bab176238e629a87d48f6f00943db4e239c9e2ec40da838308ce3bba710cdc11c25365e6cb879b1761365e0d88ac919ce29bc01184590746148c29d80091be616245f1849b13ea1a5c0f28b8b0c5e010469884bc9af7012c2ec8ca98a3a146411d84991af506de03f800d1b2e06dc0674001873232a431f8e110002000c677417182e20b8474e4b4398362d0a70ec0af1a3d386e2ab848e9c2f0e146a14e0b98023bc465a49c180962704694425d98b2136412e8015002e0e4c053811718f536fe29c80189b33008c7a54d9187060e7a6c5c6331af31a3c6f94d3b836a0e0c23387dc89e713cc6ec4a73843229ca006c00d1a75334610f8cd08327040c0a481929aef30bc0674861826e218268bceaf1a2e35b6292849b098e0e542864d55855e10f228ac5150686178a007c015001e01f26a9c5e70bde238a699cd25004234ae23c8aba9a4b11dc23d8abe87fb0ff40a1842a9a43192470842df880e0b7a68ec4030de933c601a8c6f06ea15cc66a445587ee1152674c4511df50ece2ae83c10765339e1c18eb499cb134c66ac4db091d331e0b78440998337fc64dc027008a33043464c7186c6326a603c52d07452e2623f8d88806f089c01b446f83b611bc25144e982b637da149c08f0c8e19143618bf503df3484274419d8b1a16542a182a3094103fe05682931712331c603803319f231c406580ff056e07bc0ce81c7003e15cc64e4c71815a2e246638c071b4632746384b898a7e2e22663c55b0a8e0f2a656c4890369329601e829503911fce70287f2886710cc1c94c99825a022a635c04502b633bc0018c8298cf0a14141821704052fb60188bec98a71a3c5d747d1895e12ec3d447c3850a0a0c6c54071828a05da035c07100d6007a3dfc28305021efc3e182ed0fa1313614282831c8d231617b82eb1189312e6278bf098870a141418e58864705541914c37850a0a0424481c898570a14141821d1c892ffe10b866183ea19825fcc03f003d0c8e2e48322828b05141fe8e36920b034416080d685bf02b416f8f02901f04d44824505901e141440e4bdb9c023c8c5cfc0011dfe1aea5c6c81b08ce125c0e24b6b824a2d3212ac2550d2d2d1e0118295007a011c5ed806103ca03d464c865e968b0dec0208cbf08ea120c27183f91c352c3e23a8e86961b134c6c44aff82de3a724fac02513e9284e1fa812919b1))) (q (ReplayFast.packedGroup 6 0xa6c136885f10ce17bc432429b942e0a9c2aa85e30a8e21cc14c85cd0432217c3028864853321cc44a85eb0bf617fc49241bb837616da137c281050e2fb2131c283050221ac176886e840f0a0c140886d05060a0417582f710d1077635a87f50f6a1fe413584b3023906ce1a487be832300cc78283830c4504763d687a909561e9a08bcd690b1216ac2db40c7865e036c318409f91be17ec48b403980721e6203ec05500f9024e14d87ac80e70d44401403980720a54039857500720c44182809304ce027a05cc4ed19a9027e6728206812700e403980b9062a0c442ba8093022e031c04f806d023a11ac2478ce509f9047618883050cf9027e1a68281013e0acc134409f813e309208bc07704de0e941608117023a09bc1d04117822e099c01c8311060a19041cd8452822f01cc2ba803906220c541608295022e098c0c881a9870612420c8c4fd070611a424941178126045c04fc581013d045e01c80b905020b040c88315062201cc2ba80cb052a0d340d98c25022e0ccc0d441b38b060d4a0d4c093013d062e7018ed4823b01dc1314093807202e4063857d06220c140498c2e823316d4567411786c60d9c0d9849480e7032c0394093869e06a2039c0c700720c441898093023a01cc1bc8295023213fc18a8117031607740c8829883bb2acc557847d1555062e160803906260c4427f807302320a5406383790126045c0c5817905020d341a9418b9336261c23e898e822f00e418a8313023a103c0c880c70622024c03983790172046418282c10216376c08b8ca103162abc54d83b9108a217408688d683171f9c1dc8aa1152204a40ad882482330b0408c8191021601cc01c831506260c4408e818b0232064421884ff060a02e414a8ddb022e32843c581330b76084c6ab418b8f7a1e1c20a87b0823b01cc3ed807305861f7c01c8315062201cc3d7818b007210c427f81dd023a0d3c5e241dd80e600e418887af00720c543f084e10bce047419c87e282330b0c01c83110cae00e41898315053204620c5c4e10fc104661618073086213fc01c8313062a1f643c587e102320cdc08e84e107c61fe208ec43109fe00e418883051416062a08cc31106260c1417381dd09c20b4c08e8119072238f2169cb53024a0d5c5bd41dd8ff21f143ce85f90abe1664169867705e501ce01c8311060a0b04039857d0ad630fc1a7818b818e062c61241a983ba30920c5c0b903b901ce01c83110582062c03982630cad01ce0c5803906220c4c18a80770f2e062c039806d035210c427f803906220c4c182835701720a5435b8ddb003206d43c68b91176e11e441a41a980720c44189809308620c144cb834d184a02e42e1418b8f1e10c427f803906220c4c18a82f108221e6403b807300da12e4049818b15b62b5c1ab84e115620a542278abd0352220a0c5c43109fe00e4182834d01720a543cf82131416062a3cfc9e503151e6601c82c106ae042a25cc039062613fc178807701720a541828ddb022e1adc18a84b90fd60f8e1f187e68f1b00642da42f180720c44160826300ee0e6c13a82f103e1104601c8313062a0a62207c411081d07763c681a303ba080a3cbc29907361ee43dd84bb0f451e3e1ac80388f1b068c33ece910411195e3d987bb07c61ec225cc8050f5a1fe425c84e103522cf2218c451086119060c88dae886300e41898315019610c22f4cd67087913fe01c8315062213fc1828267181d092e159824a8b6b2dac5b9429985321e3225cc7970f8e04343cf440f90aa21142078846865b0f8c37d42d3865a0b4a179c2f30b69104e43384b9116d06fe0df8840882317a42088413121d17a6483841512310a6609182990f31062e2e18c24822f062c08b45c38486068c748820a892f14ec1d14453801e080a1a9c10b04d31b4c4d5425b842e325a0f1cdbb0006195a01cc2c3007107160f881c517d2125a0d9c4fd1d12366a08bc33704d100e608b803906a606cc1368c96837f20a4259883e837717bc2fc893883670d4c08b81bb04ea06cc0df825b03c50d4e0f181bb04ce0bc414d84bb06a312cc3fe429b8fa21eaa0f1c1bb03c6099c178829b03e10bc619a858103be309214dc1e304ce06ec160828105361eb440182ef89621ffa14dc58104ae300a134c6b702ed078e01c811703c6325a131c1910215078e0dd81b3022e0b0414081bf04da1db40f885810666128c25284d5107906ee08b81f51b5e045c0dd826f03660b041408351179a3a5a0d9c1170072078c13182690366080a0f1c117007a34c408b41d180be23fa0dbc7df09721e9208bc2c10536150c29f80c316e23b746c08039050206dc61283530672045c10681d103c6333c25041e383c60bc446c884f125624b449782ef0bce0022178c4530ff1078e178800903c612b475941e38ffe12e444785e711210746160829b0a863b746c0826f03f6128c03b81d111ee23cc25788f483a319f43ee411785823b746c0811704de09a40fd80770c81045e06180b9066e0464160829b0a86031c5b88edd1b02128c1a881f104da024c2e3811703a214e447f847911162ae40928b3683a320e42558836836f0b0405c80c71dba360401c81e3036e0ccc0f8826d04ce32bc1608d811dba00e40f181a303a1045e2e184ab0972045a2e1c8c110720bcc44e430190be12e445742f18b860bc418088270972) (q (ReplayFast.packedGroup 6 0x45c03a8c2b13fd01d60378501022e01c42ac854709be125435a854f0a4a126c494406f822e01bc6218a0080df01c41d080710faa156c08b8547079606ec2ac82a909462ffc249806f0fa60472037c547053e01c42c985590552128c3ea8ddb0aaa0a141438019025e07c403a806f1d2213ec61484f8823b01c43ea899d132626144cc83b908f62fac266874d023906ee26f87d31bb600640dd411780e2335c14c87c303f607041b180710a8e0a7c2a7814507460e842c9811718ba010c103896b0936082c49d85290411082e2c4820988ae25ba103c547053e164c2a780710046081c1048a0c840f153c03882071c26275c24d84570baa276a104c49b17c61ffc25d87fc840f008c31f86430d1e313c6f98cd313ad07ee03887d4838301c43ea81b11326081c03883a303820e0c4a28547053e164c2ac82a909460a9c155828315fe116422b87831302042c4d080f9025216244118821101212c42958157101626641188a7303f5081e0e0811705560e0c1b182a91029045e1c182a9053e01041b981fb022d070603883a08377310c4ce41b3895e1be20c8c1231a8d051622c8071074504762198518822f01c42ac854705520a7c2c984a303e1027e01e81c080e3027c10685590aaa151c153829f050a0aac14182810a6a14e429d854f0bc630fc3e98145034e123c08e89990322045c101820904ca099c123839110f20c841cd85cb00e2110208ec09f0a7205142a38559034e123c14f853b187e0a9c2aa85350bc6153c10682850506084c50a820304ca099c43c839b1c0a047440084ad0ff5051629c809f041a0a141418145040e279a0a2c53b0a7215542a381b30b96027c10685390a7606cc1058117053e151c61f82a70aaa14d42f1828505560a0c140814504060994133824703760c7c4d4817713da27244df842702b638143d041b38a72027c1068285050606cc103c29b037715642a38285050207040e18041091906ce3e9809f041a0a14141828103220c84133820283230644109821513b906464c282111311045e1ab81ba813f0a7c2a3853b187e0a9c2aa85350bc6081c0c8853911fe28542a7809f1bb606cc08b85590936086c136826b0452123c4f3887903d20e6c43988910be2223210dc8a5117e22ec1cd85ef1159081e0c8809f1bb606cc08b82a9054e0a7c15582e7040e088429c89991be61a446708c3d1a0a0d12103c2e70322027c6ed81b3022e14d42ac82a9053e128429c820b03f6279c0f4849b040e218c447826d04c5082e2aa85470a7214ec2e641bb8aaa151c141828106420c7c0a785ca83230644130809f014a010c14f85470a7630fc135826d0a6a153c08b84c709be376c2918559072a126c0dd848f10f20e6c68d86970d9e142c24d820b08f2194c495858912dd082e4f685891d4106ee10b819189be15642a3828505060644247848d00820bca0c8c29f0a8e14ec61f809f0a6a153c6ed82a9050238fc0fd81bb03221fb44f641bb916a219425688ba8323027c6ed82a9053e0a0471f81fb054e155429a853b0bc6104c04f8ddb05520a7c1408e3f03f6151c29d8c3f0a6a153c2f7819110f20e6c1804191853e151c61f85c6813f045c29a85590aaa151c153829f032214e429d854f0bc630fc04f86611d46123c0da82f106061ad445988b7116a14242f8889904ce228205cc0190041027e0c885470a720a141418261013e086c1058217133202e400c81b513fd027e2a3853b0a72155404f82190b99027e10b81910a72151c2ac848f036a1ad408b853b0a6a0c0c135826d053e30fc15385550bc60aa404f839b0db5027e47381bb013d0c0e5ed8a0483bb1b3463a419183ba064402082850506085c179c3030537099410141918a72064414d82f180420b4e00c89988537064408b84c703ba14ec291828505060a6c608898d135e28140118c750732011431f8c6517a616bc05089ef04763b1214dc5390322257c00c894483bb14e40c8829903ba00840d989e7136a3a2c4cc41dd853e14d42a785470a7630fc29c8559091e077414cc03f06c60aa44814191836214d42ac85550a8e0aa4153829f0a9e06444af85390a76088424689ff0bc630fc50281fb13c21fb443c81e904da08bc1cd85cd053106462ac85470322069c249853905520a7c0c881a703f600b42a3853b187e0a9c2aa85350bc6153c08b847b10f2171c700839b04da08bc0d98a150b9a07a414c41918a72064411089e6836714e44b24191822e148c2638c110442255208bc5350a4615542a382a7053e14e429d85e3187e285c14d819103660b4c10b82a705560aa414f845f0ab2151c24789eb036a11e408b8a0085a70a9c15582a9053e117c2a785590a8e198424787ed13d506ce29a829b1bb614e42ac854704d607d4751848f133a06d400c8a0083230a6c14f8547054e0aac15485350a72117c2ac839b032209ac0fa848f13d611e445141918a6a14e429d839b0536285c14f8547187e153c2ac855510f2123c3308191045209b44eb89f70b9a06ca14dc5350a760a7c2a38c3f0a72153c2ac828505020a6c1cd82f110f2123c169848c85e30a1414182f0853714d44b5828505060a6c178c26504d6080a14dc535054e0aac154829f0a72117c1428281053607a44f58221133a017c50082d38082341a14dc5350a76285c14f8547187e0a9c2aa85e30a72) (ReplayFast.packedGroup 6 0x301c56f84770e9a0dac60086830ea61a3c1ee8e6e88270d9c570849f082d0d3608f83a306ce004400b8ef10206104c03c852d18822b8424d834c88270d9c1b1836515be305423b875d0eda0fa41ee8709055e1d5a095c11f076a104c1dc842302561082211c3b9029610860a38ada8827047c1b18161828e2b5208fc45902c20d8c209811f002e0e8c7078b1b06c62eec29c8535177e2f0468983f502762d4220bc49b0e9d104e22c80171c1e0cb66df83a2862b0cb476841618296047e1c680110036047c004816118a2117408180cf062a340a0b0c36300220d9400d81030b0904ae1c68ed6823f1b941c68363002e04ac09b8161082638dc08f8bbb141e27ec09f8e171789047e00d838d025604dc0b082e70826047c628845d0b4210ac2b78beb0b99104e1c7838d06ce0d8c5a889c716ae2714628845d08560f1c6b7801882c304dc095838d06c6005c0b08b51138e2d5c4e28c511c5a13bc09f8b5a80a7014c1ea43c387ee0d8c1e183bd066d10462a287ca820b0924082430d8036046c1868120881f0d1433885188817274c1b743f988023a621f1cadb155204a455b43a58946129423685e10a390b2e249822d09190656165819486f3067c10f8ebe86e716842e943718ace1232058c05301610cf62018cc681cf39ec34e40e381ce038c22240db81b60cac3184115822a0cf4103400d806200321a9c3f7085904e62c781390cba19e21a8cbb10a1d0d3e48c8c0112450d363b8875f07d21c2a1a2c51903be14721a0c48909f50cde6f18cc2866711bc2518367003d0c662268dde860b2edc23c8b9084b300d41ba421b849206b2082c4d918f606b45e585208157041405581d388b201a2055c105015618f20cac1d3043502ae29c8523007e0d8c091810504b2292409b8a45129e25340418a4b01560c14521829506320dd465a80d701a60e6c23a848b0906065405780eb103213ac2ae86bb0b3e0ccc491891307b2243218cc4591b860dc41cf4305820a11645258523020a096452483190b5a293c298830514990c6619b83c107920ed40148123020a09645248137148a292c055852306c6020c1a0847909d61aec360833317ea22ac20b891906320fbc2cf85cb033618346aa43419496148c23a8cc8866f00a4091810504b2292409b8a45149602ac291803f06ea32d41cd8475032a3322199c4490816293c78b8531149906562d68a4f0a622934233849b0329096612c8455148d09667168539027e292a082c12300ae04140988a450666291c4a7894d00be292c29c82310317390412c818a86670f1466d40ab929e25341068213148604fc6e182dd148e347c1e080aa8643129461681e10149095624d82551be50c7e1fc8dcc8637249449385fb11c90c5e2978e28831717240c542c5863603420e3c2bd058a071a189c4fd0b72171464e43118712138a130c26101490c2e05e8278854f131c1534305898e324a16cc31706c102ae14a803f1e76035c652865f015e02ac68f80bd069a0b6418f430382aa336a16ec4dd05ba3342179c0af007a055414a83bf01ad0a2e1ff839284b30e446db825880c7008c03141a58b6637fc1dc8e4a830b061431f4057834a2cc402b8b2905161f4c54d821300be2cb41c18a41055700a46b88eac8517015c59481a516620aac5208ddb15c6012c1798a9b04260a2c5968e4f036a2ccc23a8301898e14944bd428b834a2cc414582f385563a9c52042f1842631d2169c3c308410aae02b8b29034a2cc43298dd716650a9e2928c9285372f9469c428b80be2a6a127c04517e1015e02b8e2f1665016628e846d0945015e0d28b310a4a131c2808221153626f44dd83950936085c1278ae31bb6290402f8df31a322cb434886970476010435e86cf0c5e02940538057171a142c02c853b05162cd45958c8908ea0a3c6e8424f842e126c0d28b310a4a14041108a9b010626f44dd809b009600645968041171a0a2c595829b033e00bc68d8d1714121a6411d83ef010215dc1538a4100462ebc5f1824f024607941de830b18ad0a9e1c185711d7e33e214dc1a504422a6c04d8019165a085c025849b1a362294348838319c231d4520428b86c6088454d81a516620b9c10a88b90a762cd42d788bd0ba2167c67d41d983b20a1636f8df2838b1b741238c8e834b071452081a516520a2c4fa8b32838b06945948d4305162ccc6ed838315c60be459641a585162ccc1108a9b038a29046ed8cad15c62cb401581a51d5d07160e28bd115c507161108a9b004608b41458b330a7207643278c4f1ac607941428b2d1b8e010424481c4850b2a6c0ec864d0d0a008c14d836f050a11d472a41c58586071214dc9bd1376121a145c299053629047278be117d62cb454d828b08a22cba14cc53905310a6e7178b2903d20094266853900c62b8c14ccd4917d5018e0238dfb00c50a2e571853507721b84143c1850d050a1654d8d29165d0a06015812d07ea1ab213ec1e916c509ae2448dc2849f048c1068089168e2a7a02bc0a500ae09d412780bc841709f4195866d0415098e1a08d4084370d04780420b8ac60bdc14542098ad20b3a078c0f11cb900e60708038840f0c3c33341fb81a2035414a8156837716ac6ad411d88460f2a03ac11700de01c47a8406f80ea01bc6ed81170ab2151c5ff849318563a9c16986b500e214943fb407597fe))))) (q (q (q (ReplayFast.packedGroup 6 0x14542a082cd0219033e06d80cf0512037c08d811f07360b2c3a384370a2a15042cb85a5059e0b3438c873b0e7e1c0439e872b0e820aec0e7856101ba15ec1d4827f064e118a08fc11b00d217f41b3811f0ed6145c3b78c090499046e03485fd0ace0b3c08d811f0ea21c3421b82da81b70a2403480db027210ec08f839b0e8d04e603485ff0271036e14480690bfe036c09cc2c508263024086c10d0eba046e08d821a821b1c6c12f84ad0ebd037e1b183650ad2043418683ca81b70f8c14480690bfa0d9c1b2811f0e4a1c5421b83290eb215ec06f81390ed62c4c2b38721059e309c15d81cd0e1a1cb40bf827f05d6036c33f413980d217f46048721185e0aec0e687270356082a08dc4f506e104361b18365084a0c4a067c0690bf6004400d812305fa082413082af023605f4067870f1b46034414b81810e5e0c9c20b836306ca043409c8409079505f6091806904120984157811b05fa17ec21d871702fa105419580cb0e520ae4146866f0d020d2a20ac17d05fa048c008801b01ae1d4c14b84150e5e0c9c08681388413048c008801b0846082461780d68847048c008801b1aed105e21d8716869b0d34444441388261dd43038764882717f42ff8760852f0d9c1b28bcb052e309a08dc38d003610ec08d42af855e17ec2f8877c881715fc2cd807119390dc61b3836306e10f8e1cd86ec86c303fc39b85f90e660e6c3984289851201a2189c56907950c36034838d0022006c389842f0bf61c441048d7685b70f6c3ac425f86ce097a165c3670a26129a162c2c50efa17d43b242c58bfe17ac3b3426184c21de43028764823b15bc08e42af8ef617ac3bc421b9626086a144c5fb0df509862fd85ff0ec5097e288849e849b12a42568720843f15fc2cd8c9c84370d9c1b1801d002238cc2b3849282c31cc43a185fb0e8903fe07f87750ee617ec39a411f823e17cc2fe877c823f1ddc2f5877481ff03fc39c85f70e6d03fe30185fd0ef1028e03486fb0bee1bf2034c363014601a45df8a07140a03fc08f8539090e19ea08fc36300d2028c5df8a07140a14e418940a380d2108c0518adf0a72047c21180a3145a009c0348adf1346268407f838f06ca13ec27e867b08ea3a642cd840f08162b82051c069014614d429c8dbf064205845e340a380d20d9c00b821b0032029405186f918b20e8c2538bc70876109a10dc075043e011c01580ff071e13ec33d847506de1a0c3478d1b082e086a10fc069023e03fc4b88a850a7219ec10dc313090d01a6034805f043e0d8c03480ff071e0d9c00e8215042600245cb865f04363104209406988460d8c56a847706c6108c56a811f145a009c1b7868d01020d8c2118ad5023e28b401380690a7a2ada10fc0ff0dd1047e08f83670dda0e6c1a686f90df612ec25786e718821bda08fc11f069a06be1b286fb07d20f7437182af0de1047e00e8011002e006c76840ff843e108c0d78adb00d22adc08f83b90dde03fc51680271de903fe10f8423035e2b6c0348ab7023e0ee4126838d06c6097c37283e3058a30dc0ac80ff158600b41b6868317a637dc1308a9884bf048c0a08aa916da2e2c0ac8c7d153106be12681550846087c126836706ca268c4d081af071a0c9210fc21f023e083448883b504be083408f8e630c86313c015824d0022006c144426182de0b1210fc261023e0934112821f164a2fec584426184c2083408f8e630c7e2f4c015824d1b7637dc0ac82c5044a087c5ad8bfb16810b161c6830c84c301a4106811f1cc6190c34382611cc22e0a144c04700c203d41624261844a093212fc24d0462047c6ed805f1509047e1b1824d08462b5408f8b1b041a08a46ed8b97055629ea08fc24d023e09820b1c6df09d1047e1b1842315aa281c0348b79140a04cc092825f17762d4464e811f078e058a130c36300960e5c2118ad500d22de4126838d0036087c5cb80291b762f5416d8b5084bf0d8c2118ad500d22de41c78123024a328c5a8424d86ce0984126828904be129c1654289849a0a24130852300d2005c052836108a6104c10e801888270d8c209436191120d82165c36706c610b438f84b709761da4165877086c3098429183a0849b09842918069071e0d9c22f824d0a36310425182a3055a0d8413c424d8a460d9c008801704be09341d084a30862301403c888888bf0984291838f0932146c12f8261085b0d9c1b184af096212a439182cb0e390a26130852300d20e3c144834d085a114c28d843104be12bc258872288a70d9c00880171882128c03c82ad03be0b1c13c44318a460e3c28d877104be12ec38f442d88460d8c56a820d15c22f6c10e8ade8513108c130852306ce005c5168289153202940518c590746129c21d842715c10a2613082890c6610b2144c52308460e3c5e9868f1db60a24570442d884601a455b83631ce62b52165c567059510ae6c68c3c84c3098437c820d06ce0d8c29a849f0dee10ac24d8bc0885714d429c84231b7e2b7c5ed8ae084c3098437c44278dee140c37f4261802e0982211c01117bd10860128c82882f0e3c20b4313871e08c4189441792162862209cbc102c3126c37b406988b201a2095c4c708ee33d208fc36706c60d945028a07035d01a608f836300d1047e22c811f06c605840a3812a869b004400b8ec2825704ac08f8017069a1d2c7078a990826) (ReplayFast.packedGroup 6 0x109e2c48ab687a708541e944259ac212242a944239c5e2c021f3c29507cd0f4e630838907a5105e6028df8882b30146178c09180236f2209c58908f224c2174c6270c562f2c16182e8827b059409e81968817356475743ff9a02023a1fcc52519f90fa623c80c086a301041a843d3826e2fdc0d743c78a8a386a0c6c0f901c901f6338818d00f90abe1e383bf055d0d2e08b822d06f612241a584ce86df0504424418b8462062a191c4d3044613f2067c3f7019d09561ca825483170c8c0c542fb86de39b2141c28305f5070e60081c284970aa412543b18a66176a059c3ff016507ee01e81fa874b3c7464f418b82aa062a1c7c2ad0749092e158824a8637319c2bb40b381660f4a17fc5430aa2173a17dc5a90762157217ac3ff07f1070e6178c0903850bb63e48e050fe6181440342e985d2234c46582ed11d9002617a8008836f06dc3ed42f58636354c49185eb11c1002617a800885d3231446882e911b90bde1c782f70976214217bc857096e214a17ac2f705f6233c17a88e285f70bfc17d88c685ef226c45882f7113d0f9e056803d1592035a1f2c64b01410ea62d883a887af0f5c15b43e380620d8a1eeccf906c50f6e09b812d15cd073e23d81ce87b30fd40968e5087af00c467f43cb825a33121decbd31afd0eee0148dba876f326470880568753112420d439382662e92177cde704b901ce03984bb05dd0e3e417882b096a20c21c6c7cd10050b7e60d8b5884ef02b408b804104520a5416f8f1f090638c20cdc12d015506560cb819b032a09da1b8c1f518c50b7e16f8d231b9d0dbe099813117590d9e09b812d16850d9625e846503950d8e056801e86c303ac1f34351833e0b746e18e1d003d0d362ef8ca886970ef46b0430d89a20c321a3c3bb076e1aca199c11d0665072e2c5858703950d162398d2286330c64532433994ce376c583433798362ce2195c47502190ca65818ddb14c50c9e729815908850c7e60d8a9c863b2e1c71a8b388633376c582431594c211e453b431389b237ea188c3ef04b90b6e23b82da861b100412e42fd8b660022079c26301e203ca175c1f51dfa041a16dc3b906d50b2e2d98311059507be10885b3026a07ba167c3ef1c6904860758120859b079479642cb8b663202164c3b5101d0b162f48440816304d418c4011802202c215dc0111ae50ae60088336855f004418f429f80220d42131c01104c500e6008803881e30044078406b802201aa070c01101c10a760088db4852f004421940c980220322146c011190d0a2e0088da6851300442cf427f8022389a137c0111bc509860088be684bf00445f7425d80220e4a05bc011016d007e008801e84b304b402b424d823a128a10fc4790601037626c80dc8437316400a8cb904b9082e1098211155908260088c8b1b4e2f2a0f3c581174107861fb8e148367008c0138aae835f04dc67641ab802202b45fc418d83ae19c20c0cd3718dd05fe025839719de000c6dd411d8022076c0f0801e80ef049403b40cf802211441c98cb318e632f203bcd6509d101a60098bd919f100760f3829c80370f0c66d4017840a30846c940118dda00441cd801a8023005c034801100ee1bac37c801d0c061bec2b2821f053e182a00ec01700d2004437586f90be61bfa00bc01d002e006c03b861b0365007600d80770c2e1bea00bc01b00ee183c30d80170ded006e1d1801b00d201dc30a817e8037004400e86eb00361bca00ec0770aca0072051c31d09ed007637980110dd601dc30385f50df2102c37f401b8c0a1bea008c0770022187430f83a2802301dc03a80110ade087c37f81810de601dc1b18365023a004600886ee802f0d9c0d5849e802301dc1b3801d00220d9400b801b014601a4067857f0b36063476881af0df201d4300855d0aca1bea0d7c0770b3615fc1b3836500e215742b281ae831b01dc06784370de2166c2bf836706ca01d42ae856507b21bea067c0a300d201dc37f818d0df217b4067418d814606041f186f2830301a403b85ef019f0b2437d40a380ee007400880170036187c30c831480ef033c03b8011002e082403c81811da6082c0518621031a086c3c8871b095a1d7210dc0770022005c104807901463b2437740a381461bea105c181019e1bdc1b38531093d028e05180770412007400d8011002e3b4403c8ed307ba1bc2104c8890dd9073e0158dd4831b159c0088017031906ae1c78011002e006c1a283330a31063640c807880ef01dc0c0c3a301471bf422b80a280ef1bf40518457014601dc0c68181039d06360d5887504121c140c68702841308240c683df0e9508263aa83e50e9106ae10481ab0eaa0fa43ad42098e0e1c3c1ee8704839f0e341b283d501de110203bc077073d06ae1f083df0ec506361ed83d70e0d0606309817f803a004400b801b035e3b4203bc077111105f656285b3159d058655885b3155904e61c88c54823f09bc0c6411b86ca0a2a086c02b06dd03fe1c1825881bf0ce430840a38b56028a06ec3971af5036e0948b8a819f1bf4051c069019e028c00e8011002e006c37d85f91da1028e376839b014601a42fb86f88147033c0518772819f303406d80cf069a1cc206dc06906c2033e03480cf0bd61bf2067c069068e033c0b080cf00d209841a3839b01fd033e067834d0e89033e03485ff0512036c06782c50826)) (q (ReplayFast.packedGroup 6 0x1af423c852504a10e2e673863d1d6a14ec70581670b1211243e6416782ce2b7a090ce490242110218fc291157e344c1fa831e86f70e6404283f5025a32645d7863f17a619d428386d486bf0b5462586be866b0e640428df51d5d087e29485891a95053e0a78e43043d0c5675786910d0a3cf4086421f8812009c10f8335062a3a2c1538b74866b27d45b184c70a4a3abc24d8d130d222ebc1f786bd0715087e2048027043e08e418a8409004e041e00c810716e90c5600c8b5e843f32dc609847514a2041c52c414f88ba052c204802707321154148814f062a0cd47798023003239c410f8020866b008c00c8e7117263384046878906ae065e72f819701ea056419a4315829e11541af801914ee0c54083c213020d053e22e814b0206047c20e857f029d0d7e22e835f1b7e38b21afca6113c6047a19ac02319050abe6178ef101a5095610980e4843f338417842058096084c10f41f1842a02420b1c153009904560b18eae80cf056c641404d809a2a4c1858067004e353c1cc8265159e0454513804507ca31fa08ac22d0a72140401981f506be04bc5c68475082a07c2033c04d15ae019c0268ad71526009c5678115055e289a08ac2eb0615019e026802715260c2c2928115144e03e402084c70732265c2808eaf1a2e095410b819f0d3208ec2eb8b8d01021954102831b00ce1b641c883c102b221fc1ba8441039a0e6c0394115870606d41cf847508ae0452185c04d157a0cd4185425f8806097a19ac04d1526009c19a8acf08f60d7e0978adb0a520d7a19ac33506c30e0c6a1430b809a2a4c0138abd06160cd6513833181f21eda185cabd15ae0c2c23c852513222654087801d0b122b3c56d838306a90c2e55e8ad708f2149429d811586be2b6a026c04d1c860452161c44f07d9027623b86bd0d0a027416a4115822a3a120e6c2c3102e315a08ac1cd070a045c08a42bd81c2042a08ac1cd070a037e28080c388a20fdc639804106f6085c0cf82b90786006c059887f1b92037c1228243017a016c62b801f0586030c1b040df84de11441fb8c7304b604541878c8519e6177406f853b061509ee26d842e813b0dac2d5809c839b390c60981f500660fdc0db403980de07d40198217033e10bc62b827b04ea152c15e8039066a32420dbc217036d0136013804d1c8607345468a950ca6286a192ca2115762afc157cc9b17f9073622881cd070a0e74291853b055e288455d89e9157d048619f8120855f012c1574065804a0192157c2af004a0b3636886331b590abe5148a2d1a3611e4192420b8a4a28a20e6c45103820fdc6398cb3078610a2027c3c301fd01361058a8d12ee25cc6098a91003a390c54a401d88f600b424d8395098e1494247804f1ada323435c850b0cd60cc40e6804d0039082e7218c1300de082c157821905990abe0258c8d02aa261c1fb8451060632cc157420b98261f54742853b0a46082c5688adf1a4a0d7e75783258b121a5c3178cf684170e6c29d85230a02131c1748d2507ee09bc12e8139079a39bc348868517e6082c55c42e9891a2b52166c2e915a211e424d8eaf0a4a345c34b848d047618bc56a84bf0a760b32174cc131575082e1fb84510faa2ed4137825d0a4604e41e68e6f0d221af4272849509c504ee0cf8217199a04ac122824307ad04ae0cf821708d9043e67b8d151d5d041e0258300804f043c0138ab11d4e295c4fa822116c1009e0878107028e2a4c5138501093637cc4fa8699157a195401e8bd70476353c56b8217004e36845c68adb1c1616243ff4107828e043c28089971526126c75786910d0a34ec567829100d22b5c0838bf31579043e0878153151604ac09d8a1e836f32cc217413b9d5e27d434c8aab0caa37dc5eb81591a9e2acc263852504aa11442eb8c848257304c5578a8b0a023abc34c86551bee2f5c0ac823b08a2390c6428bb508c604aa087c075021e1404716853b08aa0e147778467103606740db4027828e2b3c01389930a4a11dc5fe8e010d16083436182d50b563cdc56385af15b614ec1af8461032a04ec174412b82a62aac23d802d0732021455984c70a4a2fcc095868b0d06082c361867502aa0b541f785ab06490efe0a580cf99b60efc0674495842216bc5614241976a13c208fc14b023d01962c48064821f052c0818031021e033a027c48f1ada0e54292849b098e142c1988c8d0096013c120448f88ee1a4a032c1e908f201945d584c282cf28b43298ac2829f11441fb8eb7087a059c62483d5029e10446e4448d95223abc24d85890d2e18bc25e8475119234aa08fc11f1a0506561af8e0d0c5206521f3c9c300d10ec604d8018871f2fcc1b583b9157909460be8ac5042213aa0c9c251071e0ec20b5c14107cd01a6037803106ae064c0a4810302d601a476f418998660622244c6a50c1111f601f8d5086cf0d9c5d14473824a02aa082ce57020911b678c825b1c5609c20e8c1d11445118e19f825a829f053c4fe445f82b619446f044539c5e2af2217cdb9159a315a214c4291bb232da1fecc7307850e2e09183c5196e2c3c2174327878a0ff2003c3f50106131c1c5865b1e2a1b24348849b14120df42858007079a175c19344379c5e2882219c47f161910c62698f20868303e455942e3815a00fc1718d231209099610e84d300821224611834104ca36e2216cf0b09c5) (q (ReplayFast.packedGroup 6 0x58c07081ed00b503f6004800d01c6026c026844b01f2010402e80cd01fa14940b18d9701db067c076836282fb017404d8161880602b40208501042e067c16b83a506c6039e07382b50566016a073ccb304de085c0b280410572348c059805b017a365c1218c5702c6039c06882730a0a115c0c740fd8012026c0268041081203342808157153e085c24d8b8d0f29038e004809b009a131c066898301c609dc02b83f50669038e066809b009a10240b08009019a260c0e080410a023abc10b8691171a09bc35e819508ea0b52065c6510db10026006800913ea2afa004c00d00120e6404d804d020603e422581bf1a16032a004c09b009a00340818cc10812011402e8009064a34ac0be835e801300340e081f9013601341cc810301f2112c0df80cd0196026c02684090ba2382c01f805d0a02100c12e800901c6009407e81591d3a0cfc100844501e231241ea83c7197d038e2808ab90a4a16cc24d83a512790026201825d01ce0a846cb82c7053e038c02d810b03560a94160847105c607f423e839b001107e629d809b009a040c22584570a02149424d83a5123506fe094845e82c71e14073c77f07361e02065ca9d0ca62a92006c0cb01ce07e40b1800d0136088402680db143a14e422582211b0a08d42188475037e288a073c0cb044207e41cc809b009a058c225800d077228a426388d5143a021410580e708ee0b6c34586890d862fd44db82cb09c628b4511840d0a76115c1b741f98136032c110804d02c6112c00680cd03f214e40fa840900ea232409d8efd086211d44c585ab083d07e6065800d06d20baa0b1c0cb044201d406689830276287a065c7d3001a026c081830b0196036c17c8162837f16ac09a841e82c7097c54e40cb9a4a026c18583b908160daa006c00d0442032c5128075131e04ee0fa803d042e067c77e813b05ae33341ee40f3845a1092065c09b001a0884026809704ca28a4105819f042e033450f844b128e070401e8501171a3abc68b8d130d2208ec1fa86a90d7a3c6450e819504ee11d41658a22812f00f40fa80ff070601fc00780cb1a0d00363e98163001a28943e9898f00ea2aec04d810301e614e410e8d85086215b47578d3d09261a4416885570cb20ae404b8403154103ce3e98ad10a4a102404d82511a2e0ba410c835904763652006c7d3001a28843e98947038203cc51484d317123612079c4790096345c689830104760fd41068211143a3a54511400d870600fc0da80ff0382003401783611a6900be2a5846b00223424134400d81fe0e0c0da87d306c215cc672803f00fa070443b8d350a9611ac0068219045e00bc0d681a303f203cc369400d881203340ab8a9f1a9a003476480bb00d606fa117cb491355058e04d804d02c63a9c0d88a74829b37fc1de8682813305341178098846f008c73841cb88ba047a0bcc4d304de09840e540cd813605e40a380cc83ab00cc20a41d3980a0aba0e5c2231bd505962a381648347068c6d241c98546092a0ccc5790395002631280088203067c1ab82dd005e178c17640cd819a04040e940e7877211dc073410180ea0334081850103ea0a4422c8033042e067c01c88c9085e14ec2a5855108d2043c0808d4c832b0d1443f40078a4a001a0c1c3f707f90336066810282cf0a242e541658a7e15142a083c91889053e7788c0110fd03b6070805a819b053c28080bf817e122c0cf821704ca010422c863d08aa306c137853b0b963cdc6a6813901d603c400f805b03aa090c09540bf833e085c0208db910fe07240f683c1017e032c066801f00b60ad40768d9f063504061b8837906ae08a40fa819f046e098c0804109898e149410a8896820307d412182451e660424080835b03320e6c74d414f870607d4311412188c214ec0ca410f82ca100c09041078306294a081c14f0206059c1678337020e04bc17c8b790a52162479e810e820f08e4083433796c227045af42cf82ce040c0a78337059e0d541b3853900ea3abc348869919c20204430824f14a6254c118843286cf3abc34886990d7a02041278a5904260fa21aac9f514ad0b3e19b8b6114a20b3c01189c913960dec02b8d8509a60bba167cb61066e29445b1802307f22d741bd8d13059e015a19bc337036a11d41c18361073e0e8422b85231d5e043c34885890d7a2e0c10980c0866f06d423a8383073e0e8422b8523021e16245b34167820601345558167155e0ee4016833682cf2aac0b389f5143d081629d835482cf0e0c0da839f074211d422b8523084e043a081c14f0206059c102433788160db2102c29107ae081400c82910c7a00a460d8523004233f4263821308f2030470486c50c920244096836707ce066a102c0191726081419b43ed8b5a104c23c8ee112650f5e1eb82a707c300645db43d7973204fc5c841678206053c0b3438b98be26da0b3c16719ce0e2a1cec485079232d21c5cc1b0522116431e853b1c160e2c0148eaf09361a4434b869919c218bc040824f03360244109821f15090e2e7658a691682008c1bd431f893623bc47d83e1102108161fa8d1282cf339c148863d0a76382c0b3850117322e74689858909360fbc3ff8cb3093d059e4fa820514f9040e0a78291009a0e2c081804d08b212441c28f351b3a059c699844911e1040e0268103063e116472f825180963abc646869115a2) (ReplayFast.packedGroup 6 0x9e40368662804f002401782eb001f0e0c0fa807f001e009a017c009000200bc5ca8e250c7e2f4c050817b177102865ca844b0266124423c8793139a05045d3402f80de0e0c0da8031005e0602004c0a11c5e000405c8a0314f238840048bb88173000407180b5017225b40048a7e817302d400080f901ca08545d689f9001102d6000844b026638845388215139a3b0423a864510fe2fd416440a18516000405081170172005c05a40b98002112c0998e2114ce084c23c83ff139a056468e8a70816b29fc43e8b9a81432e5443e8a7880d738945338e131735012e1bf86950d460faa024c2f119c6093a020c0f904a900ce18684d3074a046c5c48f12802f050c067400d8a4a1ff2004cd8302860b92000c001006601ac00680170012026c0208e43003101061c282171bde14ec53d81c30f81003600b8117000200cc280809b000b0994061400180d60004019800514fa010400b400580120034019801700d600140008dd314ee01064668c228003026c004800d0066005c035800509be131c292801914ea00046308a471d9a29aa002c01700d600cc0068265009629f4002811514950016004800d0896005c132806b0066259c4b18969033e085c0208117034e03341cc850101360b5c5c680a11d5e126c11d823d047e1a4434c826f0806344418d8ce10caa32cc26283a70a8a02d470880491bee0cd400f800507e6039c0ca83b3078203ec0638475039a03c4339866908ca02f40f58199068e2202025c01700d600cc004800d01120334263804b0a4a000463080b9148a253c05dc2dd033e010408b8efd1b860d440f9848300260af469181fa8173005c0208501042e045c5c6800900d6012c263800d0a4a3184225819f00660334042809b1a1606ac4ac895b12ba010c0508a091d5e126c11e823f07e60fc4348869704de0584670862f032a03dc7088475000a0d92049c155019d01ee0448133023101ce2018052802f005c035c00d0012008c6c58dac8067017401980168097005c0cf821709be010408b8033001a021404d850100d605940398961009604540508a09149208ec1f782d7015a344478c80bd09b603c41d9406b89be005c02080330012003404d85011b7211d477e807303fe29b410a806a80e7045c061406b811e00e633280c08067025c0358009013614040198217171a085c4648033039a07d401c853900e6024a01cc0b9007101ae04b84df05d5014e6c282bb0861005e03580530a72134c10e8d85086215b4466801680d702ec004805306c2045c2698d8500d600a403d40bb9c86014a03dc11700120034757869119c238444b08b8880d7255c5c440538012026c00c805301a601bc04d800900320034035807b172603641f0407b8136002400c800d054e14946898b91022a0fbc22583d3063901ae004800d013600643ea8021054e045406781431671014e004800d00a6045475786910d32338432a8df702b201ac15f807b14ca29f40148e1080f700240068eaf0d3219546fb8159057e0a9c2928d1314c60fbc22583d31c6a297a035ca43054e292a029c03f0a0206d407f8383078e119c69a846b00a6009e07f80bb1d9201ac013405380fe01ec40b8053063d03660148eaf1e8a3842069ca61054e29da013c3830f4a396c69d400d8012009c044809b020607640138009008a0174044809b020600f400680cd073200645ba84c70a4a067c06c81e503e631a45e482bd0c6a18cc0918ce117a631d436a821504762da468882951b86136c60a80d281b300f477e8db916d211d410a8e08804f026c06680090112040c0068027062a01d44e7813b14a9028606c8eae804f003400480890136040c066801916ea295401981f51a2e08ec688821704f5003600480890136040c13280270012022404d8103001a033401180a109362f8c5d781e51dfa0682050c023073202145088df309362f8c1f78699175e079432a81231dfa1b646ee8126804f0024044809b0206003402e807501bd003600480890136040c03a80cd001a32b4116853912a61092006c0cd004e29640068009019a345c7578d1304761a441fa86bd00ae042408340278012022404d80970205003600480890136040c066800d195a35ac52b400d8012022404d8103019a00344a98a5914ae32dc23a804b1a2e0c0411d821506360bcc529400d8012022404d810300ea033460989d1027500263e9800901c2003404d804d004e33041cc80ed157601146a78285014103f620284071d323862076c9f500190386070823300110386004826500120e6400680270a720704269821d1b0a068c0708025008a01746ae823b07ca36b2070c9871711009e3e980e10136009c004800d008a03341cc8aaf029a040a070c0090466002404d8265020500263e9800d019a0e6404d804d001203841a08ab3133626642258cc1037e2b44552827702f90386006809b009a03f466080e1073203e422581bf15420334004805d0a4a058c6cb803d013603b207ec0e10012033404d804d0732021455784c7001a37fc341867507ea015c34680810d1e06cc71d810b01ea3a7c07e8aac82171b5c00640fd815a37fc3418bd307be06940918ded18ed0386004800d00ba033407e80e101c709dc74f82b5054a042a070c00d00ba002407e80e30732026c02680f9089606fc0e0804112fa14940cf83511dfa)))) (q (q (ReplayFast.packedGroup 6 0x18a012c009000a023c01280491c5e2d8429a89ad00ce12645ae8137175d00960478009002e32ac1f784d9010a25fc1cb8e2f155600940f484791d5a229c31a863b0c661a6c3178bd30d1e3b6c26484cb17ae38ec1c08523065e0f3c1e8849d0332130a047c009011613640028a57143e38bc528821308f23894323863f0d863b6c291853109d616b452e408b9c9e005a036ce0700ad005e03f806d00122dd47178b5f0a6a00145b984910f9e005a036c06d00ff14b4124821d135a11bc776406d853601fc004809b0a6a38bc0368019135a2aac50f849918da14ac3e78ab680ff3a9c004809b0a6a38bc00c89ad15562acc24c8bf318a61a0a00bc01716f101de07e82ba80db2acc00c8b74809f16b429584e2808316b42958e7e8023174422487e8800b054c0048e390002004452d804113ae026c36886331d5a00145b240418002002471c8ab503ee2dda008c001001238e44eb89d90022013c5bb40118002002471c81f715690026004807f046601b4008808f00ee0104050817f011502860008b551c422932020c001154e28ac0208ad8811f01fc1b0800880ff1f4c03f404181f2010203fc06d0022000403b807f169e2b4c0bf8bb880ff0004035807f00561b1c6dd8b5480ff000455380db15b100460048c070012023c3e780a10a5a133403f801109f102860048c07001202841128be88143002429684cd0021023e3eb800881170004045407f85fe0a5c67440779c860022036c25f001101ae035812902662a9a035c59d15b10196227844b150101061cb8c6a801f0e1474240098fa6019400780090002026c4ce804115a6304c51586d10c663ab40618ac08083000456e8451176a2b8423b844f0b120102032ce39001d012e1fb84510a6a0f1465b8327060637242b68c390096078421e85df19e5012e077817707aa064c208400f801e0024000804b00ca01ac7538ad880d71f4c56b8e2f08ee14d4143838e80cf092426c81ad08de26b2032c009001e012c7538009001e000403280db154e2b741dc844b05b61a245fa880f1a162b2a032c00f001201d4025806501b62a944cd85350772112c3e78adf0b12019c47f813501620d242d886af0d4e107c352868f01d21822033c403015a00c41b4814102d61bd40e98c3717b21244692816d19f2245c12b83331b61019629a828705b5012e02587d300022b5c56c8a27008a31fc31a868517e6114a025c7d319820004515844b01b6287421b8a2906ba0ebc0e8402f8a560192007c009001e00bc0008ea715b2393c567402f801e0024000802f1d4e2b447278adc805f003c004802e80831fbc60087ea805f3a9c000802f15a614d43e78ad50b5a14ac2c4804103ea07544a085d10512172c2b68eba80832aec248801715a900be0008e4f036a0e0c1d0853b18022b84013c5ad0b1224041448c3a801f0024007802715ae06c45db40278fa6003c0048a2901f2000456e844b030e0a2c552400f8fa6003a00bc52b07d9003e007800900022b4c7178a2500022b4c29a8abb004a005a007c1b1004e002451380f9001e38bc5138abd004a0a2c1cb80671545009e3e98009001e009c29a80dd0a6a28b42d6802f02ca053c2958589006b059c4a0402f945a16b429a8a21005e382c295858907da277c4a0402f89ae0d32013c009001e14d471780f9008a112c1cb81bf05162a741898bf0801f00040d88ad9000228ac07c899f0896003c1cb81bf154e100c37a827702b21084560400f807e000451580f9008a267c22581c101362b2c09a85b3001e2b040b28397037e032c553815904c23a742d3820106e60d8c05682610806059465884db02e20f0405983b3017a016c1e68d970096058c25d880c802f0c4c29e400f88f22fc40f786348013026c00c8009001e005c71c800118262ef200bc00f001238e40008a8300460b32007c009001e009c00b8e4f02fe2eda013c00f02b600240bf8a7d072e3662007c009001e005c29a8e4f176e38bc5c98029030a384200bc001177a2f0c1c1844b0fb2115c5378bc6801f002400b80090516003a00bca4b1c422d4a007c001150638845e140098762003c00b80090a6a1f54717817f07762e42004c017001e002471785350faa2ce4109807b169a112c24884790fd60a4c22b85ad16a1005e0078e4f001e31c400780171c5e04940bf806b0776298a00bc00f001238bc00b8a4900822cea00bc535089604cc7108a430426389423c82930c7e16b43478017149d004614b840e801f0024000800f169e00040368a791b7600a41758b94801f009c0078027182603fc1da8383036a00d40008cf1030211ac017839f0742111c00880f51bd201fa008c15b024a078c0088213173500be0008b3f16aa084c1888392804f009c08b8001013600bc10980c314ce01b459f402f8002063403b8a4c804f0004013802f01172d5453f806d824a01ae0118dc1011500be0448001016a00bc709896d017500be22580890c7e190c3228bcf189e2fd401781e31a7e3bac07a80a9076a07ea017c0011dd22932013c00100d6190c627863f17a613a40008a4d049e2cfa00bc4571a89004661a808e8013002401380111c9e0baa008c027001201bc7278011092214d400b83050fee14ac3e78bba802314d426c890b081214d401880ad049226b408e846f0666128c0088c7b0c720b84369826919f2) (q (ReplayFast.packedGroup 6 0x349c1dc844b0d122fd4775807302390076061808d029a0544225802d1a4e0ee43448bf51dd6042c00e80ee8217047414e80e106ba0ebc0854151809a04d2046c08d05220382046c79b01de030c00ec08d02a20072026c04d1c7203ba082c24703922f74053801502090006000842282c300041ed415f80020c620adc00106710446000811082ab00047334151800225da0a6c0011515052e0008a3a8293000451e414380022c720a0c00115d504fe0008b16826f000457c413580022a4a094c001135d049e0008b1082430004573411f80022ba208ec0011511046e0008aee82330004517411580022b92085c001151d04260008a38820f000451a41038002252a080c001160103ee0008a3281ef000451840f580022bf2078c00115e903be0008a9681db000450d40e980022a62073c00112f103960008aec81c7000454840e180022a5206fc001164d03760008afa81b7000458f40d980022c2a069c00115e503460008af6819f000458d40cd80022c62065c001146d031e0008b228187000454640bb80022c1a05cc001160902d60008af08167000458440b180022c0a057c001164902b60008a3e8153000458a40a380022522050c0011365027600089b8813700044d3408f800226c2046c00112e5022e0008974811300044d2406f87de057a032c0010076376c0328089162a26cc0378ea71526006424d813b06522ecc23d868b0c5e04bc590852910f502266ed81b5070603fc280849b08ce115c0008b211de2210a032c03b1b22000401d8ddb162a3a9c549803b1bb60cb201dc0010076289c51c808917d629f40e48501094a126c02f8a75092e2a042c48065123a053c6008a6308f22452032c001147201940b48a56807700040448a390a020e8c24b839f06422a041c28c0b182e00ec24d858904da028c48e88eb0bfe24fa044c001011229f451c81c90a02115c5408527011629d4252849b0b12382c47d839b1275022e0008a3900be05745134089800228e404480150db902260008bdd147102162c488e9181a24ea03dcd6d1aea346a034cbcf02250116022825c807b00f40db40679a360274348406187de014a024c38b1be1011609c843d0802168c12e403987ea3794509402589a608942df40218052084c23c80390121005e1f781bb1d11004626c82490a6a146c033846f041231ea007ccd90712013a004c089023201ec12c400582660962000c0050522005c0048005000200840088add150601140118397001e2f0c16f812d07ea326431f86430c8a1a3c6278bf500c1003e042800e8023003c002863d0a760094705800f000a115400880091d6a116431e853b021e00040248069072e022c2e88e7517922ebc25987cd100a112417e408b86ae05240cb4069801e001422a80210012000404d80bf173500960048005001e116431e853b021e00440108001150e162422a8e0b14fe022c0cd8449042a212c0a48a70802300240008005001e115456c8025159616cc31e84590a76382c0088ae0804b00240008005004228ac022800f013618f422c853b1cbe2b8407a802f017e2b02010c00f19ce0012007c00f002f051c002400f801e009400080090042023400b8a79177216ac0118009000a000460d8b4f1932190c3228c4f17ea0f2c36b4017801200140008017015100960128001001200140468a03004201a42a685d0811b003c01080090002023c0fb8bbd14f20004004839700462804002845d029608dc67082f1011a2e54106821502422e9c5e085910201023e00280010012009450181ca804b0ec4007c025001200040078add0042001422c8ad915a614ec5708ee1186216242248477122d003e0008009000a11744cf811f001d00860478025015a008400480010a762f042c480a1177216b42248923033a3004604891f123212b444140ad815e00240028001015a005c057c025011e00240008ad315ba028456c853b15c216242d6844908ee0d3a050c08f014102b60fb80a997861b1c09682de814300140a58352811f1164002403b9de2300401d408b8b5a11240cd89231096028c457406186fe0fec7118060803f0e2400f408588aa001202dc5b3042a07c462d864507122fd40d74027829e0e340a78cdd1202122c0b340258c7a001200fc5ad194d005e09f800480131e6c002c0010012005c4ec89d7003e00940028ab5073a054401940058012005c000802714b600145be8025003e275c4ec853901e62d9421f82fb025a342c02b40278012000400b8025003e275c4ec8dc4804b0004004801716ee00943e98ab4804b00240028001002e2df41dc801f0a722fac223828100e6015a00fc7d30012000400b8b81156a0ec45bb80010012005c55a800513b2009452d804916ca05941cb819f003e344411d81dd042a2dbc5d480ba803f00240008017007e296c01189d713b2026c1c88cb109b6137405783c10766007c05983cd00b639bc6cb869103220342012c0010012005c0028b7d036a0e0c1d0853b1802009c5c24017804a1334296890b002e02146c48227189a11fa042c085004a14b42668017000a00240458dfb1d59022e03a8db3099a14b44858aab16c2008c76d863f076e31d4177820d17d102160458009002e00946558951099a14b4485821d08fd009614d802480c71f34480402589b2022c00480251566296429a8e2f04fa) (ReplayFast.packedGroup 6 0x2824543400387ea1a9c3588bcf0c92044c74782d10006387c10140138066004c02f807a802700cc003801b048e029c0b78473015605645ee800b0022005c01c802707ea004c223839b086a0dd41bb8cb3076a34d4775825b0d4e0b44034401380221f4c003801b0a7609bc01c80270066091c053816f08e602ac5ee800b00e2005c1cf8013007616b4226884d0b9630ec2b780ca807702645434013805a091c053816f17ba00540058013039201840038157043206b4101839102720c1c18482c51d9e152406a81f3183d00e629d84f08067018400887d3128a28ac0198bb50faa11441fb827f013e01141238bdd1966002c0218ecf01ee3724033820700f6096c2798cbe80671f4c0198073145900ce00880270fa628ac26380070036091c053816f072a02ac0438038804b005c54184a50189005e00b8025038a03ea012c7d30066251c4a28024806705e4003801b00660a647218027026600ec135807a8077001c00d80330532009c269806f04b900ce08180a3004b134c0bc80ed04b9005e00b8537006607140128106802f00cc3e9801714461f4c516801d053228ac2948945128e14e40e4817300c20adc25285890d96126c604893a802f02140e280ad0066041c721803b0052001c00d8133089a14e4118801700a5021605c80291c8600cc0e28107021202b40a48231062e16ac690844d01c100ce05f87cf038a028c0818085041e0b9c003801b0262073c03d839d006502fe0e280ad010a02fc003801b01c638e408440e390c211342d8864517ea038614e841b015502fe29c81c5015a05242948085000e006c1a4844f0b1202fc0138451011a248205fc8610b62122432340858fa6007414c87d30522006c5158beb0a720724252849b08ae28b42948349010901460288bdc8057116c2de802a8173001c00d404f8bb214c460e881f0a3e1354075824c800f11640778d0f0522013c2a6879b0172339c0a581490fa6043c00e8395000e046205ccd0f01c61e6c2a68459021e0a440778d0f0032016c066811f01330e54003405b803204fa027cd0f01c6013c148845901de343c011854d0f3618f4291810f02c2026405c80c7024e037c224805a81730fd407080af11fe0ea46c78df28133039408d83f90241013e1488d0f01320074027801901f9013e6878099003a008c077845906ae04f4148854d0f3618f4291804f015e039406385891be6126c1fa812d08921a4434b8ce10d5218bc048841919ee087c1da847510fe02e2027c4590f3615346878099003a03bc1ab813d00ba02fc027811b0ca60452027c02301060fd4096810b1c0e020c35386b1009e19245c7410b9422037a07ecd0f01de11641ab813d023e0fd4148813f01320074041879b1422033207bc3f718e6336c1d58cbc81df03bc0a283be81df343c148814301de01743cd80db0c7a1f4c00e8dbf0152194c05f80b081df343c032879b01b5038e0a3801c81af28a455f87b715b9032e65f8384815702ac50e815d023102ae06580ab00f6350c02f8a4a81970e14055c1190196292c0398a4f089e162407185350642293424d80ef0362292450e85ad015600845218e0b02ca035a077c451011a2472071c0cb01c61f5452440e380e6293c2c48a4b0a5610242d68035079200fc7058cbf0ada2502065c073149e04640e482990a72038c526407b819601ec10d8a7881db0bd46e1407b870a1404065807b0741003624d800c813f2bfc19f833c80f70c84777406182ea3a0a015cdab041a398c623864307221a1c19584f88037018452d80f712a6254404f8a1f0056295c13f84510faa13142918e4314b203b452a83c30036048c0108a51168a1aec347869f00f503b60308a5b013e287c0158a571c86017c52c409f82ba03da01ac5e50b5a14ac2c4858d0069018610d80f6805703dc04f80e717d614e4097844701da295401583b900c21ab2076ca5d01ee072429c850101c7129429485890936382c49d409f881203dc52c807314ba16b429380e701c60084528805f14aa053c2248589013e122c06b40e380e6038c52e402d8bc605d401640e98d7a0f145a240e7824618dc00240e38a0203dc2f285270b5a0724252849b0b1224ec770893c81c3020c50840c193ea02d2045c53504f1013e78b80ba809b03340aa80c0805b0d0c053402780ca29fa00fc3f51421007603980e90116038401680ef0a4e013409a808b01c203a400e80e308ee0b6c1dc868b0d121b0c5fa801f009d00760748589009a04d4224808b01c216b4013801c81af059c031409f90fe337406b839b013e248a06bc92112820a24734409f8ade059a045c0ed01de007404580e701ae14b40cf822316960a3419180fd0676027a06bc0ed01de14b400e808b01ce042c1118b4b051a121c1448be901fa0cec18785c5037a120474c8283075a035a085c4cd0a5a38a40dc84f881db03b404580e7003a04ec1c2808b01ce007429c80f281db022c073801d009a04ec07681351afa038c061c9d31bfd0136204804c811b3b847788dc8805b38bc00ec08d005a0074076402d805a053419880c2803b007407183611c9e304c07f838318de03840778467026a15cc1028877093603a42e585ad11f900b6148802d01c1023600880ee80e714ec64a402d803a038c061879b19ce03bc32980ec803b007407081510a72030c016808d029a))) (q (ReplayFast.packedGroup 6 0x2b7c316858911f60e6c00c400d800e003200dc0510001003600081c900360044252800d0002008400d87d309be00146ed8003154e2ad456c83f500d603e46fe8ad300e62b840238035005e059456040218faa006e00d80390002006c00ec0511d09006e000806102e614d403885230fa6376c001801d15b2265c26386531b0e2af411d80bd0036085c138401d80021f4c00e85ad00c205cc29a853b00e2148c0028ddb000600844be8aa70ca637cc24d84c7153a1a4468c80bd0d7a08ec00d8ea509cd00862d6800300422ad4509844d008e1aac34386a117fa2b4c2c480f90586382c031802f076a0a2461d887f158100861fa80871422000a00ec0010a6a14ec0028ddb00062aa4570888715b5006e13680010392099c6128ccb0149006642c881c802f14a42958b8080270714000400f8002091c095400593e600060038013002e000401b801d000a034400c800f003610e4058401b802e03440008037003a049414e8140800b004c00b8001006e007400286c68033005c0008037003a036c022803c8027004c00bce430001004e009807f0001004e00c80130002005c050808f01b600f44fa80f30161005e00084df002e0d8400040138032000426f80cd0152126c00b80130036115c06785890a52105c49d401b97d6000200cc5390001004e01884a4801f023c000852d099a242c01b801d1abe22a4116847500ee013c6d44001801e00046098013001e0004003804a800300040088012802b04946e540018002003c02e83831bae00f2007c001001e006400d80d1028e005200dc01902a6005200cc027001f003c3e9801580320072007c001015204a409f803b0fa6007410a8451176a1f5404680cf089e16241a488af04da2382000c015000e003c09b8025001e000401f8383036a393c063807d093601cc0578c011085003e000803f0812003c1c180ff036a393c02a83c900fa006c06e849b0a4a23e429d80f500b230040b3858900c5006e000800f036a0e0c727847501fe0ed402a805d0266025c678807304c2006c02480210165006e0ad811b0052084c1ec400f80063a040298003016a084c155400180b6003c0d3801905d6000400d400f80be03c40808029042604cc04886470d8619145fa8155009a003c3e780ce800b00140884059826e16b407a4055888e0e7a029ce2f0035013e0928140806300c40eb81db00aa01e4027801d016e0252027c05301fe01540eb88130062076c1f182ad00f23b8c08f82b100ba01640278457025e033424f813f0aae02641ea8e7700c9016615982ad0552075c4d5803100a603fc02a881301e2076c1f1811f024a016403c8ee30562019c233849f0aae15441ea85e308860e6c05b82f680cf075c0ef82ad0546022c29a82c704ea08a411882d903520bda027c1df009d01660ef82a3056216542c985450a860f5440f849e80a7075c0ed80550062032403c403d80ca036a013c00701e1004e00a80070036004c0018023004e00ac0684027807a004c001800708a20fdc6398027008b008c0154027826e37cc4fa8691004e14e4795834b01e100f601e811700260a9c29284c708a20fdc6398003004637cc015869101d2009a01ec013054e0fdc001800700be03c408080450c86313c65d81e509be00f2022c12918ea085401dc09301b100ae6f9822b0a79006e01580030fa6007400b805f0026008c1fc8083000e00ec013809b003603c413b801f00ad00ee00187d31d020072002cd0b000900ae3e9801d002e0a9c0094027800e02d200dc00701a5005e00d8016804b3a04001401b8fa600740098003000e37cc3488ce10d0a384c694853901e20304044809b01e5005e00187d3003a008c0098007026e38446bc863e8027004c00ac7d30039004e00180230026036c00380dd002a031c00c80cd078a14f431a8cdb0606338409181f1024d005604e801301b614e4001800701ba0054066834b0176062c09381e9041e10aa00ac53901f2008c04e802b01be062c227812702620d240c440138006001c74080dc8017008c29e4003802e000c0a581c912d225943e98a29003629f45da8a8500262a0c24d8529072a05cc03087d508a20fdc13f82b7011a0a7c02284c5079a0df434886970d0a1b3c286823b014a002c00a802500f62ecc086815f08ea071c1764025802e000c00d824114f9004e29a80131ea1006e01d86910d0a000c00b80070036052c0e487d31452112c694807b00e62a142c48e0b04362a0c25280250936009a01dc003002e052c0e4803b0a6a094c05383a31b6210ec02c403b802e000c0a58d2f150500ce5ee8015048e029c12e81ad1ded009e47d839b1239004e1d181170392094c62c81e7014e002c1698db10ce232fa001c00300660424003801b0026115c0088149098e1f4c00e852518c2041c04c80268067004c22b853b0022000c0a487d3003a028c1fb8033196601ec0c18dc9093e170429282a70936041c07d8215042e22e2009c0030026042401984f100f500ce3e98003003a005c00c40138022000c0a480ad0a4e131c3e9801d000e006c2d6844d00260854109810701f610b4003801b0fa600743608bf50836009e68580aa802716b43e9801d0266149c2638d0d173e316a001c0070066004400d80130faa009c073824717ba029c00a804302b205bc05583f50746000c50984570106) (q (ReplayFast.packedGroup 4 0x27445b08cf708ea0652009c001000a003c02b80090022045c006800b0066131426e84db00e62e1412089d916fa348c7038cb50d5e11d4020400f8012003c000800d000a376c001810500263a041208b54802700046ed8003001a008c00a400f8002376c001804500190026004801b04090026000800d001600146ed8003001e004c004801d00323a045bc401d8002001400680091bb6000c0118dcb16e50066000800d1bb6000c0418005003a384c02b801907ea04143538f1716ed00760008ddb00060034011863f0c8619143478c4f17ea00647948df1070e0fea00cc00d000a01b2009c05f0019003e00e80008017004400380011bb6000c0068023001618fc321868f189e14f4007400b8002004c6ed8003001a008c0058ebd001f00046ed80031be62e02005c001039200146ed80030d2e1a643178081001601d45c089d502e6018415b80731706126c294858919ee130423a81e504fa0a3c007400b8002376c001800b0019004e00080051bb6000c0068023000e086c02b802b16b100360008005020a00040ae800d002600645da8adf0b12001c228808d1d522aca00cc00d00262b5c000800d00262b746ed80030032030c56840198026003400c800715650066000800d0026376c0018add0936072425280f90896035c0b280730b1a) (ReplayFast.packedGroup 2 0x1038a001c0008009006613741238013001e072400884a5001601cc01682411c16000c00b80150b1217544a185091185000e000800500ae00340418ddb0006007c5bf40158002148c01984dd17ba010c2c48001000a015c08b800d0106376c0018d1b0ca6284434b83f50c5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22274 : (runProg 6 (evenMask 217) (s22274,get4 s22274 0) p22274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h104 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u104 (R u101 Z1986 101) 104) 111)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s22274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4897 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1086 85),Z6562,(R u85 Z1086 85),(R u85 Z1086 85)⟩,(R u111 (R u101 Z2316 101) 111),Z3281⟩,⟨⟨(R Z193 u72 72),Z5387,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6873,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2574,Z3615⟩,⟨⟨Z596,(R Z5786 u36 36),Z596,Z596⟩,⟨Z1520,Z7085,Z1520,Z1520⟩,Z2806,(R Z4084 u36 36)⟩,⟨⟨Z789,Z6042,Z789,Z789⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z7486,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5048,Z35,Z35⟩,⟨(R u85 Z1127 85),Z6717,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2356,Z3307⟩,⟨⟨(R Z323 u8 8),Z5458,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1379 91),Z6922,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2642 u116 116),Z3666⟩,⟨⟨(R Z670 u69 69),Z5847,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1548,Z7162,Z1548,Z1548⟩,(R Z2858 u103 103),Z4300⟩,⟨⟨(R u65 Z866 65),Z6098,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z7566,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z3138 121),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5154 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1169 u21 21) u24 24),Z6764,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R u111 (R Z2432 u103 103) 111),Z3373⟩,⟨⟨(R u74 Z496 74),Z5506,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1423 91),Z6957,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 (R Z2672 u36 36) 52),Z3814⟩,⟨⟨(R u74 Z703 74),Z5869,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1596 91),Z7319,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2931 121),(R Z4572 u36 36)⟩,⟨⟨Z930,Z6240,Z930,Z930⟩,⟨(R u74 Z2152 74),Z7768,(R u74 Z2152 74),(R u74 Z2152 74)⟩,Z3200,(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5321,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1231 88),Z6796,(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u104 Z2481 104),Z3470⟩,⟨⟨(R u91 Z541 91),Z5735,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1487 85),Z7036,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2771,Z3891⟩,⟨⟨Z752,Z6008,Z752,Z752⟩,⟨Z1655,Z7405,Z1655,Z1655⟩,(R u57 Z2952 57),Z4660⟩,⟨⟨(R u91 Z982 91),Z6362,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u44 Z2233 44),(R u111 Z3257 111),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4918,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6662,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2329,Z3290⟩,⟨⟨Z247,Z5405,Z247,Z247⟩,⟨Z1307,Z6885,Z1307,Z1307⟩,Z2586,Z3637⟩,⟨⟨Z608,Z5797,Z608,Z608⟩,⟨Z1532,Z7094,Z1532,Z1532⟩,Z2824,Z4100⟩,⟨⟨(R Z803 u8 8),Z6058,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1885 37),Z7516,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5078 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1132 88),Z6728,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R Z2376 u102 102),Z3315⟩,⟨⟨Z406,(R Z5470 u36 36),Z406,Z406⟩,⟨(R u91 Z1384 91),Z6931,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2648 52),Z3743⟩,⟨⟨Z675,Z5853,Z675,Z675⟩,⟨(R u27 Z1558 27),Z7293,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2864 52),Z4460⟩,⟨⟨Z896,Z6114,Z896,Z896⟩,⟨(R u57 Z2067 57),Z7696,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3150 121),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5174,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u85 Z1178 85) 88),Z6773,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,(R u44 Z2447 44),Z3380⟩,⟨⟨(R u74 Z500 74),Z5603,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1427 91),Z6989,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u37 Z2706 37),Z3820⟩,⟨⟨(R u74 Z709 74),Z5958,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1622,Z7351,Z1622,Z1622⟩,(R u121 Z2935 121),Z4592⟩,⟨⟨Z934,Z6294,Z934,Z934⟩,(R u74 Z2163 74),Z3204,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5340,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u88 Z1238 88),Z6805,(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u121 Z2519 121),Z3508⟩,⟨⟨(R u91 Z550 91),Z5743,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,Z7058,Z1501,Z1501⟩,(R Z2778 u38 38),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u111 Z759 111),Z6020,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1712,Z7434,Z1712,Z1712⟩,(R u121 Z2975 121),Z4676⟩,⟨⟨(R u52 Z1005 52),Z6392,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R u44 Z2242 44),Z3267,(R (R Z4874 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5016 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,Z6702,Z1113,Z1113⟩,Z2342,Z3294⟩,⟨⟨(R Z272 u38 38),Z5411,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u74 Z1345 74),Z6891,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2590 u116 116),Z3644⟩,⟨⟨Z640,Z5820,Z640,Z640⟩,⟨Z1537,Z7126,Z1537,Z1537⟩,Z2837,Z4180⟩,⟨⟨Z822,Z6077,Z822,Z822⟩,⟨(R u101 Z1901 101),Z7525,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z3101 u108 108),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5085,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 Z1136 88),Z6733,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R Z2381 u102 102),Z3341⟩,⟨⟨(R u65 Z443 65),Z5492,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),Z6940,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2654 52),Z3749⟩,⟨⟨Z685,Z5857,Z685,Z685⟩,⟨(R u27 Z1571 27),Z7304,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u104 Z2893 104),(R Z4516 u36 36)⟩,⟨⟨Z909,Z6146,Z909,Z909⟩,⟨(R u121 Z2109 121),Z7730,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3174,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5179,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1183 88),Z6779,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u111 (R u104 Z2463 104) 111),Z3386⟩,⟨⟨(R u74 Z507 74),Z5648,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1447,Z6998,Z1447,Z1447⟩,(R u101 Z2734 101),Z3835⟩,⟨⟨(R u74 Z714 74),Z5970,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u88 Z1640 88),Z7361,(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u121 Z2939 121),Z4608⟩,⟨⟨(R u91 Z964 91),Z6328,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 (R u35 Z2179 35) 44),Z3208,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5361,Z181,Z181⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6837,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,(R u121 Z2532 121),Z3572⟩,⟨⟨(R u91 Z558 91),(R Z5768 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,Z7068,Z1509,Z1509⟩,Z2784,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u111 Z766 111),Z6028,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1752,Z7443,Z1752,Z1752⟩,(R u121 Z2979 121),Z4700⟩,⟨⟨(R u88 Z1021 88),Z6512,(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u37 Z2281 37),Z3271,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5029,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z6712,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,(R Z2351 u38 38),Z3303⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5425,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u74 Z1353 74),Z6900,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2594,Z3651⟩,⟨⟨(R Z665 u69 69),Z5841,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1541,Z7135,Z1541,Z1541⟩,(R Z2853 u103 103),(R Z4276 u36 36)⟩,⟨⟨(R Z828 u72 72),Z6090,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1974 37),Z7554,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3112 57),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z6742,Z1141,Z1141⟩,(R u111 Z2415 111),Z3355⟩,⟨⟨(R u74 Z488 74),Z5499,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1395 27),Z6948,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2662 52),Z3799⟩,⟨⟨(R Z694 u10 10),Z5862,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1586 91),Z7310,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u104 (R u88 Z2901 88) 104),Z4548⟩,⟨⟨Z922,Z6164,Z922,Z922⟩,⟨(R u44 Z2128 44),Z7757,(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3193,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1188 85),Z6790,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u111 (R u104 Z2470 104) 111),Z3443⟩,⟨⟨(R u74 Z511 74),Z5693,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1477,Z7025,Z1477,Z1477⟩,(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨⟨Z724,Z5985,Z724,Z724⟩,⟨(R u88 Z1647 88),Z7395,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u121 Z2943 121),Z4636⟩,⟨⟨(R u91 Z973 91),Z6344,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u44 Z2226 44),(R u111 Z3245 111),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5376 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z6846,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,(R u52 Z2554 52),Z3595⟩,⟨⟨(R u44 Z583 44),(R Z5779 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1514,Z7079,Z1514,Z1514⟩,(R Z2800 u102 102),(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z777,Z6032,Z777,Z777⟩,⟨Z1762,Z7452,Z1762,Z1762⟩,(R u57 (R u27 Z3003 27) 57),Z4724⟩,⟨⟨(R u88 Z1032 88),Z6528,(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u101 Z2307 101),Z3276,(R (R Z4891 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4898 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6564,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u111 (R u101 Z2317 101) 111),Z3282⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5401,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6881,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2577,Z3632⟩,⟨⟨(R u74 Z602 74),Z5789,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1525,Z7089,Z1525,Z1525⟩,Z2811,Z4088⟩,⟨⟨Z790,Z6044,Z790,Z790⟩,⟨(R u104 Z1857 104),Z7487,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5051,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1128 85),Z6720,(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2367,Z3308⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R Z5467 u36 36),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1380 91),Z6926,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2644 u99 99) u116 116),Z3727⟩,⟨⟨Z671,Z5850,Z671,Z671⟩,⟨Z1551,Z7170,Z1551,Z1551⟩,Z2859,Z4304⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6100,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z7691,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z3142 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5155 u36 36),Z88,Z88⟩,⟨(R u88 (R u85 Z1175 85) 88),Z6765,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,(R u111 (R Z2433 u103 103) 111),Z3375⟩,⟨⟨(R u74 Z497 74),Z5581,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1424 91),Z6958,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 (R Z2673 u36 36) 52),Z3816⟩,⟨⟨(R u74 Z704 74),Z5870,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1597 91),Z7343,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2932 121),(R Z4580 u36 36)⟩,⟨⟨Z931,Z6256,Z931,Z931⟩,⟨Z2160,Z7840,Z2160,Z2160⟩,Z3201,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5322,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u88 Z1232 88),Z6800,(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u57 Z2490 57),Z3472⟩,⟨⟨(R u91 Z544 91),Z5736,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1493 85),Z7053,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2774 u38 38),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z753,Z6017,Z753,Z753⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7408,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2953 57),Z4664⟩,⟨⟨Z985,Z6364,Z985,Z985⟩,(R u44 Z2235 44),Z3259,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4949,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6664,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2333,Z3291⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5408,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1329,Z6886,Z1329,Z1329⟩,Z2587,Z3639⟩,⟨⟨(R Z616 u108 108),Z5799,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1533,Z7118,Z1533,Z1533⟩,Z2827,Z4104⟩,⟨⟨Z809,Z6060,Z809,Z809⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z7519,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u52 (R u44 Z3072 44) 52),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5082,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1133 88),Z6729,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R Z2377 u102 102),Z3316⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5488,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1385 91),Z6932,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u52 Z2649 52),Z3745⟩,⟨⟨Z679,Z5854,Z679,Z679⟩,⟨(R u27 Z1559 27),Z7296,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2870 52),(R Z4476 u36 36)⟩,⟨⟨Z898,Z6116,Z898,Z898⟩,⟨(R u121 Z2093 121),Z7720,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3158,(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z5175,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u88 Z1180 88),Z6776,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u44 Z2448 44),Z3382⟩,⟨⟨(R u74 Z501 74),Z5604,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1428 91),Z6990,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u37 Z2708 37),Z3821⟩,⟨⟨(R u74 Z710 74),Z5960,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1627 u24 24),Z7352,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u121 Z2936 121),Z4596⟩,⟨⟨Z935,Z6296,Z935,Z935⟩,(R Z2164 u108 108),Z3205,(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5341,Z175,Z175⟩,⟨(R u88 Z1240 88),Z6829,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u121 Z2523 121),Z3539⟩,⟨⟨(R u91 Z554 91),Z5744,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,Z7062,Z1504,Z1504⟩,(R Z2779 u38 38),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u111 Z760 111),Z6022,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z7438,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R u121 Z2976 121),Z4680⟩,⟨⟨(R Z1010 u24 24),Z6394,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u44 (R Z2248 u36 36) 44),Z3268,(R (R Z4883 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5021,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z6704,Z1114,Z1114⟩,Z2345,Z3295⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5412,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u74 Z1347 74),Z6895,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R Z2591 u116 116),Z3645⟩,⟨⟨Z642,Z5821,Z642,Z642⟩,⟨Z1538,Z7127,Z1538,Z1538⟩,Z2839,Z4184⟩,⟨⟨(R Z824 u72 72),Z6078,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z7528,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5086,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1137 88),Z6734,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u111 Z2411 111),Z3351⟩,⟨⟨(R u65 Z447 65),Z5494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1391 91),Z6943,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 Z2656 52),Z3756⟩,⟨⟨Z686,Z5858,Z686,Z686⟩,⟨(R u91 Z1580 91),Z7305,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u88 Z2894 88),Z4528⟩,⟨⟨Z911,Z6148,Z911,Z911⟩,⟨Z2112,Z7731,Z2112,Z2112⟩,Z3178,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5180,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1184 88),Z6782,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u111 Z2464 111),Z3388⟩,⟨⟨(R u74 Z508 74),Z5659,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1470,Z6999,Z1470,Z1470⟩,(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨⟨(R u74 Z715 74),Z5972,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u88 Z1641 88),Z7385,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u121 Z2940 121),Z4612⟩,⟨⟨(R u91 Z967 91),Z6338,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u111 Z2209 111),Z3209,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5366,Z182,Z182⟩,⟨(R u88 Z1249 88),Z6838,(R u88 Z1249 88),(R u88 Z1249 88)⟩,Z2537,Z3574⟩,⟨⟨Z560,(R Z5774 u36 36),Z560,Z560⟩,⟨Z1510,Z7071,Z1510,Z1510⟩,Z2790,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u111 Z768 111),Z6029,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1754,Z7447,Z1754,Z1754⟩,(R u121 Z2980 121),Z4712⟩,⟨⟨(R u88 Z1026 88),Z6522,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u37 Z2284 37),Z3273,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5033,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u85 Z1124 85) 88),Z6713,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,(R Z2353 u38 38),Z3304⟩,⟨⟨Z300,Z5436,Z300,Z300⟩,⟨Z1355,Z6917,Z1355,Z1355⟩,(R u52 (R u35 Z2600 35) 52),Z3661⟩,⟨⟨(R Z666 u69 69),Z5843,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1543,Z7136,Z1543,Z1543⟩,(R Z2855 u103 103),Z4288⟩,⟨⟨(R Z829 u72 72),Z6092,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u104 Z2054 104),Z7555,(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z3132 121),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5135,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z6745,Z1148,Z1148⟩,(R u111 Z2418 111),Z3357⟩,⟨⟨(R u74 Z489 74),Z5500,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1399 27),Z6949,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u52 Z2665 52),Z3810⟩,⟨⟨(R u74 Z698 74),Z5863,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1590 91),Z7314,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u104 (R u88 Z2905 88) 104),(R Z4556 u36 36)⟩,⟨⟨Z924,Z6234,Z924,Z924⟩,⟨(R u44 Z2129 44),Z7758,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z3194,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5190,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u85 Z1189 85),Z6791,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u104 Z2475 104),Z3446⟩,⟨⟨(R u27 Z518 27),Z5700,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1481 85),Z7026,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨⟨Z726,Z5987,Z726,Z726⟩,⟨(R u88 Z1649 88),Z7396,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u121 Z2944 121),Z4640⟩,⟨⟨(R u91 Z977 91),Z6346,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2227 44),Z3246,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5377 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z6847,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,(R u52 Z2557 52),Z3603⟩,⟨⟨(R u44 Z584 44),(R Z5780 u36 36),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1515,Z7080,Z1515,Z1515⟩,(R Z2802 u102 102),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z778,Z6038,Z778,Z778⟩,⟨(R Z1763 u102 102),Z7476,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 (R u27 Z3015 27) 57),Z4728⟩,⟨⟨(R Z1039 u116 116),Z6530,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 Z2310 101),Z3277,(R (R Z4893 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4901 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6566,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z2320 101),Z3283⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5403,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6882,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2584,Z3633⟩,⟨⟨(R u74 Z603 74),Z5793,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1527,Z7092,Z1527,Z1527⟩,Z2813,Z4092⟩,⟨⟨Z793,Z6046,Z793,Z793⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z7488,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,Z3052,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5067,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1130 85),Z6721,(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2368,Z3313⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z5468 u36 36),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1382 91),Z6929,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2645 u99 99) u116 116),Z3729⟩,⟨⟨Z673,Z5851,Z673,Z673⟩,⟨Z1552,Z7171,Z1552,Z1552⟩,(R u52 Z2860 52),Z4408⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6110,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z7694,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z3144 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5159,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z6768,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,(R u111 (R Z2434 u103 103) 111),Z3376⟩,⟨⟨(R u74 Z498 74),Z5594,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1425 91),Z6982,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2700,Z3817⟩,⟨⟨Z707,Z5954,Z707,Z707⟩,⟨(R u91 Z1598 91),Z7347,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2933 121),(R Z4584 u36 36)⟩,⟨⟨Z932,Z6290,Z932,Z932⟩,⟨(R u74 Z2161 74),Z7841,(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3202,(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5324,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1234 88),Z6803,(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R Z2511 u33 33),Z3491⟩,⟨⟨(R u91 Z546 91),Z5737,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1496,Z7054,Z1496,Z1496⟩,(R Z2776 u38 38),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u111 Z754 111),Z6018,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7409,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2973 121),Z4668⟩,⟨⟨Z989,Z6380,Z989,Z989⟩,(R u44 Z2236 44),Z3264,(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4950,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z6666,Z1095,Z1095⟩,Z2339,Z3292⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5409,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1330 u10 10),Z6887,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R Z2588 u116 116),Z3641⟩,⟨⟨Z621,Z5800,Z621,Z621⟩,⟨Z1534,Z7122,Z1534,Z1534⟩,Z2829,Z4108⟩,⟨⟨Z813,Z6062,Z813,Z813⟩,⟨(R u101 Z1898 101),Z7520,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5083,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1134 88),Z6730,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z2379 u102 102),Z3322⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5489,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1387 91),Z6935,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2651 52),Z3746⟩,⟨⟨Z680,Z5855,Z680,Z680⟩,⟨(R u27 Z1565 27),Z7297,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u104 Z2888 104),Z4500⟩,⟨⟨Z901,Z6128,Z901,Z901⟩,⟨(R u121 Z2096 121),Z7721,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3172,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z5176,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u88 Z1181 88),Z6777,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2451,Z3384⟩,⟨⟨(R u74 Z504 74),Z5633,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1429 91),Z6991,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u101 Z2729 101),Z3823⟩,⟨⟨Z711,Z5966,Z711,Z711⟩,⟨(R u88 Z1634 88),Z7356,(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u121 Z2937 121),Z4600⟩,⟨⟨(R u27 Z941 27),Z6308,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2170,Z3206,(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5350,Z176,Z176⟩,⟨(R u88 Z1242 88),Z6833,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u121 Z2525 121),Z3563⟩,⟨⟨(R u91 Z555 91),Z5748,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,Z7065,Z1507,Z1507⟩,Z2780,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u111 Z763 111),Z6024,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z7441,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,(R u121 Z2977 121),Z4684⟩,⟨⟨(R u88 Z1016 88),Z6398,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u44 (R Z2249 u36 36) 44),Z3269,(R (R Z4884 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5022,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z6706,Z1115,Z1115⟩,Z2348,Z3301⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5415,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u74 Z1350 74),Z6898,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2592,Z3647⟩,⟨⟨Z647,Z5838,Z647,Z647⟩,⟨Z1539,Z7131,Z1539,Z1539⟩,Z2841,Z4240⟩,⟨⟨(R Z825 u72 72),Z6079,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z7529,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z6737,Z1139,Z1139⟩,(R u111 Z2412 111),Z3352⟩,⟨⟨(R u65 Z450 65),Z5496,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1392 91),Z6944,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2658 52),Z3763⟩,⟨⟨Z687,Z5860,Z687,Z687⟩,⟨(R u91 Z1584 91),Z7306,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u104 (R u88 Z2895 88) 104),Z4540⟩,⟨⟨Z913,Z6158,Z913,Z913⟩,⟨Z2117,Z7732,Z2117,Z2117⟩,Z3181,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5181,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),Z6783,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u111 Z2465 111),Z3390⟩,⟨⟨(R u74 Z509 74),Z5661,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1475 85),Z7000,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 Z2738 101),Z3861⟩,⟨⟨(R u74 Z716 74),Z5974,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u88 Z1643 88),Z7386,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u121 Z2941 121),Z4624⟩,⟨⟨(R u91 Z970 91),Z6340,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z2220 u99 99) u108 108),Z3210,(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z183,Z5370,Z183,Z183⟩,⟨(R u88 (R Z1250 u72 72) 88),Z6842,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,Z2541,Z3575⟩,⟨⟨Z565,(R Z5775 u36 36),Z565,Z565⟩,⟨Z1511,Z7072,Z1511,Z1511⟩,Z2792,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u111 Z770 111),Z6030,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R Z1760 u102 102),Z7450,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2981 121),Z4716⟩,⟨⟨(R u88 Z1027 88),Z6524,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u37 Z2285 37),Z3274,(R (R Z4889 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5037,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z6715,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,(R Z2354 u38 38),Z3305⟩,⟨⟨(R Z321 u8 8),Z5451,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1377 27),Z6918,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 (R u35 Z2604 35) 52),Z3663⟩,⟨⟨(R Z668 u69 69),Z5844,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1546,Z7160,Z1546,Z1546⟩,(R Z2856 u103 103),Z4292⟩,⟨⟨(R u65 Z859 65),Z6094,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z7556,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,(R u121 Z3136 121),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5151 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1167,Z6746,Z1167,Z1167⟩,(R u111 (R Z2429 u103 103) 111),Z3359⟩,⟨⟨(R u74 Z491 74),Z5501,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1421 91),Z6953,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 (R Z2668 u36 36) 52),Z3811⟩,⟨⟨Z700,Z5864,Z700,Z700⟩,⟨(R u91 Z1591 91),Z7317,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2929 57),(R Z4560 u36 36)⟩,⟨⟨Z925,Z6236,Z925,Z925⟩,⟨Z2148,Z7766,Z2148,Z2148⟩,Z3198,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5279,Z141,Z141⟩,⟨(R u85 Z1190 85),Z6792,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u104 Z2476 104),Z3456⟩,⟨⟨(R u27 Z522 27),Z5703,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1482 85),Z7034,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨⟨Z729,Z5988,Z729,Z729⟩,⟨(R u88 Z1650 88),Z7400,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u121 Z2945 121),Z4652⟩,⟨⟨(R u91 Z979 91),Z6358,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 Z2229 44),(R u111 Z3247 111),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5378 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6871,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2560,Z3613⟩,⟨⟨(R u74 Z592 74),(R Z5781 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1516,Z7081,Z1516,Z1516⟩,(R Z2803 u102 102),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z780,Z6040,Z780,Z780⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z7477,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R u121 (R u91 Z3029 91) 121),Z4732⟩,⟨⟨(R u85 Z1075 85),Z6532,(R u85 Z1075 85),(R u85 Z1075 85)⟩,(R u101 Z2311 101),Z3279,(R (R Z4894 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4902 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6568,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z2322 101),Z3284⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5404,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6883,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2585,Z3635⟩,⟨⟨(R u74 Z605 74),Z5796,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1529,Z7093,Z1529,Z1529⟩,Z2819,Z4096⟩,⟨⟨(R Z799 u8 8),Z6048,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1879 37),Z7512,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u52 (R u44 Z3066 44) 52),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5076,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1131 85),Z6725,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2371,Z3314⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z5469 u36 36),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1383 91),Z6930,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2646 u99 99),Z3742⟩,⟨⟨Z674,Z5852,Z674,Z674⟩,⟨(R u27 Z1554 27),Z7172,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2861,Z4456⟩,⟨⟨Z883,Z6112,Z883,Z883⟩,⟨Z2064,Z7695,Z2064,Z2064⟩,(R u121 Z3149 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z5172,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u88 (R u85 Z1177 85) 88),Z6769,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,Z2435,Z3378⟩,⟨⟨(R u74 Z499 74),Z5601,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1426 91),Z6986,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u37 Z2703 37),Z3818⟩,⟨⟨(R u74 Z708 74),Z5956,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1606,Z7350,Z1606,Z1606⟩,(R u121 Z2934 121),(R Z4588 u36 36)⟩,⟨⟨Z933,Z6292,Z933,Z933⟩,⟨(R u74 Z2162 74),Z7852,(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3203,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5326,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 Z1236 88),Z6804,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u121 Z2516 121),Z3495⟩,⟨⟨(R u91 Z548 91),Z5741,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,Z7057,Z1500,Z1500⟩,(R Z2777 u38 38),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u111 Z757 111),Z6019,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7410,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2974 121),Z4672⟩,⟨⟨(R u52 Z1004 52),Z6390,(R u52 Z1004 52),(R u52 Z1004 52)⟩,(R u44 Z2239 44),Z3265,(R (R Z4870 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4972,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1112,Z6672,Z1112,Z1112⟩,Z2341,Z3293⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5410,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1344,Z6890,Z1344,Z1344⟩,(R Z2589 u116 116),Z3642⟩,⟨⟨Z622,Z5805,Z622,Z622⟩,⟨Z1536,Z7125,Z1536,Z1536⟩,Z2834,Z4112⟩,⟨⟨Z819,Z6064,Z819,Z819⟩,⟨(R u101 Z1899 101),Z7521,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z3100 u116 116),(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1135 88),Z6732,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2380 u102 102),Z3326⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5491,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1388 91),Z6936,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2652 52),Z3747⟩,⟨⟨Z681,Z5856,Z681,Z681⟩,⟨(R u27 Z1570 27),Z7301,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u88 Z2889 88),Z4504⟩,⟨⟨Z906,Z6130,Z906,Z906⟩,⟨(R u121 Z2106 121),Z7722,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3173,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z5178,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u88 Z1182 88),Z6778,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u44 Z2454 44),Z3385⟩,⟨⟨(R u74 Z506 74),Z5636,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1430 91),Z6995,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 Z2732 101),Z3824⟩,⟨⟨Z713,Z5968,Z713,Z713⟩,⟨Z1636,Z7360,Z1636,Z1636⟩,(R u121 Z2938 121),Z4604⟩,⟨⟨(R u27 Z945 27),Z6312,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 (R u35 Z2172 35) 44),Z3207,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z5352,Z177,Z177⟩,⟨(R u88 Z1245 88),Z6836,(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R u121 Z2529 121),Z3564⟩,⟨⟨(R u91 Z557 91),(R Z5763 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1508,Z7066,Z1508,Z1508⟩,Z2781,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u111 Z765 111),Z6026,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z7442,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u121 Z2978 121),Z4696⟩,⟨⟨Z1018,Z6494,Z1018,Z1018⟩,Z2276,Z3270,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z6710,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,(R Z2350 u38 38),Z3302⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5417,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u74 Z1352 74),Z6899,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R Z2593 u116 116),Z3649⟩,⟨⟨Z660,Z5840,Z660,Z660⟩,⟨Z1540,Z7134,Z1540,Z1540⟩,Z2850,Z4244⟩,⟨⟨(R Z827 u72 72),Z6080,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z7530,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,Z3105,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5097,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1140,Z6738,Z1140,Z1140⟩,(R u111 Z2414 111),Z3353⟩,⟨⟨(R u74 Z486 74),Z5498,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1393 91),Z6945,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 Z2660 52),Z3767⟩,⟨⟨Z691,Z5861,Z691,Z691⟩,⟨(R u91 Z1585 91),Z7309,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u104 Z2899 104),Z4544⟩,⟨⟨Z920,Z6160,Z920,Z920⟩,⟨(R u44 Z2118 44),Z7756,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3192,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5187,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1187 85),Z6787,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u111 (R u104 Z2469 104) 111),Z3441⟩,⟨⟨(R u74 Z510 74),Z5674,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1476,Z7024,Z1476,Z1476⟩,(R u101 Z2740 101),Z3866⟩,⟨⟨Z721,Z5976,Z721,Z721⟩,⟨(R u88 Z1646 88),Z7387,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u121 Z2942 121),Z4628⟩,⟨⟨(R u91 Z971 91),Z6342,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2224 44),Z3211,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z187,Z5372,Z187,Z187⟩,⟨(R u88 (R Z1251 u72 72) 88),Z6845,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,(R u52 Z2553 52),Z3589⟩,⟨⟨(R u44 Z572 44),(R Z5776 u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1513,Z7076,Z1513,Z1513⟩,Z2794,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z771,Z6031,Z771,Z771⟩,⟨(R Z1761 u102 102),Z7451,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2982 121),Z4720⟩,⟨⟨Z1029,Z6526,Z1029,Z1029⟩,(R u111 (R u101 Z2304 101) 111),Z3275,(R (R Z4890 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1126 85),Z6716,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2355 u38 38),Z3306⟩,⟨⟨(R Z322 u8 8),Z5457,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1378 91),Z6921,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2641 u99 99) u116 116),Z3665⟩,⟨⟨(R Z669 u69 69),Z5845,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1547,Z7161,Z1547,Z1547⟩,(R Z2857 u103 103),Z4296⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6096,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z7564,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z3137 121),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5152 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1168,Z6747,Z1168,Z1168⟩,(R u111 (R Z2430 u103 103) 111),Z3372⟩,⟨⟨(R u74 Z495 74),Z5502,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1422 91),Z6956,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 (R Z2670 u36 36) 52),Z3813⟩,⟨⟨(R u74 Z702 74),Z5866,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1592 91),Z7318,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2930 121),(R Z4568 u36 36)⟩,⟨⟨Z927,Z6238,Z927,Z927⟩,⟨(R u74 Z2150 74),Z7767,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3199,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5320,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1228 88),Z6795,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2477,Z3469⟩,⟨⟨(R u27 Z531 27),Z5732,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,Z7035,Z1483,Z1483⟩,Z2753,Z3881⟩,⟨⟨Z751,Z5990,Z751,Z751⟩,⟨(R u88 Z1652 88),Z7401,(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u57 Z2947 57),Z4656⟩,⟨⟨(R u91 Z980 91),Z6360,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2230 44),(R u111 Z3251 111),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5379 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6872,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2573,Z3614⟩,⟨⟨(R u74 Z593 74),(R Z5783 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1518,Z7084,Z1518,Z1518⟩,(R Z2805 u102 102),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z783,Z6041,Z783,Z783⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z7478,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u85 Z1077 85),Z6558,(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u111 (R u101 Z2313 101) 111),Z3280,(R (R Z4895 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22274 ok22274)
