import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124410592) (lf 140752253354076) (lf 57349)) (node (lf 125906229469349) (lf 878300895061114926) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 9150593952646429409308) (lf 4362592287) (lf 4362592287)) (node (lf 128108474425509) (lf 6493947546356924235790) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 900812293645844612) (lf 3359031) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1342104577880981538) (lf 1135033563021803622) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 128107132035271) (lf 9298167925027583557696) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 114361021104176) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416622125) (lf 123156845821996) (lf 35737416622125) (lf 35737416622125)) (node (lf 999917328870719638) (lf 7305757404690416893960) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 137455329886418) (lf 8781496940485470027802) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 87421577519247) (lf 963877532842246168) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 8412490000317058220056) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 8781370831999322030092) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 8560136017098110894116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1204359) (lf 3195149) (lf 9445732873716808532038) (lf 1204359)) (node (lf 11342766243) (lf 1144021519816441908) (lf 11342766243) (lf 11342766243)) (node (lf 17114325167) (lf 900822191330246696) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777123) (lf 120955809267726) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 94568470126730) (lf 3547567) (lf 94568470126730) (lf 94568470126730)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794243) (lf 9372081019704308629600) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 1704016) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6862900449933387776138) (lf 3473791) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97318457409704) (lf 123157785346106) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832853203) (lf 9445777875628221857800) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 9445723842328297963546) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793625) (lf 878304192388087836) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311931) (lf 9150593950447406153752) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 8707655913298387664908) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 108863462883376) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3326235) (lf 8781713149551467921500) (lf 11074117765)) (node (lf 57727112224777) (lf 1035935129564659776) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744801) (lf 9150548923247225389096) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032807) (lf 1261594) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161207443) (lf 3342673) (lf 14161207443) (lf 14161207443)) (node (lf 130303739076749) (lf 117658213859356) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 7305550239107557474312) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 140751448047696) (lf 7449976913) (lf 7449976913))) (node (node (lf 88521223397517) (lf 12080734260) (lf 88521223397517) (lf 88521223397517)) (node (lf 466983) (lf 15436677222) (lf 466983) (lf 466983)) (node (lf 12839492374438441861204) (lf 90169349013516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140754200363192) (lf 8560136014899087638560) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 123708011454623) (lf 1144000076588236828) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570745373) (lf 8486258964412544385052) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345490653) (lf 8781541968785162420236) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153061708313116862) (lf 8781641067768174051376) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 1135023667417153620) (lf 128105521160357) (lf 128105521160357)) (node (lf 1597507) (lf 900822192135553076) (lf 1597507) (lf 1597507)) (node (lf 136904835670185) (lf 127554087092256) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429642887) (lf 3359079) (lf 14429642887) (lf 14429642887)) (node (lf 91277957943850287122137102) (lf 98967321215016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241820755) (lf 84671522357256) (lf 6241820755) (lf 6241820755)) (node (lf 7047094321) (lf 8117288053041151606810) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 126459138850916) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 84671790792716) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492573) (lf 9445723845626832846880) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1351717) (lf 1116999921246863400) (lf 1351717) (lf 1351717)) (node (lf 139101174472885) (lf 7084387479601361141788) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181492323) (lf 8781713105571002810380) (lf 7181492323) (lf 7181492323)) (node (lf 8658067521) (lf 120959567364166) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155655) (lf 1157563659344150720) (lf 140752387571806) (lf 155655)) (node (lf 125905692565637) (lf 1035935128356700206) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341883) (lf 9150611967044938924060) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 6936696425724523053070) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1155211) (lf 3522871) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 1144050654123114616) (lf 1417261) (lf 1417261)) (node (lf 127557309112518) (lf 9372062987713613070400) (lf 127557309112518) (lf 127557309112518)) (node (lf 8389501029) (lf 129754184122416) (lf 8389501029) (lf 8389501029))) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362477615) (lf 139649520484396) (lf 4362477615) (lf 4362477615)) (node (lf 8120967255) (lf 114358336749576) (lf 8120967255) (lf 8120967255)) (node (lf 8121131093) (lf 122056126218266) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592719) (lf 1116999920173121560) (lf 122608365592719) (lf 122608365592719)) (node (lf 138001528627387) (lf 9150395792063801491480) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 90169349013516) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653501) (lf 120957285662756) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3326221) (lf 8191345275000580702288) (lf 1335435)) (node (lf 11745419427) (lf 109964250529850) (lf 11745419427) (lf 11745419427)) (node (lf 35738221944865) (lf 8412580081105698816040) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608413863) (lf 130851414065166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1216014782356905990) (lf 3260743) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 33538124849165) (lf 136349643374616) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 5682227753418909384712) (lf 1925259) (lf 1925259)) (node (lf 7449927727) (lf 1933420) (lf 7449927727) (lf 7449927727))) (node (node (lf 8043618172539877081226) (lf 10470121500) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1482805) (lf 13423345728) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 5903597691702104670220) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 90170691190816) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293657) (lf 954848892238331932) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064438813) (lf 7084261378811794538524) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332689952801) (lf 8117414146134136815628) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358985967) (lf 127555160834096) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1543577607) (lf 3211553) (lf 9445804950002544263272) (lf 1543577607)) (node (lf 89464347826477860678582280) (lf 1135014321366990912) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197728433) (lf 9150620980841263448104) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258153) (lf 122056126218266) (lf 7047258153) (lf 7047258153))) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (node (lf 1062946280693858444) (lf 136349911810076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15034097864) (lf 103363220307976) (lf 15034097864) (lf 15034097864)) (node (lf 7449944113) (lf 130856648556636) (lf 7449944113) (lf 7449944113))) (node (node (lf 121506572230797) (lf 12886040640) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515687) (lf 117661971955796) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 108861046964236) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523833403) (lf 114359947362336) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454617) (lf 109961767116830) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 7084324429206577840156) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490593) (lf 9445669791436188024844) (lf 141302345490593) (lf 141302345490593)) (node (lf 8658083965) (lf 8781695110963702595632) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1188972292462395396) (lf 3260715) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104984289417) (lf 1026943873429831776) (lf 128104984289417) (lf 128104984289417)) (node (lf 1859779) (lf 9298023803242437673012) (lf 1859779) (lf 1859779)) (node (lf 1117020816129196200) (lf 96768029491236) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1677910025) (lf 3195245) (lf 1677910025) (lf 1677910025)) (node (lf 131404458762415) (lf 123156577386536) (lf 131404458762415) (lf 131404458762415)) (node (lf 16376307922) (lf 8559982879317617229832) (lf 16376307922) (lf 16376307922)) (node (lf 13577380159482652917808) (lf 90170288537626) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 52229017165839) (lf 16643981379) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639513) (lf 139654620758136) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 8559982881516640485388) (lf 53332690001951) (lf 53332690001951)) (node (lf 68726792364093) (lf 8707908125872637149216) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894341157) (lf 878300894926897196) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 900825489059872796) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772475619) (lf 87970459942926) (lf 15772475619) (lf 15772475619)) (node (lf 70926620958785) (lf 130855172161606) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 130857722298476) (lf 548899)) (node (lf 8412490009117514285188) (lf 837768496066019380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 8264898036627138740254) (lf 12953575611) (lf 12953575611)) (node (lf 1062977070778040484) (lf 7305703364793423233038) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 147336437276676) (lf 3178813) (lf 147336437276676) (lf 147336437276676)) (node (lf 7315267629) (lf 85772107743256) (lf 7315267629) (lf 7315267629)) (node (lf 1044949476249747592) (lf 1117018065336205412) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788191944845590572) (lf 114361826410556) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362477609) (lf 102266661453876) (lf 4362477609) (lf 4362477609)) (node (lf 6510256153) (lf 129751499767816) (lf 6510256153) (lf 6510256153)) (node (lf 8389566517) (lf 140747824168986) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104910) (lf 756690508633669660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 137451705696443) (lf 9150449835259330035736) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144037465621479582) (lf 8707601870102859120652) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139104664395965) (lf 140748495257636) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597603) (lf 3260687) (lf 8781695128555888640080) (lf 1597603)) (node (lf 15503515783) (lf 1135014320964337722) (lf 15503515783) (lf 15503515783)) (node (lf 96716463925156082222497824) (lf 1035937876733116456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1071984270166999206) (lf 8560280120191559106574) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 96217938911367) (lf 3244363) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511141) (lf 92369446043676) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 76974940848136) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 120959567364166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521691) (lf 11275427880) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916265447589) (lf 125357211287616) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 78074720927756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710125199416) (lf 7305703374689027883040) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10625756967207516225564) (lf 1008892087766876188) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221977629) (lf 9150296715071022415900) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 120955675049996) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887615) (lf 8191246178216592326704) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 136352864755832) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197695649) (lf 7084387488397454164012) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608659657) (lf 140747824168986) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (node (lf 1433647) (lf 105563719991326) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 120955406614536) (lf 6107619411) (lf 6107619411)) (node (lf 8657936489) (lf 140752387571806) (lf 8657936489) (lf 8657936489))) (node (node (lf 121508719763613) (lf 14228217940) (lf 121508719763613) (lf 121508719763613)) (node (lf 1368215) (lf 138552693194836) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 127552744914956) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 129753110380576) (lf 16980598971) (lf 16980598971))) (node (node (lf 1008911880453079196) (lf 878296496611885096) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399665325) (lf 8486276978811053899804) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345375905) (lf 8781641047976964751372) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808577) (lf 129754989428796) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 92919001325703) (lf 3211569) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 1135030264486920288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12027736546106338197510) (lf 8265006138411358617658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893035) (lf 120957285662756) (lf 893035) (lf 893035))) (node (node (lf 88520954929289) (lf 3441009) (lf 88520954929289) (lf 88520954929289)) (node (lf 855780697969049742) (lf 138549740404776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376054855) (lf 6936714436824497684488) (lf 6376054855) (lf 6376054855)) (node (lf 1007715) (lf 8117360110635189665818) (lf 1007715) (lf 1007715))) (node (node (lf 88521357615247) (lf 16913031292) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 8264843990133075312664) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 6051252709085342334988) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672121417788) (lf 9445804910420125663264) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95119098552483) (lf 109964250415148) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084401006900703232156) (lf 1008916278163537948) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 108861181181966) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 127557308317776) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 8560280150977884684358) (lf 1204357)) (node (lf 1368103) (lf 1026927929504596020) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 9150539910550412492830) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 103363622961166) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009357) (lf 98966247473176) (lf 4094009357) (lf 4094009357)) (node (lf 745539) (lf 9150593983432754987092) (lf 745539) (lf 745539)) (node (lf 139104127590573) (lf 129754989428796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (node (lf 106114751783081) (lf 138550545711156) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 9445669789237164769288) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 8781587012478017601562) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022470681) (lf 878297595318222876) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548349) (lf 8265096191712208519192) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 7305703363693911605260) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345000124) (lf 8781641061171104284708) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3162395) (lf 8781650099156684619868) (lf 2483101701)) (node (lf 26940786663433) (lf 963877535526600768) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421873) (lf 7896161319033439420456) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 87971265249306) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988618) (lf 3178833) (lf 95668115988618) (lf 95668115988618)) (node (lf 130304812916909) (lf 102265050841116) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302181903) (lf 9445363544462503018504) (lf 5302181903) (lf 5302181903)) (node (lf 139654017630382) (lf 120960238452816) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 33537319477261) (lf 13087637548) (lf 33537319477261) (lf 33537319477261)) (node (lf 1098981675520925860) (lf 139650862661696) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725987057749) (lf 8707502790911056789516) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754200461544) (lf 8707655924293503942688) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 106113677910173) (lf 1116978478823964700) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311901) (lf 7084306414808068325404) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 130851279847436) (lf 6510223393) (lf 6510223393)) (node (lf 140203773386943) (lf 8781587024572645507120) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 1008922874092453972) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545760) (lf 8265096202707324796972) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608430249) (lf 1310752) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 3375461) (lf 10671546515) (lf 10671546515)) (node (lf 3154436111) (lf 138549069316126) (lf 3154436111) (lf 3154436111)) (node (lf 14698602707) (lf 130851011411976) (lf 14698602707) (lf 14698602707)) (node (lf 8657936433) (lf 140753461313646) (lf 8657936433) (lf 8657936433))) (node (node (lf 990895282853224602) (lf 15033524320) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 3825639465) (lf 125359358771296) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717661) (lf 5903651734897633214476) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 9445669802431304302624) (lf 16846250171) (lf 16846250171))) (node (node (lf 11208532131) (lf 109964250382376) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 7084360458003596869660) (lf 139100906021037) (lf 139100906021037)) (node (lf 9445746397716005126304) (lf 8781650055176219508748) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 8560280145480326545468) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 110512261111941) (lf 3391797) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154485283) (lf 1117018065000661092) (lf 3154485283) (lf 3154485283)) (node (lf 1035945575462789314) (lf 9298167921729048674362) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 130852890460196) (lf 16040960235) (lf 16040960235))) (node (node (lf 101165808427158) (lf 3359091) (lf 101165808427158) (lf 101165808427158)) (node (lf 8781505959783715618958) (lf 102266124582956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122060220809414) (lf 8117360100739585015816) (lf 122060220809414) (lf 122060220809414)) (node (lf 2007251) (lf 103364428267546) (lf 2007251) (lf 2007251))) (node (node (lf 122606352326807) (lf 711652313336627224) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416524441) (lf 8412471985918548705304) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 8117288045344570212364) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768189) (lf 8191147092427720228900) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125906229436579) (lf 1035935128222482476) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 1144024266984898588) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 107598678076773038304280612) (lf 129751902421006) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224751841) (lf 122060555403356) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 155653) (lf 1157564759124410560) (lf 127558247841886) (lf 155653)) (node (lf 125905424130181) (lf 878304193596047406) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523358271) (lf 9298167905236374257692) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681061) (lf 6936669404126758780942) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966160048162) (lf 1144040762276560998) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 114912455614601) (lf 9371954901322555981888) (lf 114912455614601) (lf 114912455614601)) (node (lf 1126030764565946594) (lf 120958090969136) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 50029859676187) (lf 3449251) (lf 50029859676187) (lf 50029859676187)) (node (lf 3288719405) (lf 125355869110316) (lf 3288719405) (lf 3288719405)) (node (lf 6510272597) (lf 8117414143935113560072) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 108861986488346) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 1008889888743620632) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124059) (lf 9297933715856727310360) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862815) (lf 9445453618654073847820) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 8707709969688055742500) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335431) (lf 3244301) (lf 8707908146763358076998) (lf 1335431)) (node (lf 11745435815) (lf 864793392365174842) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 7822257249148155150376) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643271) (lf 122055320911886) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 774704907278172292) (lf 3162439) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416805) (lf 117657945423896) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925315) (lf 9150621013826612281444) (lf 1925315) (lf 1925315)) (node (lf 138554371768492) (lf 1802332) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 8043492070650799079562) (lf 3539327) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105564995961004) (lf 136351925076026) (lf 105564995961004) (lf 105564995961004)) (node (lf 16846135515) (lf 8781713103371979554824) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 8560289133987883630618) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293663) (lf 864776899690758172) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504365) (lf 9298167903037351002136) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 8781442889593360089100) (lf 8657838175) (lf 8657838175)) (node (lf 70927023726687) (lf 114361021104176) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 90169349832837) (lf 3440927) (lf 8707908159957497610334) (lf 90169349832837)) (node (lf 57727649128457) (lf 1116998270033264704) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557171377) (lf 9150593959243499175976) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274537) (lf 108861986488346) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161240211) (lf 3178845) (lf 14161240211) (lf 14161240211)) (node (lf 130304812884109) (lf 123155772080156) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223439) (lf 8559928836122088685576) (lf 6510223439) (lf 6510223439)) (node (lf 7449976881) (lf 122060555403356) (lf 7449976881) (lf 7449976881))) (node (node (lf 103914654638235) (lf 13087703092) (lf 103914654638235) (lf 103914654638235)) (node (lf 516135) (lf 16644636792) (lf 516135) (lf 516135)) (node (lf 12839366271999406669852) (lf 96766418878476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056315) (lf 8707709967489032486944) (lf 2056315) (lf 2056315))) (node (node (lf 106113677893785) (lf 1144021518205829148) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919622172) (lf 9150341751067296202780) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025212065) (lf 9445624755439914237964) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555359906676926) (lf 8560289146082511536176) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 8264979113515059462196) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 129753110380576) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7895918115861830975622) (lf 3408231) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524477583) (lf 102265856147496) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852499029) (lf 7305604282303086018568) (lf 7852499029) (lf 7852499029)) (node (lf 8657707057) (lf 8191075029336124031002) (lf 8657707057) (lf 8657707057))) (node (node (lf 18144022454287) (lf 15436177510) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120705081) (lf 136354743648356) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 7674539165976971395084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492541) (lf 8560289137286418513952) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29140078370853) (lf 1135014319756378152) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557073053) (lf 900822190524940316) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 9445795892225754628108) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 122059079008326) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 129757942218856) (lf 286727)) (node (lf 125906229436549) (lf 1116999921649516590) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 9150620974244193681436) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 87970459942926) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1171595) (lf 3359035) (lf 1171595) (lf 1171595)) (node (lf 3288703013) (lf 1144050657881211000) (lf 3288703013) (lf 3288703013)) (node (lf 114362699792520) (lf 1117015866312949856) (lf 114362699792520) (lf 114362699792520)) (node (lf 7315693613) (lf 140749300564016) (lf 7315693613) (lf 7315693613))) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35737416605737) (lf 105564793733166) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272537) (lf 120955406614536) (lf 6510272537) (lf 6510272537)) (node (lf 8121131061) (lf 127553684439066) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 1135014318682636312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138001394393243) (lf 9150422813661565763608) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 7305649320498383061004) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224522429) (lf 122056797306916) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597579) (lf 3162383) (lf 9445723872015111913552) (lf 1597579)) (node (lf 15503515811) (lf 1008913531397734458) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567473) (lf 954873083440300072) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407143526599) (lf 140747018862606) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1216014783430647814) (lf 3342663) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 59927477723173) (lf 138548666662936) (lf 59927477723173) (lf 59927477723173)) (node (lf 128657491771530) (lf 6051162634893771505672) (lf 128657491771530) (lf 128657491771530)) (node (lf 8523735087) (lf 1949806) (lf 8523735087) (lf 8523735087))) (node (node (lf 1286173) (lf 13087506460) (lf 1286173) (lf 1286173)) (node (lf 11363716799950966136868) (lf 116561118134336) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967070875) (lf 6051171644292049518604) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 8117306070738196004896) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625612834976808796184) (lf 954870333855924252) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860077) (lf 7822131141761518780444) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 8560136003903971360780) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985951) (lf 129754184122416) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2617319431) (lf 3244321) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678565896) (lf 1144019867797536832) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197728417) (lf 6862999537914772619308) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500738601) (lf 127553684439066) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5838675991) (lf 3162463) (lf 5838675991) (lf 5838675991)) (node (lf 1062952877965025420) (lf 138548935098396) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712328) (lf 1114120) (lf 1712328) (lf 1712328)) (node (lf 8657952849) (lf 140752253354076) (lf 8657952849) (lf 8657952849))) (node (node (lf 121508719730843) (lf 13087801408) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515671) (lf 123159530176596) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 114358605185036) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114833147) (lf 120957017227296) (lf 17114833147) (lf 17114833147))) (node (node (lf 864779649745649816) (lf 1008893187278503966) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557187757) (lf 900814493943431196) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474257) (lf 8191345237617185357836) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841345) (lf 108864268189756) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740061028098481635332) (lf 3309867) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 1117015862219309152) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 1008916279774150708) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 103365099356196) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 31338296188937) (lf 3342701) (lf 31338296188937) (lf 31338296188937)) (node (lf 131403519221903) (lf 125355600674856) (lf 131403519221903) (lf 131403519221903)) (node (lf 134155184283858) (lf 6936696422425988169736) (lf 134155184283858) (lf 134155184283858)) (node (lf 13577380158383141290032) (lf 96767358402586) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 52228882915343) (lf 16644595832) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 139654889193596) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 8707556834106585333772) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419804) (lf 8781695102167609573408) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88253503491431971867082756) (lf 878304193461829676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 8265006121918684200988) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 96766553096206) (lf 15504007331) (lf 15504007331)) (node (lf 8657838145) (lf 140750776959046) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 140753327095916) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 878304193998700596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 6862963501421172195358) (lf 12953575599) (lf 12953575599)) (node (lf 1099005867797004452) (lf 8117360104038119899150) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 147337511018500) (lf 3277117) (lf 147337511018500) (lf 147337511018500)) (node (lf 4094009381) (lf 86871619387416) (lf 4094009381) (lf 4094009381)) (node (lf 127557309112456) (lf 1117019164847833190) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104127639781) (lf 120958896275516) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 102815008792731) (lf 3441021) (lf 102815008792731) (lf 102815008792731)) (node (lf 11215908654132681343016) (lf 105565196386356) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120868889) (lf 130851011411976) (lf 8120868889) (lf 8120868889)) (node (lf 7852564565) (lf 8191246166121964421146) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843072142) (lf 878294296783290396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004373065261210) (lf 1008916277895102488) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1144037465621446814) (lf 8781388846397831544844) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104127525053) (lf 8707755005684329529380) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 9445777915210640457808) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1144021520219095098) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 1117002670025932840) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1044962122311188646) (lf 8707854072781503954958) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 783713206178758790) (lf 3260747) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 8117197971152999383048) (lf 5436465167) (lf 5436465167)) (node (lf 139654017663206) (lf 122059079008326) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 33537051025421) (lf 13087604776) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702591025317) (lf 126456722931776) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 8117206980551277395980) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 7674638256163890004000) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10625756967207516225560) (lf 1008913529384468508) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311925) (lf 9371657643955939688476) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 122055186694156) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 8560181059691454447664) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 136352865214584) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197630113) (lf 9297996777246626889772) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659625) (lf 90170691190816) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (node (lf 3288719375) (lf 117658348077086) (lf 3288719375) (lf 3288719375)) (node (lf 14430150867) (lf 122054918258696) (lf 14430150867) (lf 14430150867)) (node (lf 7315726417) (lf 140753058660456) (lf 7315726417) (lf 7315726417))) (node (node (lf 121508719730829) (lf 14228676692) (lf 121508719730829) (lf 121508719730829)) (node (lf 104465954029718) (lf 123159664394326) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218709) (lf 129751768203276) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 130852622024736) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008911880453079192) (lf 878300894658461736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103916399665309) (lf 9297933718055750565916) (lf 103916399665309) (lf 103916399665309)) (node (lf 1153045214564942032) (lf 9445723834631716569100) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658083937) (lf 130854501072956) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 110511187370119) (lf 3244337) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118005452542083208) (lf 1144037459983581280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023060679) (lf 9298023806540972556346) (lf 127008023060679) (lf 127008023060679)) (node (lf 909419) (lf 122056797306916) (lf 909419) (lf 909419))) (node (node (lf 101715631349897) (lf 3457393) (lf 101715631349897) (lf 101715631349897)) (node (lf 1071961176731410598) (lf 139649252048936) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631495) (lf 90169080578056) (lf 122609976631495) (lf 122609976631495)) (node (lf 1666398940121808978) (lf 8191147086930162090010) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 105014166282395) (lf 17046790270) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 7084261376612771282968) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 6493974566855176880140) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792886373586534460) (lf 6936768495413189017636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125905424130211) (lf 1008900883859898412) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 1026930676673052700) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930430971941) (lf 120955809267726) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969569) (lf 129756331606096) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 8781641079862801956934) (lf 1335429)) (node (lf 3154452519) (lf 1035935128759353396) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 8412724190796216795166) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 8560136005003482988558) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 774704907278172292) (lf 3408193) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7315365933) (lf 102264782405656) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 9150593984532266614870) (lf 876611) (lf 876611)) (node (lf 138554371817700) (lf 130854501072956) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (node (lf 106114751766697) (lf 105565599039546) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869851) (lf 8560280116893024223240) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 9445669799132769419290) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749213) (lf 810733704162213916) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026805) (lf 9150539907251877609496) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 8117360102938608271372) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513899808129212) (lf 8707863092075386617892) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483134469) (lf 3195163) (lf 9445732885811436437596) (lf 2483134469)) (node (lf 26940786647049) (lf 1008911878976176192) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421857) (lf 8265096200508301541416) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274597) (lf 90170288537626) (lf 7047274597) (lf 7047274597))) (node (node (lf 783713206178758790) (lf 3211601) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304007577741) (lf 105563585773596) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 78074452492296) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 122059750096976) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129505521677) (lf 11678081070) (lf 51129505521677) (lf 51129505521677)) (node (lf 134153036562613) (lf 14362935382) (lf 134153036562613) (lf 134153036562613)) (node (lf 53332555767837) (lf 9445372553860781031436) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410180968632) (lf 103364830920736) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 123705863954589) (lf 1116999920441557020) (lf 123705863954589) (lf 123705863954589)) (node (lf 33538661785629) (lf 900812294920142876) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838113) (lf 140746884644876) (lf 8657838113) (lf 8657838113)) (node (lf 1153061709118554334) (lf 8191345257408394657840) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 11208351879) (lf 3375401) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 1008922877850550356) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595480224) (lf 9298113870836938735660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899593) (lf 114359947362336) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642899) (lf 3391845) (lf 14429642899) (lf 14429642899)) (node (lf 4228243471) (lf 139648580960286) (lf 4228243471) (lf 4228243471)) (node (lf 14430134419) (lf 140746616209416) (lf 14430134419) (lf 14430134419)) (node (lf 7315529777) (lf 6051252716781923729434) (lf 7315529777) (lf 7315529777))) (node (node (lf 8117414157133615939724) (lf 15033172035) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3825639449) (lf 136354475212896) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520916) (lf 6051225687487578062860) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 8191345248612301635616) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235063971) (lf 1008913530189774888) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021021) (lf 900818891990007836) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564843680) (lf 8707908114877520871436) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926889590881) (lf 8707908141265799938108) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 3959808045) (lf 1135032463510175844) (lf 3959808045) (lf 3959808045)) (node (lf 963880284776317062) (lf 1008916280579457088) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726115) (lf 140748495257636) (lf 15906726115) (lf 15906726115))) (node (node (lf 101165338640520) (lf 3252619) (lf 101165338640520) (lf 101165338640520)) (node (lf 1071961176664227982) (lf 105564659515436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122060220809366) (lf 8191147077034557440008) (lf 122060220809366) (lf 122060220809366)) (node (lf 2056419) (lf 8117414153830718210074) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282383) (lf 864774700667502616) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622825) (lf 8486258962213521129496) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 8191075021639542636556) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180253) (lf 8707655926492527198244) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517413531813) (lf 1116999921515298860) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 8265096193911231774748) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134568226422340206628) (lf 130851414065166) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 141304224751809) (lf 127558113624156) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 286725) (lf 1157564759124213952) (lf 129757271130206) (lf 286725)) (node (lf 99517413499013) (lf 878307492130979886) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228341807) (lf 9371954881531346681884) (lf 4228341807) (lf 4228341807)) (node (lf 134706081112293) (lf 84671925010446) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 900812294652502150) (lf 3424567) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1342130966965370924) (lf 1135043454868357240) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 128106595147913) (lf 9150620994035402981440) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 122057602613296) (lf 1941613) (lf 1941613))) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737416622121) (lf 136350985551916) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 8560136001704948105224) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 114359544709146) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 1008913529116033048) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751533025091610) (lf 900815593186639896) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699612375) (lf 6493992581253686394892) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 108862657576996) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597575) (lf 3260685) (lf 9445777909713082318918) (lf 1597575)) (node (lf 11342766215) (lf 878307492936286266) (lf 11342766215) (lf 11342766215)) (node (lf 9371810785588751483038) (lf 900825489865179176) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777095) (lf 127552879132686) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 123155503644696) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 5239505895649074839560) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 1818718) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539944263818) (lf 10201686040) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105564995961000) (lf 138550948364346) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832853147) (lf 78074720927756) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 9445777885523826507802) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342732825) (lf 878307490923020316) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504349) (lf 8486529178191163850776) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338081) (lf 103363488743436) (lf 6510338081) (lf 6510338081)) (node (lf 14093889002893577404478) (lf 120958090969136) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1105927) (lf 3490079) (lf 9445777922907221852254) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 1116999922857476160) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557171361) (lf 8486529186987256873000) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500754985) (lf 114359544709146) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 115459056910483) (lf 3195229) (lf 115459056910483) (lf 115459056910483)) (node (lf 846773498580074636) (lf 125354795368476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184724396580942) (lf 90169080578056) (lf 184724396580942) (lf 184724396580942)) (node (lf 8657952873) (lf 127558113624156) (lf 8657952873) (lf 8657952873))) (node (node (lf 121506840682651) (lf 12483387450) (lf 121506840682651) (lf 121506840682651)) (node (lf 1396149973103722518) (lf 16913072252) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839492374438441861148) (lf 103363488743436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849851) (lf 8781496943784004911136) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863938201) (lf 878296495940796446) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714816837451367415836) (lf 6641602571436743295004) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345490641) (lf 8117504218126684389388) (lf 141302345490641) (lf 141302345490641)) (node (lf 2105473) (lf 8781650074967428808752) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061028098481635332) (lf 3195179) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716705222793) (lf 1035945575126450262) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 130852622024736) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (node (lf 131403519221927) (lf 105564391079976) (lf 131403519221927) (lf 131403519221927)) (node (lf 134155184283858) (lf 8117261021547782684680) (lf 134155184283858) (lf 134155184283858)) (node (lf 13577380159482921549904) (lf 8560009910810986151962) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 52229017165851) (lf 15436636262) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825541145) (lf 136354877866086) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 8117261023746805940236) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 8781650066171335786528) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528357437477) (lf 1144021519011135528) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 8264979100320919928860) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 9445804899425009385484) (lf 15772459235) (lf 15772459235)) (node (lf 8658034785) (lf 127556637229126) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 130857453863016) (lf 286739)) (node (lf 6641602578041397330052) (lf 1135014320159031342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 9298275991627431346204) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611234) (lf 90169483231246) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1269899) (lf 3391803) (lf 1269899) (lf 1269899)) (node (lf 4094042157) (lf 1144052853146370172) (lf 4094042157) (lf 4094042157)) (node (lf 1044949476249747592) (lf 1135030264822464608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389500973) (lf 1540156) (lf 8389500973) (lf 8389500973))) (node (node (lf 10404369013426366930962) (lf 3375485) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3288703017) (lf 13423198254) (lf 3288703017) (lf 3288703017)) (node (lf 8120885273) (lf 122054918258696) (lf 8120885273) (lf 8120885273)) (node (lf 8389566565) (lf 129752707727386) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191075032088930599054) (lf 1144021517937393688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528610971) (lf 8265006119719660945432) (lf 138001528610971) (lf 138001528610971)) (node (lf 1144037465621479638) (lf 8117306059743079727116) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139104664527069) (lf 129753378816036) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3211535) (lf 8781650092559614853200) (lf 1335443)) (node (lf 11745419399) (lf 1116999922454822970) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567457) (lf 1008916278968844328) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143297191) (lf 8191246159524894654478) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1216014783430770703) (lf 3162443) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 59926403915789) (lf 139648178307096) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 6493884492663606050824) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 2097280) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888236557) (lf 10604339230) (lf 18143888236557) (lf 18143888236557)) (node (lf 1387172460931514421) (lf 117660629778496) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14698569883) (lf 6493893502061884063756) (lf 14698569883) (lf 14698569883)) (node (lf 9298276040562678857908) (lf 8707601881097975398432) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10625756950164884652056) (lf 963856091493089308) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860061) (lf 7895918118056491204636) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 108861046964236) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985919) (lf 130853695766576) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4764803079) (lf 3277089) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824421) (lf 1144021520621748288) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115288670369) (lf 7084360466799689891884) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032745) (lf 129752707727386) (lf 8121032745) (lf 8121032745))) (node (node (lf 2080563219) (lf 3211615) (lf 2080563219) (lf 2080563219)) (node (lf 1062952877763625100) (lf 139648446742556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1835217) (lf 108860778528776) (lf 1835217) (lf 1835217)) (node (lf 8657952817) (lf 127558247841886) (lf 8657952817) (lf 8657952817))) (node (node (lf 103914654638221) (lf 1638539) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564839) (lf 125358553464916) (lf 1564839) (lf 1564839)) (node (lf 123709890977949) (lf 120955675049996) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 122056528871456) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008894837821505688) (lf 1134993976845107230) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187741) (lf 7822194192156302082076) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890896033) (lf 8560280119092047478796) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658083961) (lf 120958896275516) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1188972293469052934) (lf 3326251) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 6789194545579406164104) (lf 1117015865977405536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12027736550504854511682) (lf 1135017069340753972) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 1343524) (lf 1925227) (lf 1925227))) (node (node (lf 2214797321) (lf 3285391) (lf 2214797321) (lf 2214797321)) (node (lf 131403384938639) (lf 126455112319016) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376365269) (lf 87970057289736) (lf 16376365269) (lf 16376365269)) (node (lf 1007733) (lf 7305703371390492999706) (lf 1007733) (lf 1007733))) (node (node (lf 86441664369572614550798358) (lf 16912572540) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 5829873772398985314328) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 8781343810401557757964) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658419772) (lf 9445777888822361391136) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274378863047984037892) (lf 864785690951942188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 9298023790048298139676) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442787) (lf 103363622961166) (lf 15772442787) (lf 15772442787)) (node (lf 141304359002361) (lf 120960238452816) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 140753461313646) (lf 1106053)) (node (lf 8412526040113556504708) (lf 878307492533633076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 900822190659158046) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 8191147080333092323342) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 147337511141389) (lf 3309885) (lf 147337511141389) (lf 147337511141389)) (node (lf 3020201997) (lf 92369177608216) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 8265105231896812109908) (lf 745551) (lf 745551)) (node (lf 130307900350637) (lf 122058407919676) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 120407194837147) (lf 3473789) (lf 120407194837147) (lf 120407194837147)) (node (lf 97318524526761) (lf 13423247412) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967193) (lf 140746616209416) (lf 8120967193) (lf 8120967193)) (node (lf 7852564533) (lf 8560181047596826542106) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140077751713934) (lf 774704907143184412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 137451571470490) (lf 1144024266716463128) (lf 137451571470490) (lf 137451571470490)) (node (lf 1144036915530088606) (lf 9445471633052583362572) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445872513900345131228) (lf 8191345250811324891172) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3326223) (lf 9445804936808404729936) (lf 1089541)) (node (lf 1384489) (lf 109964250579008) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 1135017068535447592) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1071984270166769830) (lf 9445723835731228196878) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 86871016292486) (lf 3293515) (lf 86871016292486) (lf 86871016292486)) (node (lf 130304007577765) (lf 95667980976156) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 8190984947447971807240) (lf 6375989319) (lf 6375989319)) (node (lf 131407344877742) (lf 127556637229126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 51129237069837) (lf 11543863340) (lf 51129237069837) (lf 51129237069837)) (node (lf 134702859460773) (lf 136352327729216) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555816989) (lf 8190993956846249820172) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 8191147090228696973344) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625756967207516209176) (lf 1026927927893983260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221912093) (lf 6346436651858344083484) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 127552744914956) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 8117504237917893689392) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289447) (lf 138551888470140) (lf 128104984289447) (lf 128104984289447)) (node (lf 7121298999747529801888) (lf 9298023798844391161900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835915977) (lf 96767761055776) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893319) (lf 3342687) (lf 10268893319) (lf 10268893319)) (node (lf 7449485359) (lf 123155906297886) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 127552476479496) (lf 14698586323) (lf 14698586323)) (node (lf 7315726385) (lf 130857722298476) (lf 7315726385) (lf 7315726385))) (node (node (lf 846764701413228684) (lf 14362435670) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 130851279847436) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816731) (lf 140748226822176) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008911880453062808) (lf 878304193193394216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100906021045) (lf 7084333436405832597532) (lf 139100906021045) (lf 139100906021045)) (node (lf 1013431976714698912) (lf 8560289126291302236172) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658083905) (lf 140750105870396) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 92919001325701) (lf 3309873) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 1144037463741677664) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127007083520135) (lf 1135017069743407162) (lf 127007083520135) (lf 127007083520135)) (node (lf 876643) (lf 127554355527716) (lf 876643) (lf 876643))) (node (node (lf 828750302635278472) (lf 3482023) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1071953480082833550) (lf 95669054717996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118211661586583) (lf 8117306057544056471560) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 8560081968405024210970) (lf 2056437) (lf 2056437))) (node (node (lf 122606352326811) (lf 17047249022) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526425) (lf 8264852997332330070040) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 6936696424625011425292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 96768029491236) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99517413499043) (lf 1008913530458210348) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 1117002669220626460) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328477483045) (lf 122055320911886) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304358969537) (lf 130855843250256) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 9445723866517553774662) (lf 1597573)) (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 900818892795314216) (lf 17114325179) (lf 17114325179)) (node (lf 13208364209916567371814) (lf 108861181181966) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 85771370446980) (lf 3440961) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315234829) (lf 105563317338136) (lf 7315234829) (lf 7315234829)) (node (lf 876635) (lf 9298276029010826690656) (lf 876635) (lf 876635)) (node (lf 130307833233580) (lf 140750105870396) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 120407194820755) (lf 3408255) (lf 120407194820755) (lf 120407194820755)) (node (lf 864788446912544936) (lf 13423296570) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 8707854069482969071624) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 8191345245313766752282) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793629) (lf 878300893853155356) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738222026797) (lf 8265105198911463276568) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329693) (lf 8191147079233580695564) (lf 70925010329693) (lf 70925010329693)) (node (lf 9335178535360133824700) (lf 103365904662576) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3277083) (lf 8781695135152958406748) (lf 9463472261)) (node (lf 57727649128485) (lf 1008913531800387648) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691323553) (lf 9150539916047970631720) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 96767358402586) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1234031379621265427) (lf 3244369) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 103915460010125) (lf 13423050780) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 6493893499862860808200) (lf 6375989263) (lf 6375989263)) (node (lf 7449976937) (lf 127557308317776) (lf 7449976937) (lf 7449976937))) (node (node (lf 51131384602653) (lf 11677491246) (lf 51131384602653) (lf 51131384602653)) (node (lf 134152768102564) (lf 15034024032) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725987057693) (lf 84671790792716) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754200461496) (lf 8117414157129253093408) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 106113677910169) (lf 1134992877333479452) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810925) (lf 8264898035527627112476) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010214945) (lf 8117459182130410602508) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153061709118554302) (lf 8560280138883256778800) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13355835527) (lf 3408169) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 1117009268907638868) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933327044768) (lf 9298167914032467279916) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899561) (lf 120957017227296) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546503) (lf 3457381) (lf 10671546503) (lf 10671546503)) (node (lf 7449468943) (lf 94569274638376) (lf 7449468943) (lf 7449468943)) (node (lf 14698569875) (lf 6493947543058389352456) (lf 14698569875) (lf 14698569875)) (node (lf 8657903697) (lf 6936696432321592819738) (lf 8657903697) (lf 8657903697))) (node (node (lf 990895282651873420) (lf 15033983072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8120639541) (lf 138553498501216) (lf 8120639541) (lf 8120639541)) (node (lf 1008927827197329564) (lf 6493947545257412608012) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9372081034554964132026) (lf 8560280130087163756576) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15235080355) (lf 1026927928699289640) (lf 15235080355) (lf 15235080355)) (node (lf 106115557138605) (lf 8264952078723155656732) (lf 106115557138605) (lf 106115557138605)) (node (lf 1153045214430625952) (lf 8781695091172493295628) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926889590849) (lf 8781695117560772362300) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 756688309476966532) (lf 3473717) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7181033517) (lf 1144039662764933220) (lf 7181033517) (lf 7181033517)) (node (lf 1035937878814244998) (lf 8265105220901695832128) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16846266603) (lf 103365904662576) (lf 16846266603) (lf 16846266603))) (node (node (lf 828750302635278472) (lf 3375481) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1450033) (lf 13423181868) (lf 1450033) (lf 1450033)) (node (lf 118211594469526) (lf 8707655911099364409352) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056403) (lf 8560136011600552755226) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326799) (lf 878307490654584856) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622809) (lf 9297915701458217795608) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 8560009903114404757516) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180221) (lf 103365099356196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 95119098552453) (lf 1135014320024813612) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592315) (lf 8265105201110486532124) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418583777316) (lf 140747018862606) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 141304224555201) (lf 129757136912476) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 548869) (lf 1157564758855778496) (lf 130856782774366) (lf 548869)) (node (lf 125906229502117) (lf 1026927929101942830) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 8486529180390187106332) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 8559982882616152113166) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 900812294652502148) (lf 3506487) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1342130966965354530) (lf 1135043458626453624) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 128107132035209) (lf 9298276011418640646208) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389501035) (lf 127555160834096) (lf 8389501035) (lf 8389501035))) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3288719401) (lf 138550008840236) (lf 3288719401) (lf 3288719401)) (node (lf 5839167513) (lf 108860778528776) (lf 5839167513) (lf 5839167513)) (node (lf 8121131109) (lf 120956614574106) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218043535) (lf 1035935126880305176) (lf 122606218043535) (lf 122606218043535)) (node (lf 105016045559963) (lf 8412526029114077249560) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 6936714439023520940044) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653533) (lf 114360215797796) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3293453) (lf 9445804931310846591046) (lf 1204363)) (node (lf 15503532199) (lf 109963646165050) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 129751902421006) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1215997190170861574) (lf 3227975) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 59926672416781) (lf 125354526933016) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 76974940848136) (lf 1794187) (lf 1794187)) (node (lf 8523735143) (lf 1900648) (lf 8523735143) (lf 8523735143))) (node (node (lf 8043618171440365453450) (lf 13087473688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105564995944616) (lf 139650460008506) (lf 105564995944616) (lf 105564995944616)) (node (lf 14967070931) (lf 5682236762817187397644) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 6936714450018637217824) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528777241) (lf 109961632899100) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 9150620972045170425880) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 7305757406889440149516) (lf 70925010329681) (lf 70925010329681)) (node (lf 14093889002893577273406) (lf 122057602613296) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1006706695) (lf 3178785) (lf 9445795942803289505896) (lf 1006706695)) (node (lf 89464347790445215167578120) (lf 1135012668542779456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115557105825) (lf 9150611973642008690728) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032805) (lf 120956614574106) (lf 8121032805) (lf 8121032805))) (node (node (lf 1677910035) (lf 3277149) (lf 1677910035) (lf 1677910035)) (node (lf 1062952877965025444) (lf 126454307012636) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15034097864) (lf 96766150443016) (lf 15034097864) (lf 15034097864)) (node (lf 7449944145) (lf 129757136912476) (lf 7449944145) (lf 7449944145))) (node (node (lf 103914386186381) (lf 13087752250) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 17047289982) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 1146892) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615675) (lf 108862389141536) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454621) (lf 864777999202385950) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899516968988) (lf 6862963500321660567580) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025113761) (lf 8781587004781436207116) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023841401) (lf 8707908134668730171440) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1188963496369373188) (lf 3244331) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128105521225897) (lf 1144031966183538774) (lf 128105521225897) (lf 128105521225897)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 1049465172316979368) (lf 140748226822176) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 18143619768329) (lf 3539303) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015240155279) (lf 13423149096) (lf 105015240155279) (lf 105015240155279)) (node (lf 14765695186) (lf 8191047997842755108872) (lf 14765695186) (lf 14765695186)) (node (lf 13577380159482921549872) (lf 8707583863400931000346) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 34636831121423) (lf 16644137080) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639529) (lf 138555109113976) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 8191048000041778364428) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727329366109) (lf 9445732852826087604256) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 55528894308389) (lf 878297596391964716) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 9297996768450533867548) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789603) (lf 84671925010446) (lf 15369789603) (lf 15369789603)) (node (lf 8658034753) (lf 129755660517446) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 140753058660456) (lf 548883)) (node (lf 8412526040113757855906) (lf 1144021519413788718) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 7822176178857304195102) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229092) (lf 96766553096206) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3522875) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 1144052856904466556) (lf 3288702989) (lf 3288702989)) (node (lf 127556839325832) (lf 1035953272043389028) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 108864268189756) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10404369013426501148690) (lf 3391869) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362477613) (lf 123156980039726) (lf 4362477613) (lf 4362477613)) (node (lf 8120967253) (lf 127552476479496) (lf 8120967253) (lf 8120967253)) (node (lf 8389566549) (lf 130852219371546) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843104918) (lf 711654512359882780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222637210) (lf 8412580072309605793816) (lf 104466222637210) (lf 104466222637210)) (node (lf 1008928926708973726) (lf 8191093036038052151308) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139104664527037) (lf 130852890460196) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3244303) (lf 9445732879214366670928) (lf 1597587)) (node (lf 15503581351) (lf 1135009370007896122) (lf 15503581351) (lf 15503581351)) (node (lf 70922862469153) (lf 1026930677478359080) (lf 70922862469153) (lf 70922862469153)) (node (lf 1071984270166999238) (lf 8560181040999756775438) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 9961593105864873598982) (lf 3195211) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 59927477723149) (lf 86871887822876) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376005711) (lf 6936606350433440595976) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 114362497499206) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 33537319477275) (lf 13087522846) (lf 33537319477275) (lf 33537319477275)) (node (lf 1387172460663054372) (lf 123158187999296) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 16846119067) (lf 6936615359831718608908) (lf 16846119067) (lf 16846119067)) (node (lf 8658034793) (lf 96767761055776) (lf 8658034793) (lf 8658034793))) (node (node (lf 87046201075363972919820312) (lf 963877533110681628) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738221977645) (lf 8264852999531353325596) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 114358605185036) (lf 6510321697) (lf 6510321697)) (node (lf 141304358887647) (lf 140749300564016) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3326241) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 123158725681248) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197695665) (lf 9297969755648862617644) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835916005) (lf 130852219371546) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838725143) (lf 3244383) (lf 5838725143) (lf 5838725143)) (node (lf 8707709976289488437388) (lf 92369580261406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034097864) (lf 114358336749576) (lf 15034097864) (lf 15034097864)) (node (lf 7449747505) (lf 129757271130206) (lf 7449747505) (lf 7449747505))) (node (node (lf 121506840682637) (lf 1638595) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564823) (lf 136353669906516) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 122055186694156) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 127554087092256) (lf 16980599003) (lf 16980599003))) (node (node (lf 8265006124671624773784) (lf 1144001176099864606) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472891) (lf 8264916049926136627228) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474209) (lf 8707854071681992327180) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808609) (lf 127555966140476) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1188972293469052932) (lf 3440943) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8560118009301034123428) (lf 1135030260728823904) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027664488512300269574) (lf 9298167918430513791028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 108862657576996) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410057) (lf 3375473) (lf 3825410057) (lf 3825410057)) (node (lf 131404458745999) (lf 136350717116456) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 8117288043145546956808) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 7674638252865355120666) (lf 958563) (lf 958563))) (node (node (lf 88521357615255) (lf 16912449603) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 7084252369413516525592) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 9445426597056309575692) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658288700) (lf 8781713116566119088160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88255274414894044026257412) (lf 878307491996762156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905906333) (lf 954873082634993692) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 1163278) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 122059750096976) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 9445669823322025230406) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114341567) (lf 8265006123018195828766) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611172) (lf 8560081961807954444302) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1206988891270258692) (lf 3350935) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315234853) (lf 94568200896536) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 9150548947436481200212) (lf 876623) (lf 876623)) (node (lf 139104127639725) (lf 127555966140476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751783085) (lf 123157382692916) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 8117504225823265783834) (lf 7852433461) (lf 7852433461))) (node (node (lf 1318945) (lf 878296495806578716) (lf 1318945) (lf 1318945)) (node (lf 137451705688218) (lf 7896161310237346398232) (lf 137451705688218) (lf 137451705688218)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 8707854084876131860516) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3391763) (lf 8560289170271767347292) (lf 872488965)) (node (lf 22542605918217) (lf 954870336271843392) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268019740704) (lf 1144024267790204968) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1071983720075411622) (lf 9445777878926756741134) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95667109314694) (lf 3342667) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915728511117) (lf 98966515908636) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 8781280757807751200776) (lf 7449731143) (lf 7449731143)) (node (lf 139654017663150) (lf 140750776959046) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 51131384569883) (lf 11543273516) (lf 51131384569883) (lf 51131384569883)) (node (lf 103366442524836) (lf 138551351017536) (lf 103366442524836) (lf 103366442524836)) (node (lf 68725718605909) (lf 8559928838321111941132) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 8560081971703559094304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357631641) (lf 1035935127148740636) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311917) (lf 6420223628153316507676) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838161) (lf 129751768203276) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824383) (lf 8191291214212866113584) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 963886881576763476) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595545776) (lf 1008916279237279788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835915945) (lf 103364830920736) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429659287) (lf 3514795) (lf 14429659287) (lf 14429659287)) (node (lf 61026184060943) (lf 136350046027806) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 129751499767816) (lf 14295916691) (lf 14295916691)) (node (lf 8657936465) (lf 140753327095916) (lf 8657936465) (lf 8657936465))) (node (node (lf 990879889489084556) (lf 14362894422) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 140746884644876) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 8781541979780278698016) (lf 17114816699) (lf 17114816699))) (node (node (lf 303139) (lf 878307491728326696) (lf 303139) (lf 303139)) (node (lf 103916399599773) (lf 6862999529118679597084) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564941984) (lf 8707863078881247084556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023611969) (lf 8560181066288524214332) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 110511187370117) (lf 3375413) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 1035953271707844708) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 127008023044231) (lf 9150539925943575281722) (lf 127008023044231) (lf 127008023044231)) (node (lf 1007723) (lf 129753378816036) (lf 1007723) (lf 1007723))) (node (node (lf 87971199107208) (lf 3539313) (lf 87971199107208) (lf 87971199107208)) (node (lf 1071961176731410574) (lf 98967589650476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976533143) (lf 96766150443016) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8707655920994969059354) (lf 2007267) (lf 2007267))) (node (node (lf 88521357582479) (lf 702645114081869848) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711688377) (lf 7084306412609045069848) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 87970325725196) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224768221) (lf 8117360116132747804708) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125905692565667) (lf 1026927928967725100) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401632412) (lf 1135017067730141212) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418583777378) (lf 127552879132686) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304358772929) (lf 140751448047696) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 8560289158177139441734) (lf 1138823)) (node (lf 6912598055) (lf 1135014320561684532) (lf 6912598055) (lf 6912598055)) (node (lf 12819226783) (lf 8264952085320225423400) (lf 12819226783) (lf 12819226783)) (node (lf 13208364209916567142438) (lf 114358739402766) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 94567463469188) (lf 3522881) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538393350181) (lf 13423018008) (lf 33538393350181) (lf 33538393350181)) (node (lf 1486246157188972610) (lf 9372063005305799114848) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 138554371817644) (lf 1622086) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (node (lf 864788446912544936) (lf 116560715481146) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967087323) (lf 8560289124092278980616) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 8560280126788628873242) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749209) (lf 837755301926486044) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026781) (lf 9150548914451132366872) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051105) (lf 8560081960708442816524) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872510601273245884) (lf 8707709976285125509168) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074084997) (lf 3293467) (lf 9445777921807710224476) (lf 11074084997)) (node (lf 31338833158153) (lf 1026927930309902400) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744817) (lf 8265105207707556298792) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273498665) (lf 103364428267546) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3260753) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884133) (lf 116558702215196) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 78074452492296) (lf 7449731087) (lf 7449731087)) (node (lf 8657952877) (lf 129756331606096) (lf 8657952877) (lf 8657952877))) (node (node (lf 51131384569869) (lf 13087653934) (lf 51131384569869) (lf 51131384569869)) (node (lf 134153036538020) (lf 15302459492) (lf 134153036538020) (lf 134153036538020)) (node (lf 68725718556701) (lf 87970325725196) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905574121656) (lf 8191201133424225517600) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 123705863954585) (lf 1135014318951071772) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810909) (lf 8412471988117571960860) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212113) (lf 8707754992490189996044) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153061709118423230) (lf 8707854091473201627184) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 1135023663659057236) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602263833815416992) (lf 7084387492795500675124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474212521) (lf 122056528871456) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429708439) (lf 3539301) (lf 14429708439) (lf 14429708439)) (node (lf 61026049777679) (lf 95668786282536) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 6936669400828223897608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657903665) (lf 87971265249306) (lf 8657903665) (lf 8657903665))) (node (node (lf 990895282853224588) (lf 15301959780) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362543145) (lf 139653010145376) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 6936669403027247153164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 8781641058972081029152) (lf 2072701) (lf 2072701))) (node (node (lf 124255955353763) (lf 1035935127954047016) (lf 124255955353763) (lf 124255955353763)) (node (lf 106115557138589) (lf 9297969746852769595420) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 9445777877827245113356) (lf 6913040483) (lf 6913040483)) (node (lf 8658067553) (lf 114362497499206) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 900803497552822404) (lf 3522869) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7181131821) (lf 1117019164512288870) (lf 7181131821) (lf 7181131821)) (node (lf 1035945575395639430) (lf 9150593972437638709312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943843) (lf 1441840) (lf 16040943843) (lf 16040943843))) (node (node (lf 101165808427144) (lf 3408249) (lf 101165808427144) (lf 101165808427144)) (node (lf 26941189365801) (lf 116559775957036) (lf 26941189365801) (lf 26941189365801)) (node (lf 122060220711062) (lf 103363220307976) (lf 122060220711062) (lf 122060220711062)) (node (lf 1859795) (lf 8707709964190497603610) (lf 1859795) (lf 1859795))) (node (node (lf 122608365609119) (lf 954870333587488792) (lf 122608365609119) (lf 122608365609119)) (node (lf 9150449853405299277976) (lf 900814493674995736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 8707583855704349605900) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 7305757420083579682852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125905692598437) (lf 1144021519279570988) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592303) (lf 9371909845535072895004) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132963) (lf 5903651735997144842254) (lf 130307766132963) (lf 130307766132963)) (node (lf 141303956119745) (lf 130856648556636) (lf 141303956119745) (lf 141303956119745)))))))
set_option maxRecDepth 524288 in
private def p40774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234044917b1aba04ec778440f8ffe1fdc3e29183032e0234044892d12e6259c7008e15081e1d1438285c10f4e246448e891b12222434446918502b643f44948945075a461e0808384a30b0e643b7876d0d1a24d41f183cb125225140988384a30745d40cb808d011606342c0918312aa252420a87ff0316259c069850d1249460e0cb917522ce25228c0c08d011645de1a583470315459e046808b22cd45d60cb91751d161f2c8bb911f12e545de8bb892ca2eb1f148bb9175032e0234044808b125a447c0c6856512e61d148bf84030f4e249448c81a506c2246c494889902b60e64219517f811a065c045917d81a6062c1a380f8a2f704b40988d9aa2f3246c48c5177a2ea109c0cb808d011205840ab9130a2eb45d42e087e11d1545d68ba8ef3925a3856046808b1c023bcc0b18e149c030234045816502d238028bac197011a022c88f818d0b823a2c3e58972a2e70dec39d51718a3a05ac084516f869e11728b6c1c708b545ae21082f0a2d31c748685167882a11741a5818aa2cb41bc40f51638cc2310a8b0c0df09a613f28afc41f05e20d440c5515d914e23ec417515b9196242445c489f913e228448b5159832e02340158029002e007c0459157031a162c211818b173e25640d48924a2af24b40d18958a2ab24b40cf892490f7240c43d488b9236222a4bcc1a312f1454e0cf81a91395454611182f1068e09ba8a7c41f05e145362ab9130a29708041f85131925244c44964d29811a022c0448d7b1ab205ac6945149826a3902180c3011275451e4a489670fa225ca8a2c2270c6544ee209913aa2871c841b983e104020ce243cce591a8e04b4720480f901e21e419651418bfe1c0289fc191065944f61bd90f0a277088c18c82f09513197439d4a6b95121f4c5355139882a117289bc22305f5445e37e87989883108435a4a4394861f9c3f28a3a94e729cc62051138fca445a842c245068a421442d4a73a22629ca88ec13f1d2d21fe20e911c9023204443f51358fce2522899c74b0f7544c60cd89489cbf02340448e5f2262353c0968e48a26302340458169225f05946f3512d8fce268a876c557038e43b2895c3e106d644a6392833aa1db023404490ec9cbf02340458de91cbe449e0b58e38a24b246c47e512392da1f744a4486191ea2182890c45d06920bc288fc08d0116160c0c6511d811a1d5c1cb4a7394961fa4539511b913a24064818900a2331c843cc51178f9a29ca88ac1a1138d444e3e787d1147543f604690fca2231d2c3cb510f90c223d4482510d86d60cea0c8d0f711fd06360c6834f0321442e0d691099042441e4858848a20b1bec3ca50e188464382881ce3f026a3a4a771c3831dc544063928798a1ff204444f50fd88220e3a870c08d0116037c87048f98e3643ec1a4873a90271c7c1b8873a8de7204c47c86f2a1f7178c31950f9913643de4888878a1eb1d5c3df4881902622041a250f3913a217e481885e91c3246c47050f18e321cea479c8f511e543be09d8e38a1db0f9c0ad50eb8e520cf2218c899086143a621087c105ca0d4a873c74b0f2a0ae43cc4a4394861fac53550e581c60d4a871c135025a3972870c58b0329437e3ab8700a1bb3eac3b08fa4a1b70a5414b8da0950b2a1454487cb148543667bd829d1b090bde470891b10b50bd617a834d05ed435e06880faa1ab035c07d50d383b208ca868c4d309d1433e29281228f3f05cc0b783528f371e7c37a879aa19b1d441ca50cb81ae432626984fa8c2f1c6c61e46118e461e7222fc22b0bd618c207fc6110dee185a07bc0ff069603da22dc45f068e116a863c71d0e7d43161a3834d04e5430e3fb90c1882e1efa85fc37904e942f602090ac889f113c21f8352813f02241608041013d42ee1b9827521730d3422b486f86ee1d02170c2e1068a21bc481888488fb119423e4c4386f61d02620ca8914d61f5c52144ed86e60de40e944e789ce1be42764c3f8dea1bf427242778566027a138c271069209da61ec37b0e7d2e7e06980d10b1e129c0194b9997322e6c5cf8503174130ee1be874098730df439f4b9d973a3104621850318792e765ce8c3f0a0a30ea5cec5090a1e30e25cccb97173a14145cc4b978a12143c5cb50b7811602da85ac22f2167178c31850b18e361ce2857c4fb0dfa1efa438c821121621c2856c089013d42ae4848862a1530dac22c50a7904a231e47688c690d700e41208068901b203443550a5806200a4851c6790955215e4698856a143149c380509f8f1a1c0284ec6790d3921964858864a137013c84cc2d70155425e055906da0da219284ac52b095541ae01d906b0125424e11d9091809a01a2847c67305aa0a0a846c7190e79422e011801b211309a4040508786f209ba451c9091145421648d8880a107104c17d508184b6020283fc8631212207a83ec04f015541ee1318080a0d3108c3a59068a0f302ac83bc497050541d640f9073921220aa838c0f106a541be4848838a0db242c416506b83da208c42ac8fb10a941a62c187ef0f7d419e1138352a0cb10743ab8392a0c707cc1018032a0c30dd40e180f8a0bf10040d18436a0bb1ac482dc22f0c6d312631d8649189141661138630a0af18ec2ef85f8a0ab035c27d505384ce09541a9505180be11fa827c357073610ca826c5df0c3907f60f881fd0065412e1ab83611711) (q (ReplayFast.packedGroup 6 0x19c05480e502c20732919c053246548d621e82e9064948ce02a8352a31302248c45231a2f6019c917c365210948b628f85c30b1d0bde17b8244a35702240a791aaa457141c033481d912e2072914c03b1cd5021e1348085810a005404352278b961332912c49524471da42a25221809a45ea90fc0ed0b5e06d290ec04d1dc1085e1308352841f085c00d820e816f022c02d82ed016d486e390879ca43306041a952178a421c0290ac15b156509ae1358352a20f203441f4889868a2284444483b921620ea462c1b5220e2312909c66b0cd2178c31b52118e662022901c03f04c6085a77dc08b0a5606149014d5f9df635d46af81311b513bee908812d02763bea908cf3d026a3b72907c8171043242c410520d83fe09c2905c42f0ec22cda904c4670955481e2178e9c9fab3f343b08fd49bcf37cc09b8de6a40b147c2ae52038246008405a52018eaa1efa8c0c037230147fe410890b102e3b8607680669ab3356409c812f027a35926accee1027e04dc6ac4ee19af204cc77051fd8ed22cda8fdcb39165e1f3c59a51f9892a1d948fbc5b50a8925ee20f897a835721340d548e5920623928facd4b027e3ae28f9c1d1039a0dd422b51f1802a235a8f7c5c90f5e20128f6c4d30e0147ae39b835291230e0c24a8890a3d30b4430c86b8a3cf043400682869107220c1a24f1b87063c6a8f2c0230421235e011820c908b235c42251e381da2a728f0c2d102c202e2448c3c3021641bc4484e45870639128efc0d322994776076806ca3b705948ecc5a523af03b40d651d5a33222ea8e9c375103311541a780fa80df23ec40c806d80de000403651d1869e1152439c81911f621ca8e7c825109a06d28e6c58d2397037c27e51c98b7e13328e3c22305e520e641c8909108d47161be8352a387014485b4ef18a3e3bc2427c897109d470625586810cfe1c0205cc08b017146fe21481b0a37b17048ca87af0ab645842c651bb8b8e13328dcc02f0955459e2e49166a36f1ee42c851b5807e03cc12f8086a3671bdc37d879ca3631ebc35b51af8ea20e428d6c4690e0146ae01e809ca1f3169407681b490c701ac87c8862a3530dd422a51a78b3a15128d2c5d10999468e2e684cca343165c266519f85a20a0a8cec7590721466e2e284cc912723b44494829912e20a2426c8ed1099466648588c4a317022c8c580150169465e16886b6a32b147c3d785c10b21464e3918796a31b02248c65191827a15128c7c08b231b014405a518b811646260a7809ca30b00dc04951838c4a1ad28c0c091103e2084484890b1072205c084800900d145fe39a8700a2f700dc034483d91da20f28bac5ab0b723d2a8b3c7af0b211de63bc87850e01457e158831ca2b3110422883529eb716ac2dc8f5aa2af16ac71051558b6e400243ac8d310e9454e0be858ea05340a481585a10b5640ea815d0292056166481750298b4616dc2d690288147009c00c80a2a29b020403f837901f144d60bb817b06a5449610e904ca2470de407e5121894a163a88fc0db09f543d620e90f4951b0dec13a4a858e8a1f2435587a494970dbc19d4a47950a2a3452387c714952a363e887dd151944560eb906aa1fb019c415c82b21f3242440a50ed86960d1c0ca4ef3a246259a778c5c30abd38560238e0181262084485881700cd22de45b849e973f024c26289cf9052225c46049cb88360e3a4c1c41708ad25ce411806912ab23ec40c492592ce1f6c4ac488d85e208bc359440f881e25b44468955032e0f9c4b9845a911b22344aa8197139624944b9c98312aa065c3f889731de5272e4c1840f094e3bc44de4983881e25b44468955032e1ff4492d167125922364aa81971c2a260c494819d033222344ac89250b820dd487e49839c2a25542078983032e25cc4b683e70fe2116a4c1c955081e43b44b64973894e16444c1858c9233449448c48e9921623a24aac95512e6272c0cb808d0116129c0c6858d01be46044ac8949035203e449249cb881e25b44e58973011a065c045818d0b0246044aa89cf1d161fe44b38e011249273e3e2908d228d272e8bf8972938f0234045915e92e725542078197011a02245cf89cb12e6291c8a689c692e73a2c20789730fa245544b38d5d12d9272e5cf8e8b12aa129c2c88e151396271c3eb89ce973f25542538b9f032e02340448ef3226217040ab49cda1f20cb24aad121081e065c4aa911f139a25b43f79114939b065c4aa911f081e44d43f785c51c2a273289ac40f12da3a2c6ae913512cd453670a91150b7e22340ab89a2a24325540cb911f22aa252288ac197229a17726aec37d21192e7e2c88ef293070234045841512f7037c0c5497992f228ec8a9898292f32e7c4bc897a973f06a488a4955a2b22522207c40f12b235745cf895512492e7e7798d5d081e065c5cf4ef3832e0234045818d1de525560458197011a068449684150316037c2858954973f0dd45cf80f89de3157c4464b9f805600a400b801f01ae2e7a6aec40f032e25644a4915703524604492893b81a603e2207c40f22ea2522207cd5d081e065c778845d082244848bd891b08b624ec4a2892907c609ec49a517b83322492890c40f032e3bc487ec45d069e03e2778c40f1d160ddc1ba8d5d1c2a259c49287c712e615fc700c50d12a935768c1892c9237022c2099120881f45d42078948911b) (ReplayFast.packedGroup 6 0x13bc23d539985ae02b29cbc67105220a0a9cac67105054cce093933302454e4e0068282a13312fc84c5391829202722a3c7610b6a151a9c7c35d0e614e3616e907ca7170d441795365a6ca41429c4c55f0aba1c8c3a68700a70f1d5c20e87bca70b06148c6538391661db29c0c2bb21594dfe957933d26fb20d4464537ba4d641b483e51dfa3be01fa9bcc16324954d160239344a6ef08ac2f581de84d7037c27f425784ae09aa9bac4bb106d48f605a923d216d4dce17682ef06a54dc60289254a6df141c0d6536d830e06241a9523d883e48f29b5c03f00a242029b4c4db09f94abe2cf92aea6cf4d8490e527fa43a013425a84f124fd4d960c1919d8956467409353638a3e156a9b0c8171042494a9afc4f309bd4d760fc8032a6b70d1c0c7535982ca147408453578ce60a0a9aac05900b60d4a92cc4b724b148660c1921885ef087417b9124a6a72e5c0945351808e47fa947c51b02c64a3c084534f8046084a9a6c88110b609229a5c7af0bb9483e907921ca6931194851534782c202a29a2c1690b4a4cf40d6884d10614d0e40a907326794d060308352a67b12f499e533f81ee2a4299ec16901514cee20d8390a673013c25c8163025a4cde054907501214cd633c9095811a4252999c41b235d4cc61209090a65f0dbc07e532d81da495a83cc2d303ae41e2995c03d01394ca6160804101354c9e15d80a0a64b0a8404952f78e3e4bda94ec03f25394c8e38f833aa63313c498c5321897a05ac056531f82fa463a98ec0b7226a463a98dc5cf0abd4c6625b861b08d94c5e4108092a62b19f4989c67b0e014c46394833ea61f0834108860b06754c3623882d10c321ad2985c29524d54c26278846ea4d719cc0eb926aa60f0a3c8c2509f8956157c33e909ea60b485c380867d09554bb604586790c0e4bb2981c673110d4c0644388cca5ff18c497ec6ff09f54bee33c9182905749dc4158064a5a712f496952f983b6188c2f752f786e21cf297ac27115cd4bce0168210a5ab0a8411d92d524414bc61b8833aa5df11c48ae907ca5db491c96d52eb854208ec974d185241e45ea973c00b20d54b961448092a5c705c405d52e18a5a1c0296fd24505d602dc0bd8177226a414c2268324a5bb238c45885f8a5b71a6c904c78d0ef6485c9048700a5b310648d752d78cf20ad434e52d5a41e4612969c16b01514b4640f907325752cee2788b3aa59f240c03e52cd8f021c02965c7870d352376413881f101a41cc46e52c98076075c04b907f211d48e615a9238a58f4aec962c82d10420252961c7c310094b0640f8096a57f2024403874b0f854af620e87570f8545063029140a5770b4c83e5077a0ee48c295cc7ed0f314ade25f82dd24614ad683f8282a56702d402c8352a4ef12fc93b52b18e56292a91cc03f04b60c8491a832705ca41c491c52af8a32150a838c0f320e14ab627b80e2a55720a404852a9903e0242953c6070d394a962b992a391a222a2950c8a310294a7e02082b301354a76131807ca537135c062529980ae01fa94bc80d05054a563d7858ca527036406e8032a52341cc054528f907a20c4054528d82e6049c945c391235e1bf437a928989d21582057c0af250f41b4141528583ae0a0a941c6ff0c294a063128478a2cf12948b3527f902a228c237527d802a02d293cd279050549ee919807ca4f321b445b5277808e426293ac4a50d6549ce3e18802a48f076c923527188a6072a937c45303a549b61348324a4d70b7414152698cc2200a933c1d9006549962298324a4c712742a252618c5a434a92fc52b22cd496e837851b24b6042292ed06f0a36043492dc00f106d496630d8470a4ab00fc92a5257808e019a92ac25b00f9494e01b8090a4a30bac85b524fa0a60c92926c4f111f5492e02380a8a47348e403e5249854e4612923c6010c4217ba922c2eb017148c602380aaa3f3017405d51718c4e08ca827c093000202aa5cbc757083a0e42488c2d720f9243e0b591711217002405449098c4a11f2481c25304ca0d4a47dc04f08dd23d602e80b491bb02ac005828291b700dc91848d3827a47e2465c28b21b509de0448276914314545cb446d88c611b2238c46308e111be231846e912f0ff4827488f9142223a405c903101521b644b886c90b3225c42c4841912e210241ac8971069221e485888690a7242c42948b591ea237205ec911017922ce488890e9163244446d489591a62252453c8fb114d20de48488368027242400948af9212232a24fc8b3093d22b6458849e910f22bc24f4885916a127a41bc8ad093d0d164438344901722141a240bd906e02f2009c80b0025490e046808b0319447e0a0809ca0fb12e483e4a85881a2a12867c4db223d2a261bd8a8891f3193c47c5051811a433a092c08d024904860468120824f02340934129811a04a223fc46508fd11e623284788177022c05d504b88ca4142476c3632095048e046812289bf119c26f40a18112028204dc089013511ee232847a8bdf11a42f740b5811602d204ec0890139185e32e861691a323b446852178a46485a920c4f1093e11bc457890b114948fe17190d28167022c0b890cf03a2008405f843d089a02cc91ec2e306a5454e28f85c322a548ee17586b4a473113491940cb809e118c40b882d114a019c03480a9015611bc065840b043648c291bc817105a))) (q (ReplayFast.packedGroup 6 0x547e02891dfa3be463a9d3d24d009e4e9c455551d809a13c4952846eaa37146c0988108aa3304f42cf85192445478683790ab02164784140547f8b6e13129cdc519115e41cc2cf933d02d201149cd48fb914641cc02788fb015213bca3f5517809a11c2a8ac23b00d1544e40b88212a230a3c049550f8906132a264c5bf0991543601b813b26cd542e06f84faaa131bdc27555078c0e1a8aa82c17111e9540e241807f08f6035c8a6550182764aae2a292ab119153fe06184dea9fb171426354fb81da2a5aa7cd165012153de221831ea9eb1e2435154f3888653c612c8326a9df147c2e093d48a87150c04a4405880a0a1aa76c17d11e953ae0c288f4a683017c9a054e9921e207aa73c04b110153962dd81b4a5cb208497254e3882a063c1a58458a9c30b4c05554df88ca12aaa6ec05d08f5536e1ba8458a9b3035c27e54d7869e0d1c07e54d5916223fa8dcd1b9024d534e5648abf0a0a2b02a68c04709664ffe9ff8066a99f00549a74e01808e00dc70054cd9592143c56154cba1560a0299dc1272676048aa64c4ad298f16e426254c5805a084aa61c5a9098953069a7807ca97f0e7458954bd897223eaa5dc4b3098901be0378822a97305ac92554b78552025aa5ac14f014152ce2c184230f8152c67068e270be63892a57c153013552b627d8b98a957076425084a7007e015401953e7876a0eec1d48c5e9897312c64d8bc507362f22914d22927ce32ba64dcc4b073e0e946264c31993630cc3208c30a9530ad4a1654a7808e4fe40344fdb853a0a647ed4c1582d60e0c60a54a5895e31462d084c498972f1c62583b118a1520e7cf8da09b33520c6cc52118f064842629d4a518aa313c1cd8c52a94b529462883a7189952961d083b31895034606a80d10065528e25980aaa94312cc87ec04721fa02aaa4fc64d15d5243e8379073097a243aa4ec23d04763352a4dc5ff242d526606d8032a92f18ac23f54958e560cf27b9c2af055a3dca7cfd4951f3e0aa47bd5495854a0a847c15493853e3642879c7830e4e158a182c3ff060a086c8795491896602b263ac3bf074a31d25c1cb830d122e029c7c70b271d523e4088916a91b2404478548b9116243264dc64d0c86324a64cc039192f011c0344c9580be11f25cccb991142142e64a850b0a0e326264acc970a22326a450c5131142143464a54898ca243eaa43c621242d5216a4286490c9a3242a42cc330c8e30baa41c4f11b394a460239291103d52060c2918ea8ff05842c74543a14e150aa3ec8bb28e951ee28c84af110d51e60278470a8ef107c17954758b561312a2bc82120e6515c048508780fe02041119086a8e700f49c0547182a651be15b80a0a8db0de4139546b888e0c8aa34c14520a1519e29581750b1d519683892cea8c7120c2645461870622dc4368284a8bf05c405a545d82e2463a946d28d0245516e01b8047246202a48bd80670816032417f821b11b5516641388330126515e00080a8a8ab19c41435453809a11ba879c35f21e5514611a917aa89f198461e544d845e18c2861c74b0afe430aa25c52b02495126019822906a543ce12490f3086d1d363a6874f0955103620687a4a88f00540118214a88b0bbca21c17b017151062428057121150fe0a7855ca87b201c4028719187950ee0e383df08b150e602e90b6a86f1d143d254359e961d847a854338f96100c21a543187da292aa17c725149550b633c869ea8571d2c3df51a78a32469aa14c51f0955509e01d82ad012550960008090a7b3118c9ec54238f5e1ae2a10c13b279a23aaa0fc4230f85507626f9312a83719b43af869e84ef010413b5419a242163421187bca82f19e434d485d848a21742fc40b3828a02caa0ac4a50d39504e82b885d91622172a08c059089d503e398911b086550362e09294a81716e49ff8ee0939f50244e788eaa81300dca03c13b012150164aa921ca7d300dc9f45403895a50062dc921d27ff4f5c26253fd829e4c9a9fdc525024d4fe69488814820b21944108671053a221c04a8093020a001414353138d461a743a69312a7ef097415a8326a7eb0d1c8d753f382fa07429f8c7870b9e157c9f7c4a50d354fb637f8682908b21140b653eb82c246529f4c09327cb20849f288bb098941d683a92b6a7cb013440f8823114625549f253e7806e35129f2c0670a1611ba9f1c453064d4f860b193df89664f6c26253dd906a23029edc8b920e6492a475c5b30989216642c88eaa7b3496433788aca7af207446040bd817a220a9e5c4ad2795445614a9114a7ab1e1c2ad53d3a35e04a29e8c827103e215c45184710c8618ec0f6531783ae07b2910c4ad006e4c5c91053cf914e22f29e6c9cf012148860268817114a48829e5c04d0122207c41188a312aa4886238864324414f2628d8886a78f05f492251c188ca47029e2c36f01f14f0e83993aaa78314ac0c953bf8cf21ada9dec835116d4e9639493a4a77700247705301a60215ca9dcc75107254ede01c927ea76b13c42b953b38ce222dc420886d2725101620282e0a76308d41905303896e4c0a0c3c18701694ebe2f18700a7274e4c08453ad8ce220da9d5c04f097202a2456c8a711594ea62d28169097a013c278857311aa4e9e41a933ca74b081c19c534581da4d129d1c671110d4e863d786b2a73f463420f91c2a73b06248c6539b8ae6) (q (ReplayFast.packedGroup 6 0x326ab26c4ad11d54f2e01b93caa5930a3c96455d3856a5932844c487211106461ae8190aa97146caa54a5982562962948d0b12521126e3ec95d28023004424d524d897249327b9c2a71ee5228607288a0a8770daca1d52ad80be4ab2953c2b5254d422e243908aabdf1054af7504d8c764132ae7c35d2b9d54fe01f953ea8f312e4a3c51138812444a92fc17524bd449631f912494bf0f7c52f565d8ff23572a4ac36f292950c63929430a48f19fc9234a898e362a22b2dc673050d2dae5b48b390fba2daab2cc447064d595e19d820eacab1494a6f565380ae120c84056518902132ab26c269007e181c10792d7042207640ed86a30f0e5944011964caca3121431b92f70cc95936b268082ac9f14940a2855eac9b357433542f988260be2b25c8bb2c9316e4a5d56478f2658dab22c2630109590e28c8572ac83456c2ba563f852a49e2620cc410d65571601f95c4ac7b178c3299058ac77147c2e1855cac7312b4a8b56378a4a052c2b0563582860e1c0b98120ac6705d42958143024558c616190acac5f19e435a558f8b4a13c425a8572a137013c25c958f2135420601f9080ac5b463ca3b91c2ac571bdc38d86370ccd58a61be873cac4f22eca81c4b328e948ae01e80572a0511be915846ea46f011c91b56258a9612aab11d053064d5886257859b0989530e25794c2ac3f011c99e561d808a3b82b0dc00b1dc1586625591ad88ce46b2ab5d56b10454d0e02393431dc1585e9c5818ea6cb05242928089013a006400e9364ac2b0b043505613892a1312b08c71d0e71583e032960d801607b29f4c4ad27d1582e16893b0ac13118c28c84b5106d581e35a86b908461a042c187beac0b12b4b01c955117a51d2b00c04d261157fe026881f11464c22afed25328fb2084a3e53db89664f6c47555fb84760a2c023803920f201a2950c169097a167c28c92a0abf312cc4755079902a41cc40b886520f14f6602793d8abef134c27c55f5837e01faaf9c05124a157c61508096abdf06f4a6d55ed87b24b620c8d5cf03224e3aaf5d27d0139499e232806124cd4c2625a9308abd3035c07c4f3f8d5e12aa771c08d1dc53b7676e816b1e7d579e3a3876eabcb1c343a386890ed9357e04680891ab335646af504d843e1aa482655e3876e1a3c3b655e18e0e192caefc3670e615776254808b111a0bd2aedc0df032957063b795c11225576618895d78fce3a2aa07c35f0c9a1c2c3f3940eabab106417855d38e0a193439855d18e220cb221ac3630e0a0e843a38435113e1db2ae7c70b065557363928338ab971fec1bb908c9bff02340458e09070637faae4c2971afd571e01480172b8b096c10855c38e321ce2ae0c87b0659567e046959eab7f10843e055bd88320e5aaddc4190d6d4a46014801725ee310c1094a2f8e32439a511d29124a528468bc87a4850b288c50883b3145d0436855906f050a0a0424e800d021956e645988feaa7b1084a1551658a3654f48b28094ab6f264432689b8ab6b1e2c2af55b386a20bea889c7490f4d29ae8898a6aa6c300dc023936100d156c639590d0ab5f0db43948201067956ae38f95aaab5b105422c5077903e41cc413880d20ed25e60cb924312f156ae1b8873ea61b0dc438f8338912712e498643c582660e0c04b83c511262092ad4c4a92b4f0ad434f512da25a26e283ac7bf0d6529be83a925294bf1cac8864a5994be29bc29f8a58ab4b1e2434f55a38076568614a8b9eab3f10641c7542f811a02240aa81c5285e0572acec7930d3d566e0e2855aab330a7404b52c7851e4b1aa17c4a706de054419d942f0e56156a52fd5990a7614f452f5599935214e44de559788ca119ca6c559592ba2564019559386ee1fd44c1481986ea070c40c5591804202d2ac7d15d24b14a869508572ab1b458c61d807cab170f8c22d5589a3321512ac3c8fb11714ed628c93b4ab0b04ec04a5583807e0cc412f820cab0300f4aa1557f82a655b2abec149013555ee09f8094aaf3075c847532580764c92abbc2510c52434a3c8c7910e0155ce28f9572a9cf0124a7355758662098410655738b7e1642a5cc4bd297155b6020956caae3010415e90aca3c3146c1c1954b001a4782ab7c429027a487aab6c2bd013555ae4aa91dcaad305f48c5488386de0cda407c8830e2a203aab3c1df0065559602b8080aac7013c92c525d870619cc92e5561a3aa1512aafc4a3006555767f390112ab70baca1c55598e3e292a9fcd3f900cd3f466db82991fa1479600a91e4aaaf008c22f847ca66300e49985555896e545aaa9c4832aa3015c23e554f8bc618ba950c8d5106a02a2035d2a100d50b861ff82e0a12300f4856483f809a4244950925889371264007849b2a960e0c41f880d050d55360a682b70135552e1c18137021955260a4932a814f058c0d88849108e20ec83980ad014e12540048108aa8f02fc0b78122aa8b0db419b5543829a026aaa0c05d121154fe12781d9041954f609a8108aa77429c04a553984b60c9aa9bc60b0c061c02a9ac1bb11e954ce2038888aa630dbc07d552f87ca1e6aa96c169294d54ae02e862b08f946e6046852f071646e247dc4b911f554a62dc80ed29a1549e33c9429240212aaa92c60705824272986c04f20e6228c98680aaaa470cd4380449f8ce20a6c1c1849f110a20f4406810d001a5152a90c2c30141) (ReplayFast.packedGroup 6 0x5f263c986a0ac17011c64b84b32c1602aabe3c16927555f161be80f8af870c841938413089e536abe0d2f70e7a1c6c10957bf86a65edc19297bd882e1adabdbc2e52f6d592e410964aaf771124193556589065592bdcc55509cd5ede1748352af6b016420a97a6af6741f43549478af63049cbd7c0c30e015eb68298320a62f090498b57aba11a1cf438e8560af53110c192575589025d52bd3d73d04255e9640e9256af4747fc048523f80ba0934316923e9e5716cc3b48f2aac37586c14157a18126208445d881f20e612cc70a924b034252eabcfc0ed0b7604b4bcec1ad22120242bcdc14b20a15b2e02d96caaf331fe497b579788920c7abcac7c703215e4e25988bb117222f4410907312aa494c925819924ad5e4641688212e7547ee3d091fb0fa21f5c5ad578f807e5a3a936c45324d95e360a181ca9e2f04fc0998f16987b4afca1e8c3d0dea1f0abc5c53109555e063609780a5834dd409f92c0af13123c26552818f8a5e043689030810f121c8c78087037e133a857c625250232543598c41215d5e1e16888dcaf0b05441fa578382c2512abc0c6bd0d7e40cabbfc729149510960b98424aefb008423d577ba68213dc23f511da23a3b129fcc04727f1150628c8540a8b741cc4aa945aaef30f540935777827e3b2abbad073256d5d76223975caee711cc5cc5771853a461216fc4bf008e207c411907312aa02a405582df00cd5db6bb681d4a4c30b94930576fa4b6207abb6c0d303a15dae1d98af6aeb7121cbb249098c4a242464a975b20a55da616e88dd91ba024abb3d2e102515d962e884ceae6f024c413881f101a41ccb9b80aaaec70d2417d5761890a5592bafd07124f55d7615883268c131824392820e921318944848669192a018439b83532eb70ba43d886b891b719ac33485e30c290b7e064840b05be236a086c383026604349605759827647de3b091f6aeaf14940a5855e88df013423757558b96131a9b1c5bf26c54f3609693ccaea7197c2495751897615cab72c5a52dc94dbe281936eae9f04b40d6574d80a25c6498e56b18a565ac27a1c133025a3d0aba5c1452d895d2620883cf235d5d06121883ea9f304b4a7c9740ae8f10bc0da574582aa158aba1c22f0c695d060969358ae7f1c8430a491992321e92b9ec36b06a55cee14e8092a0f700fc83d42bd80820af2b9cd439045e51dab96d72d223d5cde0059394ae6b12ec41b57338b86147c8db57258e021824b9257318d621992b97c16111e95cb600a945eae570a2c73b5543a79e4c2215ec2bd2a855ca616a867303ae49e20bec17d23295c9e8958212ae4b0d4c10b917f0cc95c8e1bb8664ae4305c4a34571f8e520ceab8ed2b106761c942b1571ba19e11fab8cc03f01e659fab70c41308ad584e20982f2907304bcb0988392dc123162cf9519027a2312b8bc65108fd5c561689394ae27105c3e0571185a25b728f0c13723c15c3e3ac8394ae1b18b423f570b825e584e1c19612ae13203494257078f6a1d72b82c7350cc94b762ef92dd0c395c0ea0288bcae031464ac756ff83b2084a9c5c34f27155bf620a83e308a95bee37f860cadf31ebc2e08806adef0ecc0c856f590ca4e52b79c0bf00655bc68878730addf000ca8d56ed82a60b1ab75c351069203e2b74c34d031d5b9e12f824f06a55b962788572adc7034c1a956e182ca5b52b6fc80d2dbb19c414b9284893f146c09b849eadb716a47ad56d988320bcab6bc02d04195b5609791beada70624b68c2ef23f156460c2959102512166338931710b21a42b07c85712aa583ab67d6091186546210bc251042d5b3605f8128ad97189c869457382ca14742b956c9825e127ab63c1492d8b149409253018a32167c980547791ea51dca1c56c3882a1152b60c147031d5afe09c81b0acd719e4b3556bd80a2017424750ef85ce02e420a8322a1c7438c8778e46a6bb082c9ae56bb841e44ac19352f380324bcab5cd05b090218c2b5bc12701864c525b0cb610c822d8ab5ad0a7012d061e02c8186ad67146c09a8544ad630614b57c0bb004204a2b56c465091a253ab55c44707f55aa6252869ead4f016c91e56a585ce02e2b51c05d11ea05dc91e56a180ba11fab4fc17102495a4e15a9692ad3b04e47494e5d9cba04fc72b569b89a61392b4cc2e702f602eab49d69305c60b9cb4bd2b32d2b11341338326ad2742dc05c832100b205ec829569185721e4c3514f678b3616c47b3568f89120202b46c2b92b394d5e0eb9356a55f04ec957568b85d65a2633c91b0906f147441b53758a3219cc9ba5687809a4962b09c51d02ca042a795d6130a893b6e79581351db55a162d485bd20755a0e0c280b4ad0305140b8959120a159fe12f807ca5c314bc97048c190da2302b3ec17d017159ee00e8031041959e63948338acef0fcc0a18396aceb1bd437d8612a56744d495940dd85d619e491d92510d6e0c8419180b901ba108c1b99066ace7055c1f8567181be0d4ab37c3f302260feab36c789285559ae312923aacd30c84191837304e5599e3c981511de159962268326acc71c84309566188860c9ab2fc4870995578e2e981d0a7b312dc9ec43c585320f1292ec13724b94a3e098928ea0f30a2c83c552d8e1a578aa07c311281d413e259904ea2cb04d48b244358fba10d2a8ec4b52a394e9e25c93a6a7cf12f4a964c9ba7ce)))) (q (q (ReplayFast.packedGroup 6 0x4d660969358ae6b04b477c5359a0de5cd40079358b09b05848eb58499012201439b87b306a54fb627d86fd27d961168648560b04317a4318572f904a2134b9781acafcb1ca4380549b8c0a526ab8ec29325095c0e0968f06a80b5014433528b84ba181cbf248c182924e4429280190246049c20d928a903b3964b8e8ea1010e207466584b71cda00e4751970311d5207640e971d1d421b04c1093910a4a052477d80190142049c14482bb070239dc767965b1182530ac10c81d1d425c74a389849117621947368e8d2fe23902b8ec81d013e608475451ff889e0c9a40ed84d103a352a75fc36f2e392076c268087103a333a72dc1850175207601b804d1cb661347a48ebd2d0e20744554e5bb09a021c6678e5b006e0134c22984d2ffa3afc14e91ff0125396ec268e5ab09f14ac0c2858eb09b351c043984d199612dca00c03728016136c2686c11cc5613636398452ffa3d3ac25c7870d45612625b94c6b01360242b1584783ae5b74a2a82d107025abac22ce6d17a23a846a39831307f4f94bfa5839896e13c4b0087a3115223442b857f185265fc2c16c52b030a048ac0cc427064d20fe01c883eafe30e0cb2d563f8a3604c48fb483f848220faaf9c4630a3252de4569600a6e30adc0a380a080d70134120806b24b14dae1b38244a6031464a8e4bd19996021e5e89301010e4dc40289699303241c29abc09f1d514c0698084c1010e1b049b58ea8a6034c0404397f126331af475453019d4e021c01f805121123a82043c08717a357cc75548cfa4ba22e231ac13304cb00eca5b408780a218d4b4c8087007a0994467807c810f014431a9699307e470c8c782e302ee41c4481808509063a7c25b84630c6a517498f808717a236d46d993011ac12f4625b846323860b4431a945d263e39b47528bd11c814c06339851d115a4c625e8c51d0ce6075cb1f46359cda18d401e9473010e01445e891c3231e4244995922b05a20b9c18a816105120adc266807d01a660b49c2954926021af4c228fe6a6033f947a790031ff6118c25b930097a32f4431a94731d512f4604386350d7a2f4297ec45f03be4bf423f4bd1a8e6402c3608ff08c1f179434186f50c1d18d66a38e6d307e18d426584831d3d18d6c1f91c305c657cc043846b0c6a463c17382d13072022c7539357030e520448182950c363aa426691c90afa438c0ab89b717a22f0425586950c92301a9abcea7052a4d5c43388a726323a92c22d00526ae600c98c5843afa2024ac20c07d069224eac1fc0871d4260f63638ea6b0770a5c14e8d88b073021cc1bc6bd1d4d393e4f481e713ed233e83882e32385021e04394731d52021c028803d21126082043ce4f119e021cc10c6c11d41596e0eb965aa4e30abc1568f7c9c9f233c7548d47010e3a8402897dd306a57cc98f9699306209a48e182d105c641c4a2e92713042393a938c0512d320b8c83882d1306a60c4af9913524e2393e7278e8cb06b0a6414a8f7c919f351cc1888cf2cbe3a82be8c8212fa160ce15c9660b063351cbfcc03b1cd9233e2588e59298e22ec4108093052a39b22b9c4f102ca15cc28e812f119a233c41d88a72ff20422132c25304ca0144b4c92b2b033096c9b882e3303160be15b8320b05b05642df818eb043114cc10566388d2128c34f96630d39369e1498da6a60319cc2789300b04b604c0af8122afe360948c757c386ee2e629b5d7fd056a4dac244943905c60b9cbf897c2b05736ac0978d7cb0531a7c351867b0c253b6e09d8edab04f0fecb378156b04b4dc412d82b501a6601c19356198ef61e3434b96189f030a5414c8f80af1b05c4bc651178df2445ac11c37f06a5393e7279823012e209c4069824a4e349c493785cf02b9393e0868e4eb04b1b2c9ab8e7ab04704cc72886cb1c9d608639b837f067e1bd439292729c8f440c099813f1c8d5fc6bf8982126e15f0e12d97f126e20b8cbe15821891223d406994f306a55f0e24488f501a65f0ac0fc2b92f755a7609d969cb03b034c0c7581b8252048c0a18390b033014405d81bd0649605e37f8630b02b160427d5757a0fe4d5a3c8c78b2ead1dfe3bf8790b02704a409183cd07ae0c9a7c9c29d1f255a162d99684b0232fac60187cb1809603e3cb980d8dee1a0ac05c3b317a53e0e14e8f82b01314940aa580786ea03e2c02c12902b93d0e55d87d51599042e39384e50dfe184a083c1070216003424e82869dff10b42dd81b09dcf3d0c77f81391dcd4f069e081269f070a647c15779841e4bccbbc551b84b209341a9490b82c6242ca8d5803914e219a7eecfdd0d963a72c00c057090611eabffc151088e0ae43c983fb2d2256bcb2c57fd856a5fc2bfdc4ad09895fe60049308afef51241168352afeb0a5404957f382763a4abe5c2992f955fc612e86072d76541abf7c31f2fc70d24bf157ed841e4bcca0a9778afd70a6474e57e981da398abf3d4df091d5f96351869d213a0c9c190867b2b96416c33257e3868e0beabf0c7190f311e7e3cf8122afbf125424b91e6afbb09a415c9658a6270ae4351878f26255f6e3b291a6a7cb12b49f257d9857253d2bebc4a50ac15f562088324afa70b4494257d19176531abe7c4bd27f148162df9204af9b08bc3324f83852a3e0aa0ed41528393e4e14a8f929e5b0a54796481d903a3b820d3c19d034e4fe2be5c29519e1) (q (ReplayFast.packedGroup 6 0x195c8a249218d4e2482c8fc6a520b511de867803308ee038427f49218f4a1ba4479892081fb018c07e4f259d3a0e0c79257d5871e1064bea591d83ce39d2c8dc34d068e09b2c8cc16b294d645e8ae92ba91932104464586d896661b20bfc17902fe5b9ac8ac6b70d6608bc319539b897a04ec9cd5913a9ae6072c88c03724fd643e20a8456a7ff01349ff590d91f61294449590b852e49aa62ac72321a1313e17780ba982b305474e4c4d989e31341e083bb18d131366278c55077e3132627c3b507720ec4627590991ca23c2af2d48d0dd1227e3f083a10866227caf255cd8e8e1db4a45d48b07091dce1b695cc8ee31dc43768772b20f0db41a959058ca242ca632cc6507460ef41dd8be698cb64145eb83c118c964161d583a917bd4f761de83ab18bd44fe385913f271d436e219911b271d436686d90d89f070e741db83af18c9361e74c8f83052e361a99ed4c327ba4cf2849c039212533c6678985f84765bf61218e7499e3341411e8cf0ad970e9cc2f425184a25b2a940c6d725015b6e0dc96fcacab0234b2a56b9832e5b6a7b3c5b31ecd53ce15894f2914308bcb5c443587fa10d2285c8a10a154c0e2319302a87f170ca1f5579851655e2c78c60331e15cce0bf9732b20700549c85369856a541a24dc3670935036e06d9368819712e4065519d811a46729c4c4a527115a1e33988ad2d0d64063a984aaa84b52ccadf80b88a8716bc2a1406b807201aa9a8d35128114e6e9cd92a1103e5092628c4af11723142c7fc16b0a3a168464f58fd806e4f9492958fb972e164aa1fc51f287d63e602787af25df1adc35982d10c324bbac61c4b33185550e25a804d0b42550aa22c0b7288a4acac7bc5c51d29589e4109626b1eb0b44936507b80ae41eaa8ac0392a29614e2ff9852b1e700dc9f258f183b663be31598a4b1db1e1cb54931a993308ec64c57ada4a2016417590ef2f5963ae01c9528a823494405b9410a7ff12b49ff58e998820bc2c73c625269263963598c412401638e24084c6a73312fc9cc54e5885e03b4a7241ab835620c2c70c037053a3852c6fc29d2ed163763b087691d3957d68c780512be92c0e583868916053ebec6e98df1f521b447d758df8db21b5480758dda016404c36f8faab1b71b6475658d9a2ba52f2721c1351c85635e3d08570b1ab146c2cc98d382d6327ac68ceeb1f4e05ac70758cf88421ef28a4d1491d45441639091050c293e7e00c802101013dce7b98f9eb19b008c00d80809f2f0a841538f96b197628417958c98826107c0e94b6b96d61f343ea87c9190d631e37f9054b18b0c641b996e0ab1f0ab41538f74a6ff43b427646ad8d5a08bcc104829a55e04ec9bf88c9000220a4a035543aa861312951d3092546563ac61c5a1098a4f3c926531b8f0e4c6a932c2eb24c95cde15382d32e6d630616194ae92175b544248847107641cc48558bf86926082c5ec05708fa58f404058bb905a2294bd958b9874e064216fc81f20e649dc16f58b7828e3beac5ad683030a564402d96d9017151a60ba9468b16706142c853af8a4e14a425287af285a1a743598781275d62c616198af8f1250b2c56d84d23f162ae09a9252b15312c4a3a5729806e025ab7bc1472ad917ae11585eb0c65498e0b193aa8d23498c34852a585165ca264fc4bd09e24a94a5e4c9b8c9a4e3a644c3770e361ffc39e4c4b8fba5bda5f2cbe5054a0a847be4be59f3a0aa47ba4be19896326c5f08bd7073a2f625f0c3af07462f825eecbe517b9320e6418c8918fe1f5464f4c898fa61fac6444c838fce1f943e68c8281ab034c06a80b4b14f40a45a98b5b0a0a2d2a8fdd1fb16bd2f961d183bb17c9629633d85eea5370364088929aadeb5bd441658a38dae3a727eece9d0dba3f728b0c51f252a45848ca58a1a16e107c05a589f9cc23b14c4ec13b1aa14d3e01f934f0105626e2bd84aab1331e1ca165897826a0242c4ac04702c64a3c00193f8ae8f16d4ba3589389b6036c06258918e3a1cf28f3cae506122b7a436c28f2b092106420886d23cd623e20b84110eb90416410973b000e0412c46c05d08f9622e0a69328b11300148475231896648c2c43c2b504ba181c1075885a7ba4e32c41c14d2a41620633c9428b0ff13c44ab587d84de01f2c3dd86901552c5e5908b17074e2d72c3cc141265561de4a2894107362522c3ac8ef28fe1b9abe8c29525d12bb6320864d15d90c7617d831ca09f2d043538b4680eb22ec45c882120e6413a038c07500e200ca901d7d1264947560768aa497d747544754b8d857e181c90141a1807a58c20cccb8d034206645f54b8d971a06745b7587396262c6c1d38b36a8af22eca2b88b8af4300dcbd0586db0da22e4afc4687a33212cc2d981310a36221c3438544b0e322e4b24586f8966058c925882d2332011c2d981310a364a3c2a2800f0d0e221ac36d07320de242a9e1d3c3103d61ae01b952898270e0c6095869a0e6619e45c9474a80312b4a005865a7462292bd1c03729f204b400497a2b0c70bacb17586182ca1474a8e55918a5656424e6c3570736273444b4bed97da0e9c5f0585f8e22579ac2ecb21162e0e6c597585b95722adc1cd8abab0b30b0c04d52c185324b02c2bc2b904ba181ca8383ed041d559e02e84650116537423e90cf0c52559ac2ac2b10f26541ac29c605260961461a4834d08b1) (ReplayFast.packedGroup 6 0x44ac1029953039210f40de81c308a6512c3df90551766300c7684205840a654c1b7812b191e391c772906111060cec11293c1313e1ca421e951b2101418609590609dcb04ac8308e47040a3b940e495c4ae3f35a46d581371b9957160958ebf192156e609c81331dbd4f061b78ebf2503072407c508182424bcc441502d83b20842723d08106de5c7c7234ee79dce40b2840c25d1105391e647836f1c8e199438f96572619391e9408c8f82564f140e490611d7e654c18b93c5039210f40de8453191e32467238c911a89323e095974b024a512c2529201099a418435b8ca3191e355a651cca31d19418694f88829fb72c141d48b229bb704cc09f8f1e994312fc33798de81eb03d44414bef95662ae41d58aca96c356e43b54aed95da2c941d48b0695db0f041d68af88cd7414c33540f594961c7c10280f52b8a418494f8aed03923282576ca4b0e3e0dbcae280f5040a3f6c21e951b15da3e7c07d4aeda562654c1028a4b0e4a1c7c07a95c51fb606f421e973d08a6418437a80e502422bb48408bef27822d825f7c7bd05ca2fba576d95314961ca4392871f20c24ac410280f52b8a3f6c0de8121087a5cf4a8d8453099e1bdc0728055045a2bb48f282b517de376a7edd061253e3286c4f8abc96c3300c76940f5840a654c1b795c520c23afc94f81c901ea021c12d8f9f16c241447728abc97df4a7c126951b32aa0c841448ca11ff635a46d5813717dd376eae286b9253e376c7ed973d32aa32866508d0e9bb7376cbc08ddcab8b09743358669040e4a06940832095ab2d7c5a9856f15a9535e74c98a31d213b96772982b1ad13b96a6b8efd02723b92a6bc133025a3d02a4fcf0b1f9e04cc6da4fd58c0e19aa3b1c7631faa3a623b1c7650ec63ff2601cbf10fbe1f246024bf1981a1f946014bef97de2fdc29c8bf0a65f4cbc7a08efd02623f62997d32f1dca04dc7ae4d7d9dca35f47a0838305322f1a9e0cf0b1ff604dc7e7532f827a04bc78f42058c7256ac1024c49a4ce18c25b0c41518912bb6118973d0c6610f402b94d6849b105cb9e4225abde06f422781d9044908165768883049a0c841028207293e2d82576cb61049a2bb4940c413045e5cf25b2c64316c93126624818a96c30814525872916c50936441825b265e220c100820506de10f48338b60840b220c102824d250210f4c835281840a4a044414c938c76191c649528184b64cba623c5f10c8e311a102c205278940b66b5812f1afd357e14d8da49923391c69e81371a9929661b780fb20e20764ae24205910617c4622843d2e7a08bc19082b5040a08c40de81d9290a070c94f84530392296431c836f099a324419d8ebf0df21bd437b87bd0c5e499c23980c528ce4a046af8bb31da21b1436e902ca50318e474e92811d31357e5358c8f194704fc7514c8f9aaa1b2c6a54a6baeee355a52cc5f1110618e4958836f003e005c0148089094e50bc6478211062e5214622833b22561bd42b08d5f039210f422984cd14b25cf464887bd14d63a74bbb8dd2992318b4119848c991f26e43258990981732443208c8e8c7f302c31f8bc298934f040904c4793c2192453c4c45988a31246238ca2994338047124bff8a7e14f45a549ab935e26ac28289ba97fb1e8c6504bb397662ffc5fe856f18092ffe2b5856917fd2ece5d78bad0ace2ecacacc05b0169655e01b8b9eb2ab016c17180bab2a70dbc208833b0dea0e42ca8d94f158614e455f594f95962d4429d8b5cb29b1b54753594bb2963eb43608fa2b2971b6c3618ff4846708cc8b8862d2d1d4e0e23984fc979b2f3c5e98539179908961b7833b01ea1ca4ae24221844a088248ec747081250dc48e829127056526a26847eaf27010404e5351806e5e4a890c03726a1327e0b4859f0a32327a357c4a50b2a448435784210b8a1ef2ca3c03b173d65162d687612d65650e0c291f8af9f05a4be75941897252f4c7c84ef094a4a52c9fcc41285564f633c80b705d6618ca4480b90d6e41a434d52ef809e12e4977569b8e7242c438c869aa39f502409d91ce993719e40a485250576028c999869e8d0f12cc0b1928f0152003c343882c8ee707ec3b9478b95921e2cc9d8ac4844308840194ac18bc6184a3c5cac915822ac424d8c9b0c9a2b2c55b87310e4a1c2455f878b292a5a6a3c5c78b06de2a4428a8ac321af154c273478b9562081c559830d22560c9c745872506761e2c2734ac1959224ac49495af156e4e3c31c8641157a2b1c11390fb0bc611cc23a8ac129a614343938a910c260de403d90d720c55a6e54885150a1a2b0c56085532d3564ee38386470e6164e63a987baa147022c85159378bba613ac9ac8f5016a016427f57ab86ee5eaac99c55707ce1e6a385c70b271e5bf69c188fe80cb00e40324cf5b2623ddcb7e8cf4b26364c47de823b1a3564c611e824119f164be2f98ffaa20f0e0cb8581d7220e51522b9c4b50ae5600ec019600b25b0e0c786592b88ca123ac94c3831e15649e7be83831dd16476324991c8bcf179c0ef4c6f98de0e6c64048e98dfe1bec2984691a33223a4348531780724c5ac92c3831dbd5e2e33895f3896a57ca2f6c03103be1bfc37d85ed2f15542637f95089853190c31d8c28b24750f41924c478c86311a791c16902c63c8aaf2d5e50e61311632686410c8e311276ed48d0e61382676e8e08b243))) (q (ReplayFast.packedGroup 6 0x63ac1cc0610c5a11f2c15c5ab173d385606880f8908b19e4b464345831e108c35c86b70bd218ca077c037230a12e470a881f11ba03a4077907311460b6c16c8345275649344225829899a132c175943932795ed614798892a215e0624994dcaeef14cc87157418efa1c02945c2b525155cf6175825104ba494405c8325002a008cbda570d95620c4455d570388221ff41e78458adc71fb4a1556df86ee1ceab43c3770ffe6242b2dc4172401590e22c95ad08220492af3c41f2dc5578638883b30655572638e9628ab8b0fb4880488387ba220a978c71f25e1557e08989caa9331c7c1b8833c81c30384a4c5559916a21f29dcc3db277154c6c9c91330d3d5336149965aa92b09a4bb0548b82a654822d1c5a330714f1622991eea78319bcaf953238aa61392940c673096e22da8c3c647168544fe33784bf116d436616e90d380760a5446e5081a0e64de2830d6df104d415683988b92c4140b632c84ca95ff011c57f4fbf88c612dcb434f97a61641b495b4f7785e602e27adc0372e81167e2cf9642906755e4406883312213cb61f781d49dcf0e6c0c84edb86ba44fa592d06d29452bfe83994a2957f0b44a51488b96320e6c59245b58b16108c06f87bf0dfa1402151c40b01922202112c5b10b6a3d2203bcb5b16ba1f1c5af4073aa62089403b807307be0f8415185630e5213a4290855e8547139c03983df278a089422383e105462bfc55f8e8285470dbc03983c907be4f140de843b00ee43ac0fc820b054608944458edb2b5e2e7276dd597246600cc867944b31252bfe03983dd044a0a8c57f488b804e007c273888a95ff0c3457f4e4797ea19345dd4d9f85220a746cb4c0d88d2128c62d4913890e184a17fcab505fe2aca0fac91303ea3002489c9130fbe30326b8c75d235931dec1480fe98bb121c07f4c5998b230440988d5b052e35aa579c7c715e5316e34f8614911f223c14782951eed316614a8eda95af2b5c6d84bcd95aa351a58fd0e3179a353203bd53100e60f7403b949506de2d4458f80f896a300fc5a84c239cb204c47204bcd9a7e04c469e4b4d852243625a5c03d01352b56751813b1cb114f614e8f2c80ef089403b424d882a104c7234077854601cc1ee8aff00e60f7c1f08abf054601dc03983e1167a2d14126868f169a2d8a126cb4b049a3b1a151c71f00e60dbc151407780e60dbc03b871f0547316c39e407780ee01cc1ee83df07c20dbc15192810a790a8e03b82a31696093403983dd07c22b545818fbe80ef54c41518225179a2d2c126807307ba0f7c03b809b15aa3efc14e8d9a95ab0dbc56a4b4d8a1e2d325e6c07307be0f8455f42a386de0a8c07d453d979a14f46118c5c8a7b14fc29e8c58854701cc9e2843b07ba01ec03b82a3205a5cf2151c07307ba4f14ac081c9169609341ef83e115fe2afc7cb82a298b7112c07c42a39b9e0a8c6c64c238a76316a57fcb01160a143c57f4c1b8952557a60cc4a7094200ca608d5c91ae1303e01e94ae969708945a54c07851e43625e0c4a70ac12d2ea98807307be0f842b1949507ba00fc5a58b51849e40b25a5c073278a2c7e21d907095af5c0c7a54ad580e6111c07c4ad3995a367c1208d84957f2b54ca849519d9604d46ab49138fb62b2a447cd9b05163632126c07307c20f74351407386de09340398883049e03ea445d59512ce143c4a84073a25601ca325c93f060e24ca1c2c50f12d501ce1b79323070a192cca98b2306de01cc126834d08aa0724ca9850f1641192e1c2836f00e609341a684550392192c22b87c5037a223c29f870f075a1d1c5e08913121a2404445833b0e522afc569850f1822578460d4ad380e60dbc126834d08aa06f456b4abf880e461a447c36f00e609341a6845503922d745698385a5622d441b78073049a0d3422a81c925622d2c325836f00e609341a684570f8a11540de9953256214f455f8c1918ee101c08083ad0e8e0e14447891706761c0c5e04abf8c9614f41b78073049a0d3422b87c508aa06f4ca992b10e0a2afc32687c50a7a1c14aef88ff11662c7c5e0c3ad2bcd2afe6078c23080e04041d687472916579a325d55900e609341b7834d08aa070c0e492b1157e2b0a322c9b512be00ca31fc6450c7e3022322c645177e18f45e046458c8a192c6034ee597f61c246004e4780a202ea206c6ab08192afe7238abe9dbf39f41488e989d7f2b2c56687c715910bfe17f8ab09927196cad5424d849a01cc9588c9308b607240e18abf25ee5332723c50f1591324e1b7915901f1323e5618aaf0ad62b32605cc93181509361b7928104992ffe7738e9897e316847ad4adb95b629647a5812f1e0d2b6e7e68ef902623cea52cc13d026e3b7a126c12b2e7a1054126995325620dbc19d912b1d7e1be456a8adb2896415452c8ec295b704ac75f88832f26324256ac12b17fe653a569c50f16cd296656a8a5915b6159c5694b579d3a3a542d38e9094b315a42b58b56936302d4178410d853204324d5c415031d08961b7928081eb03d44dc420580c25c320fac7d917e103d64d4850f136101ce1b780fb044a0dbc19d86f9018a1ca438f80f5191e220c10292b100f601dc03980f9087a2964838831703ea434c9c189ab006626b64d489b90a0a26b2647c2250386055413b8882844b0dbc11280f89767021c712422586de0cec38f86f50df2) (q (ReplayFast.packedGroup 6 0xec533d6b50a8926be250802f025626bc9999102935f1284017812b027e04cc9998f0681df119c23284f90b2e03bc7f08ff909e2299c4d787d5038e28e2077c037004a119404b8825118e469cb5985451fc63c2424e945f01de388ad09c289004a007484484a3254e11947948f3b19da3d2c7a3803b027e025c41288c7234e3d342d685452d66127471c80ef2d0637a2d08cead0946119c34e869f22821d2cc1a89ff0faa1f4c3e689ef13ea32244fd5a0f82be265ad06d6630e9654dad05c4b9050565d62519974a9b345144b2451586e6668a284c46708ca25ac28a8509124e53644ab5a0980620074012802f2b29673e25099ceb40f450434d57b3a0e6228cbd959ff8c7211a4d0389df0c92193453b99ff14fd43f601b90fcb40f11a432086430c762784cff89dcb40b190432189e0b407128c35a8a7f062a680632689deb3ff1c6ccdc59fd844e18dacfdc9650d4e25d2cfcc725042567de00e90acb2e7128401789a5077e65cc52459f5942a0e9c51259f393ba193453c59f187363a72cf7c39d073627a2cf6c01d215a0f8c04e59eb92860e6c4a359e9912622e2cf3c94b12e20ecc4a159e584360a8c42d8244b3c7128c15c9974ade30d9cb7859e18c7212244a7528989421bd494459df88ca122c4a759dd8dc2602e3679048ab1b053404e4a5d94b625fc52e4a57803a0094ac6497f88ce119428a850912fe536452b516f8e4218321c2c3852b29260628285131301216614b885897db0d2c8b74be797da0e6c1d98be6978b2f14c058bc8b3b702342929348b39f00bc09183d7025165de27384dea5131bf43bd9288a67765dc99d59c38b4a15cace0c7b7277d65de06195369447332c5118deead9b0d2419d953e9cbb05bcb664c7b8c0e31ec01f849333b6397434c8693339e670c3c4820b0406010400b94df099a17446ba815f338265dc86659db8c0e31ec01f848e9cbb670c3fe8e5cb3b300fc66559d78c0e3542ce1d9c31cbb133472e59778e9e65da765cecb0b4e3b0a740c28f1d01674e36e8e8ab3871c8434c8693339e674c101801d002e12ac3a687992a6e14b42eb965933ae4524ce159d784061c84ce7801d002e1d343cc869933a6175cb2c99c3339e007400b86930956145c2cb80350ebe4aac75159c9b3aa18ba72ecc7b007e181c2494c7b8406672463d99d70ff2672a6bace5d1aea04e409e8d4cb3832f84ce059d78d26181cce4820315ce1934b4d8b42b3ab41b487d86b298f731ecce459bb8ff65b7a63dcc7b098e3a8263dc6930c0e66ecb4d87892b96673c10586991d463a342d58c7ab377673c10184c733763a82ce9c01d002e1a4c255874d0a4e54dacddc4e71d4666ec2d5864d191567462949536b397672c57359cf8c061c8490b80170d26007425559cd9f5a0b4c71459cb8c9a2d0ace4c6071d4d671e2a585572665671656e830715e9670e02086071b7636d436f8d96b3830c9cb868e7cb37f0d343198c40b37b117c8598212b37730cc615850f185966e630982b50c19257e4af864714a166de02b82310c6566d606b9382b3670ba48d857a5ac025e9445559b1a2ee56b2cc3c379330d66be3a587190fda1e5a1aec35d327566b61888245068610dacd5c4270622479a72ece5d1a7d66a63a8879c9ae70a446b95465868e0d241a59464b19b28343ee8a0aafe7097c01f8085319a0dbc1064d759aea5fcc6a28da89aeb39746ba56f1ade2092ab79c08d00a65bcac59c52b3165669e20a84130171669639390d0910303242008880b347104c18c845cb3430c64ca8599f8ee2523c19555598656556482b58158fc20c44219521b81be6052308c699243503462ac861080e30de4068807101f54ee6089841b27711dce1f58772aabf0f5caaf599d83f65512ccdc3730636115acccc1c32351665e1b9831b08a9665632381e9032164261b583dd08a9446e1b18437223664ea374c6a9209a64243745993806e4aaacc8c51f0abd663e9a0847eaba31c74b6f5355a6aa02ea4dac35b2ba126764c9899d03ce26d2c97c3770e7954ce0649532ae6f0dac1ee8456ad8708bc1a954e1a2ee5b0a836c6b3045e1ada6a2c13d1a89364615b9090980f00ec15480928bd717ac319846900651bbe33c86b28bfb3ff4c978f88854f1dd434d4283854e0b4cb9b8671000a0004141906d29c117ee2fd86ef0bf92d368e182232c59232e5a68c0711963642cc6c3a71789662e8d6921721456626cbc90a2b30f088caf359858a461d342b0598389662e7acc0c5a1328d56d62e795b4a7e34c6ca4d93f0b2ff024c41088bb2949064e1a58347032565f634984aab2f708f48f359798a42129cc2951bd8a3e46f2cbbc52d2a6d65d6cb6869eb2e74ccc86659718eea1e048d6596f8c9e1acacb6c77d0f1e46b28c9c74d232565ae1a6834704e9542e2c3950aa6d7086c183936ab2d310540c94c7b98ae31ac1d78c7ab2cf0e5c1fa59658cf25a6aa0dd199110e506c2a259638576026acb0c0392805657e2958122b2bb231c45f9620a6f70b7414b937aa72b19bc259829d05ba23740028001164a4e52945d6512515656e02b84850105655637086d31cfa51cc74c552b892654aaca9c4d90b0a14c2ca8c373044609b2608c3e308b114f629e8c10b29f052c9fd593d89b611fac6fc4f308fd628e29384aaae831814ba0869eb13f0c3c55d5889b142) (ReplayFast.packedGroup 6 0x9453b89d91f9e403473a8ffb1b6a1b2c01d813f1fe24b0413289b72006209c8dd880d02b649acb418e2493b367fc323913d14fd09ee2518ead019a12744ec869f2cc6678c233953707860334756849d13b2598c13d89c3806200744098a89041909ee2518ead019a12744ec869f0ea21194234862f33c6128401796190b6a293c13d8a8b14661f943208a751f9e40341d483a332521aa44e18a210252283c20f943a84f71f345178a2d063209ec5054a4f94fe1f345414a2f8f9a1a9c4f086432019276623284690c5e66e434c871b3436276418d9289135e67fc511d00d05ba38924d7ca0b0fb2283224ec0cd135e127475349d989461a7c18b9a1a935f128cb4d499d894643c439d88958e361a6a24ec4a333c6127430c86b50d66190c320863b14f2278418a83c32859127624e99e3019a128c756846908ca26748a28633188e0d241a6906d112a29e41e195a7343659d486091bb08b1267625186b3340650b41e1909c912b3ab43ec864d13ba0f0c4f1449d819a3ab423484650dba127470f808730c612348a28a530c9a276224ec4651d5a0334cf186dd1fbe128c25c804f146212741e199d4893b11a4251802b241211947ef8e910d3a4b5c14482bb1f0e36bc0eb803b135e4f4413243c3894611a4015920901df1d2c88c40cdb3c603bc25192a71d5a03341e18f871d2236bc15d869d093a1a7a1e1c0cd1d5a0f0c15d8d4687870f0c251869f08ce1a748a0874b254e0074365899d0dde193c44a90ad13e30a4c6c4499d89461a7c34e92a71f1e127614988950cb627c21e1c01d27023692066c0ef09464a9c756846707863a44066869d0d3e4504c1a874b112a1b2c32786b31fa5033674884651f9612b425192a71efa00ec250846900560094017828903ae03343af9209135e3f3404b85b1104e209440688c7234e1514b598e95093a3be4143968307023864094804f02c24cda066c2891d2211947e584ad09464a9c7be803b0c721a6c2f880cd0916533452740cd83ae00ec2328fcb05fa118403180871c32013c049906b104e207c42b9073002607bc83e93ab019a0d6416c82db26990f0e07784a3254e3ab41e18f87133a1a7c4b88f8708ca3e141448ead095a5fe43ef8b9e93d300dc8c288210195267625192a708ca3e14256846900561d7c9048f89027e16c4c1a899d1c1a021ccab8cf2933b16c425192a708ca3e14250802f012a207c4129073118e41f49d596b30d960b440b08ee91f1e4d4c35b43c39d5a03bc5118469094600acacd9209044a0aa401d92a708ca27a444a83c3085a3d2244ac4a308ce1a74b0c83c78e9645021e1c093104a213441388950ebe023c34c89af078e0f0cb5f8329070205844ce49e99d5a03bc5118469094600acacd9209044a0aa401d808f254e4c3438c91ad0ea256e404b8827104a225442689e9145e683c34c899d02c25afa112c2251fda16f47a556bf88ca5afc7a4cf47324e3d22acdca2309464a9c75684670d3618148a0833f1452679c25184a106ee623c22c5289804a0c5c85b5197b0a229b43ec8a709447023c07784a31d5a128400e8467004a00bc511869b0c0a45048cb99df28ca09a403e873d09d24a24acd8127229268464df87d91375566e250802f036e6012944c4a12b364a22c93c4ad173d61463ef87e5150d293e52787df14a953362cb8b9ea32f465c095813f25123a8a8cbd197112a209c13251979d5a2e5c4d28381055200ec01283c30eca465c9448145071e025cb4c8419104e37bc9df880d24d63aaa8cbc2a90076128c04b81d7104e2034a668281232e3ffa511c2a9007603bc23484a3005648244d78097104e20345118381172e46bca668419277e3aaa511c2a9007626bc04b88211176209c406808f1d5a0094511815d13420e0c7828f070d963c3c92895031c0928be756839b13d61f543f38a33145e28b24f4c75f1d5a27a41e387d50fce28845178a1ca59f1d2c2da4a23935e0aa4250801d004a00bc99981291cba05840dc817302e206dc82992cf064a0b4494284971445285e50b87d7144103be00e938101dd58664ff87cd13f503be0778d468b6b687c3ea87e7151503be25192a71d5a1284233802b08ca68442da8b9730a258648d7834f083613f426685950bae065c077585189461a6cc9387d90f926144545592789461a6c54787cd150e614632d84ca934b1f543f08a8e8b6b128c9539a111d5a128401585b5032e685cb0c89af343a26943f3815f1375269634c84a3254e61448738725133a41a4266499d894200bc094815f13422694c93831b13396146756846908ca687c18b831b277e1994c288636b43f29343e68a44b43b26bc0cb8ead0e32439cd0e95cb02be2692d0ec7d512e9685ed0b84cab437686452487d9148968663f387e1150d685e251869b0cb628c2d0ac7e714d928c67568a2992d61f644b845b589464a9cd088ead0942119c017846501de1a6c8a0875d342a3d1c51481290b6a13342c1987f1e9928a679d992514621f64516865b145156e6250802f0256049cadc5a1589461a6c250802f099a468c265865b220604acd09c1272291440e88187d90fc226ec0e38a44a20726fc54381c70fce2922077c289004a007484484a3254e3ab4250802b0ebe5864d0984cd2376165c26589af220603bc89996b5a85648d432c8c40a20734346798d0b0a32))))) (q (q (q (ReplayFast.packedGroup 6 0x191443c89bf0fbe26ccb4385611b3f3a8c4fcc7611d5119161bb8a0d015e128c2508031003a009401781272c8646e41e591ad0e365eac5e689bf132e27e43224a0d803a0272504cead094200bc22d8a092b160f2c1f28127141a11741bb9a1133da21e2507c6d91d51283625180250826105c20a86b70176282c50787c9141928260578ead094611a401284651b3e11741a68413082e105435b80bb141618dc5078a090d4e3eb436c90109b3f116c1e380af1d5a00c400e83772aea367ccf68e449b3f00741f3809b1196367a722c8cb13fa1f644fd4d9f88d2119c1f3877f179a265a3edc7db1271311ec1d8938878f00bc1e38c4707ce12841e7812733da02bc7568faf088e3a9c3688db71ea23c34096892a988f21bc5184a238b0643d2503d83b1d5127e6018801d042a1a3c6db82951f19279e4f08938878f02bc75684a308d200740128465140e280426583c7228a631418d9163216e1ad485689e113ce27ec4fc864114450f1e75680af14021334503801d004a11946cf900b1fca3f3c35f900d17ca49446238e25078e536c25c82d1062e01f48568d0f0ce20a6c6da803711b9367e75680af14021334503846908ca1b44362901117ca311c1e3845905ca0ddc3198d5fb40a2592623c01d004a11940e4807d2f11281e0578fae878f128c234846517ca1ad41e384589403280436886d71fe1280680586dd1fe527867e8829d1abd2766b3d8db71f1a078c14a89d093ab311ccf9433588d200c400e80ff0c1a0cd410647db9b3e3aa22fdd1491a8d10ae39184e8815f02bc85c43c7869218ca1e1c01d004a1194080d68f2d5903360e1807c815f040425180af0d361814c978a31015f0334057842b061a24e2066c1012b96033408083e5133a02bc11a869907861a14756846908ca19941e38637277e104cb70973706aa1f6c2fd8a7d0f9a29e22fdc1e70e2a17ec46f8811065d1f6e50e87cd14410f1e05782350d32040421580cd08d2119420b905d2e6e0f1c1838a0714020d060f38e6c8497391474841018202252a123c24b0682091a0f1ce4f03c6079450c442b819a39fa196ca350cb6686a080c3c3019a3ab4213832d08563ea43ed8100936f196c52a4101865a04023edda1b0cb61f8452a442b862202ba196c32d019a10ac75643c7806200743038212865b65b474640af93b202bc4f0908d25ee0deccb689d3136e27541cd8e8c815f27844ec87db21720f0c3428ead094611a423283c7015e417434e86652bda1dcc3f38a7914fe28b450e85df06ae0e6c38a832c815f3ab405785b4878f02bc75685b513b242e423383c693c302bc4eb89d91d5a27844d785b493c302bc4ec89d70fb63ab4210942b13c226bc52249e188ce1f9451e857f1472141451b87232645276605790b91d5a3e740578ead13c2275a3edc0af1d5a1f6c4eb89d913c31f844f149d99d5a02bc3ed89d713b21c643ea8a4f13c927664eb87e713c126de251846900561d4490497e08fb702bc85c8ead13b21f6ccb68a53136d1f6e4ec996d015e42e40668ead004a4d4c5298a0b01761f6c8818a870fd21f4453894b3151d440e75691030fba1f2ca598a8a8fb73ab45248a450f8e1f6c52694b31479276605790b91d5a27647ceda1b14a7128c32e869a9417673416e82d51c1d280e7d282d31c41276605780cd1d5a27644a5842b885639fa4eccf9d12963ab43f38309141626be1bd908c933326647ce842f1e752666215842d1e5d0406251869a815f42e406684a30942119c4998373258202bc22b841708222762057d0b912664b049a680cd1d5a0afc0578f7528764d4c3668f8e815f00bc85c893325824d341e584a107c6049c15f8289019a11944d78fa11dd6075ca1d93531f5a02bc5298e0e815f12dc339804f05ba02bc5018101133150ee1b984130446668c1789951263a471a9a9c4a30d6a194c34d49afa17224cc960934d07960dcc0668ead0946128423389af08ba105c4ecc75d340d26be2518025087626bc34d865d0ca6465c35a81c1044626c24d7c43b0946471c52989d90d3619744d7534d89461a7a960c93306e60334960996d08ad4b0620b95cb234f3ab44b587cd12e9440e3ee87e314d90cb62fb88df10220cb285cc3c31d4d294e01290b6933b0d2485c461b8afe13e21e1c63909465a6c75686390c3611a4232899d343616d4cb683c31e9245146238a53147d3d2653f864714ed267631c80cd1d5a1b7c3628fad17ca1b747d1861b08d211944ce834906e618ccd008a7e97cb128c2348465337d26760668ead09420074017845d08ae5634cb699751b2e465c1e583e322061734d09461b8c763ab431c8be5133a681430c80cd09461b7c320861b148a29e462086b506e6115c111997503fe09ba4cec639133a3d241bb864313ad2f9631c84a32d3618ec529c4271d5a294c5f24f4986f626725f2c63908ce686c53c85b50d326832529c72f1d59293e3a591ac945f0d5caf04a058f8e25aa4f8cbe51b4a365c14f8d8893b30b54ce649b7b19a281230dc4651f5a186c7d0449d8e36184a13dd83513e23692066c0cd33c6127423284690c5e128c015827b0d3a4b6c34d82b5057626dc4ec863b33fe190489e8a7893b30a247e7900d1cea3fec6da813f0d525d5c13249b789460334cf1849d04f61a7415d82b505121a6c756802b08d24b6c232862f08c2) (q (ReplayFast.packedGroup 6 0x15cc32b8a1f14aa0bdc8b189e285ef0d041ab80af1d5a079c7c6866b1cea195454083110d7e0bda335c6d11d59195e1a085fd8fc23ab22b9c341065a24ac0578ead0ae611a42ab85fd2e7e29a43f48a788bfb195c3f58a688ae70d0475685730fc229ea2b9cead015e0d0432b9a188683029c4a5432d9256029c0578ead006200741a0832d14921e6c1f683ef0ae6083410a8721151226ca2b9c0a7065a2924057879b07de15cc4f7432d814e02bc756832d0cd603fc51f89f90bf919ae75680af065a19ac3b180a713b2195c51f89e713ae079c0f289be93cf198451a49d99d5a1d7c4e1c0a7343526fe4f783e914290cb6756875f014e686c75680af0ec61d7c97b80a7015e00c400e832d1f5e0ac44e18214865b3ab4018801d065a28d44dbc66104250d0675680af1b3e0d02335cf8d0ec23e2230dc46708ca186a1a0c92b014e02bc7568031003a0d044b8879b07da0fbc33582150e4226ce96787948cd702bc3cd83ef0cd6281c49c466b815e1e6c1f799f68c8b1ca430a43c7852e3dd21a0c92b078e19143ed834107d24c321a0c7db0cd6287c057865714f60d044f148f991c21afc892465788d2195a3edc0af08d21f6c38d89b70c191f6e018801d25ee084c335d16314a919161e380af006200744fe86450cd629ec10a821110260974187868b1f5519ae018801d15124bdc10646578e361852322c3c713fa02bc2b943c79d5a1f541e34573803a42b450343c7925602bc3cd83ed07de00c400e8719072608543ca874b13fe288453e868b1c890e4e234860d0c2a1974b3d431b815e08966cf8eac83271c7427440a79d5a12840538225038e0f3c20b831b0326170cbd5942b3421064e18d80a7044a071c0c980af1d5a1e6c3b189be8637029c11281c1038e00bc2508123079e105c00e809d015e3ab418d83930bf6170ca15431b814e08940e381c10326007404e81c9078e18e405782fd0ae6278449c893f125e249c18d82cd126607841b299e48ae7029c11281c70326007404e80af062e279a1e7c0a7044a071c0c980af09420f3c3cd97ab234d0f3e0538225038e00bc25081c10246007404e8193015e3ab41e78763192226fa1e7c1c709420f3a112c2250cae19140c980af1d5a1e6c3b18a710fa62a3a112c1930cae029c11292f1029e191426680af1d5a15cc2304657814e08940e18193015e3ab48cb879b0ab2195c53689850a26296a32bc7e512d519160c980af335e0ddc75684a13122156c3b18970844b064c05784a108ce08943cd842b0ab915ce0c984a30d6e63143598537015e3ab4018801d08ca0ddc47c845704260c5c50389f50fa627fa112c193014e0f1c0578ead094200c400e8025232e0ddc04e84cd044a1184aa3853706a6115c12a82e522e1064e05380af1d5a1284017844703260f8c1e583e5024e67b41c9c4a1044a0e4c1e7c5612d0e28a21c9c5fb137e283c86e42258942157c2fd89bf0fbe26ca0c9c0a733ee111c05787da814f282405784a1005e029c1128657079e1e6c322831b062e4a2426691c90b2e64cc0c98127141a02bc75684a3059a0e4c3cb874b0d6e15cc35f8bff12550e4e018801d0e4267e20c9c4a1005e10443a883932e06064c0914645815e1e6c4ec8ead2c323e1c20b85bf28550f3e0538a09078e02bc250802f33da0f941e783e707c219140938a071b5d195eae580a6844b029c50483c7015e3ab4251846908ce118429b8c11044a0ddc38c8459235a0f941f3877f0e96191450686b7220a0c646234225814e3ab405784610a6e304450483c7094211a4233802f0cae0f941e783e70efe19145068127044a17747c389b318b22b5a32bcead015e118429b84a3014e28241e3801d004a119422c94db0696099c32b831700fa1adc3a587970e42122c33546579d5a02bc053801d1c9e64cc32b8f8793ea1f944fd4e4f894200bc506933313c236be43c899698230f8485440a7814e4bdc51849d9803a0a2432bd0ad13c1191612e967a8a6f128c13fc4132f79029e7568a290c8a04ac5048427015e3ab41bb853704fe11846088daf1fe63d442de865705a20ba417584591c4e052c0538f0c8caf0ddc1e380af0946007423286b50d6e195c47c841713b252bc22c4daf9d5a1b5c6d74c118946304418b97bc9b5f00748568daf053a24e2623cc4713b109fe29b827f06ee191450483c7015e3ab42508031003a0094844873d31221bd438d855b26c643042cb8e4f0996198432a97c11f0e0c5c85689d930761afc5c18f5301da344a7c3ca09094200bc19083e3182256b4208812933f615ce2328fe91ea6401c7e985731e1d393e25186b30caa132a29bc64514120f1c29b8e4f06ee128c250802f0e7a1bd426586610caa1acc62090c108b267b426681570b06604a727c0af1d5a3aa4427c6bf1d5514de75682250bba6822230c4610dae1afc7fa44619fe61b2c808427f86ee19140958a09078e3ab47278461044a177453887c914ea105ca6d8c11079a09fa230c01d004a422407b427fab92039421380af1d5a118423282250bba29c452d8a2b13ea50d43468fe71fe63ff4256827f0a6e213a727c3770c8a28241e380af1d5a00c400e80252c525f1438d80f7069e422413494db182208340a989d90dae60ec7c381e313a139160f48f8c916f1a244fb484f836a213c45b4645941a02bc75684a11462) (ReplayFast.packedGroup 6 0x22da4e8c94b2b2a06a44934921a15a232e4658938916f1424aca468f88ce11948e545f994f628fc53c8c4b1431177e05787c512e225944b58961129624e438283630d1e177c39894d50bf118362518469093a1c6c0ff869f0c191ba637488b713f91ba6346868b14f5091e1238971124209a437499de8cc718e405387c508d211944b086630d1218dc35286e68dd318e405387c505fa1304265865f0cc219644b0896b12ca1a2437486eb127e23c418c890112960d8cc9d492188ca2484bc496ac924311942348247228a259412d89210c8218ec4b5849d12c12486123846508d245144b884a312420c5449c869f0d1a402a490c965094624fc35a86a92019241e3448960848f0bf44998971048e0d0e4b584650936193447e91790686274c03199df0996241c2474343814e1f1423484650686086c10e89d9127e25944ba905b0d4a50da483c49b120e43fc48288f30c9a1c141b380a70f8a130426684cb2bca1bac2e286a50d12258432899fb0fee4af44a589d1128d091e05387c505fa276c31c81e533be130426684cb0ffe1fcc32a894b12ea24844b241e58c7224cc00e802500c6020432d865512c225943868689048e07940f389391286278c0f0930c93c70f741e8894b128e0d7c1fe889e848f504c12349db803a009423281012b56250c4998031003a009423284cb091e01f461c871b12c2084cc8e49d988d2119410d821d127e41744b2461588d21c0c38687050c2a29e24e9c36713a5275e1d983a11425274e124910f093527461af83fd07426052490c7450806248224ec469093926ee32689ba931b1294a0c497f931a547a1a0c41706810e4e38d83928a1f143c4bf42a78cfa0a9a4e1c087169926fe0a895b49367119cc5149af8c9a4daa4d2c2b92b4926862319280931b57d4267498b876e4f724bec4b52dc9180630092f891f30df486a48818ffa64ca128c2ed04a12176030957690b71c64cdd47db89b2542a065c03701950b7e01b82de8faf12e4c7c4763852e611a38bd06f23c11c4e1a5977a8caf130481445fd8b8245822dac4a52d6d07a623484653241078e0f189dd13a607a44e8457393ca2a0c53e8a210d120d642aec1e72ab1064e0c9897487570eac4cb83ad13d50eae1e083ab134102be057894a8a77087c49f4431b412071c49543d588220dac1e48456870f16040c74193832625c45028eac8683128c25084111ae10cb63e687c9150d064e756832d0682064c1ea92f70862287c38b886f19120e1c52a44318f923ab21c3d1630caa0e1a1eac7c914c10e1e75687c914f6287c4f18a8106b2079c353912511c643dc19743418f921f4c538432d815e3ab43e48a48815f109c7569a1b0bfa0cb452a865b015d0cb62fe8ead14f6064c530871314aa02bc8b186390caa278c97b8a8106be0c4410e8a1f0bbe079c122885d11f2216a0c9c46703250bde4408430815f295cc9540a79d5a029c05789a5068102be05783870e320bdc09584a108d20074233802f013a46b43bf8751024e0c6e7468e410266351a057c3870e320bdc09580af094600743cd879523720cb2112cea91cfe1b6c75040a78aba029c18d822514920e1c17b812b015e3ab423484670b6a1d8c1fa90df0e3a28dc29f8ea286370e1c38c8a4e844b0e1c17b812b015e128418d95c90ac2089417b812b070e0c6cae484a10ac22984751853b14e20f543ed431b8ae60bdc0958387063616d62508467032615822b9c2f70256157401780a71316287c0d283b11d1a39641fa90f52c663bc43ed455da5ee0e1e756838713850f56250802f024e288c091438785ee04ac0578ead094200bc2da83870e4a0f540938a4f0aba1f442b986570bf61f5c2a9898d0a26298a32bc12b141915763928a4f05ee04ac05380af1d5a007452687cf147a157404d83eb0f36292c2a9897d0a2628da2aec0a71d5a1c945278a4d0f9e28f401782f70256128405783d5024e119c23285fb10f21f5c2a985c312fa28dc27c8507147110ae39183d988ce13921c3c0a7070e28541ec84e7146e144c282897d2b2e28e21ecc0a705ee04ac32b8e8d074a65cc51243879d5a119c3e8842b0aba0bdc095801d065a02bc754879b05ee04ac250801d005e049c1c383d901362f346a39633053a50ac4ff47db82560074196455d85ee04ac75684a10aba195c746842d07620e7c72c8a211426170c87a45b585ee029c2348467148a16d44d78a1d07621f6a4d7c2f7014e2914057846908ce0f54516839f0fb71dfc74647d78e4a11a4233877f14950f56392875107aa1e5a2dac0af0f363ab417b80a7148a1f6c09584a1003a00bc2da906902461f5c2fd83d901351f5e09584a1003a00bc093832d813a17ea17bc3411d5a1f9c17b8341065a24ac75687d70aae1f6e3f58a6c8faf28c417bc7db06820cb449580af1d5a0bdc2ab99af0fd61f5453a42f785ee0d043eb8eac8fb70d0475689b305ee1f5e3f087da85ef0bdca4c82f706820cb449580af1d5a25ac3ee89711d5a155c1f68725222215ca17bc0a71d5a0bdcd0d82f706820cb44958ead0aae1facd0a45738ae629d43e88a6c8ae71fa43eb8a8a85ef0bdc2b9892b065a155c1a08ead135e1fac4ed49b3865a195e23484670efd15ce17b892b065a155c2b98341015e3ab438c846908ce1dfc8d699af0ea2285c0f38f7d073628ac3eb8a3285ef))) (q (ReplayFast.packedGroup 6 0x91c01282f1016a160c164465d92e207a434282470f5a191230ac2270446091c137861504d9191634689388c2b029c11388030842088c12382f112e207a400e802523be197c483435d83d20d74cce83e90d0a07ec123801d0dc9177e234864486bb128c23486e904021ca462d41e98946185434d869f0d1e07a41b693a483d3128c30a8971014e177c34d825710061a3c5cb865d06ba1a3c74882470946185434d82570bbe089c053880308421a7c0f48467058a471c3d49141241a65547e7468f844e029c2ef84a30c2a1a6c12b880308421194234905d0f8a088c1238025073226c48e3868f0f521ecc204896b12861eac76d47b388d2119cbf246158bbe07a405382270446091c01286150f660d2c1a3837b06da200c40489b10b061fd4164c2470f5a0b241fa8147029a063a3fac5df048e252c49c830f1f551ece0f48247003a24841138223048e07a4136826f0c2a177c00e8025059202740a9814d0f66198403f914d069e10223d9c0a706ba089c1118247004a200c404842105e226c49b685d48f5b007438ec3d70dcb0274164461583d2091c16386148cbb275ccfa4615803a42b42fcc3ab1271177e1138223048e07a41b9826f0c7266844b880a70f8a128c00e80250bbe1a6c34f8a530cbe25ac03f8883128617e41cc83cb0e161d1c4a345f988260074012807f13b20b122efc22306e609bccd08413003a00942ef809d33da2764095845500fe10c433085088bbf0b2446543ab9d323dcca49948283d325c405387c508d211940f081e904ae07fc100896b1272250c1de81910c721904a6c41e992e2029c113846908ca0eac2ef85f903d2417440145f983c2029c3e2846908ce249c4a5896112ca0d84386905711be22c445a881111fe2454517993b128625ac38f81fb0e0224e43a1952c8bbf128c34d835d048e177c7d590110d9e3fca2efc22706ba088c23484650bf2177c31945f9814e128c018801d004a00bc35987f50fee22da204c223004a10221d5c35d0756177e13199de875700941139987016a088c12382f117ca0bd21aec0a7044e088c123802508ca132c32e83ab091e1984401842106ba1026cc389b086bb25c411382230996102432e84650756123c31c865f0cc2185437281e10bbe07ec2fc870d014e1f1438e8a41148a285482b94d506b91c7638688ed0e3a29fc50e83b32ab11c7638680a70f8a1cc46258905143622d482b46e583c21ba40fd86890bf1185626584650756123c330896b044e088c12383ab04da0d544b884cb014e119424786610946197c34d86150cba200c2108639244e13342e284c10f8a1cc448288f30e3a30fc3e186a5120e1b9238ec2270446091c1d5826d06da132c0538465091e198432f865d1006108423484670e5a1c043d482f2875719742328467099a25c405385c509f2089c11184cb081213043e28247090e01ec1d5826f068e0d541bd836d1006276c38e8c5d2cea1a143e186a512d61eac76e86e48f571904532850d130d1c761138223048e132c24383ab04de0dec20484cd12e2029c2e284a30d36198c483846508ce13e4811987f20850eae26584870cba089c111840912e2029c91384cd0ba2091c25180250f56310435987a913621fcc1d595710e3a1eb410098268f5b11a4018801d08ce548c10a471d83c207ec0ff82bf0e391eaeb1682f48757078426584870cba089c111840912e2029c2518803075607ec0ff869b0e3b198c2fc868920150eae5cb8971014e489c26685d109460074856869f02be128401783ab024e3a646ac868d132d198e7a4863b0c8229e232ec4cd014e089c11184cb0812091c25184130fee1acc179440988d211944f7432d865a1024306c74906d324649c742278946089c35b861b048e25c44ba893f12ca029c3e48a85123e2394480904d12c2095c401880112d61c143208731271e0da44a1892704021ca40e48c0d0682642212bc65d0c19089e12b8417015e1ecc33187f312e2089c4a5466384ae11a42338417015e1eb438087b112e21c7449f4257814e095c3fb87f513a5186e234846533f9095e4b880a7048e128c018801d004a00bc4a5893f0612095c30d822703d21fcc35a8965099a56543548fb90b523f12113c93f06120ffc05387c5094611a4232896b0e0a0d8c3d586b5044e18cc31c86590ca61cc4a4686628f570d8c38280a70f8a4af44a383a1113e10cc4b0889d2c7a24044b286410e61186e4a580a708d2119c3d787ab0e021c743f985830afe25ac4978957033624acbdc850512a5095e4b880a70c36095c4a7471d92960c240538247094200c400e8025005e2024aca81e90e3a25942ad89530d5214e47e0461b927e252c18483ff014e009485b824709461284018801d005e186c8d289e7101256540f486b512ca4af435489471f723f141d0859b1cfa26fc7e049e7814e1f1423287f312d61c141b18437113a2404cf087308c37091c2328de91e623cd44f384cd0c3661fa4f3c2471e6a3ccc23298c31e61095e8cd8025005e1194244848b13ce095c03d85830afe038a4f7c6590c65279e23284cd10121984244498586960d4413a450f94ba143c289851114d9143e4c2850f1311279627e80df0b211406233846501be14024f1c063091d276e38887051439276600e809d33da66624e8c031003a009401789d093a700c400e8025005e) (q (ReplayFast.packedGroup 6 0xcae75680af32e20b2a12bc0af0e32095c4b5895d1d5a00ac3f4894a84af02bc0f1878502bd091e05787251285078e05781e3048e1c8c38c850e848f095c01581e303aa02bc495846908ce1de4123425792ba079475642498056252a113c7070c7a1cc20f2c02b0fd6252a0f1c0af00620074012802f2b2a565c21589570a06254a015c0af2256095c05781e512a61c8c113892b0492007404e84a308d200c40158025005e250c1ec85532b2a078c19584112412251c16583a51dbe24e2195c257015e07944a9872304923ab422b8377149e25ac3e7897484af0cac05781e512a61c8c113892b0492007404e846908ce095c380877f187d078e057801d0062009401781e284af11a4233824708b5092600e8227013a0794057846908ce029c229844912a624ac39182478e02128401787510eee049c6ac4227815e079423389530e46156427541e988d211941e1862e83cb02bc2348031003a119c012802f03ca3ab40f4874b044e56543f287010e3225aa113c0af03d2430c4ab874b08d2119c38087190a0a25aa0f4c3cf03cb02bc018801d004a00bc3fe87fb07090406080824883c71ff43fd88b6820315942b3850112ad02be11381012b5602bc0f181e912e20794cef422783c6095a057c101044e02bc34283590327081c2ef40af844e132c2668193015e17148d281e30202091c2518469003a3cbc19683e9013a3eac34d82bf0e52244c2328fa119ee3e9cc888d96865b091c08081e3032602bc8d28f2f09460cb4394869b1f550cb60c980af065a119423384cd0b8a13e491381e3020207a4123801d004a1394525807d12a6260467b80ed13110cb61138193015e133408084a3094211a423383710e3e1fcc380875d07a20cea113c193015e132c0f18101048e128c34f82271006324c3748faa844f064c05784cd03c607a43f982268327128c080819307ba1a7c1e4802f09420f7c09399ed03c6091c19589710c8a24ac79c8da1025a3bda195c44b014d064e080836b048e0cb40c991a50655064e4c18192865b04041b581e9048e11a42328455069e0d341a0853700e61ca438f86370cca1272195c1e90202677c00e802500fa03c403941e383d224cc4b880a70f8a04040f482c906d6091c25184a1003a0094325830d082624e4c8483dd274a1a6c483896103c63a643868947075a1d1c495843114be5b6cccc81c712a624bc03e89270ab614e41b28d1d0ed608e4a99891683c700741c7911f0595040619a8971014e1f140f189db03d20b240808639094200bc499896b1286577c18688ff127222cc19599ed08960f8c1e5892b024e251c58f85332d950cae0f4893303c625ac1b3833512e2276c4a181010c72029c3e295df11fe43dc1a1832b03c20c3449c82c9048e15744a387470e161b0c36d832d1d2225d43fb84cc8abb029c3e28b9712ea0b1c3a286850e150d0e19a81e912660c3449c82c90c96104c4a18971048e128c01283990aba0e9c4a38b972abe02d44d8906d05e90cd60f1825783d2089e499834312e104060f181e902022754018801d0426089c73a410183c607a412384a3094211a400e802508ca15cc16480a70202095c2fc807d1abe18cc3178351069a41b43d780b713b246a43fb9969066a18542af99cf163e15aa30ac3e3066917e60f4801d004a095c0408465091207a42b982c9094611a423284cd0fee6754ce499fb2019040600e802508ca46940804573848e3ea42b981e312d515ce0f4864d126515ae4dd8992866b128c34f83348abb25c44a183bf125512760f4801d004a01f412bd92b09965ab20f1c1e903c6095c38d801d004a020403e865b1871095e0f182570996196cc954257ad5a196c4a741e383c607a4018801d0426128c34d8247044e0d647bd422783d20d720f1c1e90062007410984a30d36078c1cc824705920ddcac981930ffe089c165809d2db6095c1aec9331286079c4b0425789461a6c12b8359920e25c212bc4a10b220094018801d005e3e6c4ba9595049315ac497422783d200c400e821309461a6c12390ad0dd217e20f1c1e9048e128c113869f2cf60e4c12b86e9099a078c7bd82c90ffe029a113c9710946089c12b84cb06b21a6c266859703d2091c234846708ca029c3f987ff059239f41ae87010e061cccc958063078618bc2b9824913ba277c31d84098d123f1a124c40914822854614824888131d1405387c506be100cc0a8899113645e445994370eda1a9c3448a768787128c00e802b004a00bc232906d0bd61aca1aec2470946128400e871d0eb90d6632d849c859324cc188894a84af07a400e802508ca677c04084890cb625c432a893312862584483896506b21c442ae424984ae1c441ac80a714ee29a410e87f30ffe09242b98a3f10be100c44e981484af079c3448f7a844f07a4018801d04261c6c01282270786132cc958c3900f9089e0f48031003a084c012865b0102132ccef41e992e207a4113825703d219144b8425783fe241a113c22703d21a144b8824704ae0b3c3224257844e07a43428247003a0b1c856422784ae089ccd08223048e0dcc1378413003a0094164865f081201fa164c971120e07a212bc1e912e20b2412b89068593197405388090592089c401842106ba088c123802507ea06ec4d842c98c2a0d2c32e835d07e6089c0538803084220240f486850446) (ReplayFast.packedGroup 6 0x4caa2f0c75b0729177e28c859b0a8915de008849e8ae722ec43295788ad71374a9b456784ce5ea221bc01d0cf2428c0449881086e65e4310869b259664fc377455d8ce6146c1c18841134114ee026851f232a170429d92948ab3033c280453b82c213bc054915d28a514e615b94ae8a6f618c31084368a1f00e4c1f4433852a488210fc293086505b62b49452819f00e402684ad08c622ec45c88bd20e6228c4aa907d275658e4a298069043e102c067823f1016222442188e70c3a1784443947b0a3605b2284c4170fe250aa281d36d26a91406256947489d7147ca0644e5858a5052251d6011e991286c4c8e8a893b00dcc15440583ae0a5c33884052db911a6b01909288cf4f5cb104465827e488a21bc01d0cf2022ccc492da88670b74592926a88631be4298442b808e12cc45c88bd20e6255405580a9192e495c16d82d9019248ba206c6010589100e111831504d90f667068f85271a3e3a1e8c04f0d0d0f3e28e816b0aee233446a883b106a043c00492d2833705ac25e8135266d06660cc81a3033e066c5b843c9811a14bc8e043c389b2136c9a48c4887771c9c8f643ab809e12e4947800326710e4e1df83bb160d0e161d383a5159508c61b682012cf108ae00e822b046200ca1b4c34d30721f0a1b3cc31216a52121afc01d240264043df435da90a43ec618434388c614649204341847a33ca19cc12d258a498a19ad85f1f86090c1208f78814f0ecc053432d8d8e402a195c83f20210b3e01b89732e510b262fd92c884af04e415780948493282c83e4245895a5fec9e78470844f1934b7841e984461ad20f2d8852a05064e1a591d0820338f473e81371d0502be17886b4814f1c44517948f0ed900c60a398588057354c1488d42804b1c141b196fd0e610076053801d015e11a423387c50ff21fbc12480250c3200c41b181e50e4a00ac0f4897533f6100c080843332e21c043a187510f4a251c48f839d120224e4113819283d318642348639340a198c1008612820322648bc889d12020924201803106c600943e287310dda1a9c3d2402b83ca0924057802b0201079600e80af0fde25d401880250c32092400e80af0fde1f1420181e5066a0b3c3a4894333f619041b441e5806200943e281e5128607a448f89010c824e3a0f4c249080600c41b180250c32007405787ef0f8a67ec4a386410f4a4e3c86d86f111fa0ebc47089390c3a57b429d41e58492100c01880250c32007405787f90f8a250c1b184690736225c86d889d0c72198c43d87210c260784ae74031803a02bc3fc896a804b007405787f9004a25aa017c7250e010096017802512ca00c40f28249003a02bc3f787c508d2119c4ba89431266100c9c7940f120a0ebccf5886112721d44af68701127e1c841ae89ae83cb00c40f28249003a02bc3f787c5094611a4233861b0ca61adc3bc81e91286258449c83af332907a612480af2bda0c54cf58e7c83cb092400e80af0fde1f1401582c9066a186c167897512861a941fe860c82030b243b983348063007405787ef04921c9423484670e021d441a087430f8a119401888fd22f225d420687a5323e24fa018c0af0e4a11a423387010eee09241b187c50e621c2461f8952804b007405787ef004900be00e80af0fde18e4012c1e912c90076018801d004a00bcaca81e51d5a02bc08087770f0646b20f1c74b0e324ae2080c10103c600c4017801d004a5654856809d015e1334122894328621dcc03e99de848b00ac4a587eb1d5a02bc00e90ad013a0fbc12b85090e32091212bc0af003a42b404e83ef059e0e6c12b42458056252c057846908ce39f4380839b0ea2251a0f1c02b129602bc00e8101215a02741f782fd04ee4e044e9930d0f3666bc38c89430f8a25d4cd4879d099a100c4a387430659040601580af08d2119c0f182fd1296274c38c832b1d5a1fb4266897508061c04cb887790e861d444a3832d12860dc419c8245064e04040c9c19312c1091612e825b2d59040623380af13a61c641958ead08d20bf4266877932e21fb44ba802b12961c043a184030ea2251c196894306e20ce40f08031005e0074012959502021e9c49190ff123e217c499832506be192482f8437048a24bc4e882192bcd0cb61cd88971d223a6444c86c11421091e0ba8c9083c700ac4a5832b1d5a13340f180af065a0fbc1238e7d04af3a4436d99711d31091e05781e3065a0cac7568257032e091ccb882cf015e0fbc4a38751277266a4308892f0e322584200911b12d50b3e05789472bda0c2449f424786563ab4057839b048e65c405781e3065a0fbc3ce874b065602bc0f1832d07de0b3c0f0839b04ae065c018801d004a00bcaca89750202250c88994310ee6064c48f8923124e24cc4b0885f21fe0d8432499ac865b0cac75680af08d2119c19a877932e20d0c39299a906590d661c18eee86870cd4233832b1d5a02bc23487791cfa65c412b819703c600c400e99ef06861c641c999a9042a0d9c4f54343866a119c0158ead015e11a43bc8e7d33de65c4018801d100e293c390821506860d9c4fb83590802446a1b3c3af07561a2c50c435993d64ee44e24343943a0ebc4fd434188060ff4519425784ae0cae0f2895c84af02bc23484671d5a1de412b80af08d2119c19587510e010cae1958249065a0cd61878938865b39f449c839d128d)))) (q (q (ReplayFast.packedGroup 6 0x1b8c073ce8b0d9e3b62034ce59048a0f1c03486451102039c07593a71b6503ae0278687055614ac075876305a224643d791b10cda0a5c493491989821774ac395028ec718bc83e4405803a0d4a155c4c1274e540c6b388b920e6228c449907d28f21294168861911f64d2c35c40eb809e1a1c2608d5b274e540c6c788b90a5641cc45188fb20fa51e42ee82d10c32508a073c0690c8a09141e380eb01cd08761558769027a1a42075d37b1aa9039e3608d9280d309141e38d31048a0f1c0348645010e1b6c6cb40699cb209141e38069194a658469540699cb222043228245078e12b423180690db6246417580e7195623ac45d88b910ca22bc10e80eb195108768cc84630262146c9e4897d23ee19b465a91b1197103ae075893f196903ae0c2852b0ec5039e17584ad08c6593445d88b9114658e4a29861909de48ec35c866d279265842608d5b28f6363c3d7993680d316cc260892105fa207465b8d93009a593401c88bb117222f49ff88651146255407580e72c7201a410e840492431b6c48cccad32c23612440c245078e36c2322c245078e36da1e8d7c524250f1e7548645123239641e38e7507a23c2c4408e250db63ea449c8fcf0556248c80186d70d82403c80687af0ce2249a1e8c88107a23892440c0870db63ea21e3cea91cb2191448c89470db639b444083c712961b5c36089231d4a0aac3388eab12563ab21e3c14712720f1c0eb867112423e9ca8188bb11722194839945527560e04bc1494b928e13049bd82970ce23f4c4908e951256535a440ce59128e013c3438eeb12963be4155937b0ce23c3c36b8f1112562484784409b81362c045838881064d252e1348e59009e1a1c15b83270dae11247884947895a1b6c4a3894b12a6255c70789391c322faca8c49578a3212b42318087078e075c338927905a2470a4a9c947129637bc4a7c087270a3e9a4a5c94b095a118c7078e0504d2146c0eb82970ce25b2493c8e1905a260ba4a5c4ad08c6021c0288eeb0262146c05a816123860b441e393b2928f38344a1c0871ee924fe28c93a292730adc0a38b4a9267389c0438faa8c8b39644998ec71ce21b5c36082970ce23ffc32293a71ff1191680087af0c8a61c2499c9191ffa388404386db1f4924becb08e589233396448c8cca92571ebc493d5030c8a22e2491d7c726fa5462490c4ad123f118c28c93bd2f8d245610f8e9892271da48c8490785aa4e5a2fcc81d1a4509162fc8245120e021ca398d3112261fde33c87f69227021ca398d3103ca36e2483c5f9048a241c72c8913194e19e4b2688b9114658e430c986332c2224c6954913895a13044898cb7103a23acc428ca492271304b2688b920e665846c9881d271a34aa483c90712263962483ce59122a24644838d129233658473649158982207468999611f1d244e46f86792c9a67a46f74907997e12b444bd88511d509162fc8e59112e51cc0438d33009e09146e88905b10a532244bc5f91cb2130444b8d8d196600e490e8815114658e430c89051ba219e4c3188931a65241640e97b31a65225e72c88971ff60aeca16909d0e4219e404485ff11e63e2468588fda76e3fe244bce590982225c6f98cd11ce200e47ff88cd919a4872122c679048a34cc449933d1172372cbfd861b0b7a374a122d8630c3209142de85a91ba65a2c6e548f38e62227a46fc2bb01b92336bd98814912f207476445f991be3a8c2fc8d4688db1464278857108da1e8430c86ee8bf33964466803d0cf212b447588b90bf2224c44b8e0e8bf312b447588b920e606842fc92bb1bdd23b670299c31c45233672c88ed119a3dd2476c4ad11d622f44aa8e6d2126332a46fc8df119523963678d9691bf396446f8e7f095a23ac45d88e190ca55e475548df9eea23563678f8e919b658466348cb9ffe1b3c7d246218c42629245bc429240d22c609e8e96913f4284255489d8dc63ab244dd86d1dd5226610f8e7c849309247144897a6561804b188158910704f40988cde90f71e4c34d486185625eea42fc2b90efa50b2421c4ad3055204601d84ad03ae0a549e88092901716845cf47fb895a024c5cf881f0b2e64323fbd9e92a051fd639885308fdb16acca3401d803a5bca3e7c01d32f91ece00e998480e3007403847ad803a464a3d5c01d2c491e9e00e92928f4b0074bfb40e1803a03823c1c01d1c29088600e82208ef300748514477803a11da3bbc01d26691dce00e989a8ed70074c40475d803a614a3a6c01d26b91d2600e93048e87007479f4733803a549a398c01d0e991c8e00e94288e3f0074a24471d803a4672386c01d213d1c2e00e90948e13007483144ab803a12aa0fec01d03f900ce00e80328e0f3d9c7b04703852a4a12378c2bf2a0d140604a882111761402376c82110ca5ed2374c2d102191b9615a860726d24bcc347d41526651a2e12d8087056a181c9fb832116a2420a331c29324d5139600e90a332f2139232ec0b900b2108c0c7464b9ab24852322d0ab11464a148f49478821f0b4c087460d8a3a634a087c3830a3a05ac990882d10762194306810e8c7b4aec317d0731172540a30ec90f1171186e33c87d68c2b1d942d8956129751846a0d882c8c1b003414040d5803a55249cf8051007a463405b8089013e62040c7834b01aa10dcc3e45f98bf2180600e918d2146045499545f982b2) (q (ReplayFast.packedGroup 6 0x4ff476748d5a356331c9fe8cd691031b6c44043418c720bf41a0488191024d5c235808f0dc201a2440c6db1102393446a862f12c2053c9948881235638ec725843711c12586317814f26522582440cea91102235617e862f235618e40a7932912292206317814f11024ca475448819d5218bc4b091ab098211ac44088d511c325d484988e1102d2206c4191ab086e462c74b848d139622024b0c62f029e25846fc8df727e21b8c6fe49618c5e46ac4b289611cda57ec4bac6cf19b1259666b95fb1ced258631791ab01121dac95d882f12aa229c92689608c5f3a8c4ba862f1cb2390428d84ad11d6259445d462f9c8218bc4ba8463095a262415e89871d51262625684631cda3aa43608559199600f4aa68987893e3a322acceab032e1b4c75392df0ab237ba4bace410c5e09dc28d862f057612b42318975130e396461185b311d6506c45d4987898251cc2358639091a0aecc418afd130739b41498e8c92eb18bc15d808f08d60794c4189749303186c7c849759cda3a3414983830aba2be475590cd285925ce0a698588c5f18bc4b8ce7f013e25aa4b2c4630e2f4e8c754462f8c5e259473f871712d71b6c75447179c8200f42569631215a0a24a3a88b91d1a1c5c6f749659cfe12b46659475117a25548498e6c92c3334c8498e7292bb1b8473f461d8c3a5882317c62f257639fa4abc03d2c62254e0ac809c929738c40438d1a928f4794b47493fb0be3bd2497cec728e63342493c16324c60e0c490882c820f058c1c1812f020d2336047846b03ca033c6658e7f31065cb47368e411d1a0a2c8498717102911a6be9967c819f033c2568cbf1c1e11a470640cf832e12b42318ccb019e4e3416e8673105a51ec9e488650d9e3dd47d38eeb250a05040ba82890146657a067c0cf119a3eb2491c6d31c4d2456260846b068312341388ae704860d02483c6e11c1d24163708faa819f1a940679621297616c44828f8b2bf63e9a482c6790c36224c7c88e8b102a424a067c8b9019e41cc95d8f7491db14a425548e5a63e3fe22aec1370ab923360268f8f1c5241e4849489788464efa2fcc0871a4907962e081e51a8e09dc2fc86878db639fa2fcc6870bf11d8e294868109551a1ea928ea883cb0f1c34385c1095a39643b181e51b9a377444b8d3683cb23346f08dcf03ca34e2466c4ad1cb25ff446688eb117241cc692938d2576368a466cdd10d9e366a3b1c7631cb2027c76a964d117241cc9c68df88ec7396404f9041120a38ca343c5c10d0e1d8c2608db9103a23923b1ce590ec64d5c231964d117223349ba8ea4919b593445d84ad08c624fc803487b813e40423b1c76310731b047ff4763813e3ff2343c5c11a8e1a1c3b18839098220740438cd890731304ca547638d0e39643b1964d1176219441c9403000a3aac4838e7e907313043224763895a396426085b9280613147ff80051176207443289071f491a1e7538e590d0e12b404f8d1120223ff49c288eb2ae23c3445c925d1d311a1e72c80ed1d52018c260848b0c0e3a8cb2688b9117a228c4aa963900da186411a86668bf3027c80545c180d2351a2b9cdb3274e34c2272c6790a6e1de4272949b10f503ae07580691cb2592445c9073271a3552075c0691a4a01a46a084c11aaa20746a18e590ae65322034c0691cb203ac2e082ab0bf24e9cb249961117241cc9318cd32a9239222fcd3a71ce50aae2fc85c11cb21a1c34284ad0b72658426288b9115e1d8c752897d128e2f441554763b2c232fc5e889268d0f170472c84ad1f1616e426288b9114622bcb00897d19e6552477445f98b8239642fc93a71d4917e62e08e590bf216e43438e2520064edc3b1468790724edc46682fd125610dc34348cd90724edc4918437197e00f4c608e1911da052446648399c4610dc80245f99cea20e47c645c19cb217e448a8e6d0a3e592445d88b910ca41cc47d9263275617040b081d7052e51541c096c70dae3c4248ac0890ed63aa22fcce590bf239b44979961095a16e426288bb10ca2f447128cbf122a075c14b94551c320e0c4a3d5491c0924be72c85f91cda6584044876b0556249e36d8cf68bf317e4044876b1cb2249c17e892f125724cc688492781121daccb08923855634422fcc0890aca17e2490c83b10ca041a48cc67925951d8e6878087265655240a98762922b0adcbd68c0f197d23369958cca913b640c9284899913a39fa440c383163920e621b8e0c8bf339dc3b58e7281d703ac1e3c6c11d550aae84896ed265503ae03480eb009e0aac76a8e77078e51c448a43c78d9e3a22155c06901d63aac15583c728e6332a1e3c04f078e17e401e98c10d9e22622fcc6cf19ed0f1e3678f74855739647368039119903ae07582ab125e389c26083c7010e17e21e3c3c720220b1c0a9932b0d9e33f21e3d09119ad0aae73b80eb9cda03ac15582bb125e332c48c954911020f1a3b1cfa920063f3c41c8f0a8557424426082ab0ec60aac07b8e59098200e493f8921200e207471142ab99963964491803924fe0aac803492381ee3964490c5c10982122c2dc80ed172522de45b8e8b085a39f248cce0f0d9e38a2440c03d01124e7402891c305e6471c1a482290f0601f23b1c687103a344a343d473197d03ae26080eb1bde191640e8eaa878f46348e1939f2c2d0aae3678fa6848b0934ccb40eb9cfe) (ReplayFast.packedGroup 6 0x9a417e803b126624bc15686d7246a24547158e2308a649b427596f9232a0b9439b9670925f38a4493c6c11c4d238684e88e10d35239601d85c08e2f0a542e0c4ad308505f673f86cf02fa3aaa236c03b10850cae2e7878716a657dc27c85210ab505f603484ad0b8211b41958f751f5200ec38b8fa509ca3eacac7817d122a2e7c7d385b9263e396238bcf750bfb00ec2fe417d807612b415693e9122a2e7c36b8cfb0b723a2c0be8e588bfb16acad0432b88da0cac707446d8b8201a425685fd08da00ec96a82a111ca1c5c48a86db173e16e472c931f2006139480247179a1e139436d871691cb170423682a125aa00ec2fe84ad0f5a24545cf85ab11ca45d23d6c4ad3056342a236c5c10bfa01a473a846d09ca249a236c4ad1f1216ac26288bb1172208445188af0f5a249c2368f8b263e21b472c49278db63e323d6cf890b5612b43d68cf28bfb170419584ad08d6383401d82a10db62e7c48a8e270dc616ac7118e2b1c4217f4a774915895a202a2e0c32b00d211ac2e08d311b6a36246cb89151b62139436d8db6922b01a425685ab098a22e445e88af12aa424c658931f231e36cc0b093b491f713bcc6b47ad806e0a3c5cf47179f1a4b546884341846a4ba2195c34100d2245438b832b1eea3eacc61803b0cf23e9c3d687fa8657630c1958e5911f6592445d88b9104241cc99292631f1a1ddc77448fb895a480c7c5432b8656147c2e188fb0dc6207c99289811f190caec61832b1f151c5e48a958f31861c5c7ba8fa700761fea38bc717122b0d04034846b0b82365c36d8db7122a36cc30d86e31b75245603498ff0dc635846dd8525028a4c6a482c7fb1a1923863c982c491ab4c246eb48cd80d235023d6c2892b3a27c21a0c7ad0682013c05284ad1f4a3e24992881f20e6280c05547ad8f5a39fa44ec13f2fb51eb61a087170c8a1fdc7c64717895a0a0a322d627264918f68b391b087b355ec7be434180d2365c034863d1b610cae96893248493013ca8188bb117a20844aa9185061a45ea075d627284d033e6538069819e03ac0348041049101a638b8645068203ac26083d900d2207405082bb202101a61ec80cf01d61c5c322846b0682023c2e08069065626221ecc0cf01d61c5c322846b0682023c2e08069065622744918c9b05762202195c525265611ac05287ad119a20bc9d5816102460064cb183d906563442466c8a72ac63aaa3d6c7ad056e3aa4440c79328591eb664d8ea88e2f033c0a480688c8b11ac0478645068303ac06780690557462400c94710a4a4a32124c2b32afa01a2075ce7f019e01a4aa480cf00d20524bc982ab0e2e01a4047846b049203ac31c89148557033c034814905564ca44b542ab819e01a4aa48717019e01a4260846b0f5a5cb41a082aa8f5b37bc38bce7f0dc2033c03481490c5e1494994846b011e170498d91ab0dc639ecafd8cda8c8b1b4c2e0462f8d0e3aa22acd4690b8605d4a2580db31f514ee0a0929e819f033c13b8971019d0876061812883cb2e5c09240cf9d46033c03484ad098214ec17e8e6d03ca18e42ac8e590b6623ac45d88bd12aa4cc410e8087103a344c46f86d31255087665f9473127252c4713821d1c311566067824900d114ee0678069095a079429d82491cb223ac45d89070da61b847d5894f0c0214649818fac8a7739b403484ad120e5cb472c88eb117a25549988cca83cb033c034808f08d60794124d72d1bdd033e034808f08d6033c72c81e50a7609247fe85590e2e191431747179f4a426c7ff4559811e11ac06781e50a7639641248ffd009e01a43bb933d1d8509263638eab0492013c363933d00d21564cb08ea90eee51cc6864249895a23ac45c90730d8e029412484ad11d622e4839804f267a01a4482877725763e9a2acc04f267a156403446459d9220fc497462f809e4cf43638f950eee3e622acce791cee1ddc739453b811e11ac06786d303c9033e29d80cf00d205049938ea88a770f1c0678e6d0a7601a4c3c8cca8a773a8c3528558819f39fc36d895d019d14e63708cf6819f033c29d8e89019e14e4741453b80c614ec29c89648a7757ec7c4453980c62332067c0a500d261e466880cf19ad01a672085390a76258413b819708d6023c36980688a77396429d862f0a72220473f9189002a37bc92883c68a7718bc72c91ab0a721a14256896128e2332c3228ea5078e053c044853a8c8b013c34284ad08c614749698717105914eea1f853b0f5a3bc229cc64512c2238446a862f12ea335c01e8087265614e48568df902563a64144892692eb065c26089751bf209dc40e8e7728e23b549988e99248a205c0978293070605844904975895a498c416882f1076255445393312ac61b7473b8ed51dae55fc29d8e992e163b3a322c96111c223540cb84c112ea261c32289898d8e37ea4c3c8df1bdd25d626088e10c722584a39846b091a0aec46a81970c5e0224931882f114e558c36e8eab014a1dac33c942d31325a340c690cd182a3b424b0c8811cfd238646a88e108d6065c04782770b81238646a819708d6023c2e08881013e3eaa46ace5911aa220431788e11cfa620c74448e1a8e24ff474c48d59cb22204317896111aa2384ab48deb27fa37e246ac62f1102550c46a49618c5e22042358e590732053c8d584c10706122cc7f88e11de2433458e48e19d0a))) (q (ReplayFast.packedGroup 6 0x4d409584c52c42165c2f5844727e607440b88f08854b37bc0598211056a037415285018d8e3aaa152c50f0422156405984ad139e3964b498ea68423084428786870a023e947e68d0b054a4fa2280c50f0d0e17ac3eb86870422143c67b8d0b19fe0a9428046878d0e2262475c7a526a922660598ea91cfe0afc3708ea70c0e53d444c48d58dc640fa3ebd8fd0a1d15661088cca84af33e43708d1a842311ac12b8e5911aa23ac287806931863a94108812b063617ac2ac8ea28423143c10888d504ae3964c618ea511d63a341578095103e1b5c3608ead0fae3aaa12bc8d511d6143c1088e8d2c96095a476c46d1c4523ae28782110a82235405982b104b60a7433888eb05a25e5c36b8eac91d7143c25688dd20fa001494348e58da63a9a46ac9050a812336b1380908a831a1c108cea908d602cc2a086a50422210e2a086cf1cfd186e98a84aa842360f415a808704b600fc303988726d208445a886092256076c18f863705f619941a392f12fb21cf22a0c5410c363aa241fc1391d19186e75580b30c36574c15a98991d4e1b7475647fb8dba38aa30dc905016648e47518e590cf267a4afc4573b19642da2a0cea90a82170475580b30c0e246444c407585a601d22a0cea91cfe3aac2e085410ae61b8c2fcd0010c36210a2b9c50f0ae64b1c2f5c13f1d1915ce059860704c6143c15f8b8d0de250541f6977922924b1a2a0c5730a1e12b4751854111d515ce72c80b30ae63aaa2e0c95d1d4d15ceba68dee8a8322ec4108e7f10da3a8a128c2eb04a209748af84430872140a248c2bf2f9111b6b99845309d64654b7c81790e6e5edcb388627284510ce2cd85408717050c1c5812486570064a62422b8cfa23b2059c0b3086623320b6c22b0bd5033e26c84f8816710cc0598069019e1b4c41f849102da15cc1958de11bae373c3fd846c865702cc0679331102a41cc248907d05a212b445195170c3258bc19545738166033cb02933082db02cc0679331102a12442568955117a05b42624491819e02cc2569331102a228ca2984ef2a2e18644aa88bd0da60134219806906565804a3a86dd092215ccc3188d51b9e13ac6f145739a6a34cc2758d3a892302cc067806308d6130431c849104824bd2236c6dd1bc50cae05980cf107e15ca067c4ad08da0cac2d584c51172170433c8893019d1706059832b095a16ac26288b91146033cab1857380d210cc6aa40cf8ae610cc0674573886602cc0348d31010e15c63708d96865710cc0348cb108da15c41958433016601a42e08dd10dba374c30d98c31b950cae2fc80b30dba0294219806908d636ec30d85731b660cac72c45f9886602cc03486c71aa915c6236857100d210cc2fc4571886602cc31c8069095a11ac36386e10dba366c6968da31d16022c33c89190ef21c8ccea85171b3a36643d085a10ae2456cbfd481192fa35823ebc5c9321911b623687d68ff74654275816109de63649d547d780d210cc6a945c18d8e02ca236c6d3016510ce73680b3086611b42e0432b8b4213c41954669a87a4f8a2e0c0b30ff61b7440888e50cf217046859001010e3884c6187d71ff1170601d86691cb2170414482a90e2d19a633c968d1d1a301c41088bb0cd252944828d151a1a24563c393c4920b021c6f748e58d8e344c04386691c51204605986dd0d8e1fec370803b08d63eb474588111f4a22ec97298988ff702cc370803b0da61b1c80897f5095a207c41088a3117613144958597249a1fea421d8c31ff120467d28e8b1f5a52943c391bd1f4d1feec8690048f5b0a3c7ba47178cf26264b468e9c8cd3013c408416da0e6228c0b693aa8ad3148c25545378f9a2d1a29ad07121c902ce059850f80d2351a1a0c535098905f641080ca816739b40598341052a05f401d850f1086024c4108915317640dc3fd903c8a1f210c9f4894a89170ae4a35446d852a11b21a0c17d0682143c01d82950b8214dc72c425584aa099c2814341816600ec0be87171cb20d04287803b095a122c04382950f59122e01d8e21197e16acbee8b9f055238621a0c94f00760bf4256892b06820ab40439157173d0d0665f8d110d8224ca059c2950166239472c40b38682122c01d817d052a12b40498b9f103e165c83988a3016615a4bd9900c816713042358e25176602cc2468d0f15fa013497482b9046a3f3cbea992916390d06245817d0076130480582ad284e1b0440f900d140241cc451900f0ad238945d9925124ca343c02283408ad312b45cf93ab0ff652f42b49002891705f4245850f00760a5429bc4ad01262e7c40f97b320e6228c83e93ab297a0b442b4853724da16dc80a87fb201114de2568b9f0126207c83993ab114652f42b497b3120a344a245c17d125e24e429b8087095a13042358961009a122c9f4828912e225d44b284c5167a22e445e88a312aa545c8bd8619046a199c3348c89064d25d6b33983492cb2594aa1900892e3114c3c385cf30964f8c30b880892d73ab44b2c6cb0b4e401a4b0c537010e1304689848b0d96345422993f10f0e173c9088b2902a22d1419f8cff07662c5249cc939197e4fa4aa182a91c46599c70c4939807612b4bee8e1905522e7c2db8e2b27e249b40a282d1021a3812497c17d125e143c49c494f80d2281c9f44939a5be021c66b80870d823362499d2df1a2524be0be850f197e) (q (ReplayFast.packedGroup 6 0x510415c848b2cb226d417290711206094c15c9659088e259462185d303a6139c06f98a680f319146a3807907b237ba466c6e92d110f66a20867907b23e247e68f071ff600ec6038133103e243c7fc88cd0dd246c21ecc4b3306a16aca5d8b9f117600ec41083d893271b84ce940799a8e1914a20807913e2264c4f4ce0f0dc238924c9d4411326275e7d286e11ff5264eb138093012a00ec09f8f7c80f3510403c8def2ff23a9c466c8cd0dba4002466c5eb119901e692f8079051237bcbfc8093104222eca8194a51ff125ce3ed847e84a719e4389817909ee18ac35892ad0b2a009cb54878f0c0101e604689b52882015c9f18253120605bc05f89732cea179c1c8981b00665aa403c87812aa218acbb34965857226d4b2c94f52b5e264a322c9d713d2191405e89651b5a38747c28fa100764c9440f89ef13d63f8a4f7c6790e163c0c169810d2cce3f2a4f5c6e31fd64fc40958145121e3c0a4f4c0bd1fbe02f44b289e79fca1b847d04645817a19147ef49df858a1a8a322c0bd12ca36b470e8f851fc219147d04965817a277c4f38fdf0cf22594b4689bb1a923e14c1a99811fc5279e05e8eaf13be02f46a48f85052a00ec0498821117602f4244894d294a27863b58fe28fdb12cc3f649df817a3abc6a48f8513bb00ec14a8093104222ec70e95031fc1276e14a880a93b30d2c27d49d7817a3aba4eac15d192224a24e9d02912b1274601d89c5852a65fa4dfc1370c3926ee25784b31c5910fe17487b1087e648a4dac2e9087a0c8a4d7c2b501b926862e4867923621ebc377822f31920bc2219c8bb233210ca4cbc679275e12aa4c9c44705725f643c49675131359dcb554987acea03243df99d4930348cc060803292fb088413749758e6244024b9c6a3282a4f4a46cc49111b125c6292877891b3051429288d90d3525ae00f8029253a292c109496584d248d4391801f002e00a4a32807d01e241c4bdb917092c314940a2933a92bb1fdc0944839809e019c7828d0910723fba499c5271265079617581850a5607949df494f82aa24a24a5c1371ac524e63d4880092671d8c8a0909c925f123461040d5a3560352495c28b021d2436161959c920b05a489348d98f1a1decbd79332919717c448c4899a5da139243bc7790a462464301860b33151db633c86f38f2619de15f869e8ceb0b14c4c45f7930a448a0f7c13b264a20944268827101a215c0eb803b051e4a1408686750cee1bcc43b88d9121a17dc3b681ef136a5d1a440c655173118063b1889e84fb18044ab803d12e609f43bc483f80764ce241cc037033507960af81e48fef2e5c9df47d7829a4c9a2a1c13b0a851a1eb3a86868dcb14c42f684dd00651a1e47485310df2184a2fcc74b0fde1e622acc93106222522287c7ef285514060af8ab1333a2ada268d8e90d69128634d84318e6210c43cc440b8c9a2d921a0ccf11cf90bb65df864717850a96575864715dd09f604580512386463401e932b05da04540ac931f02ee17b4019824989ba03120d3c7770f7e060c627817d80420482081c7af0b8a1642065d85f15a503261a690fb188102f60338ea08167174c0e74069857e4272033c0670a1e63cc2ac40678a1e1564bb88559049201a40338ea880d3143c02680b303c212b440f8823104241cc451895520fa545c8bd83070c86032a033c17d0492143c2ac8037016601a42569253230a04ac1448067098a069c72c98ed2a2202f415280c9020609f412e812b0dca0c6a13ed00f04f31b2c8064103825619e484e94a9254e182c301877b293e485c99d40c98a1e1b74bf540bd816602f47d48e8b0c0e1b2c84e8fac817b05f436386e10dba12847d640678a1e46149298037009a12b423188bb117222f483988a312aa41f49d5945322f6019c10d80c908160d9413e8279110e004c2688103017909262878559006e4f942ac850f00d2494c8c282490682278414484ad0d0e13142cb817d0256156428780b300d212b418d85010a4a20542af88a30f0e514c27785f9107e39646f7915312d51a1e14488bd12aa14062ac804d0a1e00dc03380e522f608d4095817d016601a418d85011cb237bcb908171003200b40e5844d261d17e6292909d29521dec99d4501907e143a1a0c2491d520a962ac850f230a0a240be80b330aa22042808ea6849339fc2ac93070a1d0846158825d064105f628780b303c208442ac824902fa3ff436d834082fb092410885590a1e02cc0f082a505fa05f47ff86c71ff627a49b482990d963f343c4900082fb02cc15282b505fa092410885590a1e07842fc8ffb02fa27a412e93690c0e494c14c941502563f34bbc91488bf3156412482a50cf2143c91082991f9a1b744d29000854b08441248fa50dc617e44654249854a0bf4124850f0422156405981e11d520d0614e922113d10a96343850f0ab217ac3eb424984920bf428782110ab21f5c2568037016607841528eab0d8e62ec215834126050a963fb82108493143c10885590fae04fc15282491cf90a9634288988423143c1088559054a3884482892b1ffa24bc41c924502e24522497d3cb1ff61b0496f8ffe925724141528e21042202cc15a969301ba3fec3638ffe920b143c2ac94011cb10a966f7850f042215643eb82a5095a273c72c8037009a01a448288bd12aa4fa403380e513c2111cbc69148920b) (ReplayFast.packedGroup 6 0x19e469884b3008e140c6d987ed1b6a460c428c2d130f51fb6023886b0dba20546dd9073157e5a22281c047096619e406a8db523060b4482a80aa89c301d465341e583ca02f475841e58fda21440f284e10b5601d446680bd1f424c94413880d054208ec01d8b9f25d21b8c24b800b1fc63fac8cf968889c3138442841e5807624844a1867905d61adcc3180bd12164b7c3138e590b66501c41288c71fc65a2c3dc8feb04aa140c4b28fcb03ca1d94b598f0292cb0ae4a7b4943924202f47f1968b0dba3faa490c03b095e166c5cf828901b9242e05e8eb4919b02f4666446788ce32623f6c0bd0fda3522436c0472fa11fb605e89dc8a87166cad044e18b3612bcad14281808e21aa0f7c16b0b364f7a06ac46710d501d675080d500ea250c0f794410dc239d213ec82110d907be05e8e6f01ab01d404381ef01aa09f20f7cd47050201d403c87ed00765104342808b119a4c94150882111761b84785812d298616e4801876b1ff6146c37185432556403c27184e103de5a22466d441010e3ea401d80870116242c3b586dd1d165a2416888cc92173e9c77593cd2949226ec4480b4850301e4a208075010e0a0498f889a8503351c03c80751242259499282a1104e203437094411e9e510402880870116463c98e90b71ff60b440eb828126920e043ed890a92cb351c03a803b010e27147d349219a8e01e403a890f264a208445d86e128825884801490f810e39fa485d3490a4219e4a4b874924121a6ca168729058a1114bc241ef85a207ba428c0bd1a911fb63f6807512e2021c05e8851030a02e41688e9f28823a9c466c6e11f4a365c09d803b052a0244a108827092e5c22428c7ed00ea25c40438851288223346da900313ee3fea466c9710dc23e9c7d289f71b2d21464b880bd1b5a3f8c4fb8fe08fdb01d4a2e8e588e07058c0b48e488b3f532c428407580ea3a82169c825118e213440f88af027605a425e859f255d01d66f7807905a6022401e9473288201d438199db31821dac44d87ed1f523c2c7e790031e4604bc2d4890f108e5b523f6c6e101121dac01e98c133b651cc7d38e7d0fda3baa44dcf4f0dc23cba381c4b305a651cc03c944100ea39643818ffb1f5216cc44d8f0b02c61b8c80798b112163f3a44dc5b3288251cc7d489eb0eee400c7e78169027a46fc42688bf2bf11c0e03a82d31cb251cc38186e111363e92381c2d328e601d403c8e590cf20224a6f87772d721c0c45c9073115e094c259851702d252442bac57505a21e849df4703aa0610fe3708fa485a70b4c03c94411bee0b4c381843f108a241a21fc0790e0610fc16999db00ea37a47068e051c322484c1a803b025a209c40f85b9070620348378964887f3494169c4b300f21c0cced9441119a10fc4f8876b13f23c2c73a8163025a00ec14a9459012e203440f907320de524408382d31f9e21147d449f993f22114370840e93f360d4b258921012a04e47be49f1887e233425980790e06676ca2089f11cea3c8c01d90031e1653e4096800980124cda4f8c0790e0610fc46684b333b627ec37089f1108a3e9c77598d113f127ee2598f8b1dd205a44fcd4c3025a515a4f8d9db2c96248601d8c072e6a024221fc0792882354403c8703087e2334ced8d891ac224846d288450ae124860b1812f05260e0c490882d1092524477f82d12d1236ea21fc0790e0623344f880790e06510421f49f1b3b635846d987ed1b49233603c944100ea27e473080751e5227c403c870300ea00ec37089fb0dba23324fdc07513f52336ced8e391eaa233479d49f980f201d4a208e6100ea394c4f880790e06676c03a8e390dc227e40998e5713f7211479749f98076024440f890f1e9927c603a8d3e8e0727c471089f100f2510471289fb13fa27e44f88e0d0076501ca108827092e203436e8e2b2d120b4438149fd93e234c24fdc9f100ea382a4fcc9f100ea34c47058e0d1c42388c4fbc03b095e50824f8c9f1096627dc6d88f89007616e4ad049f793e2351c25997f9284127d69bb847e8bdb00a42f649f180ea3ca47a580751aee17f625985fc8b7b16f42d4902093df0d2422a49eb807a00c24f4c0bd1f412596bef8b9e8fdb04bc4878c508ceb19d46c582991efd167e9b7859e8ceb0a546d3407580ea00f499591ab30f251cc0448079288219d43f68e7e92071b7c80047ed9d4e1b9636f8eac8ceb19e4a6f944100ae191429385c92d121ebc4d090870dde06dccda85928c8b19e4a6f86870d361dd4172c6e50a6213641024079817a3a7a03acea11bde191403a944100ae01e442282e50897264c7d486e3201d10fe422823285cb1e4c0a8966733b624642e7844b21e62014404861318721ec4a4b95db039d01e6322807500f2676ca2089f104660b943b585c3058a62644f985b7201e0f663708e8a85cb0b9473a8fa91e16527c80194e926490b9633a899284a71b847d342338ae236d203cc64500ea08ccced944100f260c418d8d470122208445d8ea7294a1b74804423380ae19e43b59733004e005c014823301e205e49564233a8ca240cbdf97b7046501e648c85cf0f0e114c03c88090696065638d873e80f324642e7878708a610fc40481950e3630e493740758c8a01e403a8253288227a2129c2530c8901d66a380790c8a510412989d700ea0a543d640758fda3dd403a950284a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9401b819d05e2258c10c861f11c622cc16283990f2625b40f68f7484371894377867918821ccc00f847f31324274a16877b12ca50aa0ced2fb05a2676c4228f7d021a3ba2083c0cb00ea33140658093092e2114c1a9185103e41cc03a955b33b63834774923129720b442628f8a819701d406580bd1a0e032c27080cb012614cc3428075017a19e4352803b020e18e427286250dde3104399819d09a2258c10d82190c3e0e643c988e312da33dc45981ed8dc61dc20ced2fb05a2676c422819c820f032c03a81ed020d086e14a82c5126907b601d8093019601d442281ed2f9665fc68641edb3b61314168819d8a863382083c5391a1d032e06580bd020e3522065c107012619e4ced80cb0c724bec27286250dde31043d08733003e00a443f847f09de43840ce8845054636946d98d311ac212bc1c183ce833b0b4401c80bd0cf21a942688963125a251410c82230c3e24c4473823b047e54cca508d2c819706740658093020e12bcced80391aa2090469899191ac10676083955b0465032e0ce8107012601d40f68271019624c43b58d9d2bf634d20f6c039108a086c12081ed0966011c01c8c97102a41cc05582d1098a353a0f6d9db1a6a34bc6938503098a075c14983830be20b442cf81ec84372114ced8dd51ad236ac3b584c50706567c4a2419d820e024c045876b1a9d041e049819d0436139408380bd00720aa470e85fd1f410aa625788450b420aa45cf4621852a4612083c0bd0126067410d84e5020e0a542728eb30ed624d416296671cb25e8470e4107908a041c154c2a91f95041e75986790e16461441088bb103e41bc413880d108a3f2c70e8f03020e12cc72c891528fe3faa10dc19d012602f410d89e7095e00e442286751015086e0ce809300ea02f4310827104361fb412089310ed61b847d847ed9f6617f4717421b817a086a310c19d0072024c05e88450cea461441189550436242c1208c971be1086e04589e0833b086c0ce45fd808e4baa0cec093033a188405e86790d4a17f431c92fb0c4a1bbc6208733003e258c43f894505e211fc10c822321c2187c498892d11ce08ec11f8e0f2a660a5470047338cf212ac399949b123117f6049819d00ea09c42fe87ed126208ec19a840f052a3cdc49a966705891fb63b590028f5b1dac249894c8c43024c0ce86210bfb0a5412085fd1196264a310c29509ca19e447085f10bfa08ec7d4419d833a086e257803913b5067603a955b033a1dac00f80290546140c2f8819d0ed6007c01482a3108a00e410d8241052a17f697392e8898b140c3b5801f0a3e19e49df86b50f6a18ac262878d0e4e124c2ad857f08f5140e3b58029003e19e434d878d0ef663bc262c70109e610fe249847a85474bec31282e90dde1c4c23f87b520a65edc27991410cca18848bf421b8a3e1dacced86791f024614413881f10422034839906f1176086c2598047297648c4054859705a205842c896890d6a163c5cb969b08e6294451387e51e49086e7038e1b026604341c182d12fbe5a24a3f8e36833b211417e8e95180e208c4aa8039033a090464b8df4833b301c41088bb1046255440f907300721a143528e230966011c9188c9724ae02a410d823f054661d2049c075012633140498e710126350404980bd1cde067401b8093087e12bc2cd87ad173d10fe21f84979cea1b84734443f8c4a3dd47c586ef0f5e1b8c7c8419d8126556c01b85ab1c1a12cca818b9f117222f4144907312aa582a049c0750126342c28189d10339079625796410989067628180930076079403a8679087e12cc02384970c7209044359361294e4ba436e881512aa04ac0b08289055241cc45e923129760b442cb819d0d6a18b47fc968913263d8474e84470ff5125e7fc804725d63e9424b8ffb0c4a1bbc3d79154892f12cc01d94bb173e22e445e935105120aa483989552462325c168823525f60c7c7ae84471fb110fe04981e50bfa125c049843e892f01d40f28503012617f47108ff928720b444479185104e21d424b859722aa00ec3d786ef3166189478f99311f7a04341898fd9084e1e2440244978bfa1fb424b8e131c62189437787af0dc638d23f6c8cd206d17f6aad8e208b130bac3bc91f90b124efa049c5030bfa024a2a1c10d19fd024e2a1809300ea32ea2a1c0930a06250c120854310da241a2a1c50300761fb425785428fdb250c12086390a0600ec0f280750cf21fb40238c9725d22054144907324620b4435a862d2cd11fee0e7946d063d1fb64a18503012616ac4ee824100ea18e471184930fda1fea4eecde9138b090401d956b280d250e2d581e50126140c466894292cb13cc8a049439bee00ec25995a0919b233497d49218fb22d6a24bc8cd2871024e28181e50b5650e416882950076024c413880d250a125c5cf48fb826a146c8c048cd85a215c601d81d7052a46145cf88cd104d140e6a689210a32166c257857103ca140c02e9621117222bc6a8862511f61bba490c5ab03ca140c2b884e100ea24844a194ed1b65250e4a1823b1b2d250e03a88f5016e01744a18ae715d2124c2ea86250b061bba4a1c07504e209b41bc86250dde11fc2c58d7b0baa4752490c67905d659ac35b91f91baa162cbc048fb91f611fa2b8c50303ca556c2b848cd892e4a5a281c1e50a0613823f6c7af0b92114ca1e8c2c8a07) (q (ReplayFast.packedGroup 6 0x90410d81ed1f95086e00d897100be02f4781421981261de400d89710bc201d405e805f034e09c47eb8f151f660e0c11d892e83db0e0c49741a781121dac9fe88df19360aeca168e59031a62642de81ed1a2e338c660816b034d07b601c8eb50482042c9f38df080bf024c044801b0ed64d24290805f03da1d7448c405f9cda01d466580930036522c0498089269219e400d96550bc201d410c8271043609043708e7d00be3baa10dc089269219e4b2a85e1043209c47e783cf32522b8a10cc08926921dac33c82bb285a6264904862b31c907be3c786a083cf1d6c1c8401b9cda01e400d81e701260b0c0f78679011224cc25541ef812619e404481e709561d8c00d82c300ea50b43c7889f0c561acc2c2849308f1079e03a80bd03de079c66641ef817a079c75881e70126006cc5880bd03de3e843718fea83df1f5c46f8e591d6638740b493da83cf024c0f3801a83db19e431298e483cf02249a498b1058619e484e942d31ca1e3c312862b0c25069e6718d0105264334609410f88665882085ce2d27c23c4a02fc38315c5006e05e8e9f00ea086c049801b0eee042c0d3805f19fe1ddc04493490a2e342c67b81e70dc2330c6748d21026e1852085c0750126006c04493490eee0174233849329ba161c47a401b80ea086c049801b0216069c02f81ed03de0a7c370810e83df33e466e8cbd137e33ea0f6cd050dc239f20d3c089269219e4116410b8036086c049810b01124d24296852f0cf21894c729141034e1a6a085c01b00be086c03a8cf70126124c0f7814102161b8c68a410bb07209c404493490cf2134431592e10f024fbc085949d03d907be2ea8bf11679043e6618d1f021e33a20eecb972b760e420d3c78103ba4b8200dc01b012602249a4805d08ce01d424994dd0fb623d200dc09300ea07bc04493490a5a14bc33c92fb0c4a450417794150d361bbc1c882530036069a0f7d72d17e217542498b3c803702249a482530cf21a643c0801a83db30ac5dd8c350a7e095a030c7e307423a7202fc21b03da086402f809301124d2428b80750cf217840f3822d04e2124c030969b186630844c982a91e4a16c43e68c2d0ee630da0f3c67901124d2429387632d121ebc359906d0c560bc438084130f0222544014061b0be33d4120893f06823a2c09b86151c2d017e10c81ed0436024c04493490cf208b40308679043207b410d809301124d2403a82710d0e1a6c39890cd086214c43e2878109b20cfc10284d103ce0b94022805f08ea45640f78233185e309460e8c210dc217d44e642339d0e08cca8a90791be5079e00a843e80c308640f6821b012602249a480750cf20564030801508ce09c4343869b08621e0419f8adb03cd018604493490cf20184116d2fb0c4a119c11684d080c302249a4867904e21a1c34d873105ca0184268847515ce07bec2f8cf5048224fc19a81ef1c2d086603a821b012602249a481ed00ba119c138821929da5b4c151838f08950866044934900ba119c33c868704321a6ca0a80990e62433429886f9067e079c1e78ae315c20e9474641e7956e2b140f38ab088cf1894377847f0eaa654a225c271079e116c5728ae31326266479242a3812602249a480750cf21ebc377862b0c021e0434d871b100215e4bc0421980ba02249a486790d0e191425041ed8126086c04493490a5a14bc03a81ed0432450413882a308961c8439383cf08ce3884afd8fa488cf124c61a853f1855112e151809301124d2410c821b25c2178c04493490a5619e429684d106b70d4427d82048547086c0498089269214bc2968219228207b4b968ea71d461b8473e813d1e5d0866049821b03da19e404493490a561a6c10c82a2846737dc2338ecc843319e4049869b025602249a4852b043601d4b96801b0f021c941ad85d904e2264c22d8e8704760aa44588f671e82307c1d88c2683db19e40498089269214b4297852b00ea07b434e96a922821c843af92e12a5608620f6c0930112086c11981ed0b810f3ec2f82411f5108ce11980930cf202249a4852b04361a6c151c1dd25c21e04c73844a83bb18ac2f781dd09a108ce0498089269214ac10d80750cf25cb412982330d32006c3c085d905460d6e97d862505de480437742a384e2264c15182a9932623547de42a39ece2ef4c2f8e8680374b8431585ef00360272119c09301124d24144867904361a6c0f6823313ad094e08a88f4846714ac2f880390466588445d88531d4e0904b0680d48467094c801421b80ea332c0499327025600e404980890cf20aec9a496a90e621a743908799132e1d7c46f8517043214c426c84d505464bec312890905a20ba4377865b0a1e08cc10d8e208547024c04493490cf20aecb5487310d3a1c843cc899711be1d7c10c86868467142ca50421b8b56151446388bf2c42388a10cc6790a5a4b848a085e30d6a0b4410c84b3008e02ac416882f2332255443590030bbe3fea10cce211c4665742ef41eb85d616248fc93bf018f108ca1540138732011c01c81d7052a4614413881f104641dc42b801312aa0b4416d82d927620a540eb8039222a07ac032835b018e203a0f6c6050bfe06769709348820f2bdc57c839b15f5032ea1593be81273a8405e80cb1cde032c6a080cb00ea33cc3428093020e086c31286ef0cf2310439984e525f618e40658533017a) (ReplayFast.packedGroup 6 0xad435183cf2252324412c815b1fe1032e78b894b1b8902fe0d380931d22006c15a98f101960ba421e93bf08462e5c5f0815d017e112c30597668197006c0d3809331e2095c30580cb01df057406ec08d0339032e00d82b501ba3a4406582a3235e0c645f0913b08a603bc9df40cb856a037408591af06322f84a8d913b08a605e4065410b856a19e4ad496a905ca16240858c9085cb2e5c1c7811b20da125cb32879e85470ad4b5482e50546324218cc2b5235e16a42298be085cb0ad4b548589071e0a8e05f812284af006c0d39239056a03740498e910d460cd4a23820f235e0574a8d8be108a644ec9df84f72855069e0af81a700360ad429c83a50d45073e9708122834f35d404982e51d21042e05f81268127069c0ae810b0036024c174843d09424efc5cb82568127069c648801b0546182c085923901260ad40e7820125e2443418f82d109c20bb62498e46839f069c00d838f039e3244151810b2472095c229844d2682140c2624257839e069c648801b0546182c085923901260ad45f08fcf04ae096418c873b05d9095e00d9239056a0c7c16884670b2e1b7474e93c5275e4a543ba84f32a6d073e0d38c9100360a8c305810b2472024c15a825704024434525833b063e43b416881cf0b2e124c2338be317960e745f442578036042c0d38093056a324412b82e9087a4efc5cb853e84af069c08582a31922006c91c8093056a0e3c12b8587089a4d0426281f30406546cc6293bf285656a42a144c5856a13142d4cc7b22321cc42cfc02904191316262858998ca2f4ccc68bc68b0f324429fcbe11d2a37b4749861d1c7d095e0d3801b071e042c91c8093056a63c42298be11d2a161c29f82592a364d0412b453f856a14fa2c3c10b08a60a8c00d9239034e024c15a95a90a7e09640f982032a364d042a1c0e1087d14fe648831f05a2119c2cd8e928547069c0ae801b056a1a8c15185398e4a4434a7891288a171ebc2e4880685470a8c0d3801b056a1a8c866810b2472511c107825919220c6487882ed087a140ea8d84f789ee10fa176cbe11d3a124c17643198cf266cc2e484532eda546a151c1a700360ad435190cd021648e4049815d06320a8c174843d277e2f843d884c59d3a1b747e74319992205749788725221a44a412c815b063e0b446a884c51a1d0bb65f487e717e90a8e0d38c9102ba006c15a86a3219a042c91c867931e2511c107951b04ae50ac35b831917c23d0c74e42578f021dd438084f5087d04de09b8d6e82b70bb432686491811042e0d3809300360ad4c7886791ab2056c218838f0216182c12b82a3007e096c281930f041a45dc978977f221a139430045038cf200a430042a3834e056c6ac821884af006c08581a708620ad412b92f12efe2fc415144e592ee26e44c78991134619340cf8d7c84af0e3c0ad8d5917e217545e78bdd1d19042e0498431034e006c15a941504ae042c27282592a3613dc38985950d621ebc22c832289cb006c15a96bb0d45062e5b68bab0a262ec2085c01b056a1a8c2189177031644a41a8820f0216096c249425780360ad4351815b1ab2063412b825922522abc1728e951c1224140b28e0284af056c6ac820f25e21c945258bf104ad10c600d82b503d9069e3bb81a6866b112c250843084a7094c629898b18d20e8c63941a78036069c19a8433894210ca270ccd533ae13169298e2515fe207a233cded08ce52ea250c2b5068e08b489482010d4510ce1d28431856a1a8ca0a912b08620c9a19ac1a7003663c405f844b0c164b84219801b034e112c05f808d066a125e12c93410e110cd6046801b31e2069c225860b25c21f3c05f833524720ad424b93e3064e071c249902918d6315c1de8c8c892f3a549f183271d3a5b7c0e385a7092632343ec8c8a88cf22ec45c882120e6528c0008047012232ba225c0bf056a1a8ca0a820f086210ce174817312b910c6a8d91af1cb902fe15a8019005a02fc061820d042a54dc12c951b2f6e670219ac1a7003619e415a98f1066a182c970933b2a8e049c5cb838d20da0d4ca8d9664834f006c0af81a7074a0f3e15a86a3066a44a412c92f2874b0ad43058201221a0c9a19ac68f0d45069e0af8d75034e0b9600d82b5156607b455b83bd07462b2c8d78ab8845b0ba41164253884e3e0c629421b89262bf458a83bd07462d148d78b1c834f023400d82b51d2a069c10d8cff00ae096c12992f105465dfc1b792f301790a8e0af8d7504af139c2ea8bfb1802144c5b842538036096c0468679056a63c4107860b04674b84a6f422da77e105c18f421b80c635d40af821989262af20f6c2e9277e105c19141a78b52166c79e410b82160ba444b410bace24d0423d40bd8e9a44a43514093935e006a03ad6850e0d017e87583fa80373a8400d80bd00be3e1200dc07500be02f4666801b0126069c02f80bd086e042c7d095fb1c39042e33c890d086e02243b593fd19360aec72c98990b7a042c6f8890527bd069e05e805f1cde024c00d8679121a017c03a80bd199a01d405e80930036017c0d380890ed600e40f682190436090437089bb1f623bb4c8c8e1084373f5c80f8f151c5e24ac7d94219817a017c049808900361dac0f6803900ea069c29281491d6a09043708fb11c224f9c72c931b33a507b603a80bd0126006c02f81a704e225c43bc85e10432))) (q (ReplayFast.packedGroup 6 0x112c3f387d516d115fe17893bf0a1e1d2c2bd857f3036124cbbe40b381ae024ccb58113235e02ca05fd1f51d2102ce06b8679012665ac0f4836d005e310c85d80b319222aec5648ab715721f9ccf840b381ae19e4049801b32d607a41b683790692044c01790bb039a0784342870b06be02fc35b8d7501660bc2347ce9d0c8b13142fecafb2ed62c1a1c6cb6b070a3a7210ccabb15960edc5594113803619e406b809332d607a41b6837b069200bc85d81e10d0a06741c28b970d6e2dac1788a6b00ba02d44e58113017d06760ce8e90839b02344ea41bd94d63a7206bc02f0126035c0e68219103206f40e4837505ca47ca10cc093005e006cc78821902ba0234a0b934925c21c64154c2a51da6091c74342a383ba1d5c1c6906d06a508660e68093005e30ec152861d2e1a2aecaeb8ac8839b024c01780d70036073410c812b02ba06e4a0b912b299e5d241544219839a00bc43782a50c3a08620e6c093005e035c33c81cd02ba505c10e81d30e16174a123c6e31fe1087633c825702ea05c4a15906d229e1ada0e6c093005e035c0e581d50ba6091c10c40d788b635d40af970d15622b1455d8649116e3cda017c01b005e073402b821d06f2093c03d847b01ae57a48ac81cd005e08741bc807b00ae11ecaf480d72aa219e4a0b87810eea30e428581dd219e13ec26c906704ae601400d98f10bfa324455e421d839a006c01f802f01260854078821d22b201ccb7f421d812600bc00d82150c8a05740e281b705461e043ba821c8c8b006c04998f1282e17f46488615ae1a39fa2fbcc910b521106b8683a11cf908566ba815f1cfe5c340c99806839b00bc0498679039a0de4cb581e8839b024c01781cd0cf208540de844111ea505c3f8841e842b006c049802f039a19e4c78821502ba07140db808d05461e0411942a3a7de202440292f10f621ea4195981a842b085400d98f10bfa1cca10ac093005e07349f791ef054608542498021219e11ea151c8092eda191447c8204842b06fc0918732839b35d40af8ac523a617dc558970d0c923a1a017c6790126006ca0b87810eea00bc01f805700fa01fc12f824f09ce0734ba684d108e608541518615229e1fc49df421584be44a402b803f31e205742fa9415042a1c0401684de8c2b1e0433c82a303aa453c3f793be839b19e4a0b8775003600bc01f805700fa097c89481dd0f0201fca2780931aea057c0e687f10d1e11520e6c7c503c22b1455d8ac9156e2ae43238ee6805f505c33c80930e0e00bc30a81cd02ba02343b881d3022a537a083c3a3020d1dc6cb586790fde54d420f46158fe211442ded06d04e907360178707282e19e40ea81cb0fde1fe483681cd0d6d09268c38b3e839b024ccb58679130a641c3ba87c5003663c40ee85fd229e324402e824917c21852017d417005e057404687810cf2006cc788232805f1c1ca0b80930cf200bc0ea81cd10b61fc483686b70b7a453a017c707282e1dd433c87ef0ffa41b435b81cb0cf2024c00d98f103ba453c017873399220862383d4170eea1f14049801b03c219e46ba815f158a1c1ccb581e906f60db41b98ac9156e2aec32381910736077455c4707958a24a43c098f10cf22ac43248e872e1a0c1c89587f103262ad4a67906d08260bc42fe860111351a3e20986b68ceb66ac5944645900a20243d891c48c5b3a046a545f5811a19e42fa81fc855302344ba801b0cf21d7c04998f1041e0cac144976702521ddc38c851731ca10fc239948520520aa210ed8f10cf24b8438081dd0439187e7d2813f1b2d187688e8d508167024ccb591af21765a7c0b8852b01650aa67f88d51012a20944638545055118562498bdb17962fcccca8bf48493022c12481fc8bfb19e43c0877525c20774bd845bd8cf2006cc7885bd235e00bc648815b0926022c398867929be324400d805d31e211ec26c85310e0216143c0900f17f21f345fa402f82e25a7c090852d0e9e00bc19545f58232537a2f7d8930065150e2a18c7518c20eb463645d58fca1fac64345c18246049c933914f0fed16f612b96d08b5716ac1848307177116ae5db831117a916a65cb95bb071d092612487788b13162464e87e7190116263f087df0fb231fa2c3ce910dc639f22a1cbf717c60e9c5ed43a197ce2f5c5ef83a117b114fe5918b6707422cd229cc1cd321e0752281caf115e62bba27bc42306bd13868148466898b3a2c1468e9c894314a4b8342e9968a2d0c3e38b46826f3a7409b82e8892f060c62743a5874a3a421d1c497074652fa24bcb11075e2c6a233c46718de31e2233c46707660e9c638446798c60e84633444b966a1f3459c443384ae5d9c1c681dc854b0a94326864916c5107e83683cf85e21ada1d2ce951d3a169c59e41a7834e3a421c2d87311160e841d98b10866b20243d492cc865f5c7c6ed8efd026a3f62151c1cd03961ff42fc82a2863311d455e40cb81963a42176d5dd0d6d07a64c281e904e90ba655b838515710b9622096e1082e4efa151d6e10d6d095e211841f0d6d07a683381e8826f095c09b8dd284af04fc0998f20834f20240cece7d0dc63a7205fcab7158a2aec38a8357065e21f487b88b511fe415c563862d151a2b243f3878a812702fc00d81a7012610cc0ae410b892630c2049c0931d2247d405f92f10036069c91c810b04020bb475e410ba5e2) (q (ReplayFast.packedGroup 6 0x1de00d802f057e62bc2e9801b005e07bc22081eb003600bc15f98af0cf201dc350877d07c2430429f820e80ef006c017844103d60afcc5798f10cf2182c03b877d18f60f8486081e9041a1acc380802300520f0c21f4077803600bc22081ed03d60afcc57807700ba0f045f6889a87831114a224077803600bc15f98af03d6182cb6f81ed0782063403b83cf2692596c2768b1f0a0114fe1b985bc8a03300c6478075205d13b658f8ac280ef110400d802f057e62bc0f5860b2dbe0e6435283cd13a64d24b2d902916be2d6c5808b2116ba01dc382891d1d150f3e4ac83cf12510f060f5802f088a10ec220801b057e62bc30596df0cf23ab4276835f00ee16f41e086570a063af41218cce89db24944b6444183d6006c01782bf315e63c496b94a9088e182c1f3885b0bb203749948b1f1d5a2b243f28ac283d7006c01782bf315e174c0f541e59f4663440f28fa688671b8476941ef808258c20f5c01b005e0afc0f598af1d5907b600d802f057e63c433c808d269214b429792e12a6e07ba0f5c01b005e0afc33c869d03d6006c01782bf315e19e4219877d03da54dc9a484d931ca5e0400d82bf0cf21104878834709c359b420f4441889650ac358996b077a3ea41e0811a8867124c5a28b3d0fc62ca20f6d291148507ae00d802f057e62bc2e9801b013e006cc7892d70c16037401782bf315e11040f583b500360afcc5792d7295204ac0f698f10c1603741e791fa83db0afca1590f5229608b20f5c01b005e0afcc578ead003600bc22082bf315e52a40f584331d7607b42ce8eb883db07b48fd44338cae47eca15822d046a1b74219444180364b5c305802f057e62bc39c44339aa238949b08d0e83db07b4a15441d902645cc10743cfa0560ed42d88eca87830f042ce85b11f6d024e04999c487833eec2d38fb4877b479c18699c4876b25447284071855201c21cfcb6b1d590e7659787d516bd0cee22383f3083a1d5c08942a98fca1f4c5b4411b96b619345744113888e2622049c30d06062b7a038c92116b900be00d809f005e006c305811b007e03bc02b80930cf201c4886827f05465c6422b81130386072401f860b01de0aa40468c9107250aa6838839d2a7d044e00d8057007e01f40f996e7003a057464889d509ce0384a694071805e006c305811b007e03bc0498071073d03be61c80570c2e01f2038c01b0c1663c407783b501e2006c01f8057067607fc0f9807b055211ec03884db0226031219dc3b50036182c02b9719067663c433c83bd2a7e08648388433192216a4b868be11cf90ef630598f10cf21a6406e85f6876b006c02b803f0c1663c433c807d03fe07cc077803f03960aa412b87a72dcd0e7e00d811b007e00bc0498d7502be0e7c30a825f03fe07cc1548782873f057c6ba8057003600fc03e81ff09ce0aa438481133126534a089c1f30c1663c433c92e102250e760fb869912720c621c9c4e701e90c6602b803f006615ac9a442a9811a32444ca89a3061e39fa151c03f08aa46a4b3f41a789c2069a10acaed17dd07d64a4830f1269046e08d801b005e182cc7880ee839b25144a083a712d9046e33c801b005e182c0498215039a046c88681e903ea31ec3e78731041a54dc01184d9087d07d600d8215005e182c08d910d0cf2024c0f481f5043b08741c98b1907822bda10ecab715660ef456541f59d2239f41da81f484330064b6b41f595660c34558411b8126073400d82150cf200bc30598f105460cec100977f068e046c3e788f301ba1cc48d783192a6e072c26c849329ba43b208dc02f05465dfc00d820b04024bc404981cd042a5aa415481f5043235d40e58c91043a046c2e042a9805e0a8c00d820125e2024c10a82a903eb5aa400d819d03ea200c3d4933a8547024c0e6801b042a00bc30598f1073e0a8c3e780dd0bc10a8e1518e911cfa0e741dac6e10c390e7e00d8093042a00bc30598f117c239f406e8c91073b627c55942a985520e741da83a916350e7657c839f15f50aa655c82a915650c666ac864b03ea2ae4154c39d157507d67488e7d03ea5c320f4d96b06e607a2151cc4d0bfa2aec1d78ab6843b022c33c860b31e24b840b8969f0f9e551c0918b9705460064016821d25e208048868b6b10063a2c0de84c5176a0c445e4421d841a0dec1b98b6b100606f42628bc51d39085633c801b005e182c04998f103fe07dc10382090d3203742d48c91039a4d24220821524ce00cc02e831909a1085633c84dd31260314a9b820506960d3c0c98755288a0f3a0fac6e1065d05ce0948e5d02e65b9a089c25f007e0074b7382a304ae0492059cb6b0d1d00be0598057003600fc01780930cf2044c978821522520cec35186f503f607d40ee807d054a057c0e281c31da616240ce87e50a7d085601f825f06de01f20fad2f100ae00fc0fd807d054a292c30e8ed30e4a39fc10a81f503925c32089c6790d3a006c0598057005e024c089825f055208742fa815c8553116c172999a843b19e41548c910b522aec10e87e70fc23d0c56481e315950aa600d81f104be08d401f8679003a5b9c151825728960874af18d750a022aec55c839b0b0d087674e8a6b30b5044e00d80b3007e015c017809300fa30ec15440d795762b243e88acc8167035c33c809332d607a41a48113005e02cc0af815d043a23d42bf84ec8897) (ReplayFast.packedGroup 6 0x50bc9588560844f56c42ad41e980ee089c01740b38036182c0bc808300ee00bcced86790e7202cc10385a91de63a2c74e82851e4a1b8478d40b38036182c39c802900ee01d402b802f33b6064410080b304a63bcc74e40b3a0ca02ca0c8d719007e4c3a0bcc01b005e19e4c78920929be03d629185212a6e1a6a041c01b0eda00ba03bc075003600fc01799db31e219e415a9473108a021c12d92392952020c21885a931320634904942b0bb65a6c0148a730e2e4c3c01f8029041a0dbc0aa897909ca38e40998d8280eb00bc3d6807480c31dacb3385c32e6625641c78945129225b48f7806080eb006c017807700ea020cced98f103c219e407a87c510ee2464c4c878704fe07a4270860b040e485c1c7845526920ddc4b38931039a06444a040f5803600bc03b80750106037633c86f308b5020e33c82b5108a4b5c13f98990c16116412c80dc80eb03d401799db003663c433c8075123262643c3860b057e07fc103808280eb03d403b802f33b6006cc78867900ea05e4904808b248643340b5c92d1292251445b8dff1c7238240b58ee282f3006c01799db00ea03d403b98f10cf205e4b0a8227242e17842ed8493074a0e143959744844f676c9a487792486252449688b71c7234a47048133129d05e600d99db31e2182c90b93490ef2490c496896d129222dc70483b3076e2504103893480eb00bc00d98f10cf21244305807481eb00bcced801b31e219e415a884525ae52a42d498990862182c3bd92090f7e1ce48a38327126a1c5c10083a280ef03d400d8077005e19e496b891931e205e43bd92092182022c0d1c27f083d05e603b941681eb006c03b802f25ae24640bc996b03461e3407a41a382f20d1c017807712321d0400d92d732d619e4248819733b61a1407a86f5072a124c0d14179803601dc84e802f33b619e424892d71232065cc78817903f626146218227094e148490b9201241213ec39685bd09261524a6e937e844f676c1c786852692259c4a28949128210d41cd896d1d3a50ac2254179803601dc01799db0cf212441c792d71232065c34280f50f1a124c0bc874103472c745948b45086a2d0a0bcc6f906960ccc27d94cf08f503d600d802f31e2485c39c934912ce24c4aec894881bb63c41b592172692005c2cf40838b52485c9a481cd0ab239f203bc01b0c1600bcc7880758cf2124c4a6921729bd00be00d807500d200ba03ac077003600fc01782bf31e2182cc5780dd02f201d485885dd0106096c12f80f508ba105c20a83c10b2103d600d82bf315e182cc7886790881020e15f86790782537c0148089041a2c7c07a83df072501d60bc801b00ee00bc15f98af0cf201d4041825b04be09fc22e4083803600bc15f98af02f2182c03a96df00ee00fc33c81a3069e0d1c20b84130d76015c27380f9010611cc28041e583ca388c7a681631e110796482912f1c15068e00d802f057e01dcc57860b00ea5b7c0bc85d903462fb422e958306ea00a49a481e52a6e136426a8b9883cb1bf461f94ac8347006c01782bf315e01dc814860b00ea5b7c0bc85d931e2037403181e105fa51cc42f94a921820f9c2738b1f177a3b946028c010f9a089a03ac01b005e0afcc5781790bb201dc02b803f03ca08040f98a8905da0c0418c802724865654496894912ce068c3f480751eb10c063be838907e50bb600d82bf04b607ccc5785d90cf240a4180877d2cda0bb418c430180360afcc578a8903e6093c100825b07e643d429f8a47011628ec18089f283cb006c01782bf315e05e42ec98f100ee182c01f80dd073219e4858902903ca0ed41a7822d0a4e1df4a9b8c4109da290c9a483c309aa1282276d53721623a2c2768a3b061e27ca276c03f31e207849a48319078613540fc8b9d062213b2293c01b07a600ba280c5d9094303e45cc43b5803663c430580dd03ca0afc02b8679076a1df4b36953720da1adc1a980c1072e424419395dd0e9a59ca1dac3d30035079601f82bf068e0cc4293877d072e0fc404f815682f3006c03b860b005e0afcc5785010e7607941da843b094219e407883c12dce537c0bc80272559128621d856a876b006c91c82bf2b0263c4305803f01ba15fc1da824f00ae5d3433c83c129be009c1e9877d2a6e13cc21f85350b06107a1e9c2bf28590ed615f98af0cf20f04a6f802700520834273935f2a6e1df425087b507a6291c74583b51322265418589a28aff006c01f98f10c16037415f958101ea07cc91c98af0cf21a7c3be831914860c0a07ac2bf315e19e41e094df00520834273869f14860fb41da80f483cb00bc03b81e5003648e4ba6843b09c115ae01f8057057e03c403e44e1857e19e4270869e83cb006c01782bf315e174c0f2453fa6921d6c18c4527857e08341f98029072e1d6c9a44247861e3a2a0f2c02f00360afcc5780772052182c280873b2e9a48e4c7880dd0866290c8fd93490f42145c12381e48a0342c412f8331088a03cc1bf41ed83da3a2a078c0f100e654fc83842478dbe091a219ce8b08663b02276cc7f18ce309c0c8c64d032101de00d802f057e19e434e80770036124c4a683c12691110630081f51292575c4b3443f84ae1ee42ca43cf879e1f843f38b66879f2cd43ec8b368783149cce8430185e20c04745430383ea3a2a0f7c8131886083a0f6cb0106062c3a0f5c7df0ba9)))) (q (q (ReplayFast.packedGroup 6 0x174c2c48b0f165e2ba408d830483eb10141c741e7811a0572092c1e7071e0234255410ba162310c409803f00ae084c22f87390e8211fc37c89d881bb018415a80dd18860f3c21940dd80c20ad400d80dd02160f3c15281239d16602c819410b83c2006c342810b02271f043dd83470dea1cea085c8130199037603082b5003600740f08685040e06741c29387019b124c03a406180c21a8c305801d033a03348b98231079e1912066c6a30c16033439c83ce819b018400d8e8b05ea024a030c6a30c16007400d806122e608c47568b6b257a094c5ab85d30b110186a9c86a30c16180c00d831f2b7e513403083470e762dac085900e80c3006c351831f2b7e182c091839e803b044c15f86a30c16006c00e959d02a25f5ca9884a9262a584424481250876111c03080dd0199049615f86a30912006caa783fb16d608046189025208a40ccc618e36803b044c15f812500c200747f585411d8100760fa843b057e622c089812500c2091cb73803f0d4607cc00e860b2dbe006cb89868500e2020c75f8285108618b2038c1c700e1091e0fa8445057e044c0928061087648ccbc741f5857e044c09280610d46182c34281f5068e1cec1e7821883eb0afc089812500c2006c34287c103ea2dac10cceb710863b020fac2bf0d46182c39c40618d46006caa7860b091a07d45a2820316525b7cb89806102fe413c033903084071f841234125857e1a8c00d954f0c16111ca9c848d04061f040929173073d04963e084470676111c8af8123aec61cea089d88b057e1a8c30596a90036044cace81512fae54c425493150cfa157c26b96112ffe0bd4091844508760704c0d9341072e1d341fc412387f62dac10083bd1d15044e15f86a30c16180c00d867709524c5408982f50432111421d9341024a048a198c0f124f50866089801b0cee64e415f86a30c161ce45b58432824b4164c9e8708822719dc33e82bf0d46182c98a84a90c06006c223820301c2044c8af820b0662513417d934108fe136c933412380365c4c15f86a30c165b7cb5480931d1601c40e081c71d7e17ec091812507aa086219dcb6b18623b4a101c4470d460d1c39d8203063e56bc19d839e84070d1c1a7844721d20e7a070c1f304b24164a8d820301c2663a142c2851d610aa61548b5f0f9a2d6a1aec53716850d66b8785a8866b10dc44c42ab82820aaa199c63906cd00963ee802483df42c40f740698c0e01a2195c5ff2e810c661a896a686170a5c8834307a182068a181c5591d150c061838b0a824f4bc419582e5024e04a40dd985d05db1fac3e98b3885cb32440ae8f4285474bdc8468261041d0a167218d488497072cb2e81d0845f116c1b9807b0a7107d62468afc83d31bdc37d8798839b00fc40990f1299e0df403e417f968619045a04179a99e5c620b5c15d074103be33c80890c01038e60c84de81bb00fc12f81f313025b9a066c03f01025fcc9194079902612246218c3b269d006e00d8078816700fc4a340a789120ba2041cb05160e1f1c584407789ba1c0203acb45162a2d1c59487450f96029a030cb4516861f6480b83d9204900be129820118620c7c117835c8037006c01780610c4a1bbc3a586791882181cc7880750e261ebc10b866525ee1c64a6798df0e0101d633c862518821bbc30392fb31e250ac28796e30fe25cc419a8261042e13d4cc74061805e19e400d86070d3500be01780770ed6006c030878725221e4cced90cd0ef61e34013808b0a3e63c438084f326be154c2c7807522ee66c40e640758cf201dc03a8057005e01843bd878d003663c438084f30a3e1dac013935f0aa610fc2c78205007e41c40bf807c80c300bc03b876b0116676c0308083232a13ac4bd9688810700bc03b876b003652a4030896d0cf20334948894912ce1f7438283631d16020c45b8f54810714cc0f0868507320afc248999f126a2504185820112610186017801b295201dc3b5808b00ea015cced8ef12e3201844d081b723290186b999667003652a422b806080ef01dc03a8057003600bc04180b30f0e1e4c077845a8167020c03b807500ae00bc00d867901660334c4c827f057e0a8a066c01b01ba00ba059c08300ea015c00d803f005e63c405989193132182c0ff9217019a4c6a059c01b00ea015c017808300ee19e40599349004e038c077d71905ca115a071c03f057e12440a8843b0ac2157c07881c100fa669407196e68167006c017867901e9020e03b802f33b6020c0bc808b01661e1c86680ef248605aa077c07500ae00bc059878d003663c43bd8701010605e4ced90cd0f0e129c014802700ee00fc33c9719252203bc0e6855309be44a427a82132dce3104239895f30ee3f3a0e6ca43225261dc74e40ef805e1e1c00d80752522676c866802900ae1a640c882010606290c2ab8be103ea39f2059c1790106006c03a803f005e676c33c80b3123262642d4860b03fe081c0e69243125a03bc4a4838512ce24c44a08945080e503a0e6c02f0166006c48c9899040e19e404199db02f216a403b85cf039a0a1423381e932521b8412541e986b216847d341cd9d2239f43708fce816705e425380890106006c33c81e901661a8417681fb039a3a744a4896d076625020e6c01b252201dc5238b97039a161a176c01b005e01d404181790112129c0f480b30052015c01f821300fa) (q (ReplayFast.packedGroup 6 0x2cc3c9878d017e01d413186652ec201ec34b80cb0f564b6c64181db2e4d032e131803f12d501d6038801b00e902fe038801b0c0e01d2059c01d00e6029c00d80f4814f029c0598263211a4bdc0bc40b3a27a0732053c03f0c0e1a6454490f1102605ca03dd6cd0d3a01e633d863680eb032c053407380e2006c03a801d00f21e4c038801b226601ecba495cb0552155c0e081132e9601cc2c386e30d9a04ca03dc0b300f60074038801b05ea44cc22580bf005a098484640bf80360074899807108961a5c30380790f2627a420688d905da0e742ab908d21da092a059c07b0c0e007403c879300e2006c89980e72e920a8c15485570b0e044c7ed87cd16120ea4593407b803a01e4038801b05ea44cc03d869701663a2ccee8ff68167006c89980bf016501ee3c9807b1d1613140498af521760c2457d407b8f1a1e4c03d841d089644ac85d820e80f71e4c06e807b017f216c249835c80f7112c89e8813077a041c73e4079803a038415f80790c0e01c400d8075226601ec154844b038e044c05f86e30c3e39f203dc2f522661c643cc87510e9e572c1728e5d084a085c016807a81c301e4038801b05ea038400e40e78546112a070c607003644cc2e9902905460aa40f640b3ad36112a03cc0710036007403c82bf0d320bd489980750216112c38c913d0f3200b43a8874f00f7049c73e407980e2006c00e9133023601ec42d807901cd01ee073913303de112a038c01d003601c4c43807b22560ad4303879304ba18240a2407b803a01c415a825d310e006c895831f2fc644a400d801d056a01c43039887225601ec12e92f30c125054345877d30ae5de40598feb054619947ea862308e665dc38040b380ce02cc6e4407b80e20ad4303801b003a44cc151807a8167387c41c8fec80e30ad400e801b01e21e4c3c6807101c2107434e867b02461134059900f026e4164249817e82470ad434e867b0f1a10743c9801b2a72403c0a290590321038600e8c7b01e201c43c982b50036038442d8123201e124c0ce963d02fd067622682b51862117c98740e1803a03c406e879300e23a7415a801b01c2403c0ce8231020d067615a953900360c7c249833280e3007415a819d10b6069c05980711fe2124c12441a7803a067442d843d01e21e4c15a8c7b024601c474881a72286086a0d3cff10926672a099cdc702663c62038c01b00e1067600e82b5003644cc070844a8323124c6054145863e5f8cb2b40dd8f261dec4b090cc8167096c06e80b2826f083c3929656824710f4226812281e303c4756410b8ba6216c15440f1803a03c400d810a82272b243e68acc8217216c07ad13300f103c600e801b22660ad403d80e1a27a5fbc87840a79fe21b147fa407ba052174c8fd40718dba09e200ec01d26d2033400d801d26d201c4039cfa30d963eb2038c6e30d9a3fd2017c0671f4100b68f399ab06010076017802d00c20384ae8801b003a01ecb8980a680c3129407a401d803a00bc038801b2e2600b4437806100e603c403a4073933a015c01f971908ae0d3c085807d038607240398563337a432c23f410b83fe07c434d8c1b30425c6a078c49305d101864ce801b05f21a8cb54869f0c0642cc33e814501c20eec23f8057217601840498e8a81c3156c0e3856080e3006c01782b50d46182cb6f80710912553c0bf890a80e30ad401786a30c0610f422695a9003601c424980dd887a015c078925480e34d0407080dc80c301c410a8fdd1d2100be030802f019b006c03ac0e71fed01861e781e100361a14409811300c242c403a40618036044c085881303c21a14066402f805a007400d82b52a721a8ca98869f0c16018424681371d3a1ce40a2802f201d051633e89612e1d04de0f78b6a80c300b415a869f0d46006ca9896a92a7200740f78b6b1d3a124c030831f0666403a030d63d046211e464a8253308a0514b87402d805a018409b417391ae5c6209bc01b1d3e019c08dcfa31fe21b2436f903480c3006c0309713005a0ad4351860b2dbe046a091c25b0661046e03c807b9fee019c7f540798ba60aa2030c09f005a00740308079056a3a7c00d83cf00f6019c7458d19206a40cc7ad8dc880f3046c03c40cb8dc6264c3658fc880f3204c00d81e10d0a032c9c3807580f2123403a411b90261a54305873b068e0494065c3851d22019c7e5407b879e1a1410c402d813e007403d811b00ae00b415a97192052174c22b819d069e104406581fb162d032e01f807d00e62c5a016c11b007e015c00d801d00f621bc35196a9317a5c642e9802d04b658f4117845708fe1044867817302b900b6351860b0c0600fc00d9713003a064403e802d03f2070caf780f1039e104406581368237006c00e807b10de046c15a90bb0246069c1524123ae26048c038861d1d7d069e08d82b500f6007485d899d00360bd443797132166069c2498c31161a2d043549048834f140c0388ebf08161872065cc0301961b74197411b8d46180c03d801d0036046c85d95a9087a038208dc01b003a01ec43797130236267417c80931d1639f4038821507aa087208dc6a30c06006c03d844d087a4d0424980dd88fa5134190407b803a006c03082b501ba015c01f810b023607c40fd825f049e174c0d381f5083607440e9807b02ba554423d808d08ed046e00d810b00c60ad417a81972052) (ReplayFast.packedGroup 6 0x20944638827101a130400d8d110ed2177c68686d700ce345468396dd0da60b446878625284503ae0758013000612c4c1a849c81d7004c00184c101d6094413c801b1c523f4cb138c0684f3094413c8e990602301a13cd427104a208446388bb28ea12cc70c85eb055109462608f8f00363e34938825081d7004c00184c101d60a041729409104222ec13c868500363f4c142947528122094463884d1046255409d85b3006e234c07691dd1dc2487c0d6823f0dce1004a7388ee850b27141724279a81220944268827101a04ec2d980eb00ce0cbc175828505c20baca048825118e04ec2d98067054609e47e542a3a812208445d8825118e04ec2d9805d23f2189435c847f139e530c2c592251d290a16a04882111762094463813b00ce0a147958fe7201647e41208161298623ec15142e589823cec7a9813f180e006c41288211ea2231c45d82e48503019c01b84c1032e092caad801b25be3f9c126c6d31fc903ae03380a79f1e556c7c240138006004c67980a7197e03ac689824780765fd4413880d261503ae67984c1003603ac68840a78076019c68380a71a2612c4122c245284233b2122d50511ea33840b08135312e19ccbb740a780ce0932009c003014e004c12298a91176208431042459c1a08de11b98a8845f3e5c1174237aeea22e2009c0a7000613040098eab0036502441088bb00ce08dcafc8e1c846f08dca0488211176281c12882ed0c4a502441088bb104e203436b96dd05a20cca11bc245048d004e0538067000613040098f851c3a3fa400d80eb1fcd004e0538003098208dc00d82b91c523e3c7a98447008e12cc1cc8013052a075c4f6918520ee0ffc40f882305a20b648398955063e02a411a806506c20bda11bca07230a208445d823705da09448c288211176209c40686d72dba0b441408625066751d4198c4b3095e38aca118e228503461441088bb2a0638a2128d185104222eca818e0c846f461441088bb1046255411b82511c4e0a0480542518da6540c71242379f1a03563698e74814f000c06a8237014e035211bc067046e0ae41288e591f0a019c3398295230a24dc413881f26ea20342348fe284a312c4a3e98ab230a0a5479495051dd108de2588a070939035626080d504a2006c7c79409104a21344118955027616cc052803723ba3b8490f82370ae1094606a9409104a2134413880d027616cc033832f05d60944170d8ad1fcd094606a80a500ce09447c29409104a21344118955104e203409d80372dba4774770921f046f08fc11b804905c1094617580d528122094426813b04a10cbe2d980671fd23e3c808984d2e2247e206ac0d51cb10c263698f4e81ab019c75592512ab64f1c96f80451f0a3f8c06a8fe4860b0b44a114301904222ec17642f9aa5238a2118c81f20e608c2176d5031c4d0b96a3a82a989864892151cf0d030a4012142ce990da63f3a13cd225139d09863638f4e84973fa47a98fd300ba541485b86e91e1d000e6a380030496332c2f59253104222eca818dee8497000c665824b096217acafe424b9996092c2f58067281220944268eab05d63a7c128c5b33159092e0338eab04960936aad8d06849717ac0339253104222ecb10955b1cb24f1c7f14245a812208445d84c10036091401b95291c49091636995f91c4d029e25889ce8007351c00180a70962273c66540a7814e37bcc358cca814f019c0538e9f1d56017491f82eb0176125c90c81812a36110c8af4211b0ae0912053c4c11d56332c720801b2f463aa4752825111c9000e6a380a70422000c124c6c11d51000e03380031d3e066eaad8eaa8007029c158853304923aa47558def19963904338829d008e12cc01b819b0006237436b8ea502c20b4431e8eac849317ec7a88157053a2aca108c0a700ce08441248e592a0a3a7a124cea9272a37ba108ce5900ce09240538210849354140b892451fd108461248ea91bde332c338829d042212cc01b9786849323947544247a0220896369900c814f029c03d8225028660f4122c2b126d2181c12e97ec84634adc117c6c71c49029e29985fb00f6029c112c6cb0d8e3d547a7878926d1029e0538def14de332a110c75b095501ee260807a82670144122813300f908769c28956843705443bf8ef084334eb440f9598842f1684803421580661bfc0ef4205840a433c93342138efa1a7a004cc3b25ee310c85894c0800704d48b280030011080623d95570bdd037623180dc83f705840e841f9807657c20fac01d1f2107b673f8ea1044a076e00d86cf1d55069e16b84bf0ce60a3c37688dd105a069a0e9c3f507ee0afc19e41d1a7860252006c2ad001a45920e7c51727450736131995a839312d4a5b41a7800242620cec809082e20020c8c0671d3d037606e891082ff0174a3b97392e36499a0bcc7112b8105ce0338d48828b09acc9a4137827e54ec2324133849a6662093c8411155048e21488c4823708841364113806e5402085c6891555041eaff9248801b003483540f5897a0a0a078c4b30505039e242907a81c33d3471197a11a19037641a913e819b12fc9bc40cbb2721eec3aa84aa817f5a8c15c969481673a84365807a814f122c17382e329e64aca03dc01b1d5501d660390a7113901c602382dd2945007604f801d00e20332039c7190546107200ec01d00e6029c01f801b2266))) (q (ReplayFast.packedGroup 6 0x1304249988d011609840a88525095603dc076867d0d5a60841b4828482a312c4a6388bb104221e4929410d80ba022c28f84f3045612ac33d86ad262a41648fc878d030a160414d82270e1a4a6c1dd81551836010c15c820e817f019c01b84c10462124c0a8405f8322017c7554071901a2554b0d405f9a8e3a8c02f8249096201742608071016602fc08682b92d2261543c9968d2d5217fc33e80432ace5d4c328847f219e0eec60d855b03be176c1719796821b12c401b85b9173e0a24c1a8607282a043205fc0371e9a276c11740718962147c05f969100e2043601b85b9298e2e7c45d8289306a2084351825d24a64bcc095812d02724ccc77c407180e23cea05fc05d01161d74279971729b901c6045851f095619b42588037053246145cf88270b6e203411792852fe20b44ca18e3880bf019c01b84c1032e017c1258fe9017e0844230901480bf00dc0338231098201c47f186c11fce5a4c02f85a101663f2c1288fea80e300dc260950528720b441088279017e02cc038810d1e2109e626086c108c2404a118d4ed046259f4b408fcb05a204347814151ad466234a6e834b06924bfa02fc44705720544b4887932d2a017a128c78704f108c60a884470b864fca108c5cf08a60174a7696a32d321cdc95f401d8006351c00e8231042237bc01b952904c208c601b8250842337bc6a38211008e12c401b81f5008e12c401b86cb1f2e502c117cf5505523ca2108c927096200dc02386c128163d420fad40b1e95007675581f5000608446a384c1055e08bc11882b92cce0544c76801d1cd908c6157822f09820b64736823124a604ac15a98ed00390b662e1823124a604ac18d963b1de23154a3342af8d820cb20fac0031d5608446a38249006e13040fa82af1c1a0ad4c2a825d310e4da43038e1906521d7c3c392f3078a0074a348e04855f0abc71587870b9e4fc4b27812b02a238149298e19057b41fcbf842af898202ca0fac4b1006e13047cb82bd016607d43c393f126d2054415742bd896200dcb3382af056a0974c43936922565fbc89442afb06a19ccbb442119ffe08443638ffa842338846a38fff055e18e47108f971f120b7c92985fb0422328a157cfff272a3ff2154c78726d10a8e1a896e88537147c27985810e921e342ad4285972a1aac5c240e9853a4ba4700867111ba0b6c16c836501d24212140d5291cb109e622985cf100a202495e930d08cd099620c812484ab0ab4a2d40078262146c14d80068007000c73f42458fb608deb9c847e844b03b472a4221904220ecb779406843f19cc86c419b8eb20882092c3910eb2049209bc05d287223d4171818125f9043e862913681d72124425883b12aa4eec08440cd81d63f5a038c4c101663a72009c671053a5cec46e881f05a241cc9a3863c80230abc09b4007844a244a001cccb000e000c0098071021e12c43609357019a3a34736851b0ce65fc4149880d00222212066d72d1c81029e22694f080e3043c36080a70336027c6f78071105a219410f80cd1d19087e77486631df1066e7138f0d019a3a62087c7d70491029e0a093270491004e00380030026043c053417585760564050410f898220746118e411d3e19cc25888f502c2496cc3340a7814e3962066c51b096219cc038882d1076221c007954a814f000c0038013014e0334087804730da087c77c410f8962381470c88cf28e903362998adb021e16cc11b84b11c4e38147068e190a36497446186c70a8a38943af9368814f004c15b810f0b6612c46118def008e3aa472080cd0a36029c947410f833637ba009c6c10026130440e810f1d520aec9c080152d0605d425886731d3e075ca1c82d11d1a3a941498519126e49e20bac09f1cd9043e0a395211d51004e2588def30d201c2003cccb1d56026c0018245000e004c6f78175021e12cc74680eb1c8105d602384b3088e0adc4288322821f09540ba8671096600e474687691d4a166c28c9503021e534445d86d70a26221c756896912b61fe44b74175828205d4caf8019013909560a0946e84a30be47a942459cb2000c009800731d637ba112c3831191001e003809b1d55029e00786108137130412840078006004c05380071cda5bdc72c88e504ba16cc15980410d0a3a343b4829b0135001e6f78225033618e42598e390ce2540c45d842b000e4f22112c309033761bc72040a7898209140098225033612cc05382771dd203ac7be419b8a66383470282bd0a3619c470c819b1bce0e0c14d84c311924892122c24504a3006c754424590f63e3a112c53b1cd9066e70c80eb853615da053c2bd1cd9004e66584c1002603ac72c8067014e066c7f48225248a0bac05b82970da605840c2818926da3f9478182550262159c1928fcb084e1da44488576814f019c260819b1fd20894922925105d61b4c02c86d71fca3facbd69411056e0c94053818320a503ae07593c71d5503aeb9680130982066c07582251d56006c9228f0d200a058428d859b2a3908967f4801b2ab903ae0cd972d1d56494400a954d014e118c25692df0da63c2c24f8fce814f3f8c7818fcb052e12bc2bb401380ce029c04f82b300ce557400997ad1d55004e033824d2ab60892001cd470006004c0758cff19e604fc1328827101a094468982450cc632fa122c03b04a2344c2588067048a341a128c13f04ca) (q (ReplayFast.packedGroup 6 0x9062f980390482216205fc08b017d04ce1f181328393118c0e4432bafd2335a004c03f00110ca637e83c886471294c72431986920c6218fc52d29fd0c76c14801a8637131c00d4309899a006a182c4cb00350c0625a834285f30cac34e42f79d3e426c75342eda376019a172c2dd21f90b8e297838a850b12fc142410585b212fc08282d91a7d0b7e16f8e7e85c3450434e42d985b20b7e0d38d4685b339fc033810f1a8e0b548dd8ea32ca2597c16f82d91f2e5944683804f097e19cc1a142df9f1633cc7c285190b3200dc2d1951d2f4a3e440b080e505b7174493742d99f2e343216ad1a51d4e1b1475642bda6323a9a159c5a31b750abe25f8463115a558a155c7a315590a7e214829f06250aa620989ee853700e4023823b105506ae0768cc4825f10a40b1812f03564e62143d47111810a1616e909732150a065b582531d3909862e5879084a305a40b18d66849716fccc8421fb18e4162100c03d04d24224042805380aa014c1e8400380063a420f6c0030dd507360018ec082e73a8c087ce5901ab468c03340bd809e49644558835271902a6044803d00ae120cc3c820080f709dc99384cd0576071c193810f0645019e0018ea080771af46db40038152000c73f402f8e5e1e8c5b440038006021c6f7803b00f605cc0d3800301aa02f403380e7005d05ce01d80d5013e000c06a80bd01ce05ca05ec0670d8e1b3c7d4406781aa07b4001803b307a096c15a860725e6571c8f2988726d2019c0cb803f014a130400d912b063e0974bf180f9017a1b2c0e697d91fd507b672c803b0982000c0f680d5056a096c9f186cb1d59085e07292548323027c6a340d5898200ec00d8eab0d9e035473f40f183be00ca06ac0f101aa000a082c21f1e5103c6259821f1cd9035601d94731a8d00ee75486db007502a626082fd03d900ee01d890f000500ee6f7828101e239fc140803b053a19c42dc84b32c922e7c45d88b9000a00044108865020a41cc14380a92b0a0254720838102c23a8c09596c4807700ec0c880d51d563964001825b246a098206ad395050100ee26080030076064406a9441329503563698fa880770644140824b05360354128803b09662e7c00194410d82085a128c0670d820a1206ac28104960a6c25980d500761b4c405900284970a0414d824b0b725fe4cc1424b8322000c140824b2882094436b80670966000c9ca8285202a19c4c7a90d284a34e547a9424b85020c2412586d70da6403c12893952019092e140808f0dae1b4c807824b0d82403214dc281011e281a142c0031f0a51047c742818c5e351c4728003007a52540c8427984b600fc03e80f90562096c0438349068e110c18e426180ae00fc12d971924c25d7a12ec34f2b65092e166824a84a3111c9e2850b04a21e1461c425582c65d3a128c24b088e4f142e48f2c849b1ff4193424b88a61ebc2e486688493014405a8189216e471cc2082f283b7561446e80052569033680c80cd1e29000e00186db03b508c635684aa83a70d240e9422f85aa03b473241db9d52000c26081da821b0a34339810c844f010c019421b884e0c8a108c44f2c4507d60fa8d0319de04bc67241f594b2220c6754151a716226a0a7c2e72885043628e9460800f19c400340bf80ba23d444d80df13ea1e9a051c5191f7d000e73f80031995026e28e92a280bf0af431a40038322028c04d80a32ab6000c6f7400b867e1ca433240038016028c0018ea3021a02fc0a4929f00bd02fe05f8e58821b556ca389189296a053c13b803505120aac6f78e411cda12cc74681d707061b5ca2a8ead10ca173c91b40e9adea02aa051c1910016028c0018ea3078e09dc736947126ca0174c50812501d203dc7468293021a03b454b8a9b057664b2086cf51324a0aec57c40e181da3962051c00b00060f1c7518def01d2028c01a801d01c23962051c4b31cb203b49fc94a102c2058c16e8f0f2022052482882bb014503a69fe8ea881c30accabe80bf8966592445c90811c81017e72c9529003b00e47364013807239c2005c191003a556c6a38067006e130400e801b0026017c00582811c39017e71395291ea1002e0098003003a351c05f800b00be1b4c712400b806e18940708e0b0b720a74b9d8b9f104e208c40689551dc21b5c00597150661038614e80e9096600dc5cf85a101c103a68c297a1103e1b5c8398f55060a48c2009c003003a351c05f80670982006c0098e1d1fce093425984c10036019c7f380370c7203a47f194a50b4222e445e8255173d03a6260801b1fce11b436b8fea8027000c00e8d47017e130400d801301d2248c71240e98982006c71380372e76208445d86d7294a23b47154013800600746a380bf0982006c75480e9021a0a7402384b3006e004c01b86d3173e16dc80740e981d2043614e9185104222eca528ea481d300dc0749791248e1894b998713096648c492582d102c2460c42e922d0d0213ccb9240e9ae66189438990530966130400d983b230a207c839923124960b440b09183245a19fc279821b059a0c8205fc0371c4212cc02381f50966130400d8ffd053a1b5c5cf90010b42004c7fc405f8da6017c02384b3006e03a202fc4b3006e509c156881f2f422e7c83986d70b42492c7b693eb1ec50076001801d1a8e3a8c02f81911d5602fc2608493311a5374aab8249021a) (ReplayFast.packedGroup 6 0x86e0068679011a12ac2928ea2842f003433c801b011a12ac29285170eee085c91589eb1d2a4ea47474217801a006c7518ea5193e3a7cc00848309de4e6c6a34031801a1ddc0188217043e39f474a82bb014204ac10d421fa6e239fa10bc031001a19e404684ab0a4a1ddc10b8e951aea086e9a28cc8842f003433c808d095614943bb80f7001a006c33c84e71cfe269415c85d7064642742638651091e6594bb94031801a19e404684ab0a4a1ddc006801b1cfe543c10b80311d29085e33c89a50427175c18441a989064a6201dc13b0075039607281a901e90036006806c8403116c0c994e10f5e1714a7e85930b2213649c1927483a304ec0e883ab1fc507ee6d981db993e36b20e8c0a503ca074478141b5953a2cb42838b2a834b2b3c1888ad081eb2dd460b81a5175d003607a8067001a3aa40da8e9f0db23ab42e29917328106d60da94fd31b506d6240994c81eb03d4033800d00cb3a942d2816901ce332c02380ed2c3e4d1441788310256255442681b308523a34ab68e6d04760192073d22b01cd03d607a8067001a3aa46a381b51d4616bc36c8ead0b8a682c74f81db01ee475466541dba88265320dac5bf34163a7cc71994c81eb00347548d4701ea3a920d3c2d32b0906462df851f239a55ca066d24d1d85003673f8067001a033413b947123920644a879549034e3a949d4851d1c81069e7818fcb1fc63e141858fe68323003406691c9014a03dc14381e5031a332c0768a9281ff17cc14b9316801b39fc7518ea901fe00340338d472a1e36440c88e8d1d3e3a9433896ce8323597c8cd81498cd63a9a07fcea91d46019c066827701ee01b407f8ccb01da0074be78ea481ff09dc044919b0ec60524b2880ff032234543688d0e832303b45538e6d0be63a9a0a4cccb09ce03b400e8aa124ae205474f8ead11461d84a5e8aab0a0a1e5438c8aa8819b00346a340bd8ee61aca017c689154d004614c9728801b3aa403380cd017a064473f8163025a029400692272392597c266950f031a2abc2ab8ad90d1a0ce47f286d11fd50036006825b2ca600440a48fe08023058c09685af0756146c110801110923f2c0d882b1303100360b1812d011e02940d3800d005e0eac74f402f9f1220fc7f0400d82c6120c2678597005e03940428ea31cda08d475385f3001900be0b1812d005e00ec1568f88834f121c134808502ae45f45574191819a39020a4c29d067104be8908ce6819b019c05e80cd01d34724a8780e79d4a4e9c74f40cd9d46019c05e808f0a6616bc09d80cd1cfe096cb298e9f053a19c425c891f03a256140ed8ea502c22094168852b109a0c94c1284270042085c0da40cd9cfe019c05e806d2ff2501c1698533027616bc7368ea5055a14ac06680ff1d4e17cc5ac85c50cd503360478487288209a474f8f9f03f6609205ecccb01da6382036c0051d5501561128cc68077442c04a402f82c608844248254800b00140178067007601b402a8ccb2456424474f82c1106639b201dc03b05bd00c69d38e8e800b00bc72c84bf01da001402a9277105e20c44aa884d265a00d403680bd265200c4751957f02923a340978e40806303b4c4a956f1d1a00c472040bd80aa03b414d8e6c80db01543618ea880ab00ec73f400581da015401d8d9724ee20b4417886512aa4cb40368005061a423a01fcf852ca239d201dc03f199600ec02ac0cd01da12fc172405381da16bc8e7403f80c6039c01780a50d4a019cb2980e900a602f401f900a80a7096c15a8321064e014c12e843900aa09e205ec0bd1fcd03a601d84bf05ba328414e8005000203a2073c03b01ce019c0c8965f034e00ea0f7d65f1995069e1238e748323091c67940e781ce019ca878cca81cf039c123803a81cf02f47c240ab8572084a01dcd4704ee039c6a382bb0076033425f80670142007409580ed008e4cb440a881b20e6213426680ab0b2e0b4410d81b4820b14b429795372829039e754803b1a8e09dc02382851cd903360178e5880a7104cbf180cc807f594c12d803f00a503768a0931280f763dc74e4053890e422402996448077019c665802f0d4a351ca3982bd2a1e121c100402f80760374017403b8076065c017808f05b2019c94582d4805f00ec0c8802f065e12fc05286a505ea02a428c8e7f05ae24f49528e6c805f00ec17686a500ce01ec13b82b5251646940f795311b6636d40178dba80f700ec033832f05da065c05286a5020a4c9c03d81412ca23a9474f98d51c8101eea39807a80ab015417d40dd834e39fa066c25b056a00fc196930e80773aa4033803b306e59440cb81730cde332c05495f31d3d02a61768ea480ff0534a3740578d7e36ea01dcea900ce597c0cb803b02e6019c01e958d30f246ac17686a5015219bc8488289265604ac25f80570a32166419d87690a8a230cb0486bd0199015e7f18f090aba3a5201dcea9055e0cbc0cb82d905da00ec0738ea50a3239fc06e8e9e8077065c16c803f00ce0bb4352803b0906015cc0095532aca087c03f403b865e0abc176803b0506146417b8330807700ec6da42af865e065c16c806705da1a94b298333306e40147f3900b0a3219cc157433384b6594c01f975b090e0cca19dcfcb27b23f3a199d08921160cca141c4bf05063e9a199d1b500aa5f0490943319f524f647d0432f832e05ca196c22905f5))))) (q (q (q (ReplayFast.packedGroup 6 0x68c17888b7069e13f40da40cf8cf202244d98763340d02f600d8679316253f42e287af2742080432a880680ab4cac07b9327265219e404484ab0a3e139c13880bd32ca033c05786b301ca427416181a300a903963908ac0815f15ec05740cf80364cac993932904e203dc33c80890956147ca1682c30402015645b805503ea4cbc08080ed04862dda05ec01b265619e4a7e85c50f5e123c35981630c561e0407740ad801a19e400b80890956000407280ad017a056416198b1213a175c1918651063502f633c8089017a12aa056c017001a006c072965f01ee19e404484ab015a139c07485d70646086c18d8655019e2e62074c0a5001a005c072801b2cbe03dc05684e70002063433c8089095662c40b380e9054e14c426c813d16da2eb42838baa827b000438140e9801a005c072801b2cbe03dc05698b102ce19e4074813d06361fcccb7416780022b6a09ec0a5001a005c072801b2cbe03dc05684e7000206340e840ad8cf2006c04484ab0a4202b4191821b09f204f43d5854f11020c6a09ec6790d36039e328830481cb003433c8017011212ac000813d09ce03940ac82c331624274848942d0bae6594191803101ee076a072c13d09ce0294000818d001a19e400b808909564ca499593270d0e03dc138909d0d360b0c3988531222e2b6c07387f92b96039209ec00d0cf2005c04484ab017a003400b80f501ee19e404480ad32ca04f43d58217091e0c6a09ec679121a02b499388b7014a02242558523060e4ca4191869b0bc6184c0328727027a0c1202ac27101ee2dbc5dc81ab293a015207ac679011212ac99580bd8a9a0c22057c5851731005e0008017163e055c0068679014a02bc0b3818b01ea03dc0b481a7211a572c8bb80e5060a44c432a80bc81cb06645b680e51751069e33c869b0cb60c120b4c00d002e00040ab8b1f02d202ba0cac3a11d39062e0068001015e059ccb28017163e055c0b4c679061205a449484aa82d3139c2bc94d282cf466c00d41638cf21acc34d8805100219441bb8194815f005c00680af042504be3fa84aa81cf062c0ad8f22815f039c07b80af014a00040c6801709ce2c7c0ab800d06121fe40e840f5acbe006a057c0af001a19e434d80e7060a03dc0008017163e055c074c0a500020634273865b03ca062a073c00d0036597c057c0a50002063400b84e7163e055c0068679015e039c0748775003619e4474853109b26004c8a87ef0611039e0528001031a2c7c0ab80f701ce062c5b68bab0ff2572c28880f481cf058c0b48251025e3c72057c1a70f8a0294000818d002e139c58f8157001a006c33c942d0d36059c10f82090c0607dc07384ab015e0c14247820509a211d401984dd0a6203143aa834f13624efa073c0a50002063458f815701cd02be25581fb33aa03243d4853109ba00cca5599b7015d07eec0084772aa5059e33c869b0d0a569c988868706b212ac4cf89bd1352263c4cd870f02c6059c1d395cc834f0294000818d002e139c58f8157001a19e4c57878905120afc34d821f034e03dc182865b03a31c0c0c541a7802e5104751800103f6069c0e8421f814a00040c68017163e055c00686790d0e03a625580e783ca263a018d9d5019250aa00bc00d00364724018800d003619e400080a5031a03a40aa80ad002e086c073845b060a0c2489884ab0f560c8c34d86272911039e0068679000200c40748155015a005c052818d043e1dec3c6822101ce4274898822da1820c5c9df40e7801a1dec0008155014a063434c80e70cf2197c328822d20e9088625594870645087e018800d0cf2005c00080e902aa02b4052818d0d36181410f8bc109d21bf4073865122624304359421f8cf2526c255421b890242ba00bc00d000200c40748155015a02940c680f7003619e400b845b116e0c141849789226212ac1918549027b11cc0da4017801a00c400d80172f1100a633c95a7130e1a6a00bc00d000200c40748155015a659407b813d0ef61e3410b80170052087c86093bf062e086c84e421f801a000401880e902aa02940c69130843719e4860910d277e1acc28a862b041a184a10bc67909561eac191854f03b75dcc18d413d8002003401880e902aa19e4a16869b027a007c5e0872721a2525ccdc413d801a19e4ad3869b2cea000401880e92622010c1ac8155015a6594255852106464ddc09e85431d2a33249149342827b11d401980c506960d3c22c87bf071903a600d8679108a1e4cace869b057e0c141849227008603a432f86510d661ad41918743081e246c2ac40e9a44e02940c69789241a59d418380e90a9a12ac2ac840e81d344c4b3a84ab0a420c8c315847526ee184c0198729018a0d3c5f6996680cb0194cea40ad803624643c385cb0159039e4d38e5f139102b62af856321e6135427440658f7e0c8c1a690fa80630034074801a800301b40008031001a19e404684ab0a4a1ddc75180651d4a04f49a28cca80cb0034073801a800300343bb8679011a12ac28b803100ca3a9409e93450002076c658400182d216bc41482d3015a501c423800126de4a820edc01b2a1e076a032c00d0eee19e404684ab0a2e14940328030815b12f483988af0aea02b2032c3991aea0194761934519a10196761800d0036543c9d48fe08063085c018800d00361ddc03242178436085c6a391211995) (q (ReplayFast.packedGroup 6 0x268a014c0470cf202949df8029213a01dc18b81a280ef011c00d8679003e033410d844b25de3ada014c01f008e039c377401f808e19e40048533019a659400f80290d3601dca158347069a427462086330dee439c0f482bf04de10842848e6d1cfe65ec7534077808e00240669965003e19e429980290d364274c8a81e905724efc05282bf22a20a9475340298cf2261c00699d5019200c40f0835f285a081c0ff8194803f011c0669965003619e400f950f005201dc34d942b0a1265ac21082a5005a3ea203bc029008e006ca87801f019a01dca16942b0a1265ac21083bd1cfd01de01480470036543c00f80cd32ca002429980a50d324834055807701820574046835f084200b41e78e8a8183029402380090a66033400f80290002006ca87920d32ca02ac03b8699057e050c3439349015f3bcc18140ab8d3219e4860827f2cea0d7cb9b81e1057e065203bd96501560b1434c867903c263c4305820703ee08240ca8077060902ae34c90f5057e0fd4b3a8729067a0d1c3df4029803e011c33c80a503460334023801b0cf200a483693bf2a1e007ccb280a505e265ac152844b1da500a601480470cf2006c359906d277e0004a87801f001214cc052869901ca02b4057815d034602aa057c029008e007c0668679000202943be80c1060e02ba060c0470cf2006c01486b301ca1a6400f950f18f61df4a9b875f20da4efc0669965001214cc27380a502560fb4178834f068e65ac07d820d214a145c26c8b990b2e351ccc98cca815f19e400d950f20da4efc055d14f05e2013e1a7834702d100a602386790d6618ac00f80cd32ca002429980a5285a00a416280470cf21a6c359862b014a002429980cd32ca007c01486130e5241b49df80012baa068c8a883f516d6050c74586870ab24d22014c6790d3650b483693bf03c2182c10381ff057e0654aea81a309562dac97081bd02d63a7200fc047019a6594004853300360004a87801f00521d2c3df89b5056a058a014c001008e002429980cd32ca007c00d950f099619e49df86b308e611d4014909d25ae0ae418a804326ee046429984e7054a1874a6940298036132c239862b32ca139c34c872101ca31ec05680292232057464889ad0e6100a642f80c0803f006ca8784cb0cf250b434d94a90572010cb3a931102c6077411687bf16d641b435981bd1d3a179c23a81190741002607480cd008e006c33c801f043600a4b2f8e8300123f840278893102a39c4a8a8cca8053007c06680e9008e006c33c8001099600a434d96b5019a011c00d8679003e086c07480290d36427415c84cb01c64efc18b81488053011c00d84cd0b2e132c33c821b0ca2196c37786b518820d7ca1587bf011a50b4055815d192202bc18b912c803f0334074801f1d8a240c7d2401f808e0334cb2800901d2006c33c8001003e543c7628163005250ac9df86b301ca427418a82a48233057404684ab023200ca014c679285a1a6cb3a822d0f7e062a00fc6790052261c84e82b9003d03360008199008d00260748047003619e400081990012086c9538e831fc24aec41788a701990526977844b2039038e0f181488013011c18280e9014a000402381990012069ccb28ec501c606a488b84e70cf2123c1ad81ab213a13442398475036a057404684ab023207f415241b5836a3244a6941b5811a12ac3988307054a023485f81fd023a072a0d5c679014a4464305873106521d2c0ae8c91034644b480041a9856a4b5c4da9119015a50ac398815d192227044dc87cd2001038e02380e909ce02940008199001265940d3877d0cf20afc84e803118f61e3c30180c10e0206a418280e308e6009c25384de835319e43598c412cd9038e02382bf213a19e405284ab040a0c8c26e84750e120c1c7d29001077a45ac22540c1aeba53cc4da81f32a361c049a080c109ea038a0d3c1e10cf250b434d94a9057e181c30586030412081c0fb81ff216206541828077091d0656046815d06b232444de899f1372266cadb87d9317101de25580770a5e1d6c3aa815d1922068c5b581948013011c00d86792cbe543c0048031213a0afc00fc1e9322a66fca154009808e000400d83090b2e19e491c950f2cbe0024a16869b057e6754064835f003e0234b8c815d192202bc22b912c8333469400d41498caa1bba03bc4ab040a134423a80770065041697b89b6808f011c75440afa0763c84306901c808f066403380010292597c2658481237602bc0238e9f020a3a920a4c067000246940a440af9a0e02bc686419981d23a8a0c6c03d265606a40e2946283172dac800416981f6072a0b3d70f0bc212aa0b1d0c5246904f601b989724923baa082c67106010406753866b1d5103be37c928281d3035400040af8ce202ba067c23d222902f6ca28e388003000472c40af809e0c02056c08d020a1f3a036c08d0a4a12aa02ac679011212ac47486870bae64543f7869a802f19e42be85830956271c9df400d8cf200c41e98986800301b40068679002e02242558001015a147c4d984e700aa056416198b1212203dc17c942d213a19e404484ab32ca02bc35983c101c901560068679002e022425580ad0a3e139c4d9876300020294995932701ee015405e80cf01d21c643cc82c305c103a69938679011226cc3b184ab014a02bc9df906d0d664504312909d0586) (ReplayFast.packedGroup 6 0x133433e808909561d5439891a51d3a2dac0e381c12bd503d63be867d05861a7a04cc0170df61bd437e80890e91005e00b80992916000a05fd5bd072e106c05d4099802e0004a459365244e026415d8087063a4c9c9fe84cd09960c649c091c90aae005435180b511366414a7180df20960c9c32f97888133000400b948b26ca026401e805101ea46ac12480dc8133005c8d180170002522c8e48e951cfa489c74e9365013e022422d80bf2ca2132c266814101ba026402d81a3323605440ba8165034a02c4016417599d608ec79341518a3a479c74780b1034a059467585a31e89050633c8779016e0c8c3d581a6817f005c00092272916116c8e48e7d1d3a027c0448271068202fc33c877906120c8c8f387ab0d625a6c5b540bf8002027c00b948b244e47249b280be81bb054485b40bf868209c473e845b01ba02fc45b8c2481bb5af40a891e6817f3d143648f40813339f43668f00802f005c746401fa83e1f0c00cc4210171005e0008067002e19ec33c84a531065484b1881470032005485b80b5003e226c06f938b0996228423f809932ee037204cc1a1091d007e00b800100ce58c400a80b5216e19ec33c801f2ca2513423f85810999007e03380012c62005485b8017016a54840a395bd00320684252801f099a132c2c084e7091e137c06e401f803e0004b188015016a006416184cd0d4616043c790d72839007e00086792c6200542b98349016a620c161809f0d2643ac8cd913907e5005e03380010112027c25580170df21bfc4d9852d033205d47498e7d099a05040c98613213a1a6c88b85f90ffa4694c8a8f3b003e02fc13880992e1a04c471f4193800202dc2658089095614b44d996510326445c19181a7a9121a6a0c9c001013e3a54b2f9651099a165c73e80890956145c8d28159013a028400a90b7016a226c0b0834b0326100cb8681f52a3a3a3a0a0c001011212ac00b89b30a5a06640ba84cb099a13640a081a7091e06a400a809d035646940ac41aba22e3a743dd916d0d36196c5b541a98df2628485b80b50ae61f0c9c58349113646940e091171d3a1cf45b541a780ba08da0d1c57300b2063c7bb4199b1060b0c266869f0f12175a0bac001010e4c9c26681a902ea54d4bc44017811212ac00b81991d25005e04480010956005c0cc81410a2e027c0d19651099a165c0d491410d361d7c0d387c523361fe403d85311d3612ec0d58183022a027400a90b70ae6471cbe641ab816a02e4cac8021008a5b641798121323604ac33286192b1222942388fca834f000426696510282027c0d385d70f3207a42be87190172656482d82f3323619920d4c4cd09960aec34e869f0cbe093488c41a38112000425580170282068c0d482bb2702132c18c9789002a1a74c82897311e906a600081991f96017412288f4828300048c6932b28e601448e18141043a04540a841a780025cb48dd8530834711acbc4419980025484b188147002a14c405a857d0999005e044800109560c741848e8d31065484b188147002a14c400b80b4803f03d4915801e81570e0c05541958df25bea084c2a92c25003e0078499021100060008dee821b12ec086418d81b6085427e418b96562cd42828b2c82df05ac5a48b550a262a8a0b5c169169e143455041698a0e14145544055a8122094426805482c702dc17594232ab6504405c91b10bd20c949b682670c65052618c945f243206042eb825923fd050e02e98a111ea0c6424094dd01be13ecb38844f20a61be437e8737064e200c46d82b10f3905068c78051265600f40db89c300f9049e09384aa825f01049c84127931a03942c6401b8d0a0bf40cb85330f36116c45b920b00350466aa2833706d60c9a074c23b053d039e37e852901ca27942c640e58a521d4c25540e38dfe1a0c4d940cd88c63d1a060d1b301810326398980e804f009c06192e10c3503063988682811b023411940af8e7e18fa055c51d024e5802052c51d039101de2d7940901da5cba02ac5af23ad013e04588ea808f0174a76943911ea23a43ed9948803f597c04f80550611006e8fe8e9c80130f0484e4005a13a4464a164001800a3aac023867900020294004808909560c2400d869b015602ba00dc01b3106468c8d291bb011219e4398911722320774097909d223e0504c3c82bb003201dc090804f04ae007a057c01b0cf2022425591bb234a0c8cc4191a306120c1404f942d0d360aec98885e30ca2184cb3a89870d0e1be418381dd031a0d6c88f8141241a00640908257037e05bcc1140ab803619e42e385d12d36193c19140778a12068a00fc88d277d0026023801b000246ec023801f00120c14014c6790caa196c3778c412dc61a6a004c047060a03340148001008e007c00480a500ee0c240e380a50002011c00480cd003e00a403b86790a6602ac057869b285631042108659005a39fa057c6510cbe0c8c62084ab285602ba055c67901565ad434d40ab8cf2194432f8323064e12ac15c81e680ef006c33c821b0a66139c03b90c104fe1bf41af84f9011a17ec4d64077a1ea006cb2f8679032e01dc027942d0d36181c302865101561ad462082c503a60bc2027d42b018e013a055c6790ca2197c1918c41064e12aca1582b91de606f203bc6790d0a01dc3588659064a16ac73f4077a1ea0c8c62084ab285626f44cf89b9086a))) (q (ReplayFast.packedGroup 6 0x184c0af801705760cfc193944f1cb2000404380f719960684000808719960bf4076818d033207b4478890132762e6c5c48b8b1722138c4e641a181da3b140ccc18d0c76191c5d3418d97022e1c1d78b8e829300040908117099a0ad40a4413f8002021c6658f4f1ff601546da4133ac123faa090c001018600bc05a80f983ea000206dc001063a021c0fd951b303d030e00082e7030602e2017c0012ca24a2c01780b503020c64043835320a6036c06180f8823704fc01c40c3811601b433d867d00f2010c0ef80330186009c8a0970481f3000406d802f016a060418c9651251605841a99053306642dc168945f022e13342cb831d010e332c07c811b1e9a3fe4b4e80548237046c7a599111fc1046e28c951d1e8e3f2c09c805481f302246d993011b59036e000802f016a060418c835320a660cca2f8117099a4d9415d82110bad00be00080590042133418c835320a660cc01781e901b646940b8844d02520484252852d0a5e07148a0869b22021e6438c837e81b7000402c831906a6414cc1981e9005e00549c08021022e4a2cb2884cd0b2e0c740438ccb0bae113c39b83252c460b4405882890252048425285170a5a14bc09591410cca1a6c30c875f01b60224b94882101f23d7c81c9911203503e645295551fc102266e58dbd1b1a36a40448dd081b700e46d98db91b4a36b46c480898ce6600cb8e4039806e299a017c001011660cc0f48021022e59440a284cd063201b429293fb00f204a42aa80b1063e0c943ae9722804b45a44044013811600040098051030a0bb4915803d030e036c99581592ae2021c12480b7031a466c4ab909107de04cc000897f18ba121c2738051005e01f4012916302d62d242898b54805f03e41be8379079e0a9476940258002014403e8aa322c605aa009c0010116061406d82ed199603dc0cc80b50172008400a82d1013a42b40ac83d707de0fa41f1808905860e64ab880e100722a6c5558a9d0e8e004c138811b0c720dec2658aa90cbe00bc0124013800223d47548013034206d473441a195362aac54c8a9d152a1d9c3b0823b1399004e0098eb11ce25014b6e403980020bb406d81851996066405c82d1016a0054856809d02b2022407095710586011472a8e631ca608ec01c88632db90666665819901da0bb472c41998332133427382ed01ee06820ccc0db03ba06641768ada83bb036c176815901ee139c26681a1954200040c28581030e06840ee82b7215a0054b3081e7a47a00020eec2ed0b02171427380f71cfe06d489c837702d62a8a0daca9d06222a520d0c5c505da03dc0d08aa922c6132a0d0c2ed01ee1414551419985da4cfa0c2c1851a8d06260cc8000830b0bb472c808f05da3a8c06d815703120614665418985da023c06d81571d460004043813b0b5e2af42438e7f1d4e2b0c2e286e4830b04ec176806301da4cfa037c30f062201bcb9441038002021c99f40ef800214ac0f98185309e16540da85c5270e5aba06dc0db022e62d400040db8002019c11481a101de0bbca408103022e14ac0c282ed03e606d406d982d025206240ee812507ae03dc0f38a971556080c54e41e781da332a0d0d4eb000103be00082ed022e1ddc116808f045208cc06d982d00ce06840af81e7030a14ac09483d7290203dc0c48103046e123c0c3968326e613f400a80232aea03bc54b8b03065508de07b8ccb16fe089419586d91ccd08ce0458001045214ac0c28232845b000404582290a56061411682338e861652116c00105da036cc16822d028e34fa116c00104520614295812905de0492114c001030a02e20f3ce63053a35ca0d0c08b000214ac0c285bf2ae61c8cc2791b70e8619fcb5881a103cd06261ed92d8822f019c000811704520164010852b030a0bb40c48199045a414cc12422d800207d4114406b9b86377c6ca806b1bc9045e00095911df6045c000982d0296061429581e9025108a6b41800084431e4c37840e381161bf4071421f856e254a045c08b000108763d5869a8437120c665421788c612d4c329600842b4d64954421396d63bcc1af420db1421c7c85b411f8836047c0c742098dea6032073c5bf244e039a0a1c4cf2ab623d4a6e814324361bf400f420783360e5a102d51b064d080633e81f283f70c643c482b9134a1124c0f90ef0cfa09cc1bd927283eb5af426541f3811612aa03cc67900f107a60928183083202e2064c0c90f550646050855704a5049e26683190116017447a85810afa11fcc1097e681cf147c09380e701c606420f3d20509a64e220c8c4fd03220d3c3de41e5899a019a0f1c1b91355077620883cd0249076e73381391aad074e0768e6682ff010413b808b02fd07463d58060837b1294a2f8171004202e40948419303506d604584a50d5e03942ca41ab80ba23d4a6e98a101be0e1a0d4c35100b215ca0d3d327270206ec93e418983125a920d0c14b0249022615b808883330614ac898b704ca02e2081c52b030a040a00cc7bd031200620c9c06301ed05d605981cc82a3190c3268c8481eb4e2c058889b0ae604441148032813310841af4089a392056200bc089002e19f4398869b002e19f40448001013203d400184ab0eaa14bc398809f045659d426584cd0d3e196c32882bb0d66054406e85d700b6200ccd381a282a3000400b80f50006027cb3a84cb0cb6) (q (ReplayFast.packedGroup 6 0x9dc03f812901b60dc400540db8116019c00391a3099a174434281811a8e01fc06d8e9d00221e6c22682070709036e0458685000e019c26685d1234606046a3807f0f360044176844d040e084c97b83851d19011e000811f05da004404396bd091e42dc023812901b607ca0c0c001000e0c6495940f181161bf437d80c501e1047e000925125be07d202bc001002212040d598e2800f001c0c0811e800f015c003418d822e1964b03418180ae019c8e48007800e353a08bc0010022045a02bc001000e019c0c0955b031a489c02b8db8831b0004008856500ce060447a805d1136037ca6e955b209604a4a1c4181800e36b400081810a3a021c10b8cca8303001c0088d3c82d70004008865d216d050e6c085a50285056e000831900220bac92880b900b20d120a1c0010022021c6658d6d1b0261846e0411f800e06140334007800e047a09cc08b00021cc42a88797041207ca09bc0ed1e5104c68e480128253000445085e911d207ca08fc2771cd9001e0338011000e51c48e48ea51c823a341858e58800f13342cb80071cb10476008821f2159001e000801100260a5c0eb86711d46390475281310a36001c0b28e8d056e42b400a90b724a20b4475596dd097621a493c883d001d045e85b8325017201644d5410386964d6a07bc08b0f861d4c2b440c383d61622046c8f5000100460088066806b04a47b2402f805e2dec3248ba4805f18ec3218b788023000407b80110242045c017813702861204a1c88f500ba541491380c30632113c1a9808d08fe228435686f70df6007c01a837b320e0c5440181f302721e7201ac001005e489c09b80f728720044090811702860174046847f09021ab447a950503e6045401a827710c235d40c08102806b000407b805d11ea50e40088121022e00bc09b81430902023423f86ad2a0a058418c844f01860d4cc8288a10df6489c19384cd03e6047422f8c19006a047c08a8289003e1bdc0438ccb031a1d7c3fc879d26e205ac8058f511b6e3ff409d815a82d705ac0cc8fff0d7a3fea0ccc19904823ca409d8d88833362747a7416b82d6056c6da418d90060dc41fa8199031a3a320ccc00107ea021c66583851d3239ac1208fce831b0e841dc83bf075a317a0b5c097104a21340b58f4d00aa3fe20b5c16b23b23d2a0b5c5990a3200e2046c121005e004408b814309f611cc37c86ff01b602320a1c001244e0c64a6e988d09f6050cc0b40f7800200bc043816b234a03da0b5c001005e06340438ccb01c205aa0c6c00102e20b6a0b5c001022e00bc9138087031a123c0a2812101860c642738aa323d605aa0c6d765153e0606000808701c2332a09bc001005e04840618319010e556c175844f249e5e22017c001022e00bc17580b902e204dc041800105d6048418c80c306a6159cbd680b900220a1c26584cd059a581c328973c826f0004aad806a82533dbc7ab978b1ebd036e000805d27da11fa017c02f00223aa2017c84f022e00bc76880110252404c09b84810296036c7f5414b80025cb404140db8002021c6659601114a12d423180db20023d54a868dba81b70004061945f02e200840e780da826f000408b8ed1099e175c0b89505326a2cec7f5412980025a0414396511fd600040438ccb1eaa64446dd4121800201640c080b481b7022c094819b303500be000802f11ea01ae0439788805f00040c0806b000201b408b80110632021c9f6802e80d70004035827702e2060406181170f82004418c835329e61e6c0af8d750242175c601886f302216ec72c40c980025af4267406b8002036c0b88181010e03dc03580c9099604fc09b414982921b143688f6e82933dac35f8f68826f01b4008813704121ce209fd6bd000104de0008287002242dc0f38315062e0b341bf83eb2c6d032608b808280d70004043817101b6060408b83192cd202c403580838bae1332035c0010116021c18c80f70186045c3e08011199601b414384cd3042079c10487390106052c22187b30d061bfc27d847f0896000404380f719963b440e9806b152e14f4c888f9281070004045806d04121ce430781e901920cfc1408373188a04dc04181d31706411a09bce750526361a06dc00102e2060408b8319010e432406d41218002021c6658e9d03b6074c08140db800200bc2eb9509099e18c409f848e805f0004036978930425a82008c00101860c64043831d099a132c0178117024206040b881370022036c2eb806d2d22591c33d982107765e2409fd6bd08fd04e608a811f07e104de000852f04010046000812102e2030c017831d027200447308f530d8a399a008c001010e04840b884cd022e04e42eb80c3005e0c6418e806d30421494143818102c2132c2cb8ccb2f125af423f90cf0e3a671c0958137056a546c193842701da06bc424882100223f3c7e986c51d39004635180111b76675c3628db8826f00040458087026e089a09cc001024205c40b080c3005e132c2668597063a0c640439227091e5af4a1c814903e6145c08a87db264e11fcc82869d0d360a2418a875f0ff2063409f81991f9a04e41528dcc833304ec6a2413f82b604fa0c6c001010e332c7a58d7702363cea0a4c0010996021c061802f091e5af491387c503d204840b88181022e0c743428319094a19ecc10847f219e13ec8649671089e1c7437c83550292) (ReplayFast.packedGroup 6 0x133418e8011056a4a2c02480a3014e5a8a024c0010072019c945806a8077000403383190072132c266831d0022021c0cb803b25160464023c13100cd00ee01d8067008e47240248f88808f00ec02580471ce5012e0088ee8809300040438ccb000e065c01b80112eee502402a882302c22554b0e80b48077019c03886392ca200ec0458001002200e40cb80871996001c14a8077009a0b9c1038685006e0bf40768ee123ba4874022804b009208fc05a991329f62a6c15c8317153a0ff444488f703da10b47e540778002021c6658007032e00dc0478011102e208443c8096807700040339651000e0a540438ccb032e00dc0478011239200ec40b882128122b5c04b403b8002021c66580ed00ce47240038295099a165c01b8ee1243a011405a816100763f82038c001032e019c18c80390996133418e8011010e123c09380a280af000404594dd311a50e447a87db046100e601c8066808f03ac00040399d52004402b811f007202a402380710a32468c783407180020044787866f01520c6403f82ed25660df422680871996072478188f50d7e06fc95f8f10808f00047548057023e00e4054831900fe0bb4959837d089a021c6658eab0cde029474f88f50d7e06fc95f8eac8073015c1768ea50002015c18c807f000e4acc0438ccb006e004401c969523460a248a48097103e011c74f848100ee2af2023c0011146021cb008cca8073015c8d1800100ae0c6403f82ed023e001c959844d0696023c00880870112011c0ea8039187a4f8ca7980c907de010c40280f1003d00e6754800700ae00448a4811f00e23ab40008519000e021c665859d0ec20a7401c4071a0021afc7ff404780023aa400380570022452408f8087199600dc2e880472a6a566400080871996207c4518070808f011c003801122922af2044c00700224524047815d157a011e0008057063201fc959834b008d01c6b00807080ef0004a9a98e280e33fac35f8fe880af000402b9227000e3aa40438ccb006e004487180771e9602f4aad943901223ffc1688827104619bc14e807080ef0004008800700ae489c8718ea9010e332c01b80771c72146c044846301b602e4175809b1ea5036e000807700ae004406d8f53022e058c08140db800201dc0438ccb1d5200440038057244e438c71c851b0112118c01b809b896e0862044c001002238e47a3811d287223d433782d102c2036a03bc0010022001c02b922721c6021c665808900ee00040438ccb000e5024412884d06320044781851b23b6015402985af1fc605842138113030e02d42e2875f30920322044c001010e332ca86800680af00040038ea90022021c665808921c6015c05e809b1fd654347aa40bd8002004400390e3010e332c01b8f4b26ce3f8204dc001000e021c66580372b3200040438ccb000e00dc008881f104620944518955118e026cbac963f0a8e12542378f028137001c00880bc80af000400880070112438caad88f500ae058404d81491ea9026e0008007010e332c01b8091104a21340768055035a16ec80040898002022c0038011010e332c0448f111c7203b48e48f0932223c0caad88f51e1e032cc8982aa81130004754812902c223d405c82eb239202247a6809b1ea502260008007010e332c01b812d0122483c04441299d5204a48e48001000e021c66580371da25e7c7a6412981364684000851d010e332c00380372a3a047409680ed2f3904760008f472ab63d4a04dc66f01361afc7aa409b8002021c6658007006e026a075c007025a021c66580370a3a476c0b280ea822f000418c82eb023e556c05c936d02b605ac08b902d0d71003e837800f106d036e00080871996001c01b829d2b32209c40f880d20de4e4a04dc12d042902260008007010e332c01b80111e063f8c7f4866f042901360008007010e332c85b8117008a5142003c0070002019c0269251002a0bac05c811f2ab6021c26584cd023a04c4913818d2f11001e000808900ce013417580b902c24944022831d023e556c0038319002235ac6df8d7f26da026c6eb40898002019c0269251002a0bac05c811f0022040c8e4811d03090136033804d000e036c754404d800e354c033804d23920612026c00100ce132c26683190022021c02685cd0112046624780a38002017447a94391136002c06f904a8113019cb288d490002019cb28804d244e13342e685970022021c6658d4f02863584b0088a911a213c428e97510b46360a026c067009a59440448dad1b66000400880871996580445488d1102235da044c001010e332c033804d2516594418c91a500fe4acc226969504ce0a2415c83251b4a0b440448dad000200440438ccb0146359c2ae8dd8814714641598db8809b028c0268d548147000403384cb099a0c64008805d11ea50e4c50800b08fe037c86796711136113405182b50409028e045800100220c6404385ed044d01366a4800100ce13342cb8011010e332c0268dcb1aca14742d1951d1ba605948d28d78809b00040088087199601346b380a31ad1013628d804d0ce63efc1808dd481b7022c00082770022133400b932727020aec09881a7073200540ac8167023202d491394e30321002e0459905304208740944007800e002c03fc14f0001002e033800723461a1408f82ed0022132c0c0834b089a011c8298d47064a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c73240118996004402d80db0842080c011823105a242b404e8049001607bcb28804b01fa00d4913815301ce04e405181050082077c5b581d315390106b28809d02a64e4491380eb019a38e45b58ed11d3a04347b840358092012c00581ef046203f4008805b040600d404c8e5901d603b40da4035aae20124025800b03de08c407e801100b6036c2108203004603acb288ea9099a01040a285d7009a1b0c01a404d899a0124025800b03de08c407e801100b6036c2108203016202740758ea9009a19843fc865b036a06940cf8b310d122cda026c803022e03440b74041aae2466c3cd810516d63a747aa80ed04010046118809d0092012c04480f50312038c062804c8017012c005801100a200f404490ad27220902008c00b0096004408c812f2f260174093808d030e47240c784cd01be0364356821c8023012c008400b8096002c07f8013014a0046075985f012203840c98a948017012c75480570252004c26589e3027e021c0449793217a55c402081590326048408a811103e600cc05586ad0d0207dc10e84fb0df21e74005821f0021002e0c9800b02162a9a094c057002605fc08cc9e30995015e85e804100a20224069818700ae5e4c02581192336063c0888033015605b40fb807d12760df46228ea6823355c4bc9814b02b103fe01580a3215a00f40f880ea814b014401e8089030e027485680d32d81012e8d1812905da3aa4015867101fe0294bc995710256090c02591a52342046428c851b1e110466075867131ba151436c88c302663b42052cea901fe04a417680a5007a42b4ac680a2814b19c47528e41014a3a7a07fd651024e015c16881191cda5b74433885501fe3a9a08cd79302321332121d79300a2017c0444241830e034c8e4818e840303ac2148a9c83e3617c0488adc837708dc03e405f83761332015c289005642f407582912e5500ae015829d00560a3c02f419b833602fa0d7c37d01f905260ff8653012103662a6814881a70d2c06c80d3035e01f40f88200847f00ec10641a3824202dc1a9418180860602084c3752e1a03aa012c5bf05da068c3c38109004908f61ba80fc84630d241a380da81036764118822d010103ee028808680af086c02b406380c603ea021c0630085026e031809a8133018c04c409180c60242040c081199501f603e8cca810b021466540f381e6332a11bc25f199508ce1278cca8463098c665422d890e332a01ec03d199501460288cca8283050418442138f8a084a056c6990159068e8d281a2845758ac90942298daa03aa082c65b0209052e0c4814a8033006406541e9843e47720b3c1e902cd089e36480ea844b0a2c07541d18d26074203dc07b00050206028808080fb014403e422380fe0b8a10fc24301d5087602e847e81cb0dcc05c401981ca006210cc57b0b06053c047421782c2023208fc481023d0856252949b099a071434d4211835208320e8c5e522dd03260e483770191007e00f87530a5e07ca035c037054201aa0d1c5cb27aa1e1cc04406b80d607e2000d4250001022e04581d0800f001c0d1800081eb001c000808b01e9037600380dd0001007e00f80008337022c0cd42078116081a0f4c1e90001006600c80008213001c084420d800e15cc00041f383e6000205fc0bf000106f60de800082ff05fc0004209811608aa073c08b01cd0506000808b0281039604580e48183022c0604145828a0002027c04f0001059e0458166827b001c09e42059cb60002101c0072c250806045800712f9032e04580ca83fb001c4ef41fba88a00020fac89b000107b619a800083d721dc00041e792e200020efc007116d00ae003802a83bb62cc00041db800e471a0ebc007133907560038bec839f022c3e7416d811605b20e4d9a70001071604587aa837f022c4d941af81161e9a0d6c08b0f4906aea2f800083531de400041a7b26a00020d0d95900010666c27800083236234000418da5c600020c3d8a10001061600396d88307022c3b54181aace00020bdd78d000105dea6e800082e35c84000416b800e4e2a0b1d2b300010576045874c82b747e4000414f81161d0a0a4c08b29bd050eaf5800082535cb40004127a872000208fd54100010476003958a823354d4000411781161cc205bc0b70001044e89a800081e3060c00040bb8176000202dc05b0001016602c800081d7001c73f40db800e0bca058c0b1000103260038454817b001c22d40b9800e117205ac00708ad02ae04581fc8153001c16540a7800e0b12051c007058d026e00382748133001c136405180a20002048c00704e100ce0458032811f02e40004089816a0002043d0b7000101fe0b8800080ef05dc000407182f6000202ec05d000101ae413960f1045017e0038e8880ab0df4af3404d8002022c10640498002001c0d4403b8002016c11190b68073001c1a4834d08b900be045800109ee026405c4011800e00bc112801116f900be54a97e90daa002a008c007044a00bc2048b78801703b47304007808e001c01d8e58800f000418c803900fe002c00382b92d2d001e000803900920c7400380111cda3aac746805f1c81012e7838ff91f9a02ac7f0400b80020124005806b00cd002e000808b00ce0c6401c8011234617b426584cd063a001c047808700ba5944a1c800b08fe433c11340498002019c18c80390996) (q (ReplayFast.packedGroup 6 0x603391a300060e6400b8007009a34fc2dd80ed0f8a1e4c00081d5047a00345d187d9174100363e285bf005e2ab455487c7155500063e2806700061e4c0618b6b0b7e007c0004007802203ac3e2806700061e4c00384cf0992003400f80cb16d60294021c057008a05dc0018793001a1f1403384c92346133c00f80cb16d64bdc0268399002e088403098910e7a012cb1b86f9069a0a8c0628043009d01860bb8067099e000c3c983470e6a08c403080bb00425e6c10383f50aaa153426f931503e501861a380670992468c0018793031e59bc03686950161012e025873c80af01140bb80030f2600343e280670992133c00f80cb16d601341a583510e821cf4110804b813208aa022c067099e1324006801f008a13fc135805902d602ea022c067009a000c3c9800d0f8a1324267801f01962dac1cc801703220114110862303010116b4d98bf0e81007e3e280030f2607b4cb28064801b019c26487c52346000c0ea801f008a06a40f6800d0a4213ec0bb404580ce133c00f8c890f8a1324001879301960ba200fc06723461f1426480030f261a6c3519417094a64e408e97ab05d1001e008804d01d61f1403380030f264724266802f000e19e40d4942d282e07b4cb286b301160524c2f8502800f004402b80672392013407587c52346000c3c98049009608841068021008a072401a8203000e007c0494045841a011402487c5239200bc8d18b6b01664bdc8b18231030a0fd41f980fd02560a240da82cf047604da02bc0670f8a472401791a300061e4c1a481a100720a8c5b598912c8d012e03391c90f8a468c0018793009501363e280672346000c3c981ef01f64724265821b013a050401c82028097029c01c809c802303ac0338011004a012c8e484cb0436050480a404b8022012c01280030f26013410f90150352079ca0b80611e2217c47c8812d01da01aa026c011004a40540f6900e8097004403391a300061e4c0258f5303da505c0f580570be2033c794404b80ce468c7aa4025a44e019a008c06700063ab4130822700ce468c0018399002e21e475392c9044239b2001c067021e065c0018011009a16fc0c182090992092c05c804b02aa04fc077820503ba0094c67404d899a0334087807b03be065c05e80c900061a14299874100ca3b44265813f005e021c0c3804d043605140a0974301a2076c57240d182a22cb42789024809b007459a8b39166e2b94382804d09350336087819701920d2c1a484cb014f04fc0fa8525042101ee00880030b9601ec400819d01ee50b40f580a680f7000c064801101a2172c0f5806103e6033433e807a81a307f4053871b18ed033603090c70ab503260f7804b0c720044087819700061a142659227005e0324075865b0caa19840ef92f703fa2b9459c8b1316622ccc0f082390e2a1a9c96e4011821e065c00191c9244e02f40ef80cd002207ba066c0170996065c09f809d007a074c0c98200818304fc06e40b98b7e4d8c125916903320552059c4cb0cc200b2058c34906f601e433340a58e82310c051c2310ce901961098b6b0846108400087b702b619e40d48065282d0276265802f027e2dac043996504621d0203dc34706ee4b0a02bd1a31e9d000e3c38175099a1e1c2a58557008e015c74e81cd234607cc0e780bd0d2e000cbcc908d27ea2f8202bc0470a9606a42ab878d0f0e02cc8d181f3039e02f434b8003211a0d241a381250b6a001a001c09d009601ec3c3909d0d3a1e3400181e500ae176a04dc05b00a2511c8f2836d0135000e8d1800301462f84894836d04624794043407b8f1a01ec8d18003067e02745f080a3a19a4b640b88021031902762ab81e480f707940258787213a1a743c685db0aae015e2658167009204fc2da81f48097012c2658066809b1d145b0404b80ce489c240804b099a16fc0a2804d0f1a152c2a981c5039e1a5c332803b04220084a0e404d83da07bc2df91a3017a00045b58ed1028a165c02681df1ea901365998b39165a1a9c2b6856f2a3a409a025c04b00ce12040f6905b0c6e016c043404b8ca219ec965804b039a19ec059804b842a07ca01ec087011200f404e90ad01ea034c0d4811503e901060e480b8806b07240724009801206a2011c1c908a2058a00ec03b0135006ecec801a8017002c033401b81e606ea008c19323c5002e754800b31b603aa005d2271d46002c00896512336051491387c503de03ac00d84cd016e012c754801d03c208ec0c984e701da2a8c5508a9501320dec0b4401d804655c400e8f8524fe3e2a011c0ed01d619c40118fcb2be601ea011c1231d49007e1e5994e8023004400dc04b1cb1004600581ef009600440248015010e08c407e818703b6594400d92272336139c266814501d603b40da8aa115461ffc0b4401b801607bc075804b0022012400a8087046203f40c381db0172478c21781d30369004600581ef01d600d4008808f010e016c856809d0096015c020804b001607bc04e8011006a015c02680eb215a3aa400d919b099613342cb80eb0036028c0478161010e016c011812b009200ac0ac801f022a03c40f980c1014a109cccb97a7036217c442486910d861da47e940a5a4d200b202bc0eb244e054c0c980bd03be2a741178b0a809b3aa407586c31d910106ab8814707c6004c0818099005900d602580eb1d52) (ReplayFast.packedGroup 6 0x18a4019815b000a00048678ff91e9603b40b582310406061427d80fd0df22dccbb381651e0d00ce001800500ce000480091a51e9603ac0b081b30dda2122014c0292a2100c60178031000a014c72c403180ce000c8d28feb011a59440b0807f201e3c4410f88fa805f000c033802f234a3ab2017c02f2a1a3962017c0011e9603ac01b9513243900160028066805b01440c381a3004100260008db0800b000400c81970012001407580ed005a2f34037402d800a351a014c82312aa07a2002c01901d610a400240098032065c02881310052002400540298262014404481610996086c0148d4700320044ac2881f115e3a7cb808ea480530c3c0754027816e6764028808901f60fbc055807d00aa053c401402180a2061c10681db2dd601f200fc00133b201440448157163e07d4069802b156500760018d568033396400ac067234a004e0018eac801b000c7aa400983de00f2003d85f01d5001600b800a8007001c00180eb0056004c146801680070014003828900061a8c0154005800e0a2403380030f8a00aca16860b0c0e00640048005002a082c0438089041a08c4006803903ae06e40d5801e801b1f1439d844a80131f140338007005600640018289285a00ec8b9820d00a200741b98b6a800b00040018007051200aca168607217a1f14002820d23e203ac409800903920dac10180b50082023c1ef807f0bf60bfa004c7c50011001600080670006001c144802b285a01243e280190c06181c30590bd00b60d240d081d900661cec013800505da17ec5b581e31d7d001630587c50c0e0d2439d8020800700343e28003069243c400280218072002603380190895000e03380070056045c3e282890006003401084cb03a20014a9b80ad001206fc0604021a13a026c106400d8f8a019c003802b00320a2400180052ca2181c039869d001a112a004c001061200242eb4003800e000c009400d807200d400680790cc9000e00080070056045c00282890f8a42b40508017002a000cae28399010e4b641d1401180023a8a002c00700220014009c0eb044a0a3c6c440058f8a001c008800505da0a2400981ab00fe088c02e802100b6023c01581bd2c6a036c03480312139004e00087c500ce001c008800505da0a24015877d0026022405f805f0052073c2668531038213740ae83f0805300040338007051200440158013010e02240c3805f01d642740ed820f0bf644acb8640138f8a019c0038011000a00ac3be82ed008a0a24014801307da511c30380f8805301441f08445288e47c4303801c802700042fd800705121f140098071072e0fc497b80d68027014402c808f039656f4031836f07e1001600082890f3609ec08b9101223200141079447047d004614490bd014205344c14007800200443e2801305da00a40e484e7000e0f8c0dc81c3038e02d40d397c2800f00a4009800700ce050c0e084cc800f351c0008ea300260bb475280010b5a004c01480eb002200b4754802f088a0f2c15f81fb000e39b41648eaa805f146401481c900261f1405a8e8d0eca046c03a801b1cd900b600085ad002600a400887c50d0a1d84a97802d088a02a2016c1c905da1f140b181fb0342032c75581c117f900a6014801305da1f140178b6b00261f14033802901d6132c8b1802d15e20c4459b402d8f8a0bb401787e10f922ce2014c067002603ac17680110f8a012c38c8d5d211a570c1bd8043009a132c01482310059013600080eb0f360fbc0bd85fb2e19010e0008043022e1e62025c0130f8a0bb4022844a8027000403380130002019c3e28082808b54f4063808e80870b0c005401180860044584404380ce1f1400cc02f0032086426640118f921f343ea8b07160a572c57d400780fe05f40d5400387ce02f2000c045002200040a98d468003043c00180ed0002043c06a80030326010a000c10f0006011407580110256019c0008ea9000e011c6d28db3085243e411488471b6a228cbaa96011b5901160008ea901d6000c9248825109a208c4aa8037021e00440958067243a53940f48e9f1d5a5d5475340258c46064200fc19b07f1004606a80030326007c00880670002012c08b802515320fac39292270f2d0096548806701aa00941cc83b1153a489c05e40258096011400880eb000200940268e9d0db23a62026c04d004a03ac1f28a9d153e013c55486610369013e06a87e71ea9013601280d52b862aa402683e5153a013c3f38f6c809f000c10f8a95012207fc3238aa6809b3a743978f4080972a4400880671556092c0268a99077e489c06a8003005e2ab40278a9d009602f2027c7450a660d5c3e58178809b019c1258aab008a2a4400880d50a6600940268399077202f454e404d805e4bdc5568aa90f8e1d143828e9d0ede0f7448b8a9d21fe0d8ca194045800603ac06a8067002200940218045154a16fc0178aad00962a742178eac80970e64075803500820ddc1ee83e5152a2aa454c8aab043e08ecbca4045a342019a021c0bd03be2a72008c011003f043c076800280232a5c000802a800f0004005400380ce07bc26685cb020200060339227000e000c1cc80171aae019c26680110002013403391a300060e6400b80071a7e03b43e285bf003e01140218c430e82028c0754045a2c603ac0da8049035d004600087c500ce468c006c3770081))) (q (ReplayFast.packedGroup 5 0x62002c0110016001400a801c80030034004801300060014007800b00320004036806b00c66074042823500ce5fe443c80eb140e005c04b400180160004012801b1cda003c00c80eb20c207e200eca071cb2006400e85af0046025200dc0050016000c00d8047003d006e003800d0006002c00480051d4e676403b801b022606b4b61823300fa031400081b70df206540574029800a00aa012c0051d5100666a3800b80160016002801300060184034805b007a351c00c80ea8047442402a40198022007400c81e50b2e04ec02a827d109100760b08008801f0b44003400d800a061a004c0050111001e00180fa800b0144001c013008e001400180eb000e003c36a92491fca57fc8014005801a02dc00e80070d0a002c001800900b605140028d3f1b5a36cc01480230b3213c402540058006003400e805b028a001c0759249103e228c01280b703f6008c02b87370009009600184a31e8d0076023800900a6003e00386850016000c00380091b665e2c6d6400d80b600940068003000e00246d98dad278236e2006c00301d6001c00686c31fd1003607580072492207c45196010d86401a001c0eb00660034032800300623d4a001c0070d0a0034005802f05da01ac001400d9d4e1b54003400380ca00cc02e80070012000c00681ab011a00dc00e813d006a058433784bb103e04d40074033800e00cc42488212492212c4aa868500b2002c0f48db4806700242d780ed042e00e2018c6c3000d0026004803101d6001c36a804100ca1b0c0224009801200ec02d8042801303ac0038025020e0022012c0070d0a002a00bc8710065001e7548025000e00640cb8d47002e0e640b3803f00b6062405e804f006900fe04f801701d655bc423884b114625540f491dd047600fcb008f8a809f0e0c02740678102019a036c22d00cd01aebb280668007000c768406983de019a002c0050315019608f806680a700140294063a9fa019a01fc03f00cd000600085fa80c34694033405f80022b5202dd19b00cd0166b28806680af00042734055800a06c2027c005163501360028afa8097001463e40498002057a022c0011ffd010e0008ff8808300047fd403b8002000c8004039800a06ca01bc003202900d60018f1080670014189403180023f82017c48100cd00a62e88066800f05cc00080071b62000c0338001013e40047c4919b11f9001e0018067000203ac6d890011fc2005c04f91a5024e59440038f891e960b448ee887301d100960018067000200dc017803101d640047f091a51e9600940148ffa804b000c0338001200246947a580ed0902047c01298e329fa06440bb8fff0b2e) (q (ReplayFast.packedGroup 1 0x2c0008009002a004c0018019000a6764014800d037608dc1ba802100be042402481150222009c026400d800e0004001801500590016002801500be) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40774 : (runProg 6 (evenMask 217) (s40774,get4 s40774 0) p40774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3311 u120 120),(R (R Z7758 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z924,Z4372,Z924,Z924⟩,⟨(R u27 Z1559 27),Z5175,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2571,Z7056,Z2571,Z2571⟩⟩,⟨⟨(R Z190 u72 72),Z3572,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4704,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1850,Z5736,Z1850,Z1850⟩,⟨(R u101 Z2740 101),(R (R Z7230 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,⟨Z1203,(R (R Z4806 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2222 u123 123),Z6830,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7351,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z761,Z4092,Z761,Z761⟩,⟨Z1447,Z4960,Z1447,Z1447⟩,⟨Z2415,Z6944,Z2415,Z2415⟩,⟨Z3195,Z7518,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3373,Z7790,(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4468,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1597 91),(R Z5353 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2621,(R (R Z7131 u34 34) u98 98),Z2621,Z2621⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3620,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1107,(R (R Z4742 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1898 101),Z5852,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2804 u102 102),(R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z665,Z3884,Z665,Z665⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4842 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2307 101),Z6880,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7387,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z784,Z4144,Z784,Z784⟩,⟨Z1504,Z5039,Z1504,Z1504⟩,⟨(R u44 Z2440 44),Z6979,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3211,(R (R Z7643 u34 34) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,Z7840,(R u65 Z67 65)⟩,⟨Z1005,Z4536,Z1005,Z1005⟩,⟨Z1642,Z5394,Z1642,Z1642⟩,⟨(R u56 Z2652 56),(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1140,(R (R Z4760 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2011,Z6739,Z2011,Z2011⟩,⟨(R u56 Z2862 56),(R (R Z7271 u10 10) u74 74),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z699,(R (R Z3998 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1364 27),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2350 u38 38),(R (R Z6903 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3103 u108 108) u123 123),Z7440,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z813,Z4186,Z813,Z813⟩,⟨Z1520,Z5083,Z1520,Z1520⟩,⟨Z2464,Z7007,Z2464,Z2464⟩,⟨(R Z3262 u123 123),Z7676,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z4616,Z1030,Z1030⟩,⟨Z1659,(R Z5588 u36 36),Z1659,Z1659⟩,⟨Z2693,(R (R Z7198 u10 10) u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z558 91),Z3784,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1173,(R (R Z4786 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u44 Z2118 44),(R (R Z6769 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 Z2878 56),Z7301,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z724,(R (R Z4028 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1400 27),(R (R Z4889 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u102 102),(R (R Z6922 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3172,Z7478,Z3172,Z3172⟩⟩,⟨⟨Z883,Z4304,Z883,Z883⟩,⟨Z1539,Z5127,Z1539,Z1539⟩,⟨(R u57 Z2499 57),Z7034,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u56 Z3279 56),(R (R Z7735 u34 34) u98 98),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3316 u120 120),(R (R Z7762 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z928,Z4404,Z928,Z928⟩,⟨(R u27 Z1566 27),Z5180,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2582,Z7071,Z2582,Z2582⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3579,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1095,Z4726,Z1095,Z1095⟩,⟨(R (R Z1865 u98 98) u108 108),Z5751,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u56 Z2764 56),(R (R Z7235 u10 10) u74 74),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3866,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u56 Z1210 56),(R (R Z4812 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2229 44),(R (R Z6840 u34 34) u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2949 57),(R (R Z7357 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,⟨Z1477,Z4988,Z1477,Z1477⟩,⟨Z2424,(R (R Z6949 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3199,(R (R Z7525 u34 34) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,Z7803,(R u65 Z29 65)⟩,⟨(R u91 Z973 91),(R Z4476 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1620,Z5367,Z1620,Z1620⟩,⟨Z2630,(R (R Z7135 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3647,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1112,(R (R Z4748 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u101 Z1903 101),Z6715,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2813 56),(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z670,(R (R Z3978 u8 8) u72 72),Z670,Z670⟩,⟨Z1307,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z6886,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),(R (R Z7401 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z796,Z4154,Z796,Z796⟩,⟨Z1508,Z5062,Z1508,Z1508⟩,⟨Z2444,Z6986,Z2444,Z2444⟩,⟨Z3239,(R (R Z7648 u34 34) u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3470,Z7851,(R u1 Z90 1)⟩,⟨Z1014,Z4548,Z1014,Z1014⟩,⟨Z1647,Z5409,Z1647,Z1647⟩,⟨(R u56 Z2660 56),(R (R Z7183 u10 10) u74 74),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3749,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1144 u85 85),(R (R Z4765 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6753 u10 10) u74 74),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u56 Z2866 56),(R (R Z7281 u10 10) u74 74),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z706,(R (R Z4006 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1380 91),(R (R Z4868 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R (R Z6908 u10 10) u74 74),Z2356,Z2356⟩,⟨(R u57 Z3118 57),(R (R Z7445 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z822,(R Z4214 u36 36),Z822,Z822⟩,⟨Z1527,Z5091,Z1527,Z1527⟩,⟨Z2471,Z7015,Z2471,Z2471⟩,⟨(R u56 Z3266 56),Z7683,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3522,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1034,Z4652,Z1034,Z1034⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5606,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2698 u120 120),(R (R Z7203 u10 10) u74 74),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u44 Z574 44),Z3811,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1183,(R (R Z4792 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6775,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u56 Z2884 56),(R (R Z7310 u34 34) u98 98),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z733,(R (R Z4039 u8 8) u72 72),Z733,Z733⟩,⟨(R u27 Z1404 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z6928,Z2389,Z2389⟩,⟨Z3178,Z7483,Z3178,Z3178⟩⟩,⟨⟨Z901,Z4320,Z901,Z901⟩,⟨Z1543,(R Z5138 u36 36),Z1543,Z1543⟩,⟨(R u121 Z2525 121),(R (R Z7038 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3283,(R (R Z7739 u34 34) u98 98),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,(R (R Z7766 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z932,Z4422,Z932,Z932⟩,⟨(R u91 Z1580 91),Z5201,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2590 u98 98),Z7109,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3598,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1099 21),(R (R Z4733 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1869 u108 108),(R Z5776 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2778 u38 38),(R (R Z7240 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z645,Z3875,Z645,Z645⟩,⟨(R u56 Z1219 56),(R (R Z4826 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2236 44),(R (R Z6845 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2953 57),(R (R Z7361 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z774,Z4126,Z774,Z774⟩,⟨(R (R Z1495 u85 85) u89 89),Z5009,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2432 u103 103),Z6956,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3203,(R (R Z7530 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,Z7813,(R u65 Z33 65)⟩,⟨(R u91 Z982 91),Z4508,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1627,(R Z5377 u36 36),Z1627,Z1627⟩,⟨(R Z2642 u123 123),Z7159,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z343,Z3665,Z343,Z343⟩,⟨Z1132,(R (R Z4752 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1961 37),(R (R Z6721 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2850,(R (R Z7259 u10 10) u74 74),Z2850,Z2850⟩⟩,⟨⟨Z675,(R (R Z3986 u8 8) u72 72),Z675,Z675⟩,⟨Z1344,(R (R Z4853 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2325,(R (R Z6891 u34 34) u98 98),Z2325,Z2325⟩,⟨(R Z3074 u59 59),Z7425,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R Z801 u8 8),Z4162,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1512,Z5070,Z1512,Z1512⟩,⟨Z2449,(R (R Z6995 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3246,Z7655,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R Z4578 u36 36),Z1019,Z1019⟩,⟨Z1651,Z5443,Z1651,Z1651⟩,⟨Z2676,(R (R Z7187 u10 10) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R u91 Z541 91),Z3754,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1148,(R (R Z4773 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u57 Z2076 57),(R (R Z6758 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2870 56),(R (R Z7286 u10 10) u74 74),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z713,(R (R Z4014 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1390 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,(R (R Z6913 u10 10) u74 74),Z2365,Z2365⟩,⟨(R u121 Z3138 121),(R (R Z7450 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4256,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1531,Z5097,Z1531,Z1531⟩,⟨Z2481,Z7025,Z2481,Z2481⟩,⟨Z3271,(R (R Z7694 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z175,Z3546,Z175,Z175⟩,⟨Z1038,Z4668,Z1038,Z1038⟩,⟨(R Z1788 u36 36),Z5656,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7209 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z596,Z3828,Z596,Z596⟩,⟨(R Z1195 u85 85),(R (R Z4797 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2175 44),Z6795,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2923 57),Z7337,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z752,(R (R Z4044 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1424 91),Z4914,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,Z6932,Z2403,Z2403⟩,⟨Z3182,Z7488,Z3182,Z3182⟩⟩,⟨⟨Z910,(R Z4332 u36 36),Z910,Z910⟩,⟨Z1547,(R Z5150 u36 36),Z1547,Z1547⟩,⟨Z2541,(R (R Z7044 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3294,(R (R Z7744 u34 34) u98 98),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z7783,(R u65 Z21 65)⟩,⟨Z936,Z4448,Z936,Z936⟩,⟨(R u91 Z1590 91),Z5282,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,(R (R Z7118 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨Z290,Z3614,Z290,Z290⟩,⟨(R u21 Z1103 21),(R (R Z4738 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1882 37),Z5799,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2797,(R (R Z7245 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z651,Z3880,Z651,Z651⟩,⟨Z1232,(R (R Z4836 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z2278 37),Z6862,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),Z7375,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,⟨Z1500,Z5022,Z1500,Z1500⟩,⟨(R u44 Z2436 44),Z6973,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3207,Z7555,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3441,Z7835,(R u1 Z38 1)⟩,⟨Z995,Z4524,Z995,Z995⟩,⟨Z1634,Z5382,Z1634,Z1634⟩,⟨Z2647,(R (R Z7173 u10 10) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3689,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1136,(R (R Z4756 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1971 37),Z6730,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7266 u10 10) u74 74),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z685,(R (R Z3992 u8 8) u72 72),Z685,Z685⟩,⟨(R Z1355 u89 89),(R (R Z4858 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2341,Z6898,Z2341,Z2341⟩,⟨(R (R Z3099 u108 108) u123 123),Z7431,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z806,Z4178,Z806,Z806⟩,⟨Z1516,Z5077,Z1516,Z1516⟩,⟨(R u44 Z2453 44),(R (R Z6999 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3257,Z7665,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z4594,Z1026,Z1026⟩,⟨Z1655,Z5474,Z1655,Z1655⟩,⟨Z2683,(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),Z2683,Z2683⟩⟩,⟨⟨(R u91 Z550 91),Z3775,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1160 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2102 121),(R (R Z6762 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2874 56),(R (R Z7292 u10 10) u74 74),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4022 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1396 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2374,Z6917,Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7467,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4276 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1535,Z5116,Z1535,Z1535⟩,⟨Z2485,Z7029,Z2485,Z2485⟩,⟨(R u56 Z3275 56),Z7719,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z183,Z3564,Z183,Z183⟩,⟨(R u21 Z1043 21),Z4684,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1812 u103 103),Z5691,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2729 101),(R (R Z7213 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3833,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1199,(R (R Z4801 u8 8) u72 72),Z1199,Z1199⟩,⟨(R (R Z2217 u108 108) u123 123),Z6823,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z2933 121),(R (R Z7343 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z757,Z4054,Z757,Z757⟩,⟨(R u91 Z1428 91),Z4946,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,Z6940,Z2409,Z2409⟩,⟨Z3188,Z7507,Z3188,Z3188⟩⟩,⟨⟨Z918,Z4352,Z918,Z918⟩,⟨Z1551,(R Z5156 u36 36),Z1551,Z1551⟩,⟨Z2563,(R (R Z7050 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3302,(R (R Z7754 u34 34) u98 98),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3312 u120 120),(R (R Z7759 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z925,Z4376,Z925,Z925⟩,⟨(R u27 Z1560 27),Z5176,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2574,Z7057,Z2574,Z2574⟩⟩,⟨⟨Z191,Z3574,Z191,Z191⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4708,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1851,Z5737,Z1851,Z1851⟩,⟨(R Z2748 u85 85),(R (R Z7232 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,⟨(R u56 Z1205 56),(R (R Z4807 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 Z2224 44),Z6833,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2946,(R (R Z7353 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z764,Z4094,Z764,Z764⟩,⟨(R u21 Z1455 21),Z4964,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2418,Z6945,Z2418,Z2418⟩,⟨Z3196,Z7519,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3375,Z7791,(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4470,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),Z5354,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R (R Z7132 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R Z298 u102 102),Z3642,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1108,(R (R Z4743 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u101 Z1899 101),Z5854,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z666,Z3886,Z666,Z666⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4846 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z2310 101),Z6881,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7388,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z787,Z4146,Z787,Z787⟩,⟨Z1505,Z5040,Z1505,Z1505⟩,⟨(R u44 Z2441 44),Z6980,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3219,(R (R Z7644 u34 34) u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3463,Z7843,(R (R Z87 u74 74) u98 98)⟩,⟨Z1008,Z4542,Z1008,Z1008⟩,⟨Z1643,Z5400,Z1643,Z1643⟩,⟨(R u56 Z2654 56),(R (R Z7179 u10 10) u74 74),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3742,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1141,(R (R Z4761 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u56 Z2019 56),Z6744,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2863 56),(R (R Z7278 u10 10) u74 74),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z700,(R (R Z4000 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1371 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2351 u38 38),(R (R Z6905 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3105,Z7441,Z3105,Z3105⟩⟩,⟨⟨Z815,Z4188,Z815,Z815⟩,⟨Z1524,Z5085,Z1524,Z1524⟩,⟨Z2465,Z7008,Z2465,Z2465⟩,⟨(R Z3263 u123 123),Z7678,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z1031,Z4620,Z1031,Z1031⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5591,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2694 u120 120),(R (R Z7199 u10 10) u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z560,Z3786,Z560,Z560⟩,⟨Z1180,(R (R Z4787 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u44 Z2129 44),Z6770,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 Z2879 56),Z7302,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z726,(R (R Z4030 u8 8) u72 72),Z726,Z726⟩,⟨(R u27 Z1401 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),Z6924,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3173,Z7479,Z3173,Z3173⟩⟩,⟨⟨Z894,Z4308,Z894,Z894⟩,⟨Z1540,(R Z5128 u36 36),Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z7035,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,(R (R Z7736 u34 34) u98 98),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R (R Z7763 u34 34) u98 98),(R u1 Z10 1)⟩,⟨Z929,Z4412,Z929,Z929⟩,⟨(R u27 Z1570 27),Z5184,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,(R (R Z7072 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1096 21),Z4728,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5771 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u56 Z2766 56),(R (R Z7237 u10 10) u74 74),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z642 u5 5),Z3868,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1212,(R (R Z4815 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2230 44),(R (R Z6842 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2950 57),(R (R Z7358 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,⟨Z1483,Z4999,Z1483,Z1483⟩,⟨Z2427,Z6950,Z2427,Z2427⟩,⟨Z3200,(R (R Z7526 u34 34) u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,Z7807,(R u65 Z30 65)⟩,⟨(R u91 Z977 91),Z4488,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1621,(R Z5373 u36 36),Z1621,Z1621⟩,⟨Z2632,(R (R Z7136 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3651,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1113,(R (R Z4749 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6717,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u56 Z2815 56),(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z671,(R (R Z3980 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1329 u25 25),(R (R Z4850 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2317 101),Z6887,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),Z7405,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4156,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1509,Z5064,Z1509,Z1509⟩,⟨(R u44 Z2446 44),Z6988,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3240,(R (R Z7649 u34 34) u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3471,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1015,Z4550,Z1015,Z1015⟩,⟨Z1648,Z5431,Z1648,Z1648⟩,⟨Z2662,(R (R Z7184 u10 10) u74 74),Z2662,Z2662⟩⟩,⟨⟨(R u27 Z522 27),Z3750,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1145 u85 85),(R (R Z4766 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2867 56),(R (R Z7282 u10 10) u74 74),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z707,(R (R Z4008 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1381 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R (R Z6909 u10 10) u74 74),Z2358,Z2358⟩,⟨(R u121 Z3132 121),(R (R Z7447 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4226,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1528,(R Z5092 u36 36),Z1528,Z1528⟩,⟨Z2475,Z7022,Z2475,Z2475⟩,⟨Z3268,(R (R Z7688 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3524,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1035,Z4662,Z1035,Z1035⟩,⟨Z1765,(R Z5610 u36 36),Z1765,Z1765⟩,⟨(R Z2699 u120 120),(R (R Z7204 u10 10) u74 74),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z582,Z3817,Z582,Z582⟩,⟨Z1184,(R (R Z4793 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2168 u74 74) u98 98),Z6782,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u56 Z2885 56),(R (R Z7333 u34 34) u98 98),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z739,(R (R Z4040 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1421 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6929,Z2392,Z2392⟩,⟨Z3179,Z7484,Z3179,Z3179⟩⟩,⟨⟨Z904,Z4324,Z904,Z904⟩,⟨Z1544,Z5141,Z1544,Z1544⟩,⟨(R u121 Z2529 121),(R (R Z7041 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3284 56),(R (R Z7740 u34 34) u98 98),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3341,(R (R Z7767 u34 34) u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4424,Z933,Z933⟩,⟨(R u91 Z1584 91),Z5210,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2591 u98 98),Z7112,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3602,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1100 21),(R (R Z4734 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5780 u36 36),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2784,(R (R Z7242 u10 10) u74 74),Z2784,Z2784⟩⟩,⟨⟨Z647,Z3876,Z647,Z647⟩,⟨(R Z1222 u8 8),(R (R Z4827 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2239 44),(R (R Z6846 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2954 57),Z7365,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,⟨(R Z1496 u89 89),(R Z5014 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2433 u103 103),Z6957,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3204,Z7536,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,Z7814,(R u65 Z34 65)⟩,⟨Z985,Z4512,Z985,Z985⟩,⟨Z1628,(R Z5379 u36 36),Z1628,Z1628⟩,⟨(R Z2644 u123 123),Z7160,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R Z347 u72 72),Z3666,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1133,(R (R Z4753 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1962 37),Z6725,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7260 u10 10) u74 74),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z679,(R (R Z3988 u8 8) u72 72),Z679,Z679⟩,⟨Z1348,(R (R Z4854 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2329,Z6895,Z2329,Z2329⟩,⟨Z3089,Z7426,Z3089,Z3089⟩⟩,⟨⟨(R Z802 u8 8),Z4164,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1513,Z5072,Z1513,Z1513⟩,⟨Z2450,(R (R Z6996 u34 34) u98 98),Z2450,Z2450⟩,⟨Z3247,Z7656,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,(R Z4580 u36 36),Z1021,Z1021⟩,⟨Z1652,Z5452,Z1652,Z1652⟩,⟨Z2677,(R (R Z7188 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z544 91),Z3756,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1151 21),(R (R Z4776 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2093 121),(R (R Z6759 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2871 56),(R (R Z7289 u10 10) u74 74),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z717,(R (R Z4016 u8 8) u72 72),Z717,Z717⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4876 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2367,(R (R Z6914 u10 10) u74 74),Z2367,Z2367⟩,⟨(R u121 Z3142 121),(R (R Z7451 u34 34) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4264,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1532,Z5100,Z1532,Z1532⟩,⟨(R Z2482 u108 108),Z7026,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u56 Z3272 56),(R (R Z7695 u34 34) u98 98),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z176,Z3547,Z176,Z176⟩,⟨Z1039,Z4670,Z1039,Z1039⟩,⟨Z1799,Z5661,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7210 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z608,Z3829,Z608,Z608⟩,⟨(R Z1196 u85 85),(R (R Z4798 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2207,(R (R Z6796 u34 34) u98 98),Z2207,Z2207⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7338,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z753,(R (R Z4046 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1425 91),Z4926,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,Z6934,Z2404,Z2404⟩,⟨Z3184,Z7501,Z3184,Z3184⟩⟩,⟨⟨Z913,Z4342,Z913,Z913⟩,⟨Z1548,(R Z5151 u36 36),Z1548,Z1548⟩,⟨Z2554,(R (R Z7047 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3296,(R (R Z7745 u34 34) u98 98),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z7785,(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4452,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),Z5292,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,Z7124,Z2600,Z2600⟩⟩,⟨⟨(R Z294 u72 72),Z3615,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1104 21),(R (R Z4739 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1883 37),Z5820,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7246 u10 10) u74 74),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,⟨Z1238,(R (R Z4838 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u37 Z2285 37),Z6870,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),Z7376,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z780,Z4138,Z780,Z780⟩,⟨Z1501,Z5026,Z1501,Z1501⟩,⟨Z2437,Z6976,Z2437,Z2437⟩,⟨Z3208,Z7558,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,Z7836,(R u1 Z41 1)⟩,⟨Z1001,Z4526,Z1001,Z1001⟩,⟨Z1635,Z5383,Z1635,Z1635⟩,⟨(R u56 Z2648 56),(R (R Z7174 u10 10) u74 74),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3690,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1137,(R (R Z4757 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1972 37),(R (R Z6731 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2858 u103 103),(R (R Z7267 u10 10) u74 74),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z686,(R (R Z3994 u8 8) u72 72),Z686,Z686⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2342,Z6900,Z2342,Z2342⟩,⟨(R Z3100 u123 123),(R (R Z7434 u34 34) u98 98),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z807,Z4180,Z807,Z807⟩,⟨Z1517,(R Z5078 u36 36),Z1517,Z1517⟩,⟨(R u44 Z2454 44),(R (R Z7000 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3258 u123 123),Z7673,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨Z1656,Z5479,Z1656,Z1656⟩,⟨Z2687,(R (R Z7194 u10 10) u74 74),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z554 91),Z3776,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1162 21),(R (R Z4783 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2106 121),(R (R Z6763 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2875 56),Z7293,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z721,(R (R Z4023 u8 8) u72 72),Z721,Z721⟩,⟨(R u27 Z1397 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2376 u102 102),Z6918,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3150 121),Z7474,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4288,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1536,(R Z5117 u36 36),Z1536,Z1536⟩,⟨(R Z2486 u108 108),Z7031,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3276,Z7727,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z187,Z187⟩,⟨(R u21 Z1044 21),Z4688,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1813 u103 103),(R Z5710 u36 36),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2732 101),(R (R Z7214 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3854,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1200 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6824,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z2939 121),Z7347,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,Z4078,Z758,Z758⟩,⟨(R u91 Z1429 91),Z4947,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,Z6941,Z2411,Z2411⟩,⟨Z3192,Z7509,Z3192,Z3192⟩⟩,⟨⟨Z920,Z4360,Z920,Z920⟩,⟨Z1552,Z5158,Z1552,Z1552⟩,⟨(R Z2564 u34 34),(R (R Z7051 u10 10) u74 74),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3303,(R (R Z7755 u34 34) u98 98),Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3314 u120 120),(R (R Z7760 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z926,Z4380,Z926,Z926⟩,⟨(R u27 Z1564 27),Z5177,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2578,(R (R Z7058 u34 34) u98 98),Z2578,Z2578⟩⟩,⟨⟨(R Z192 u72 72),Z3575,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4722,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1854,Z5744,Z1854,Z1854⟩,⟨Z2753,(R (R Z7233 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨Z628,Z3862,Z628,Z628⟩,⟨Z1206,(R (R Z4810 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2226 44),Z6835,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),(R (R Z7354 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z765,Z4096,Z765,Z765⟩,⟨(R Z1470 u25 25),(R Z4969 u36 36),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2420,Z6947,Z2420,Z2420⟩,⟨Z3197,(R (R Z7522 u34 34) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3376,Z7793,(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z4472,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1603,(R Z5363 u36 36),Z1603,Z1603⟩,⟨Z2626,(R (R Z7133 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨Z300,Z3644,Z300,Z300⟩,⟨Z1109,(R (R Z4744 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1901 101),Z6713,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z668,(R (R Z3974 u8 8) u72 72),Z668,Z668⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4847 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2311 101),(R (R Z6884 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z7394,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,⟨Z1506,Z5042,Z1506,Z1506⟩,⟨(R u44 Z2442 44),(R (R Z6982 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3233 u59 59),(R (R Z7646 u34 34) u98 98),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z7845,Z88⟩,⟨Z1011,Z4544,Z1011,Z1011⟩,⟨Z1644,Z5403,Z1644,Z1644⟩,⟨Z2656,(R (R Z7180 u10 10) u74 74),Z2656,Z2656⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3743,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1142 u85 85),(R (R Z4762 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6750 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2864 56),(R (R Z7279 u10 10) u74 74),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z701,(R (R Z4002 u8 8) u72 72),Z701,Z701⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2353 u38 38),(R (R Z6906 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3106 57),Z7442,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z816,Z4196,Z816,Z816⟩,⟨Z1525,Z5089,Z1525,Z1525⟩,⟨Z2469,Z7010,Z2469,Z2469⟩,⟨Z3264,Z7680,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3519,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1032,Z4632,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5596,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2695 u120 120),(R (R Z7200 u10 10) u74 74),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,⟨Z1181,(R (R Z4788 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R Z2164 u98 98) u108 108),Z6773,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2880 56),Z7303,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z728,(R (R Z4032 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1402 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,Z6926,Z2382,Z2382⟩,⟨Z3174,Z7481,Z3174,Z3174⟩⟩,⟨⟨Z896,Z4312,Z896,Z896⟩,⟨Z1541,Z5131,Z1541,Z1541⟩,⟨(R u121 Z2519 121),Z7036,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u56 Z3281 56),(R (R Z7737 u34 34) u98 98),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R (R Z7764 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z930,Z4416,Z930,Z930⟩,⟨(R u27 Z1571 27),Z5190,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2588 u98 98),(R (R Z7085 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3591,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1097 21),Z4730,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1867 u98 98),(R Z5772 u36 36),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2768 56),(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z643 u5 5),Z3873,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u56 Z1214 56),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2233 44),(R (R Z6843 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2951 57),(R (R Z7359 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z772,Z4120,Z772,Z772⟩,⟨Z1489,Z5005,Z1489,Z1489⟩,⟨(R Z2429 u103 103),Z6953,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3201,(R (R Z7528 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z7810,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z4504,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1622,(R Z5375 u36 36),Z1622,Z1622⟩,⟨Z2639,Z7140,Z2639,Z2639⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3661,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1114,(R (R Z4750 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1959 37),Z6719,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2845,(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z673,(R (R Z3982 u8 8) u72 72),Z673,Z673⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z4851 u8 8) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2320 101),Z6889,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2998,Z7408,Z2998,Z2998⟩⟩,⟨⟨(R Z799 u8 8),Z4158,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1510,Z5065,Z1510,Z1510⟩,⟨(R u44 Z2447 44),(R (R Z6992 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3241,(R (R Z7650 u34 34) u98 98),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3472,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,Z4552,Z1016,Z1016⟩,⟨Z1649,Z5432,Z1649,Z1649⟩,⟨(R u56 Z2665 56),(R (R Z7185 u10 10) u74 74),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u27 Z524 27),Z3752,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1146 u85 85),(R (R Z4767 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z6755 u10 10) u74 74),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2868 56),(R (R Z7283 u10 10) u74 74),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z711,(R (R (R Z4010 u8 8) u36 36) u72 72),Z711,Z711⟩,⟨(R u91 Z1387 91),(R (R Z4870 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2359,(R (R Z6911 u10 10) u74 74),Z2359,Z2359⟩,⟨(R u121 Z3136 121),(R (R Z7448 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4246,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1529,Z5093,Z1529,Z1529⟩,⟨Z2476,Z7023,Z2476,Z2476⟩,⟨(R u56 Z3269 56),(R (R Z7691 u34 34) u98 98),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3525,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1036,Z4664,Z1036,Z1036⟩,⟨(R Z1786 u36 36),(R Z5615 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u44 Z583 44),Z3823,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1193,(R (R Z4794 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6783 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2915 57),Z7334,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z747,(R (R Z4042 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1422 91),Z4904,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2394,Z6930,Z2394,Z2394⟩,⟨Z3180,Z7485,Z3180,Z3180⟩⟩,⟨⟨Z906,Z4327,Z906,Z906⟩,⟨Z1545,Z5146,Z1545,Z1545⟩,⟨(R u121 Z2532 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3291,(R (R Z7742 u34 34) u98 98),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R (R Z7768 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z934,Z4428,Z934,Z934⟩,⟨(R u91 Z1585 91),(R Z5248 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u98 98),Z7113,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3603,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1101 21),(R (R Z4735 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1879 37),Z5789,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2786,(R (R Z7243 u10 10) u74 74),Z2786,Z2786⟩⟩,⟨⟨Z648,Z3877,Z648,Z648⟩,⟨Z1228,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1228,Z1228⟩,⟨(R u44 Z2242 44),(R (R Z6847 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2955 57),Z7366,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z776,Z4130,Z776,Z776⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5020 u36 36),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2434 u103 103),Z6958,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3205,Z7552,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3390,Z7817,Z35⟩,⟨Z989,(R Z4516 u36 36),Z989,Z989⟩,⟨Z1629,(R Z5380 u36 36),Z1629,Z1629⟩,⟨(R Z2645 u123 123),Z7162,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3668,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1134,(R (R Z4754 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1969 37),Z6726,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7261 u10 10) u74 74),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z680,(R (R Z3990 u8 8) u72 72),Z680,Z680⟩,⟨Z1351,(R (R Z4856 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2333,Z6896,Z2333,Z2333⟩,⟨Z3093,Z7429,Z3093,Z3093⟩⟩,⟨⟨(R Z803 u8 8),Z4168,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1514,Z5073,Z1514,Z1514⟩,⟨Z2451,(R (R Z6997 u34 34) u98 98),Z2451,Z2451⟩,⟨Z3251,Z7661,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1022,(R Z4584 u36 36),Z1022,Z1022⟩,⟨Z1653,Z5462,Z1653,Z1653⟩,⟨Z2681,(R (R Z7190 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z546 91),Z3757,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1152 21),(R (R Z4777 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2096 121),(R (R Z6760 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2872 56),(R (R Z7290 u10 10) u74 74),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4018 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1394,(R (R Z4880 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2368,(R (R Z6915 u10 10) u74 74),Z2368,Z2368⟩,⟨(R u121 Z3143 121),(R (R Z7452 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4268,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1533,Z5104,Z1533,Z1533⟩,⟨(R Z2483 u108 108),Z7027,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u56 Z3273 56),(R (R Z7696 u34 34) u98 98),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z181,Z3550,Z181,Z181⟩,⟨Z1040,Z4672,Z1040,Z1040⟩,⟨Z1801,(R Z5670 u36 36),Z1801,Z1801⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7211 u10 10) u74 74),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z612 u74 74),Z3830,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1197 u85 85),(R (R Z4799 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2211,Z6800,Z2211,Z2211⟩,⟨(R u121 Z2931 121),Z7339,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z754,(R (R Z4048 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1426 91),Z4930,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z6935,Z2406,Z2406⟩,⟨Z3186,(R (R Z7502 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z914,Z4344,Z914,Z914⟩,⟨Z1549,(R Z5154 u36 36),Z1549,Z1549⟩,⟨Z2556,(R (R Z7048 u10 10) u74 74),Z2556,Z2556⟩,⟨Z3297,(R (R Z7746 u34 34) u98 98),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7786,(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),(R Z5342 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u59 59),(R (R Z7128 u34 34) u98 98),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3616,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 Z1105 21),(R (R Z4740 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1885 37),Z5850,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7247 u10 10) u74 74),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z657,Z3882,Z657,Z657⟩,⟨(R Z1248 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),Z6871,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),Z7383,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z781,Z4140,Z781,Z781⟩,⟨Z1502,Z5029,Z1502,Z1502⟩,⟨Z2438,Z6977,Z2438,Z2438⟩,⟨Z3209,(R (R Z7633 u34 34) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,Z7838,(R u65 Z62 65)⟩,⟨Z1002,Z4528,Z1002,Z1002⟩,⟨Z1640,Z5387,Z1640,Z1640⟩,⟨Z2649,(R (R Z7176 u10 10) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3691,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1138,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1973 37),Z6736,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2860 56),(R (R Z7268 u10 10) u74 74),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z687,(R (R Z3995 u8 8) u72 72),Z687,Z687⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2345,(R (R Z6901 u10 10) u74 74),Z2345,Z2345⟩,⟨(R (R Z3101 u108 108) u123 123),Z7438,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z809,Z4182,Z809,Z809⟩,⟨Z1518,Z5081,Z1518,Z1518⟩,⟨Z2455,Z7003,Z2455,Z2455⟩,⟨(R Z3259 u123 123),Z7674,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3509,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,Z4612,Z1028,Z1028⟩,⟨Z1657,Z5492,Z1657,Z1657⟩,⟨Z2688,(R (R Z7196 u10 10) u74 74),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z555 91),Z3780,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1164 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2109 121),Z6767,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2876 56),Z7296,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4024 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1398 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2377 u102 102),Z6920,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3155,Z7475,Z3155,Z3155⟩⟩,⟨⟨(R u65 Z872 65),Z4292,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1537,Z5120,Z1537,Z1537⟩,⟨(R Z2487 u108 108),Z7032,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3277,Z7728,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3568,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1046 21),Z4692,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1814 u103 103),Z5725,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2734 101),(R (R Z7227 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z616 u108 108),Z3858,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1201,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1201,Z1201⟩,⟨(R (R Z2220 u108 108) u123 123),Z6826,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2940 121),Z7349,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z759,Z4080,Z759,Z759⟩,⟨(R u91 Z1430 91),Z4950,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2412,Z6942,Z2412,Z2412⟩,⟨Z3193,(R (R Z7512 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z921,Z4364,Z921,Z921⟩,⟨(R u27 Z1554 27),Z5165,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2567 u34 34),(R (R Z7052 u10 10) u74 74),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3306,(R (R Z7756 u34 34) u98 98),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3315 u120 120),(R (R Z7761 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z927,Z4400,Z927,Z927⟩,⟨(R u27 Z1565 27),Z5178,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,Z7064,Z2580,Z2580⟩⟩,⟨⟨(R Z193 u72 72),Z3578,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4724,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1863,Z5750,Z1863,Z1863⟩,⟨(R u56 Z2755 56),(R (R Z7234 u10 10) u74 74),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R Z639 u5 5),Z3864,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u56 Z1208 56),(R (R Z4811 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2227 44),(R (R Z6839 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2948 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z768,Z4104,Z768,Z768⟩,⟨Z1476,Z4985,Z1476,Z1476⟩,⟨Z2421,Z6948,Z2421,Z2421⟩,⟨Z3198,(R (R Z7523 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z7796,(R u65 Z28 65)⟩,⟨(R u91 Z971 91),(R Z4474 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,Z5366,Z1606,Z1606⟩,⟨Z2627,(R (R Z7134 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3645,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1111,(R (R Z4745 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1902 101),(R (R Z6714 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2811 56),(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z669,(R (R Z3976 u8 8) u72 72),Z669,Z669⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4848 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2313 101),Z6885,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),Z7400,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z790,(R Z4150 u36 36),Z790,Z790⟩,⟨Z1507,Z5048,Z1507,Z1507⟩,⟨Z2443,Z6983,Z2443,Z2443⟩,⟨(R Z3234 u59 59),(R (R Z7647 u34 34) u98 98),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3469,Z7850,(R u1 Z89 1)⟩,⟨Z1012,Z4546,Z1012,Z1012⟩,⟨Z1646,Z5405,Z1646,Z1646⟩,⟨(R u56 Z2658 56),(R (R Z7182 u10 10) u74 74),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u27 Z515 27),Z3746,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1143 u85 85),(R (R Z4763 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z6752 u10 10) u74 74),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2865 56),(R (R Z7280 u10 10) u74 74),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z705,(R (R Z4004 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1379 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7444 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z819,Z4210,Z819,Z819⟩,⟨Z1526,Z5090,Z1526,Z1526⟩,⟨Z2470,Z7014,Z2470,Z2470⟩,⟨Z3265,Z7682,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3521,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1033,Z4648,Z1033,Z1033⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5601,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2696 u120 120),(R (R Z7201 u10 10) u74 74),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z570,Z3792,Z570,Z570⟩,⟨Z1182,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1182,Z1182⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6774,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u56 Z2881 56),Z7304,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z732,(R (R Z4038 u8 8) u72 72),Z732,Z732⟩,⟨(R u27 Z1403 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z6927,Z2388,Z2388⟩,⟨Z3175,Z7482,Z3175,Z3175⟩⟩,⟨⟨Z898,Z4316,Z898,Z898⟩,⟨Z1542,Z5136,Z1542,Z1542⟩,⟨(R u121 Z2523 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3282 56),(R (R Z7738 u34 34) u98 98),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,(R (R Z7765 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z931,Z4420,Z931,Z931⟩,⟨(R u27 Z1572 27),Z5199,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2589,(R (R Z7108 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨Z247,Z3596,Z247,Z247⟩,⟨(R u21 Z1098 21),Z4732,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5774 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2771,(R (R Z7239 u10 10) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R Z644 u5 5),Z3874,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u56 Z1216 56),(R (R Z4819 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2235 44),(R (R Z6844 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2952 57),(R (R Z7360 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z773,Z4122,Z773,Z773⟩,⟨(R (R Z1494 u85 85) u89 89),Z5006,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2430 u103 103),Z6954,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3202,(R (R Z7529 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z7811,(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z4506,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1626,(R Z5376 u36 36),Z1626,Z1626⟩,⟨(R Z2641 u123 123),Z7141,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R Z326 u5 5),Z3663,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1115,(R (R Z4751 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1960 37),Z6720,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2847,(R (R Z7257 u10 10) u74 74),Z2847,Z2847⟩⟩,⟨⟨Z674,(R (R Z3984 u8 8) u72 72),Z674,Z674⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4852 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u101 Z2322 101),Z6890,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3069 44),(R (R Z7424 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z800,Z4160,Z800,Z800⟩,⟨Z1511,Z5066,Z1511,Z1511⟩,⟨(R u44 Z2448 44),(R (R Z6993 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3245,(R (R Z7651 u34 34) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3475,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,(R Z4564 u36 36),Z1018,Z1018⟩,⟨Z1650,Z5441,Z1650,Z1650⟩,⟨Z2675,(R (R Z7186 u10 10) u74 74),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z531 27),Z3753,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1147,(R (R Z4768 u8 8) u72 72),Z1147,Z1147⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z6756 u10 10) u74 74),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2869 56),(R (R Z7284 u10 10) u74 74),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z712,(R (R (R Z4012 u8 8) u36 36) u72 72),Z712,Z712⟩,⟨(R u91 Z1388 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z6912 u10 10) u74 74),Z2361,Z2361⟩,⟨(R u121 Z3137 121),(R (R Z7449 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z826,Z4250,Z826,Z826⟩,⟨Z1530,Z5095,Z1530,Z1530⟩,⟨Z2477,Z7024,Z2477,Z2477⟩,⟨Z3270,(R (R Z7693 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3539,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1037,Z4666,Z1037,Z1037⟩,⟨(R Z1787 u36 36),Z5636,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),(R (R Z7206 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u44 Z585 44),Z3826,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1194,(R (R Z4796 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2170,Z6787,Z2170,Z2170⟩,⟨(R u57 Z2916 57),Z7335,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z751,(R (R Z4043 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1423 91),Z4910,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z6931,Z2401,Z2401⟩,⟨Z3181,Z7486,Z3181,Z3181⟩⟩,⟨⟨Z908,Z4328,Z908,Z908⟩,⟨Z1546,(R Z5148 u36 36),Z1546,Z1546⟩,⟨Z2537,(R (R (R (R Z7043 u10 10) u34 34) u74 74) u98 98),Z2537,Z2537⟩,⟨Z3293,(R (R Z7743 u34 34) u98 98),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z7775,(R u65 Z20 65)⟩,⟨Z935,Z4444,Z935,Z935⟩,⟨(R u91 Z1586 91),Z5261,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2593 u98 98),Z7114,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3613,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1102 21),(R (R Z4736 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1880 37),Z5793,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2788,(R (R Z7244 u10 10) u74 74),Z2788,Z2788⟩⟩,⟨⟨Z650,Z3879,Z650,Z650⟩,⟨Z1229,(R (R Z4831 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2276,Z6851,Z2276,Z2276⟩,⟨(R u57 Z2956 57),Z7371,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z777,Z4132,Z777,Z777⟩,⟨(R (R Z1499 u85 85) u89 89),Z5021,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2435,(R (R Z6972 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3206,Z7554,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3403,Z7833,(R u1 Z36 1)⟩,⟨Z992,Z4520,Z992,Z992⟩,⟨Z1631,(R Z5381 u36 36),Z1631,Z1631⟩,⟨(R Z2646 u123 123),Z7169,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3670,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1135,(R (R Z4755 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1970 37),Z6729,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7264 u10 10) u74 74),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z681,(R (R Z3991 u8 8) u72 72),Z681,Z681⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z4857 u8 8) u72 72),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2335,Z6897,Z2335,Z2335⟩,⟨Z3096,Z7430,Z3096,Z3096⟩⟩,⟨⟨Z804,Z4172,Z804,Z804⟩,⟨Z1515,Z5074,Z1515,Z1515⟩,⟨(R u44 Z2452 44),(R (R Z6998 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3252,Z7662,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z4592,Z1025,Z1025⟩,⟨Z1654,(R Z5466 u36 36),Z1654,Z1654⟩,⟨Z2682,(R (R Z7191 u10 10) u74 74),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z548 91),Z3763,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1158,(R (R Z4781 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u121 Z2100 121),(R (R Z6761 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2873 56),(R (R Z7291 u10 10) u74 74),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4020 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1395 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,(R (R Z6916 u10 10) u74 74),Z2371,Z2371⟩,⟨(R u121 Z3144 121),Z7459,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4272,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1534,Z5115,Z1534,Z1534⟩,⟨(R Z2484 u108 108),Z7028,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3274,Z7701,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z182,Z3563,Z182,Z182⟩,⟨Z1041,Z4676,Z1041,Z1041⟩,⟨Z1811,Z5677,Z1811,Z1811⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7212 u10 10) u74 74),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3832,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1198 u85 85),(R (R Z4800 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2214,(R (R Z6819 u34 34) u98 98),Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z7340,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z755,Z4050,Z755,Z755⟩,⟨(R u91 Z1427 91),Z4941,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2408,(R (R Z6936 u34 34) u98 98),Z2408,Z2408⟩,⟨Z3187,Z7506,Z3187,Z3187⟩⟩,⟨⟨Z916,Z4348,Z916,Z916⟩,⟨Z1550,(R Z5155 u36 36),Z1550,Z1550⟩,⟨(R Z2562 u34 34),(R (R Z7049 u10 10) u74 74),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3300,(R (R Z7747 u34 34) u98 98),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7787,(R u65 Z24 65)⟩,⟨(R u27 Z954 27),Z4464,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1596 91),Z5345,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2619 u59 59),(R (R Z7129 u34 34) u98 98),(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3619,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1106,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1106,Z1106⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5851,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z660,Z3883,Z660,Z660⟩,⟨(R Z1249 u120 120),(R (R Z4840 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2304 101),Z6874,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7384,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z783,Z4142,Z783,Z783⟩,⟨Z1503,Z5033,Z1503,Z1503⟩,⟨Z2439,Z6978,Z2439,Z2439⟩,⟨Z3210,Z7640,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3447,Z7839,(R u65 Z64 65)⟩,⟨Z1003,Z4532,Z1003,Z1003⟩,⟨Z1641,Z5390,Z1641,Z1641⟩,⟨Z2651,(R (R Z7177 u10 10) u74 74),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z443 65),Z3692,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1139,(R (R Z4759 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1974 37),(R (R Z6738 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2861 56),(R (R Z7269 u10 10) u74 74),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z691,(R (R Z3996 u8 8) u72 72),Z691,Z691⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2348,(R (R Z6902 u10 10) u74 74),Z2348,Z2348⟩,⟨(R (R Z3102 u108 108) u123 123),Z7439,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z810,Z4184,Z810,Z810⟩,⟨Z1519,Z5082,Z1519,Z1519⟩,⟨Z2463,Z7006,Z2463,Z2463⟩,⟨(R Z3260 u123 123),Z7675,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z4614,Z1029,Z1029⟩,⟨Z1658,Z5587,Z1658,Z1658⟩,⟨Z2689,(R (R Z7197 u10 10) u74 74),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z557 91),Z3783,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1167,(R (R Z4785 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2112,Z6768,Z2112,Z2112⟩,⟨(R u56 Z2877 56),(R (R Z7297 u34 34) u98 98),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4026 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1399 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2379 u102 102),Z6921,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3158,Z7477,Z3158,Z3158⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4296,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1538,Z5125,Z1538,Z1538⟩,⟨(R u57 Z2490 57),Z7033,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3278 56),(R (R Z7733 u34 34) u98 98),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3570,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1051 21),Z4700,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1817 u103 103),Z5735,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3859,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1202,(R (R Z4804 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6829 u34 34) u98 98),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2942 121),Z7350,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z760,Z4088,Z760,Z760⟩,⟨Z1446,(R Z4956 u36 36),Z1446,Z1446⟩,⟨Z2414,Z6943,Z2414,Z2414⟩,⟨Z3194,Z7513,Z3194,Z3194⟩⟩,⟨⟨Z922,Z4368,Z922,Z922⟩,⟨(R u27 Z1558 27),Z5171,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2568,Z7053,Z2568,Z2568⟩,⟨Z3309,(R (R Z7757 u34 34) u98 98),Z3309,Z3309⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40774 ok40774)
