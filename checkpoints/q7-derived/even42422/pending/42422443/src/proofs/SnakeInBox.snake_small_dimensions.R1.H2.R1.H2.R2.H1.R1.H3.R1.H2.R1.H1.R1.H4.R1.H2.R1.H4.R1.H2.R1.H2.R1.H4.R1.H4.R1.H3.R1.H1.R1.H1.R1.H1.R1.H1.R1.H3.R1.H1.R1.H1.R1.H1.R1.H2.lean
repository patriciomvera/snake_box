import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064508) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 8781532962685419290638) (lf 7315365933) (lf 7315365933)) (lf 5839167571) (lf 139104664527037)) (node (node (lf 94568470126724) (lf 139650057355316) (lf 94568470126724) (lf 94568470126724)) (node (lf 134153036538004) (lf 96767761055776) (lf 134153036538004) (lf 134153036538004)) (lf 105785658228184424395685918) (lf 3195157)) (node (node (lf 88520954912905) (lf 7305757404690416893960) (lf 88520954912905) (lf 88520954912905)) (node (lf 9298023808194401697964) (lf 1622086) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 131407143526599) (lf 3293515)) (node (node (lf 53330676293661) (lf 7305757406889440149516) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854519879) (lf 122058944790596) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1007733) (lf 105563317338136))) (node (node (node (lf 4630585349) (lf 6641602571436743295004) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 140747018862606) (lf 1433647) (lf 1433647)) (lf 14295802005) (lf 1153061709118554302)) (node (node (lf 172051) (lf 139653010145376) (lf 172051) (lf 172051)) (node (lf 12416622761) (lf 7305793446681575456800) (lf 12416622761) (lf 12416622761)) (lf 15101321425) (lf 3277089)) (node (node (lf 1286173) (lf 8707754990291166740488) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 127558247841886) (lf 12819325087) (lf 12819325087)) (lf 128108608430249) (lf 3490135)) (node (node (lf 1008911880453079196) (lf 8781587004781436207116) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874309) (lf 122059079008326) (lf 57729796874309) (lf 57729796874309)) (lf 16980582645) (lf 1294366))) (node (node (node (lf 4764852231) (lf 8412580075608140677150) (lf 4764852231) (lf 4764852231)) (node (lf 855780697969049742) (lf 127553281785876) (lf 855780697969049742) (lf 855780697969049742)) (lf 1007707) (lf 141304224751809)) (node (node (lf 86321931657349) (lf 7231763262812585050120) (lf 86321931657349) (lf 86321931657349)) (node (lf 137451705696443) (lf 8781587015776552484896) (lf 137451705696443) (lf 137451705696443)) (lf 15504007331) (lf 3326257)) (node (node (lf 12684894365) (lf 8781695088973470040072) (lf 12684894365) (lf 12684894365)) (node (lf 141300197744817) (lf 122057602613296) (lf 141300197744817) (lf 141300197744817)) (lf 1007723) (lf 3195245)) (node (node (lf 11745419399) (lf 81373390077966) (lf 11745419399) (lf 11745419399)) (node (lf 8560226109437932765320) (lf 8707863116264642429008) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905574121656) (lf 102266124582956))) (node (node (node (lf 9740205152083657170950) (lf 9297969755648862617644) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106114751766697) (lf 108861583835156) (lf 106114751766697) (lf 106114751766697)) (lf 138553499271380) (lf 3227913)) (node (node (lf 10671546515) (lf 103363220307976) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 129754184122416) (lf 68723839311925) (lf 68723839311925)) (lf 1099008067021611234) (lf 3522881)) (node (node (lf 122606352326799) (lf 87970325725196) (lf 122606352326799) (lf 122606352326799)) (node (lf 1613893) (lf 114361826410556) (lf 1613893) (lf 1613893)) (lf 138554371817700) (lf 3252619)) (node (node (lf 1044936280432255142) (lf 127552879132686) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5302181903) (lf 8781713150650979549278) (lf 5302181903) (lf 5302181903)) (lf 70926889492541) (lf 138550948364346)))) (node (node (node (node (lf 286727) (lf 7084261376612771282968) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 8707754993589701623822) (lf 59926672416781) (lf 59926672416781)) (lf 14295916691) (lf 2089087)) (node (node (lf 1171471) (lf 139650460008506) (lf 1171471) (lf 1171471)) (node (lf 1515687) (lf 1310752) (lf 1515687) (lf 1515687)) (lf 122610245099679) (lf 3408153)) (node (node (lf 720660063086346376) (lf 8707709954294892953608) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9298023808193998979228) (lf 140750776959046) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1071984270166769830) (lf 3244369)) (node (node (lf 10625756967207516225560) (lf 8191237151226128269324) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 126458200129735) (lf 140750642741316) (lf 126458200129735) (lf 126458200129735)) (lf 2056437) (lf 86871887822876))) (node (node (node (lf 9463472261) (lf 6862999529118679597084) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 7305631310497920057364) (lf 61026184060943) (lf 61026184060943)) (lf 1540282755446358038) (lf 2105473)) (node (node (lf 115458788458643) (lf 138555109113976) (lf 115458788458643) (lf 115458788458643)) (node (lf 12953526425) (lf 8560172043696106668064) (lf 12953526425) (lf 12953526425)) (lf 123710025113761) (lf 3408169)) (node (node (lf 1946329101) (lf 8191291192222633558024) (lf 1946329101) (lf 1946329101)) (node (lf 17114325151) (lf 129757942218856) (lf 17114325151) (lf 17114325151)) (lf 136904835670185) (lf 3342687)) (node (node (lf 811043) (lf 129751768203276) (lf 811043) (lf 811043)) (node (lf 114912455614661) (lf 140750776959046) (lf 114912455614661) (lf 114912455614661)) (lf 16980549861) (lf 95668786282536))) (node (node (node (lf 11208302727) (lf 7084360464600666636328) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 96766955749396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14967070931) (lf 1157564759124213952)) (node (node (lf 7822230220957885309074) (lf 81372987424776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548349) (lf 129753110380576) (lf 1548349) (lf 1548349)) (lf 57731139264581) (lf 3359031)) (node (node (lf 12684861581) (lf 6936615359831718608908) (lf 12684861581) (lf 12684861581)) (node (lf 106115557105825) (lf 140749300564016) (lf 106115557105825) (lf 106115557105825)) (lf 16040943843) (lf 3342701)) (node (node (lf 31339370061833) (lf 6936696425724523053070) (lf 31339370061833) (lf 31339370061833)) (node (lf 745551) (lf 9445795929609149972560) (lf 745551) (lf 745551)) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 756688309476966532) (lf 105564659515436) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105564995961000) (lf 9445624759837960749076) (lf 105564995961000) (lf 105564995961000)) (lf 138553499222172) (lf 3195149)) (node (node (lf 14429642887) (lf 1114120) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 1540156) (lf 33538661785629) (lf 33538661785629)) (lf 1099008067021611204) (lf 3227973)) (node (node (lf 855771900802154638) (lf 107761535320076) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1459221260487139332) (lf 130854501072956) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 138554371768492) (lf 3219847)) (node (node (lf 3154485283) (lf 7231916388498450808846) (lf 3154485283) (lf 3154485283)) (lf 1712209) (lf 141304224768237) (lf 136352327729216)))) (node (node (node (node (lf 1204357) (lf 8412616101106624823320) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 8191291195521168441358) (lf 130304007577741) (lf 130304007577741)) (lf 1744981) (lf 141304358985967)) (node (node (lf 1216014783430770703) (lf 136352327729216) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1368215) (lf 130852622024736) (lf 1368215) (lf 1368215)) (lf 1144037465621479582) (lf 3244315)) (node (node (lf 828750302635262088) (lf 8191237149027105013768) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8523358271) (lf 129756331606096) (lf 8523358271) (lf 8523358271)) (lf 57731273498665) (lf 3375445)) (node (node (lf 106113677910169) (lf 8560181039900245147660) (lf 106113677910169) (lf 106113677910169)) (node (lf 126458200121478) (lf 9445795923012080205892) (lf 126458200121478) (lf 126458200121478)) (lf 2056403) (lf 1277980))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (node (lf 61027123585039) (lf 8707583860102396117012) (lf 61027123585039) (lf 61027123585039)) (lf 122060220809366) (lf 70927023808609)) (node (node (lf 29139004497941) (lf 76974940848136) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 8191246169420499304480) (lf 16711622809) (lf 16711622809)) (lf 17248821409) (lf 3309867)) (node (node (lf 33537319477269) (lf 122054918258696) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221944865) (lf 103365904662576) (lf 35738221944865) (lf 35738221944865)) (lf 1117020816129196200) (lf 3391845)) (node (node (lf 3154436131) (lf 8781650055176219508748) (lf 3154436131) (lf 3154436131)) (node (lf 114912455614601) (lf 9445795924111591833670) (lf 114912455614601) (lf 114912455614601)) (lf 16443547829) (lf 116559507521576))) (node (node (node (lf 13355835527) (lf 102265856147496) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 103364025614356) (lf 35737416622121) (lf 35737416622121)) (lf 15101288605) (lf 3195139)) (node (node (lf 2080579607) (lf 8781316786604770230280) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 9445732852826087604256) (lf 68723839311931) (lf 68723839311931)) (lf 13134604257418583777378) (lf 3506487)) (node (node (lf 2214846479) (lf 8190993956846249820172) (lf 2214846479) (lf 2214846479)) (node (lf 141300197695665) (lf 8560172059089269456956) (lf 141300197695665) (lf 141300197695665)) (lf 1639378441399517284) (lf 3285391)) (node (node (lf 97318121824393) (lf 87970459942926) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925339) (lf 140752387571806) (lf 1925339) (lf 1925339)) (lf 16980599003) (lf 105565196386356))) (node (node (node (lf 900812294652502150) (lf 105564793733166) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1387172460931514421) (lf 8781587009179482718228) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 53332690001951) (lf 3326221)) (node (node (lf 18143619751945) (lf 130851011411976) (lf 18143619751945) (lf 18143619751945)) (node (lf 95509714830349899919622172) (lf 108864805060676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 61029808136231) (lf 3162439)) (node (node (lf 1318945) (lf 122055186694156) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 8191246189211708604484) (lf 125908377182341) (lf 125908377182341)) (lf 13503584176538449985582) (lf 3383707)) (node (node (lf 1342130966965370924) (lf 7231970431693979353102) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 184723389923400) (lf 16980598973) (lf 1753174)))) (node (node (node (node (lf 89070240841860) (lf 138548666662936) (lf 89070240841860) (lf 89070240841860)) (node (lf 129754184654988) (lf 122055320911886) (lf 129754184654988) (lf 129754184654988)) (lf 14295916741) (lf 141304358756543)) (node (node (lf 11678113926) (lf 136352864600136) (lf 11678113926) (lf 11678113926)) (node (lf 4362543145) (lf 7305757417884556427296) (lf 4362543145) (lf 4362543145)) (lf 53332689952801) (lf 3440927)) (node (node (lf 1270064574955225106) (lf 7674737322161552801800) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 12953575599) (lf 1900648) (lf 12953575599) (lf 12953575599)) (lf 57731139051561) (lf 3359063)) (node (node (lf 123708011454617) (lf 114358605185036) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 8560226107782356140102) (lf 40136939708425) (lf 40136939708425)) (lf 8389566565) (lf 109961766567966))) (node (node (node (lf 1006706695) (lf 8412526032412612132894) (lf 1006706695) (lf 1006706695)) (node (lf 131404458762415) (lf 108861583835156) (lf 131404458762415) (lf 131404458762415)) (lf 6376087635) (lf 70926620958785)) (node (node (lf 83418980732527781374738436) (lf 5460875831733246869512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 499771) (lf 114359947362336) (lf 499771) (lf 499771)) (lf 15504023779) (lf 3211569)) (node (node (lf 103914654638229) (lf 140746616209416) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 8781532981377116962864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 893035) (lf 3457383)) (node (node (lf 11342766215) (lf 81373390077966) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 129756331606096) (lf 128106595131529) (lf 128106595131529)) (lf 141303956185273) (lf 136350717116456))) (node (node (node (lf 40134926082057) (lf 136350717116456) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381414440) (lf 8707745989688981749780) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 16980386005) (lf 3547567)) (node (node (lf 10268893331) (lf 7674566185375712411656) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 108863462883376) (lf 33539064438813) (lf 33539064438813)) (lf 134706081112293) (lf 3309885)) (node (node (lf 6375596047) (lf 81373255860236) (lf 6375596047) (lf 6375596047)) (node (lf 9445602264933595545760) (lf 8191246184813662093372) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127639781) (lf 3359091)) (node (node (lf 128105521225897) (lf 108861181181966) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449747535) (lf 130857722298476) (lf 7449747535) (lf 7449747535)) (lf 17114816699) (lf 105565599039546))) (node (node (node (lf 147337511018500) (lf 102266661453876) (lf 147337511018500) (lf 147337511018500)) (node (lf 103366442524820) (lf 130851816718356) (lf 103366442524820) (lf 103366442524820)) (lf 69825364353055) (lf 3260687)) (node (node (lf 10330428900450345598996) (lf 8191147077034557440008) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472885) (lf 129755526299716) (lf 139101174472885) (lf 139101174472885)) (lf 128108608643271) (lf 3162443)) (node (node (lf 35736342749209) (lf 140746884644876) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026937276696404100) (lf 114362363281476) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139654017663206) (lf 86871619387416)) (node (node (lf 4094042157) (lf 8781496933888400261134) (lf 4094042157) (lf 4094042157)) (lf 15034097864) (lf 17249050861) (lf 139653010145376))))) (node (node (node (node (node (lf 155653) (lf 2080894) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 9445615749340171108366) (lf 7315234829) (lf 7315234829)) (lf 6107603027) (lf 16980549821)) (node (node (lf 10470137988) (lf 105565599039546) (lf 10470137988) (lf 10470137988)) (node (lf 466967) (lf 103364830920736) (lf 466967) (lf 466967)) (lf 140202833862871) (lf 3227925)) (node (node (lf 101715631349909) (lf 103363220307976) (lf 101715631349909) (lf 101715631349909)) (node (lf 9298023808194401697948) (lf 122059079008326) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 131407143297191) (lf 3342667)) (node (node (lf 10625612834976808796184) (lf 103363488743436) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12027664488512367419398) (lf 127556503011396) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 958547) (lf 109961363914776))) (node (node (node (lf 1409392645) (lf 6862963500321660567580) (lf 1409392645) (lf 1409392645)) (node (lf 3288719375) (lf 8781650056275731136526) (lf 3288719375) (lf 3288719375)) (lf 16443416725) (lf 1153061709118423230)) (node (node (lf 188435) (lf 126459138850916) (lf 188435) (lf 188435)) (node (lf 12416622745) (lf 7674728328156437577760) (lf 12416622745) (lf 12416622745)) (lf 17248821471) (lf 3293473)) (node (node (lf 2214830101) (lf 8781541966586139164680) (lf 2214830101) (lf 2214830101)) (node (lf 17114325179) (lf 129757271130206) (lf 17114325179) (lf 17114325179)) (lf 136904835899593) (lf 3162463)) (node (node (lf 1008911880453079192) (lf 9445669791436188024844) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120437257) (lf 127556637229126) (lf 44535120437257) (lf 44535120437257)) (lf 16712114405) (lf 136350046027806))) (node (node (node (lf 4764917767) (lf 9298185920734395400222) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176731410598) (lf 129752305074196) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1827035) (lf 141303956119745)) (node (node (lf 117110136316053) (lf 78074452492296) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451705696443) (lf 9445669802431304302624) (lf 137451705696443) (lf 137451705696443)) (lf 15772442787) (lf 3391797)) (node (node (lf 103914386137229) (lf 8781713103371979554824) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744801) (lf 127555160834096) (lf 141300197744801) (lf 141300197744801)) (lf 16040960235) (lf 3244397)) (node (node (lf 15503581351) (lf 8191020979543525720078) (lf 15503581351) (lf 15503581351)) (node (lf 1044945627757707400) (lf 8781650092559614853200) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140754200363192) (lf 105564659515436))) (node (node (node (lf 9740205152083657170948) (lf 7084387488397454164012) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 864788446912544936) (lf 8191246162823429537812) (lf 864788446912544936) (lf 864788446912544936)) (lf 123159933780124) (lf 3260681)) (node (node (lf 14429642899) (lf 107761266884616) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 130853695766576) (lf 35738221912093) (lf 35738221912093)) (lf 1062977070778040516) (lf 3547567)) (node (node (lf 122608365609119) (lf 9445453618654073847820) (lf 122608365609119) (lf 122608365609119)) (node (lf 1459221260487163973) (lf 122058407919676) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 130307833233580) (lf 3424633)) (node (node (lf 1044931881915957384) (lf 129751902421006) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449862223) (lf 9445804944504986124382) (lf 7449862223) (lf 7449862223)) (lf 14020102025499227619388) (lf 109964048269376)))) (node (node (node (node (lf 286739) (lf 7084306412609045069848) (lf 286739) (lf 286739)) (node (lf 59927477723149) (lf 8781541969884674048014) (lf 59927477723149) (lf 59927477723149)) (lf 14698602707) (lf 70927023726687)) (node (node (lf 1215997190170861574) (lf 8412616123096857378880) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515671) (lf 122056528871456) (lf 1515671) (lf 1515671)) (lf 140202699579551) (lf 3522841)) (node (node (lf 828750302635278484) (lf 8781496930589865377800) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592315) (lf 1704016) (lf 4362592315) (lf 4362592315)) (lf 1071983720075411622) (lf 3260753)) (node (node (lf 10625756967207516209176) (lf 7674737324360576057356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 117661167575174) (lf 8707863109667572662340) (lf 117661167575174) (lf 117661167575174)) (lf 2007267) (lf 94568469331996))) (node (node (node (lf 10000343173) (lf 7084360458003596869660) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 7674566191972782178324) (lf 7449600047) (lf 7449600047)) (lf 122609976631495) (lf 70927023841401)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 8781532972581023940640) (lf 16711688377) (lf 16711688377)) (lf 141302345490593) (lf 3457321)) (node (node (lf 4093878293) (lf 8560226073697495678984) (lf 4093878293) (lf 4093878293)) (node (lf 1581121) (lf 130857453863016) (lf 1581121) (lf 1581121)) (lf 1117020816129425608) (lf 3514795)) (node (node (lf 15167963299) (lf 130851279847436) (lf 15167963299) (lf 15167963299)) (node (lf 128106595147973) (lf 8707863110767084290118) (lf 128106595147973) (lf 128106595147973)) (lf 16980549845) (lf 98967321215016))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 8191147083631627206676) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16846151899) (lf 1157564758855778496)) (node (node (lf 7822230218758660702340) (lf 6936642379230459625480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738222026805) (lf 130852622024736) (lf 35738222026805) (lf 35738222026805)) (lf 59930162520133) (lf 3408183)) (node (node (lf 846764701413179532) (lf 7305550241306580729868) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197728433) (lf 8781650074967428808752) (lf 141300197728433) (lf 141300197728433)) (lf 16846282987) (lf 3162479)) (node (node (lf 57727649128457) (lf 7231844330904412749838) (lf 57727649128457) (lf 57727649128457)) (node (lf 876623) (lf 127558247841886) (lf 876623) (lf 876623)) (lf 8523833435) (lf 139649520484396))) (node (node (node (lf 900803497552822404) (lf 9298023798844391161900) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105564995944616) (lf 114359142055956) (lf 105564995944616) (lf 105564995944616)) (lf 1826911) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 122054918258696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570810925) (lf 127555966140476) (lf 68723570810925) (lf 68723570810925)) (lf 1892455) (lf 3260741)) (node (node (lf 999887088878010510) (lf 108861046964236) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125908377215173) (lf 140750105870396) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 3416479)) (node (node (lf 7181033517) (lf 7674638246268285353998) (lf 7181033517) (lf 7181033517)) (lf 53331750412361) (lf 17249050875) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 8707800029585975410702) (lf 130304812884109) (lf 130304812884109)) (lf 64327135043605) (lf 141304358985951)) (node (node (lf 96217938911367) (lf 138551351017536) (lf 96217938911367) (lf 96217938911367)) (node (lf 104465954029718) (lf 140748226822176) (lf 104465954029718) (lf 104465954029718)) (lf 1144037465621446814) (lf 3277083)) (node (node (lf 6107389981) (lf 8560172030501967134728) (lf 6107389981) (lf 6107389981)) (node (lf 4228243487) (lf 130855843250256) (lf 4228243487) (lf 4228243487)) (lf 66527500755017) (lf 3391829)) (node (node (lf 123705863954585) (lf 8707754992490189996044) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 9445804930211334963268) (lf 1646665) (lf 1646665)) (lf 1859795) (lf 98966650126366))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 96766955749396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 118211594469526) (lf 70927023808577)) (node (node (lf 46731190542357) (lf 7674476113383164837896) (lf 46731190542357) (lf 46731190542357)) (node (lf 9150449853405299277976) (lf 8707755003485306273824) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345375905) (lf 3326251)) (node (node (lf 33537319477261) (lf 127552476479496) (lf 33537319477261) (lf 33537319477261)) (node (lf 70922862567473) (lf 107763951239216) (lf 70922862567473) (lf 70922862567473)) (lf 1117020815994978472) (lf 3457381)) (node (node (lf 6912598055) (lf 9445732841830971326476) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 9445804931310846591046) (lf 128106595147913) (lf 128106595147913)) (lf 16443416757) (lf 117659019165736))) (node (node (node (lf 13355901063) (lf 109962437656616) (lf 13355901063) (lf 13355901063)) (node (lf 1369121227842879528) (lf 8560136008302017871892) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 16980336853) (lf 3252619)) (node (node (lf 5838675991) (lf 87970057289736) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 8707908125872637149216) (lf 33539064504365) (lf 33539064504365)) (lf 130307766132963) (lf 3178813)) (node (node (lf 4228128799) (lf 8559928838321111941132) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 8781532987974186729532) (lf 141300197695649) (lf 141300197695649)) (lf 1639370194860933164) (lf 3309935)) (node (node (lf 128104984289447) (lf 96766553096206) (lf 128104984289447) (lf 128104984289447)) (node (lf 1917146) (lf 129757942218856) (lf 1917146) (lf 1917146)) (lf 16980598971) (lf 109963242962996))) (node (node (node (lf 900812294652502148) (lf 8412616113201252728878) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11363716799950966136852) (lf 122055723565076) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 69825364451415) (lf 3162383)) (node (node (lf 31337759285257) (lf 140746616209416) (lf 31337759285257) (lf 31337759285257)) (node (lf 95509714830349899516968988) (lf 114362363281476) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13208364209916567371814) (lf 3211591)) (node (node (lf 18144022470681) (lf 127552744914956) (lf 18144022470681) (lf 18144022470681)) (node (lf 125358554284229) (lf 8560181070686570725444) (lf 125358554284229) (lf 125358554284229)) (lf 13503584176538181550126) (lf 3441023)) (node (node (lf 1342130966965354530) (lf 7305757407988951777294) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 184724396580942) (lf 141304224719085) (lf 1835104)))) (node (node (node (node (lf 1089541) (lf 6862945485923151052828) (lf 1089541) (lf 1089541)) (node (lf 1062952877965025420) (lf 127552879132686) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14295916693) (lf 140204578824415)) (node (node (lf 11678236815) (lf 138551887888456) (lf 11678236815) (lf 11678236815)) (node (lf 8120705081) (lf 103364830920736) (lf 8120705081) (lf 8120705081)) (lf 70925010329633) (lf 3178785)) (node (node (lf 1270064576834289692) (lf 108860778528776) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 12953575583) (lf 1933420) (lf 12953575583) (lf 12953575583)) (lf 13282128667113555558440) (lf 3408215)) (node (node (lf 864779649745649816) (lf 8191291194421656813580) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 57729796874311) (lf 8707800060372300988486) (lf 57729796874311) (lf 57729796874311)) (lf 8389566517) (lf 123155906297886))) (node (node (node (lf 4764803079) (lf 7379535385880762466334) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221903) (lf 114359142055956) (lf 131403519221903) (lf 131403519221903)) (lf 8255168603) (lf 14167680482238421270592)) (node (node (lf 83418980840616371454885892) (lf 78074452492296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8254890043) (lf 8191291205416773091360) (lf 8254890043) (lf 8254890043)) (lf 15772459235) (lf 3244337)) (node (node (lf 10805813397) (lf 8707863076682223829000) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268019740704) (lf 108863462883376) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7449960547) (lf 3506535)) (node (node (lf 15503532199) (lf 7231790287708884205582) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 130855843250256) (lf 128107132035209) (lf 128107132035209)) (lf 140754200461544) (lf 138549740404776))) (node (node (node (lf 9740061028098481635332) (lf 6862999537914772619308) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524526761) (lf 8781532965983954173972) (lf 97318524526761) (lf 97318524526761)) (lf 15101239453) (lf 3383707)) (node (node (lf 10671562903) (lf 87970057289736) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860077) (lf 114361021104176) (lf 68723570860077) (lf 68723570860077)) (lf 130307766132933) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 87970325725196) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445602264933595480224) (lf 8707755018878469062716) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 130307900350637) (lf 3391859)) (node (node (lf 128104984289417) (lf 114358739402766) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465167) (lf 140753327095916) (lf 5436465167) (lf 5436465167)) (lf 16846250171) (lf 109963645616186))) (node (node (node (lf 147337511141389) (lf 9297996781644673400884) (lf 147337511141389) (lf 147337511141389)) (node (lf 134153036562613) (lf 140747421515796) (lf 134153036562613) (lf 134153036562613)) (lf 105785658228184424664186958) (lf 3293455)) (node (node (lf 10330428900450345582600) (lf 8560081958509419560968) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139101174472861) (lf 130855037943876) (lf 139101174472861) (lf 139101174472861)) (lf 131407277777095) (lf 3195211)) (node (node (lf 53328528793625) (lf 7305703363693911605260) (lf 53328528793625) (lf 53328528793625)) (node (lf 125358554259588) (lf 8707800059272789360708) (lf 125358554259588) (lf 125358554259588)) (lf 131407344877742) (lf 92369177608216)) (node (node (lf 3288702989) (lf 7305793436785970806798) (lf 3288702989) (lf 3288702989)) (lf 1712328) (lf 141304224653501) (lf 1867876))))) (node (node (node (node (node (lf 286725) (lf 139654620758136) (lf 286725) (lf 286725)) (node (lf 33538393350157) (lf 7674737325460087685134) (lf 33538393350157) (lf 33538393350157)) (lf 14430150867) (lf 16980484285)) (node (node (lf 11543879812) (lf 9298023806540972556346) (lf 11543879812) (lf 11543879812)) (node (lf 1396149973103722518) (lf 107762877497376) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123710025162911) (lf 3277077)) (node (node (lf 101715094446217) (lf 8191201120230085984264) (lf 101715094446217) (lf 101715094446217)) (node (lf 9298023808194401632412) (lf 129755660517446) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1071984270166999206) (lf 3178833)) (node (node (lf 10625756950164884652056) (lf 8560136003903971360780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12027736546106405347334) (lf 129755526299716) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 811091) (lf 1245208))) (node (node (node (lf 4630618117) (lf 7084324429206577840156) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 87970862596116) (lf 7449485359) (lf 7449485359)) (lf 1098995421161226388) (lf 1153061708313116862)) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 107762877497376) (lf 16711622837) (lf 16711622837)) (lf 15101321377) (lf 3326241)) (node (node (lf 2214830093) (lf 9445624753240890982408) (lf 2214830093) (lf 2214830093)) (node (lf 12819226783) (lf 130856782774366) (lf 12819226783) (lf 12819226783)) (lf 136904835899561) (lf 3211615)) (node (node (lf 1008911880453062808) (lf 122055186694156) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 57729259970569) (lf 129755660517446) (lf 57729259970569) (lf 57729259970569)) (lf 16712114389) (lf 138549069316126))) (node (node (node (lf 9597689991) (lf 6862963506918730334248) (lf 9597689991) (lf 9597689991)) (node (lf 1071953480082833550) (lf 130851816718356) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1794259) (lf 1157564759124410592)) (node (node (lf 6641530511650192507012) (lf 8190993954647226564616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16778756283) (lf 122056528871456) (lf 16778756283) (lf 16778756283)) (lf 1053968771944571042) (lf 3506485)) (node (node (lf 10537312397) (lf 9445795890026731372552) (lf 10537312397) (lf 10537312397)) (node (lf 106115557171377) (lf 129754184122416) (lf 106115557171377) (lf 106115557171377)) (lf 15906726115) (lf 3260781)) (node (node (lf 1384489) (lf 8781316789903305113614) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 9445732879214366670928) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8523849851) (lf 1409068))) (node (node (node (lf 110512261111941) (lf 102266124582956) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318457409704) (lf 8707754996888236507156) (lf 97318457409704) (lf 97318457409704)) (lf 138553499271324) (lf 3326217)) (node (node (lf 10671546503) (lf 108860778528776) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 107764756545596) (lf 68723839311917) (lf 68723839311917)) (lf 1099005867797004484) (lf 3178821)) (node (node (lf 122606218043535) (lf 96766418878476) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463588810756) (lf 127555966140476) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 138554371817644) (lf 3449251)) (node (node (lf 1044936279962468488) (lf 130851414065166) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6375989263) (lf 14020102025499227553852) (lf 123158187999296)))) (node (node (node (node (lf 1161947396767268868) (lf 92369177608216) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 103915728511117) (lf 9445624756539425865742) (lf 103915728511117) (lf 103915728511117)) (lf 14430134419) (lf 14093889002893577273406)) (node (node (lf 1216014782356905990) (lf 109964048269376) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564839) (lf 127554087092256) (lf 1564839) (lf 1564839)) (lf 1144037465621479638) (lf 3162395)) (node (node (lf 828746454143238280) (lf 7305793433487435923464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 122059750096976) (lf 4362592303) (lf 4362592303)) (lf 1908841) (lf 3293521)) (node (node (lf 88521357631641) (lf 108861046964236) (lf 88521357631641) (lf 88521357631641)) (node (lf 126457260597382) (lf 8781650085962545086532) (lf 126457260597382) (lf 126457260597382)) (lf 2007251) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 87970862596116) (lf 7449468943) (lf 7449468943)) (lf 122609976533143) (lf 70927023841377)) (node (node (lf 15944596496403) (lf 139654889193596) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416524441) (lf 7674737335355692335136) (lf 12416524441) (lf 12416524441)) (lf 17248821457) (lf 3162411)) (node (node (lf 4093878285) (lf 8707800026287440527368) (lf 4093878285) (lf 4093878285)) (node (lf 35738356260913) (lf 140753327095916) (lf 35738356260913) (lf 35738356260913)) (lf 1117020816129425576) (lf 3539297)) (node (node (lf 3154452519) (lf 140746884644876) (lf 3154452519) (lf 3154452519)) (node (lf 110514274869385) (lf 8781650087062056714310) (lf 110514274869385) (lf 110514274869385)) (lf 16980549813) (lf 102265856147496))) (node (node (node (lf 10134610055) (lf 7084387486198430908456) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 8707655917696434176020) (lf 1450033) (lf 1450033)) (lf 15101288661) (lf 1157563659344150720)) (node (node (lf 7822230220957683957892) (lf 81372987424776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026797) (lf 140748226822176) (lf 35738222026797) (lf 35738222026797)) (lf 59930430971973) (lf 3424567)) (node (node (lf 1302559) (lf 7674485122781442850828) (lf 1302559) (lf 1302559)) (node (lf 141300197728417) (lf 7305793462074738245692) (lf 141300197728417) (lf 141300197728417)) (lf 1126030764565946594) (lf 3211631)) (node (node (lf 10920940896786848227366) (lf 7305631307199385174030) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876635) (lf 129757271130206) (lf 876635) (lf 876635)) (lf 17114833147) (lf 1425454))) (node (node (node (lf 900812293645844612) (lf 123156845821996) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 8191291198819703324692) (lf 1482805) (lf 1482805)) (lf 69825498701915) (lf 3260685)) (node (node (lf 1253401) (lf 127552476479496) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 129754989428796) (lf 68723570745373) (lf 68723570745373)) (lf 61029942616135) (lf 3293509)) (node (node (lf 999903581619609750) (lf 114358605185036) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111478853765) (lf 7674737355146901635140) (lf 117111478853765) (lf 117111478853765)) (lf 13503584176538450182222) (lf 3539325)) (node (node (lf 1342104577880981538) (lf 96766553096206) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1513262256791076936) (lf 141304224768189) (lf 139650862661696)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (node (lf 103365905588364) (lf 8781587005880947834894) (lf 103365905588364) (lf 103365905588364)) (lf 1531287650685304852) (lf 141304358887647)) (node (node (lf 95668115988614) (lf 139650862661696) (lf 95668115988614) (lf 95668115988614)) (node (lf 1515577) (lf 7674638256163890004000) (lf 1515577) (lf 1515577)) (lf 1843297) (lf 3293467)) (node (node (lf 6107389983) (lf 8707745983091911983112) (lf 6107389983) (lf 6107389983)) (node (lf 8523341855) (lf 140751448047696) (lf 8523341855) (lf 8523341855)) (lf 66527500754985) (lf 3473749)) (node (node (lf 123708011454623) (lf 8781541968785162420236) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 114362497499206) (lf 44535120453701) (lf 44535120453701)) (lf 137455329886418) (lf 102265185058846))) (node (node (node (lf 882786900221427845) (lf 109961632350236) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 97318524477583) (lf 103364025614356) (lf 97318524477583) (lf 97318524477583)) (lf 122060220711062) (lf 70927023611969)) (node (node (lf 46732801155093) (lf 76974940848136) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228358203) (lf 8781541979780278698016) (lf 4228358203) (lf 4228358203)) (lf 1153045214564843680) (lf 3440943)) (node (node (lf 33537050976269) (lf 129751499767816) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862567457) (lf 8191237171017337569328) (lf 70922862567457) (lf 70922862567457)) (lf 1925227) (lf 3359079)) (node (node (lf 11342766243) (lf 9445777877827245113356) (lf 11342766243) (lf 11342766243)) (node (lf 128107132035269) (lf 122059750096976) (lf 128107132035269) (lf 128107132035269)) (lf 1693423836756607032) (lf 125355600674856))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430828) (lf 107762072190996) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 14698586269) (lf 3318163)) (node (node (lf 2080563219) (lf 6936696422425988169736) (lf 2080563219) (lf 2080563219)) (node (lf 33539064504349) (lf 9445804910420125663264) (lf 33539064504349) (lf 33539064504349)) (lf 128108474425541) (lf 3195197)) (node (node (lf 6375612447) (lf 8781289767206029213708) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 7674737350748855124028) (lf 141300197630113) (lf 141300197630113)) (lf 1639378441399517228) (lf 3342703)) (node (node (lf 128104447402121) (lf 103363622961166) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 130857453863016) (lf 5436465223) (lf 5436465223)) (lf 17114816747) (lf 1474612))) (node (node (node (lf 1155085) (lf 139649654702126) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 127553281785876) (lf 103916265447573) (lf 103916265447573)) (lf 52232909938719) (lf 3211535)) (node (node (lf 31338296188937) (lf 7231916385199915925512) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399599773) (lf 1605700) (lf 103916399599773) (lf 103916399599773)) (lf 13208337187768711561254) (lf 3227975)) (node (node (lf 35736342749213) (lf 129751768203276) (lf 35736342749213) (lf 35736342749213)) (node (lf 116561655931012) (lf 8781541999571487998020) (lf 116561655931012) (lf 116561655931012)) (lf 131407411994799) (lf 3211649)) (node (node (lf 1342130966965370914) (lf 103363622961166) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 184724396580936) (lf 17249050869) (lf 136354475212896)))) (node (node (node (node (lf 872488965) (lf 7084306414808068325404) (lf 872488965) (lf 872488965)) (node (lf 129754989961356) (lf 129751902421006) (lf 129754989961356) (lf 129754989961356)) (lf 117112149942421) (lf 140203773386943)) (node (node (lf 95668115988614) (lf 139651399532616) (lf 95668115988614) (lf 95668115988614)) (node (lf 3825541145) (lf 8560136014899087638560) (lf 3825541145) (lf 3825541145)) (lf 70925010214945) (lf 3211553)) (node (node (lf 1270064576834273298) (lf 8191246156226359771144) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 17114341567) (lf 1949806) (lf 17114341567) (lf 17114341567)) (lf 128108608659657) (lf 3424599)) (node (node (lf 1008894837821505688) (lf 8560226075896518934540) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535120453641) (lf 8781587036667273412678) (lf 44535120453641) (lf 44535120453641)) (lf 7852564565) (lf 125354929586206))) (node (node (node (lf 1543626759) (lf 8412553054010376405022) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 1212436) (lf 131403384938639) (lf 131403384938639)) (lf 778331) (lf 141304359002337)) (node (node (lf 86321931657363) (lf 6493893499862860808200) (lf 86321931657363) (lf 86321931657363)) (node (lf 12752224443) (lf 8560226086891635212320) (lf 12752224443) (lf 12752224443)) (lf 15369789603) (lf 3260721)) (node (node (lf 103914654638221) (lf 8781650052977196253192) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 114361021104176) (lf 106115691421873) (lf 106115691421873)) (lf 8255299691) (lf 3309929)) (node (node (lf 11745419427) (lf 7305577264003856629774) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747652) (lf 140751448047696) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1153058410180968632) (lf 139649252048936))) (node (node (node (lf 9740205143286557491204) (lf 7084360466799689891884) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751783085) (lf 9445615752638705991700) (lf 106114751783085) (lf 106114751783085)) (lf 16980385949) (lf 3178761)) (node (node (lf 10268893319) (lf 8707583853505326350344) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977645) (lf 1441840) (lf 35738221977645) (lf 35738221977645)) (lf 134705812644037) (lf 3408193)) (node (node (lf 88521357582479) (lf 7305631306099873546252) (lf 88521357582479) (lf 88521357582479)) (node (lf 9445602264933327044768) (lf 8781541995173441486908) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127639725) (lf 3473779)) (node (node (lf 128105521160329) (lf 1163278) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 140753461313646) (lf 6375989319) (lf 6375989319)) (lf 16846119099) (lf 125356808634426))) (node (node (node (lf 1206988891270258692) (lf 9298023803242437673012) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1098981675520925844) (lf 8781650059574266019860) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 105784551419033653416149022) (lf 3326223)) (node (node (lf 84122774184073) (lf 8707655911099364409352) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996946589) (lf 140750642741316) (lf 103915996946589) (lf 103915996946589)) (lf 131407277777063) (lf 3244363)) (node (node (lf 53330676293663) (lf 96766418878476) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 8781587035567761784900) (lf 1630279) (lf 1630279)) (lf 139654017663150) (lf 98966247473176)) (node (node (lf 7315267629) (lf 107761669537806) (lf 7315267629) (lf 7315267629)) (lf 1835217) (lf 17249050813) (lf 1884262))))) (node (node (node (node (node (lf 155655) (lf 139654889193596) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 108861181181966) (lf 59927477755949) (lf 59927477755949)) (lf 14698586323) (lf 9445872513900345131196)) (node (node (lf 11544002701) (lf 109963645616186) (lf 11544002701) (lf 11544002701)) (node (lf 1564857) (lf 114359947362336) (lf 1564857) (lf 1564857)) (lf 140202833862815) (lf 3375385)) (node (node (lf 101715631349897) (lf 8560136001704948105224) (lf 101715631349897) (lf 101715631349897)) (node (lf 9298010295745849426076) (lf 130855172161606) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1044962122311188646) (lf 3211601)) (node (node (lf 10625756967207516225564) (lf 107761535320076) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 127008023044231) (lf 130855037943876) (lf 127008023044231) (lf 127008023044231)) (lf 1666398940121808978) (lf 138548666662936))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 6936696429023057936404) (lf 61026184060967) (lf 61026184060967)) (lf 1761367) (lf 1148555359906676926)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 8191237162221244547104) (lf 12953526441) (lf 12953526441)) (lf 141302345490641) (lf 3375401)) (node (node (lf 4093911069) (lf 114358336749576) (lf 4093911069) (lf 4093911069)) (node (lf 17114325167) (lf 140752387571806) (lf 17114325167) (lf 17114325167)) (lf 128108474212521) (lf 3318163)) (node (node (lf 319523) (lf 127552744914956) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 130855172161606) (lf 57729796874249) (lf 57729796874249)) (lf 16712114357) (lf 94569274638376))) (node (node (node (lf 10134560903) (lf 94569274638376) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410574) (lf 7231916391796985692180) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 2056411) (lf 9482770506747171569856)) (node (node (lf 7822122132367603810436) (lf 8707502788712033533960) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16778772667) (lf 127554087092256) (lf 16778772667) (lf 16778772667)) (lf 1876069) (lf 3522869)) (node (node (lf 12684861589) (lf 5460875833932270125068) (lf 12684861589) (lf 12684861589)) (node (lf 106115557171361) (lf 130853695766576) (lf 106115557171361) (lf 106115557171361)) (lf 16846266603) (lf 3309933)) (node (node (lf 26940786663433) (lf 87970459942926) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249731208) (lf 8781713142954398154832) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8389615707) (lf 136350985551916))) (node (node (node (lf 110512261243017) (lf 9297996777246626889772) (lf 110512261243017) (lf 110512261243017)) (node (lf 105564995961004) (lf 8781541973183208931348) (lf 105564995961004) (lf 105564995961004)) (lf 138553096568988) (lf 3178765)) (node (node (lf 14429708439) (lf 114358336749576) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311901) (lf 108864268189756) (lf 68723839311901) (lf 68723839311901)) (lf 1099008066820260036) (lf 3195205)) (node (node (lf 122608365592719) (lf 103363488743436) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459221259681832964) (lf 129754989428796) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 1135037413930598572) (lf 3187075)) (node (node (lf 1044936280432255112) (lf 140747018862606) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 7449731087) (lf 14020102025498824900668) (lf 1572928)))) (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 114358739402766) (lf 130304812916909) (lf 130304812916909)) (lf 981902380739747986) (lf 14093884496544365527102)) (node (node (lf 1216014783430647814) (lf 123158187999296) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564823) (lf 129753110380576) (lf 1564823) (lf 1564823)) (lf 1008928926708973726) (lf 3195163)) (node (node (lf 828750302635278472) (lf 107761266884616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592287) (lf 127557308317776) (lf 4362592287) (lf 4362592287)) (lf 66527500755045) (lf 3342673)) (node (node (lf 123705863954589) (lf 8191246158425383026700) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035945575462789254) (lf 8781713136357328388164) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2056419) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 7084387479601361141788) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 8560009907512451268628) (lf 61026049777679) (lf 61026049777679)) (lf 122060220809414) (lf 70927023841345)) (node (node (lf 46730922074131) (lf 5460866824533992112136) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622825) (lf 108862389141536) (lf 16711622825) (lf 16711622825)) (lf 15101206689) (lf 3195179)) (node (node (lf 18143888187405) (lf 9445669789237164769288) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222010417) (lf 140753461313646) (lf 35738222010417) (lf 35738222010417)) (lf 1049465172316979368) (lf 3375461)) (node (node (lf 6912548903) (lf 8560289126291302236172) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035271) (lf 9445732873716808532038) (lf 128107132035271) (lf 128107132035271)) (lf 16443547861) (lf 105564391079976))) (node (node (node (lf 11208351879) (lf 7379535391378320605224) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365801) (lf 7305757411287486660628) (lf 26941189365801) (lf 26941189365801)) (lf 16980386011) (lf 3162371)) (node (node (lf 7822230220957885309060) (lf 8191020976244990836744) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026781) (lf 8781650066171335786528) (lf 35738222026781) (lf 35738222026781)) (lf 64328745918533) (lf 3473719)) (node (node (lf 2214846487) (lf 78074720927756) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 107764756545596) (lf 106115288670369) (lf 106115288670369)) (lf 1941613) (lf 3244399)) (node (node (lf 10920940896786378440712) (lf 7674566188674247294990) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 181426532859982) (lf 130856782774366) (lf 181426532859982) (lf 181426532859982)) (lf 16980599019) (lf 102266661453876))) (node (node (node (lf 7379454317793297612932) (lf 139649520484396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538930286613) (lf 8707800032884510294036) (lf 33538930286613) (lf 33538930286613)) (lf 69825498701911) (lf 3293453)) (node (node (lf 18143619768329) (lf 129751499767816) (lf 18143619768329) (lf 18143619768329)) (node (lf 95507501207548606221221916) (lf 130854501072956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 61029808365639) (lf 3342661)) (node (node (lf 999903581619609742) (lf 1146892) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907571875973) (lf 108864805060676) (lf 125907571875973) (lf 125907571875973)) (lf 13503516619794991923246) (lf 3359103)) (node (node (lf 1342130966160048162) (lf 8707655914397899292686) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1513262256791076936) (lf 16980599021) (lf 1638472)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (node (lf 129754989985965) (lf 9445669792535699652622) (lf 129754989985965) (lf 129754989985965)) (lf 12544308434414017740820) (lf 141304358887615)) (node (node (lf 10604372102) (lf 9150611991234194735176) (lf 10604372102) (lf 10604372102)) (node (lf 3825639449) (lf 96767761055776) (lf 3825639449) (lf 3825639449)) (lf 70925010329681) (lf 3326235)) (node (node (lf 1270046982769180690) (lf 8781532959386884407304) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 12953575611) (lf 1818718) (lf 12953575611) (lf 12953575611)) (lf 66527500738601) (lf 3490133)) (node (node (lf 123708011454621) (lf 9445624755439914237964) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 8191291226307494019142) (lf 57729259987013) (lf 57729259987013)) (lf 8121131061) (lf 105563719991326))) (node (node (node (lf 1105927) (lf 139648446742556) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 107762072190996) (lf 105015240155279) (lf 105015240155279)) (lf 1794139) (lf 70926889590849)) (node (node (lf 83417800140907063963435012) (lf 8190984947447971807240) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228358203) (lf 9445624766435030515744) (lf 4228358203) (lf 4228358203)) (lf 6913040483) (lf 3178801)) (node (node (lf 88521223348365) (lf 130851011411976) (lf 88521223348365) (lf 88521223348365)) (node (lf 70922862469153) (lf 8707746005082144538672) (lf 70922862469153) (lf 70922862469153)) (lf 7449976939) (lf 3408231)) (node (node (lf 11745435815) (lf 9445804899425009385484) (lf 11745435815) (lf 11745435815)) (node (lf 114912455598217) (lf 127557308317776) (lf 114912455598217) (lf 114912455598217)) (lf 141303956283625) (lf 1376296))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430824) (lf 8191237155624174780436) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 16980336797) (lf 3326211)) (node (node (lf 5838725143) (lf 7305631303900850290696) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 107763951239216) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681093) (lf 3277117)) (node (node (lf 52229017165839) (lf 81373255860236) (lf 52229017165839) (lf 52229017165839)) (node (lf 9445602264933595545776) (lf 108864268189756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13429788191944845590572) (lf 3482023)) (node (node (lf 101716705222793) (lf 107761669537806) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 140753058660456) (lf 6376005711) (lf 6376005711)) (lf 17114816731) (lf 138550545711156))) (node (node (node (lf 147336437276676) (lf 7084387492795500675124) (lf 147336437276676) (lf 147336437276676)) (node (lf 134702859493557) (lf 129752305074196) (lf 134702859493557) (lf 134702859493557)) (lf 69825364451359) (lf 3244303)) (node (node (lf 10330320810210796666888) (lf 96766150443016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139100906021037) (lf 122058944790596) (lf 139100906021037) (lf 139100906021037)) (lf 131407277777123) (lf 3342663)) (node (node (lf 53328528793629) (lf 130851279847436) (lf 53328528793629) (lf 53328528793629)) (node (lf 125357748953220) (lf 9445624786226239815748) (lf 125357748953220) (lf 125357748953220)) (lf 140203773485231) (lf 3309953)) (node (node (lf 1417261) (lf 8560136005003482988558) (lf 1417261) (lf 1417261)) (lf 15034097864) (lf 141304224719037) (lf 138553498501216)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877965025420) (lf 130851414065166) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16443416773) (lf 1153061709118554334)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 8781496943784004911136) (lf 12953526453) (lf 12953526453)) (lf 1585337444088922144) (lf 3244321)) (node (node (lf 1270064576834289682) (lf 8560181037701221892104) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 12819325103) (lf 2097280) (lf 12819325103) (lf 12819325103)) (lf 128108608659625) (lf 3473751)) (node (node (lf 8265006124671624773784) (lf 8707800028486463782924) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 57729259986953) (lf 9445669823322025230406) (lf 57729259986953) (lf 57729259986953)) (lf 7852433461) (lf 126454441230366))) (node (node (node (lf 2617368583) (lf 8265006123018195828766) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 122055723565076) (lf 131404458745999) (lf 131404458745999)) (lf 745555) (lf 141304224751841)) (node (node (lf 117108525670547) (lf 6936615357632695353352) (lf 117108525670547) (lf 117108525670547)) (node (lf 137451705696443) (lf 8707800039481580060704) (lf 137451705696443) (lf 137451705696443)) (lf 15772475619) (lf 3309873)) (node (node (lf 10805813389) (lf 9445732839631948070920) (lf 10805813389) (lf 10805813389)) (node (lf 106115691323553) (lf 8191291214212866113584) (lf 106115691323553) (lf 106115691323553)) (lf 909419) (lf 3178861)) (node (node (lf 15503515811) (lf 7674512145478718750734) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 8560289163674697580624) (lf 936859236700815496) (lf 936859236700815496)) (lf 140754200461496) (lf 98967589650476))) (node (node (node (lf 9740205152082650513412) (lf 98967589650476) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 106114751783081) (lf 7674737328758622568468) (lf 106114751783081) (lf 106114751783081)) (lf 16980287645) (lf 3211529)) (node (node (lf 14429659287) (lf 96766150443016) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 122057602613296) (lf 35738221977629) (lf 35738221977629)) (lf 134706081079493) (lf 3440961)) (node (node (lf 105014166282383) (lf 7674566187574735667212) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602263833815416992) (lf 9445624781828193304636) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139104127590573) (lf 3506547)) (node (node (lf 828759099802173576) (lf 122055320911886) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731143) (lf 9445777922907221852254) (lf 7449731143) (lf 7449731143)) (lf 2072701) (lf 1523770))) (node (node (node (lf 95118293049477) (lf 8412616116499787612212) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152768102548) (lf 9445732846229017837588) (lf 134152768102548) (lf 134152768102548)) (lf 105785658228184424664121374) (lf 3178773)) (node (node (lf 88520954929289) (lf 7231970428395444469768) (lf 88520954929289) (lf 88520954929289)) (node (lf 139100905971869) (lf 114362497499206) (lf 139100905971869) (lf 139100905971869)) (lf 128108608413863) (lf 3260747)) (node (node (lf 53328528777241) (lf 8191147079233580695564) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 9445669822222513602628) (lf 56630687899719) (lf 56630687899719)) (lf 139654017630382) (lf 102264782405656)) (node (node (lf 4094009357) (lf 8191237152325639897102) (lf 4094009357) (lf 4094009357)) (lf 15034097864) (lf 16980549869) (lf 2031736))))))
set_option maxRecDepth 524288 in
private def p26727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae408d812b18aa298a02ccced029a33cc1eb83cb01462d645ad8a9902ca155439f87410ece1da4346869d00b22404307898100520bcc09080828c1f0f240928c8280b30f2c2aa87410ed21c1c35c869d0e7e1d9c34683d916ba0f5c5ac8ce713020bcc0918a4f04da2d7c24e833700b10bce1ec8b5d07ae2d641e481190142293c1368b5f093a0cdc0c3426d8c2a110c0a284a308c6342424640a3997633b40a68cf305e609b45578127014501660c4825900b20fd215dc7510d41028e1e583c901460ade35e855481470cc41eb83d907922ec424e81870d3a1a8c3b487270d1e1afc3bb811b0232095412c863b056e0aec05181ad0392183c68186cc85e733cc676814d05e6049c4904d138d720952490c3310796332c2aa8921008a0264674c22119fe095435687670d6d332e1e486bd99961cfa179ccf319b6235c39f80450ece1ab467f8098858704b4641426d99da33a4679814d1a0e18540b383cb0792344c2aa8cdb0662049c16186b90d7a1da43a8868f0daa1a8408c82f30306027c050826d01da29940a2802f01890b0e12a82210afa152c1618d1585721f7a689c6150886128c246873f0e8a1d9c3a886d71a1634461988d0f824e343615c82f08d9b1b341424d0b8d1a110c0b2814d07920ae408f811b0142048451484631a13106c2194ce999e633a2683c3d9174d341602684329a071d943b94d0199ba33d6007809699db32ec1ec8cf319da2ea467a8615160d33fe1e5822119fb0ae40f84cfb8886124267cc91d124633dc4924ab187ae0f6455b8ab1156a33de30a8cf58886128c2484cf383f207f45ad4ced87b633b45034cf187b6281a677c5ab0c0d33b61e58ba50aaa1d043b486b90136088412a833316ad33ae096807a99d32e944c68ce7803a3342672c045012d338e099807a99c315545d24cdf88ba1faa66cc3cb175633645ac4cdd827e020a66dc3cb15662a6466cc2070aa9335e00e807899ab0fd412c8cd3996a1c32668c3cb19891a6624a84648d27007402f415b8ea21a4a06ac11b023a035434c815a999f01ec666c66719971d9c3468cc98572046a2fbc615092117b62f685f70b29331e02583ad0719320e39f87470ece1c9c346866f1905331665f8078998715545f7807a99830d0c1a98292997f2fbc2aa4cbd994a027265dc3d7174132e61ec8bce987b00740e58c3c996f13ec1d5838c996b1c9c35f4cb382c2123a63cc02518f132c61ca8ba8995f2fb41c64cad83ba04140374cab806610841ba4ca9804604bc03b4ca780da01ac156810a994b05740af8292994706bc5f24ca18e4e1d1a64fc3d1091d327607184308ce719cc3b3865c9937129423247038e060f3a64cc6e70e0d325e0128c9580f20fbc649c6710db61c3a190c3210579324603c8c8f8cd6017c330c7610cc1323633a8c8b8ed21d02361c203168909ce36182728ee30ac460a476f8ee21dba644c2af0b79321e21e8159023132160508118990701dc0018118990319d4373c7690dcd31fe62c836698fb046463dcbf50ccd31e6639807698ef039c63ac405086531ce1b28c718ce21b6c3774c6f8dea1d8433b46e18dc21b8c3b64c6d816a09ca628c2af18d91b26193857a8d8f073414286c90d4d1a661428c510d31196632c86c68ec7173430f47598ed61c4a355c7570d5505be3b2876282d705ac147816e8e3f1c7c39cc7570e711a263b586888cb7196c3ac85868dbb12e428346c38dba1dac36147358ee21cd2343c0f9050a1b243434c09981218f2636c5a10b7931ae2d8827e98d30e544714c678e6a1dc435347198ee21c62123c5cd0c410916122828d048d319609d81a4909b0d9405c86eb10931d44342481d903a212416a884c98c7174c16244e981be101421844e38b46312a1afc1bf09821412088c4e30b1613a2084c111051604221adc35f050e0d6a455c2af115316942e04891912222a431788aa98c304fc62fc031010504de09b8c5d805e020a62dc10f02c60a4a39ec35106820a4a32ac6550e7931663a18c578ec21ba21abc28d06ad315601781450105314e15585c28d6b00c41bb423384660a1435a8c518eca1b32627c0310109313606f810e83cf06ec28441e383c60a240f34c4b855e1702624c2b10b85311e15885c0988b070c621c4b90a0931062d185ba987f10c42c88622987b01e461dc253187319a43b486b8986f025c04c806d00d6039c19282ad17d930661cf8c18986b1d9c3564c338242119a618c4cd00420d9a617c4cd0aa530b60788a7a98570544614c04107c20232613c6550d6130962a183d298470d9c329c6530dd130862ff8594983f150c2b146af8ed21aba60ec041183708a40474bf197e21aba60cc03b00bd305e29f822503dd30562d085be9827076c0364c11855e077a607c06d00d6303615681e0981710a4604c5870e361dac3ad46538ca619ac03c46f18ece1bc2603c5390aa51b263b886c8980b0e645d44c03899a2f5a600c041011d2ffe012807881830ca42e680c097fb0f2c0f74bfb8cce2fe63b3867297ef03fc1494bf58ece1a325f9c68f17e31da433a4bef8e8e1c9c337463d880210a2060c4870c7a188a05ec0bd018200625f6c1bb05252fae19185d90581043615680df0866043402580670719229e0e1850a90b3229c288885897d306ec28241d383b2074c1494be780a60e425f2c4b709e5) (q (ReplayFast.packedGroup 6 0x338c4d0484d804e03c41cc884c9563177c02c83df07c20f741ea8b55142228542218ab096ab01642ef83df07aa2d545afc3dd07aa2ed25aac69f1775198e3a88662956f00942668c22956b036c6534ab38e821da4383469f99ee059434f405980b22d5a340c65f00c71da4340406180c600040304a69876a0fda533cc2f099a31fa02cc0591749282650484608147107c20c868480b3028c02c85e114ce12b45d44a6787fa028a504c41f140b106435d46838ec21a0a4dec0a10239264e34687670dc91c763b2871c92bb06dc1214925891e025c2028d0490d312841fe40a381462e5236ac1830d371a343b3869a89fb33dc30a895c8147028c12689cd09f91a962218c9a89fb13f465d469d808a00a4036460f83161c3c2fbc6db0d4913f61ec83db00b2177c22184fd1412282c2f08b5489fb0f6467980a300b2177c1e484fd029a05942fb85e11566127409380bb0d3a1da43478cc88bef110c307869f156e0cc409385f714d2051423386bd8846106c35dc68507a517de5ad868d0ece1adc34d82590306071407680f10bee249234fc443094618542308c7509191a162a585490b29183e2218bb3156a128c198812708ca05145338b5b0d1a1d9c35b869b04b2060c0e280ed01e2248c2fbc045005201a227ec0590bbe028c67984fd0bc22e9227ec4fd19ee2adc1988ce889fb0f641eb8ce519f2110c5d98ab509460cc42328461024205142088a6701e2028400f80b90d061a143b087510d761a7c3318255031608841f5809d006e017205dc331030d028e30780590d7a17dc3898cbb1736262c5cb83e5140a17845cf84b10bbe0f2c05d83d109fa2db40968ceb0cde199c33487270ece1da43a386bf0d621a3432f855316be131c051814d16b6297c09d842108d1028e2588ce5013a24640078037009e013400e837b06ee330422a83930146067a05dc5df0792119423081210276104405d45f78c1e177c1e48443094a11942308121027610442fb898b017702ec52f45f78886183c1ed83d910d228244a58a0b137a178403d8a0d0cce17dc3b3814d0da921a61ec860f079221a42f0899314ca02ee03d80230142199c33587670ec21a3434180ba90d30584672844308d60f244348cf900f60074333866b0ece1d84346868319b633dc65e8a6899b70f245338cbd814202ee08e82d7017513f62f08b9f004a177c1e580790cde1c9c3a386bf0d6230bc5cc8b5f0afa15ec30b84fd18ee0a2c0268cbc98ef330414985b90c992d7e1e5822104aa0b440f84869932e17dc4ca46bd90d22e545d283db07b2110c02c85df0bc21af45058b55941a128c558ccf70c2a11844aecc7709191af635e83d90886183c02c85df12ba2d541988ce30cde19a439387690d7e1a7412a8221013605340c3849507d61a64230814b082210845584b558886265c4ca84a319ee1854232846102ca1234684814a956331e45b7495d87b2110c558895d156e2ad467584a30c2a199c24687671a1521a665d8b948e271a245ce83e3172d1a261ec83d7175911e634487128437086c434405980b22d5a15bc4af07f1016615b8a0707ca2e8423c8059155b12a41fe49cd827e332a02cc059172917de25585f68ba71874248447983f211e409389cc857f174c15f4a4f8052020a23cc1f9139a0adc23c8223140d11e61988478939b0adc02c8aad139a336c3a087690d72345455b83330446095236ac68d16b51ab63b486d488f30ae423c82f10d5a1d9c36946a387921cfc3a387670e4e1a343378119000601f223cc3cb19f90ade5ab86a3049a340c02c86a319c211e41e58a4f029a0adc09b8b550aaa29945ad868d0ece1adc5af890117612d5623c86a300b23384527814d056e04dc3a087690d722d545afc33304aa088404c800f19b92d5639f87670d1a2d545adc3c919092d564808a68856f0f2c1e482b71735293e3518d0108f1240625983fc8d4711e402c86a316b626045aa820919ce3344480801b004a008c0228b4d149e0edc550c10100d51dd625783fc8d47183c126867184361f1223cc059049a0f2c351867115422d645ad8a9916aa33cc2aa87410ed21a743ba8d031a2a2d7c19b849b0c7611e40c34aa18ce209345508d038242332e10b8086954319c402c8aa11a0605345ca833119c20f2c1e48ccb0aaa235c0c3869d0ed21a3c08c80a118aa2992681caa106623384674cce901352a866708cdb0e7e1d9c34686ad154205346814d15895a0ff2681c3c919912a8667f809a91af12541fe4671879619c45ad89810412339c66885551202001439f80450ece0264356822103dd19c602c860f0ce2235c099898c91af2ab4559895d026a339c6688a2911ae00945508cd9876e32aa641c04501311a8e3518c830242336454c8c5d0246293a66ccc8302421a8c62e8127025628a2641cae71906059c66c4ced87260fe266cc2bd1a29320e6708c8306623362670c2071609336604d822104aa1ae43b486d51a19320e02c8aad1566336c103874101361da411086b904aa0ccc55b8921894e0ff2351c6a30d7a2a6409289808d7b04b4093895c8d470f2c3388b5b130208246614671931a183c1e5807b0cde1c9c3a38ce08c1f081c102899285e71b6c338405980b233c2161c02106c9028e076805c80b333b40a683d7079201640b08b5919b21cfc3b3868d01460b0c4c740a38792) (ReplayFast.packedGroup 6 0x1d8602880968ebf00e43338bf9011d1d76047800903dd1d6e00e892c8eaf036c62d4751808a30da086c40502191d2e0128c228e67008c568472b87aa1fa2389c3d50eb51b8e1ea87508db700ac65646898e260f54344468b8dc61a2a366c7650d99195e36d86568d671b6c35946978db61a5a33ec6db0cf91be63b486f8801b1da400647218e561c8238bc72b0e2d1cc63ab87328aef1dac2bb47278ed61cc2391c7270eed1b6639386d88deb1d8437a46cf8ece1b3a327c7670c9d1c063b3874a8dff1d9c39145878ebe161a37ec75d0b0d0f3e37f83ce8df71bf41e746f98df60f3a368c701079d1b3e37c83ce850b1b4414246518d9e0a12006c6510019195e32b800c8c9f193c0064b97874a1334010889296ff0f846004b7b805a0dda5afc40d193914961d28c3089c714942714b558822118a568c129014231f403e4ab18dce197a3a1c4470e85025608086bf03ae0744652809503352a8e11a82928ea71c9c3a94a6f89aa13742ca4a6d8c1615c2515c443094a32ca50bc23b0af50256652833f04be0a4c026809492bf04044af4a13869e268a508c0410cbe19d4379805d00be0234047838301a60c4c0d6892c939f197c33a805d011a03b40a6819c9347011c4d149cd867e08e413449bf89d614ba4d1c0490525257e46c80c6925f14dc2b8492d8d26017414e86c69253110c252848e91b3004c03448b398ce0732449c36718b2154a426c13f149d20ce1ca80250fca0fc23f4c01d0fd1199636d86648fd31d443f2c7070cd201da3adc39b07e11d461ce83f080e7076c038c071001e01ca3a3c5a90c0d1d1601d8692847b013c11e80988e8711142ca47138e260f741ef8bc28dd3229c29641dd83ba0a4a350c1f10d2b309c34a468f8ed21a3a331c6630d4116de29985310972142a10dc5b70c9903561df852e80b3035402c821b0dd11d0632f86698ed219a2374c3dd16c51b5e19b87e68d97007436546d3866e2daa351c44308c5035606a87750d45175e2eb86228d8330e412a46bf808a1ac601580688d4701641ee821b0d4604841268ccb0d6204cc4d246b180b2086c36046a38436035402c86bf07ba0934256835b0da6332c22e8bcd07ba1a8c56883330d611b4e1ee8bcd07ba12b41e5820717a217842aa87470e4e19bc03d89a48d830f7456246bf87fa0352197c7ed0fca18c43f4432d8662095210dc86901ab01641ea8b6100b20f841ea8a0f0436035412689cc81ab086c02c83dd07aa03540a6816103f2266c09683c9199d035602c86d307ba0f5467280d5065a04b4459432d865a04b44cd432d8d7e33dc197832c8d7f04b44cf432f83f2178419746b98db61b02196c12d13450356672805907aa1b4c0fc83dd01aa22cc494892d19ca0f2c67b892f0bc2330a06ac05904360354196468d823a002c0f9432d87aa1b4c0fc83dd065a266c5e08ce700f6177c2f0866f178a1c9c25886bf04aa096411081cb013a2efc027804d1982192430b8c76865b0f543698cf716220f540fc832d065f339c4b6432d87aa178458a40d58436339402c86d303f20ccc1ee83d501aa24a467b892e81ab0cb4197833306560f741ea86d713362f045e28ce7003a12c403d82d10cce19a43b387690d1a197c1ea83dd007605c41f083c901aa04740e380a100b61ae453646d780760cb4197833302e20f841ee83d5079212942218cf71792268c673801d00f6177c16886670cd228243b3876916fe1a3432f839900be071c06a46d387aa0f7c58946b981da04ec0cf421b80b2086c35c46cb8396306235cc3d516c115de3ad858685870f2435c426d8d960a1210dc05907aa2ee402c8577024e016410d82c30aee0f5413646b18bc2224a136c331049a0d6c419833104da2ef22bbc3d515710b0e02c821b07ba0f542518bb484db178466f421b80b20f841ea83cb04da086c50989cf0586285a10dc3dd07aa0f2c10d8bc517822aec161c5e10666081c2aa87450ea21b5c687421b84360f541618abf066207e41ea83df178e110c1e48577029a049c35885df05721ae6178811b17ea1b4a358c12707aa0f7c5e3846508c228240a2841116f629bc5ad80a10d2a2134393892d0d6233fc64145778922026c2bb83d2858709341ad82c30d470cc43f342c3840e110c1ea83cb1586178419985550e821d0c3a287690ec21d4435c86e90dae0f5412a82211a1a320c090812b11b2118c515841108422a8c1cc82c284370f841ea83cb0436253450989cf142e08242f08cbf19c5086e1ea86a30662086c4cf820519c619bc39386bf04aa088404d814d137d086e1038331049a0d6c10d46a387962afc561895f040e17842aa87470e4e19bc675469f877232aa136c05907be0f841ee83d50d462f045098bc7157e33dc198814d02ca049c4df899f04da1a7c53785df16b61a343b386d303f234324dfc127079208146668ce28d4701641ef83e107ba0f541e582071562155439f87670d1a1a8c5aa8a11142a273c221861519ee12340a680e704da26fc0988b5a96ab2d7c1e582070aaa1d143a886d70e7e1d9c3468d1107be0f545608cf7029a05941368a2b02562d6a351c3cb040e2ac42aa87470e4e19bc02c86a307ba0f544cd8ce315751a8e02c820707962ac42aa87470e4e19bc5aa873f0ece1a341ea83c919ee0534351812719911a8e4af812d0d452d561ef83d51582))) (q (q (ReplayFast.packedGroup 6 0x1b8a717c40f1a7938b62318469086e177c367873f0aa9161627985850851327e64f848d06521882715c1a7036607ba0d4c1a9034e1aa23acc03b0cbe1bcc02e805f070a0a743ac4e298a861582354c1cd0d521342713c03b1a22008432f86f30e0e01741c183ef01de12640bf807718f219ac38d8c570b3a0d9a712c443091d1c9e1e885628d531c9c3544e2387a2118a710c04d0e79387e2518cca9c3b00bc0a280809aaf007c6ab4e178062084426d8e169c3737ec1f74e19827e354270bc08106f6117c2b44e15997e1972089c6af0cd214e410186f900f601e4089800503e534f62b485630b9e34f2355c6ab0399384e26d8bc89c23136c60f4e0f82c2025a706c5f909621194705c3d10ac138262c9854c9c0f1184702c5470a8a107c20c85949c072fec6744e01997e1c126ffc67d0e1d37f60a8808c8df730c429b86fa9bf719943874de79bce0e126fcc03b1a2300746884df78bf211826fac6f50e1137ce2a98ca10e1a0fc26f8c55317de01e26f7c01d0e2637b664980789bd7007c3308d569bd3008c03c4de78a2230626f2cbf90d6d378e25c838c9bc3128c2324ddf87ca055c0484ddd801236fa6edc5430af9376623385cf0a99320601083e107322ef464083669baf16c413d4c5998b21b4266fccdf023937561108d849ba70f1435a4d9583fa36526e8c1c504c934ce1ef8d329b9f199402f4dcd954605960b280969b97112c2248dae9b9312f40de81aa8df71bd437d4d4d877235326e3c3c51955371667283251905370e0b38ce49b8308a40484dbf8a7207f40f74dbd844636ee29c81ee9b73012c1c687510715306e1f38c1a9b6f08b45bf48498522090a375c6eb0dde21243328db7017116ae23284630b56173c2ca4db7800e01726dac0a11af536ce19582689b63084404246638cc606126d7c4d709be16526d6c03b003e0e7c6188cdb1aad36ae0a883e7012215bc3a9867a9b5300e46b64da7803e00e46ab865f0cba1a3c5fc8d6c956b2ad40354da582a22ef2260c6f50d2106fe0df84c10355368e1d68caa9b3f011455187651b3d36861498d9f820a1afa6cec0e70869366e29b855283bb07540ee4d998cd232a26cbc5a909c1365629c8c2e9b2710f41f186ce9547025c55180989b2331c403e4d8f883634fa6c6c16502ce0a4a551c3251545362e11080989b13110c2304d878cbe19a46004d85829a02726c1c0a71b0310ac2074d7f8d5e07ca6bec28702d935ee0aa843d023134460978d111aad35e6026804f052530c61ef8c30994710fc22084150b0f1c5c2c348b39a7e0f4a398c401096e105426887310e291d660d788b319451c6e2008429082a1d6438d4d778d3606126bac105134535ce6b481851ae30aec33c4d6f80aa0a4a6b4c3e51ad135b60a88b5b96b602326b5c0a1017135a60ab808c9ab70e5c6ad4d6780820f840a881251acb02345fd80769ac717fc21184669ac3033c2ca4d5f84062ada6aec03900b9356e01284cd1ab331c403b4d5781e201726aac38518de02326a9c4fb0a5d354610880869a9f17e460a4d278b4e349a399c1590e65353626d8b7a9a970a9c0f0410d87ca056404840ff81fe04326a4c16119c9351e11e8ca519c9351625884649a870f7c276838098e331c41b34d418cea19a403c4d3f8a8e34f62a28594818b031406385b304f534ee0508129190d34e61c2822109d615ea69bc2f30e0530861e984650a8e308269ac7430b2a151c1e94d338a7e1be2698c4c706cd34be37c87249a5b1414695c593086134a60e2805e9a1b0f946864d27854a16fa067c0a7081d032606780110191349666b87410d25348e0fb85629a43135c26f836b0e86119c68fc55907a534765cf823b047a057c0ae8ca503a60d3c1344d1b8e6e1c9c2684d198ac2345e2ff874307a50afe18f82be9a1f343c3654c8582523212688c74100ed343e3a08cd69a1b05640464d0b8cce2fe46794ccd805a3332684c56f0e9a1d3c35786f5182e341600483849a0701140c6815f02ba32be3b280688be717cc2ca475d8bf2158230ec66f0cce309c5fc875c81ff150c025802d075a33341ba806d0716041c07f84e9195e187411c857c821b012c01683ad199a2dec1ba806d0202135c26d81d10a0a043267fccf30cea19a403d4cfd8422313a67cc66700f91766326864b0b9a189a191c3230bb2189a37ec4d10e621bf2679c22316fd2ff65fe86e099d30f9c39cc22d0dc1194639c865099c7329404b809b009a08dc1494ce1812e01341494c9d87ce327266fc15b079d2fde0838bf6871f1bc4372410d821a0e3a160c31f0581336e378865c999f159c22f837a881310240544ccd875a012c0354ccb8c2a1232664c293198703840728018997f2fe404645578bbe155a65ec59309cd32ee27d8388996716bc2704cad8a721be2558cab106cd327601c8c1a9937076c1344c7f80a2088404e4c7d86aa09a2633c03306f5316e07f876498b31d4c2b74c37805a012c1d6806c986313b41c24a13867e284a600c01d00ed1ac608086b0979300cc210837a978f08ec04c4bc5875632aa5e0c4fb0af52efe21e8732977b00e40464bb38412335a5cfc23b01351b8601c808e8bc71b842f14b9b80a20272568c0790002023a496c22916fd1fa60ac8c870eef001c046476b8a6e08a42b8476989f60e323b3c051196d1d960e881d70525) (ReplayFast.packedGroup 6 0xb41db83f9032601aa7b3c39b18613d961cf8c309ec70edc1fd4ec3808a2f1a6b9c1571ae50bde0c88ec2857f0bdc15f4cdf857214fc66f4f6188e203ea7afc29f0b5b16b413d46418c820aac60a4f5d8b4216ea7adc5ad0c0d183619386248b8b18bc2e2860c9eb30c0c7abc31f058d3d5618f857c9ea70f6c65fccbf1801047661a8bf503e207b41e6800b02391ab61f386ac9ea337fc0864f4f84062c6a7a6c4671e97131c20883689e9317f42324d87803a00e46c3805e9e8f0a846354f4596660e845a14f43898e356279fc5a71e851b3679f8118807f00f401f86cc97fb199c5fc866f184e2ff213ec2a504f93d0e15285c09e830a942d3827a879f0f841e74f3f8792023279ec125025228b279dc5fb0ac91dbe3b786a69e730c7c15e4f378b22188279acf3513a2055450c4f3582b205445624f338c0a159267fc1fb19fd39a6192806b00da39a455a8105036e0a4a61cc259187201ea623c5a5188d3cc630c816309213cbe6378c309e5b334c12a4f2b892a124214cc25305320952301c6030b293a965fc8ea49d6f0f9475b4f299e1a37941294f278d0a38e2307c0f10c1d390e29f8e429e4b17ac2ca4f1780760e7478b44a989520fe278bcf170dc53c860b08d008ae7014438685730ea60f342b646ad9e42023a177c04b00d905e605080630d1e1ab405b811702f20bba791c23b1c7d385670a805c833f00e400e83f10e0e1c14384866917f21984600808d00ba04840a680ed033d3c8633d87530ae13c7e00a835f07193c761d88f1b80960e3278cc3db00720fc478bcdfb00bd3c561ce86e31bf61d1266dc0290109306601d839f1832336c6184f13854209e2788c0510ed13c3e05280fd01953c36111808e8ae71c3438287530dfe11fc23d814d084e02741c8822109d615ca785c18f0ec13c261eb83f29e0f0f641eb8b8c9c4f0f547134f05835e13d625b84f490b7055c42d4de780421c1c38287090dce1bc43308de706cd3c0e1ec83f2891f0f842474b978a722e5a780c1fb00f13bfe29b853d0df934e62a18e390bae0f4a3b9c7730c191b461d08e891d390f3e0208bf90de234e4047415b8a72080415c83cf0da2056c613811d0016393277ec213010d3bee099807c9df307f429c83f31def2acc2a94ef580420e8c1b24ef3808a2ad46724ef1804a0d92777c3b916f53bb61d48372891f1bc45fc80411cc20234213848e9dd700ec1c24ee983f6088c61e4ee78bbe1542772c4a107f13b8e104807896ab04845aa4cd184123342770c12100ed3b7e07384309dbb0ea41ba4df782c21d826b7c5fb0ad10a0e22184a31bed03ee06b863c81ef03ec14180f680a7014c6b74edb8fd2199a76cc0391a213b5e221848c9dab0e8c01c83db0cce19ac5fc8661011e023402f8eaf1da7034418981ad053a1a1a768c12d0fd13b3e018837a9d9b00e41ed8e1b9c360172765c03b07320172764c40108291c2e15d870b07dd0d6618d816d05160d62763c1250cfd3b16028838a9d870aa41ac4ec187460fba75fc2cd0fa13af6016837a9d770f847304eb987b60fba75bc15917793ad609a80769d6717fc2fa8bda9d6304fc043486b890e0ca4312486393ae278426689e2904b0524040482385c60ba416c88769043208c42e88210596209242ec823059e0b5442e485b8072385402f483b82b20ae441d48239046216c16f8862843717d410d486782820c12430ceb110d6218416588669d633ac443182d710b93ac616882e110b52de65bc8b9507462dba5bcc399073a2de2558c02115623aba06cc0dd01b20062757c3a300420172756c3db011d3aae0a08ea98bfa11a2753c12108d13a9638283f09d471c141f947e997ea2fe41f287e89d43056c3854e9f8cd21c1c1f84e9d899a0e841b34e9b899a0d9a74cc4d30e8535660128d589d2f038c00c4e958a020e42749c0e100313a462fa85af08d1022e01c808a9d1f0f6c0484e8d8a022f9a745c3db07e13a2664c83f08edb009c1b246598cb21db2743c0250ca60d92742c3d507e13a0e01c805e9d03014c1c64e7f97f22dfa73ecbf3190d39ee28e86dc9cf30e841cd8b6e9347268c0374e778cce01e273ac53707b21b3a65fc039197e199a240c14d084e1202739c2090aa9123e0a6848e9ce3324c33f4e6f8cd619a462b870706ca0fbc208849508d139b602083849cd70c941214da78246369a6d5c2291b55393e3348bf91c9e01da734c0e501b601aa733c0291b6139960a4820d010d398e1a482669cc301041c14e5f805a0eb46dc4e5d97ee32ba72dc3b107f1396615c87030d6607c272bc10100560cfc1a4834f018a268c0528cae9cab08d45fb4e5399260fca728c01d00721b84046869300ba0c4c068824f035a1d6a727c0010119393629c81f29c9700ec1c14da999320d9233fc02500ed02e60788123014202e433f8bf917ea36a20e7c1af0a22073a724c6250c3e0a1c2c485be9c8f0e541cc89268e5b070c282468b8d161cb2722c019037a0a4a2e8c5cf0ba20f4a11fc23f02be026a721c22503e139061d9804b0ed1312e1ca83ee915704fc231437989c622ac1bc464b8c9619242d08c4a9c7f014404c43398c5e0c4419c430f861e0ce271ec3db07e237fc0474e3b8a8615922e6c5cd0c451d66335866918ae1d641b34e3988860f4a71bc3d907e138d630a857e9c6700ec6188e319bea)) (q (ReplayFast.packedGroup 6 0x184004803720c936fe2fe8de098ff03c46ab8061001236fc11082511d4e2e6a161c4430662118415c81271732177c63f82c28dd700843758ef4a0d30f5c834506b8bbe419a834cc8b0a72419c37c85df086e38aa39dc3d500761cea833c53903fa1552832c53903fa36fc2aa822104a2177c04e8ea7829a06240c184951d4d418e49584eb071941861988d1a84af08945cc41eb83d6095a6f0c4431bc1417e20085871d91417629b85549c5705142334d1b844a07e412a40af815e193a279c4b71a3613ca2e4c97d13520c2e10c81fd0f8909b629b86e71dea1abc64581fd044a36fc0f8892b0df2155414c82551c5600242e4830b08063abc2bb80ef04d911d623a86f88e7700843718f170e0e1c143848de7038e1b9c378866106ca0d9c7758e4b1aae16745f28ec90e2e1cea28dc1c50a35416e828896e90930a3c4244a8d899a2a3266fc43d19bd1a8615c86a1022d41663578dbaa0af05245745055804e1b42829c105052541460148a4f010a413e0a48216a09b13b4495504b8a7e15ba669c3f119a6094a824c1430101302601580fd014a031a021c0431811411e146816c87030e141c0856d008639d42e5847318110cb6103832c81d703f405280eaa08b055405d5043828e118a820c753125540fe29b889286c710441b1431f863e090a5ccc1f9173124ae29f892a98ff053463f4c07804e3eb205dc12701751dbe2f085548b8b07f460341cf8a6e1d4c65a8ca103fa08946cd85550ae215bc1298255053217143b781cea07b088471f503b844a15c23a8c75116153cae29b87070e9a3c0c7958570a0730e544c64f2b8c123caa3a8c3950ea22c0281bcff70e0940d60fc81270572390c34a8fee9cd7055421e847c97330cc409382b904aa047435b47518ea20e4c028838d09fe3c444c8499d8b560f4a4c8c7611cd638fa495c2250add247e1ca8ba28ea31d441c9891f132240d448cc92b072e0e9448c492b97320e644954991933a0e5c4c5491f87260e8c1d08395123e264481ac045005239a66728e6919051d461c990351fea01441c6838b0ea225b281ac393074240d4028838d07161d444b95035874640ce1d08932a06315bc38086b6a05f0e844d3502d8266061a815c335030d40a60228051078505960268164921707fc485502786920c22812c3d10ac9338e67190238522013c551502180a21d840ae8aa298e731cc03e501f83fe2bba80ec23702be027280dc06500e1406671f8237046a01941d9901797ee01c280ac3d907aa248a809c34906aa2daa808c34f03b209aa807c1010d7d40361ea83d71239402e10790098c0a15a2803c0251fc737b41f84e938c0a3f8c8014ad595aa125c5674bed80ca38fc11b8fc31b3d019671f82370ec201140eb8e9300ca0e341c580e717d93a4e0eb81db1c7e08dc11a87611d8601146dc8fc907220d7c7495005945a04d454d5003841e3cca800c56107a211827ffc3d907d93ff61ef8e4a9f5b3eb47b84ffb8a7e364a7fcc3d71fef10f43674ff5976e0e944934ff380763eba7f8c0451b993fbe21e81550235304e022802b18253fb61ec8a789fd70e541f84fe987420fc27f3c3951d093f960228aa09fc70f442324f0989323c227f0cc9907e93f7e0128f009fbb0f442b34c9399263c027edcd8f08cd3f660e18c150a593f5e359870e9fab394c03b4fd3878e0e327e8c16101353f3e2c4858f09c9338602887611f920e42153cca519c1039611d8543142e2f1c2be826504ce026c0728329054e2fb27e6c4b508c93f2e2a285049f93039c1494fc78c0a05043524a6d87c629b2749c0450eca01947494fc587760fea7e1c0fd0d7d3f0630588029f7f00941ca8fad1d093ef624a83f49adb036c0854ad1824635b23a8c0290ea124963b0892490bb0f6c568485b87ca216a411c82310b92ac61d18ab08e6710f43994e33874e38ca7afc3bb182539861f08e609e6312ac7984eb5804e3ad277dc01d1df52e5e0fe8b968173007c05c42f786360bda787c02b1e1d171618885c49cdb0f847364f058a223c12755c4b11d550be617c8f5e8c7f18fc3b84fbb80620dd206fc0df18e93ee61b38c991d153ede29f81f28fdb20143f688078c6e201a7dac3a11f673eb41f84fb1869209aa7d7c39718613eb664c83669f570ebc1fd4fa983ee131c2b34fa7866e0952124c31904913e961d08fa386ce3e8664c8e369f3f0e8471b4f9d87620fea7cdc6230af91b26364857897d312e428f8be89de312942314b559de22d5433f4f998062020205bc0f1016d3e5e1d68b7a9f2b0edc5bd4f93888e36ba7c8c03b1d5d3e3e1ea839d1dd5316e7c7806b18b601b27c7c049008e2fdc3b280709f1b084c0424ee185e63b82550c02b1541307602083e11e5e30727c5cce51cd6320a7c4c02d0772304a7c3cf711d4236d26eec70517f21c1c35782231bba3c3262cc3e318b1273e01c89ce9f0b113c1e94f8388223a1a7b8c3d71ee13e0601c8d68956f082455b4dcf874a072c6e785249eff21240b64db5824636d26b5c1231ad53df677b86e29ef70ea41fd4f798b4a16ea35dc419089a1aea6e8c2211ba11b2e00e86cb0e823b8a7bbc57b0afe0ca42a584870c451bee1cf86fa9eeb0ed426d83769ee700b41d683749ee312641f74e61873239827b7c3e501193db601780809b9f373c3774f6b880a10ba7b4c04519ca) (ReplayFast.packedGroup 6 0x43361ca8ba6a0db009429b906d044e29aa836c025072a089c5304c59976a0e545d044918c5212447f78e4718b22eec1d189369c8f391c1b08b791235316629b83931c7e01441c6822109d631627f7cbb5074624c2248cdf709213cde64d81910139383e3ba8e0e83270eec672807303260ffa707d08f1a3a423c7079019163a423c6a48689162e3cdc1f68b0a9e6f14dc6c987049c1f080c58e836120da14dc8478df71c7e383c11083e314da3fbc3a64e0fa0fe2c321f6c49707d912462528e0f145605842218fd1009a10cc24882371e6d432e5eb83a5127130166028938a193133459550bb874a2c6261fc4fb19763a042bc86c9187d423e84790bb218f0e4c15b50c597ae24e47208ba8a11f423c58550c382820c0a847d0bb07422c6485d83a3072a423c5808e4111d1423e5858b1d0406009484789dca183014c2168390811700e46ae869301da0714045819a9c2b00e470a50bf84061d2c46cc4cd16310986080802b034a0d3c13088d90189394632f86751ca142f624a8eb8a1771dd485b4d53875e354a3acc0250eb136ce221848e8db304ec4af42f1825a01f433786d921020ae41108db305e142e635781eea16f080c4ee90b5961642ce01290a48eb30f843ac50b199ae1d046ae50af834a190423450ad99164172611c4c7184542ae1d08b0a923f247c854cbb7214f0e5c5ca50a587b63f8a851c02507b61b4458c50a180960ef2701ce0319ad427e5fc8ce8a13b1bbc179909b8406335a842c3e70072199c3358bf90cc20234047908500b9022e0458262a1331c143848bf90cc23942847c22d211d185e1e387ee8a6313ec2988e810c2e074a84bc3e7212b08b430ec61d00f1424e5078395140d424625983fea11f0f6c845c0790cde199c6138bf9211536a66d483f0a11b0eec1ff508ba0d6023a844c52f09d639b2843c14d03410bbe1d982ee98cb0404632476989ce16a4299453189f61da42988e8100aa16e414986178472185c2bf44e78a6614c425c84e681170534110808aa10b0344189822f0eb541ee012907a87bb0f743ac5081857204b408e8cf8a08319a43738b549e57080c03c4c73804a11842328411024231ca734c0451cd13c3e25683f69b1312846c44ea9825201da02cc05915b933467208ae288730f647f143eb9b26199a075c0eb085e16342028c091e1e04e413d42278252364c67c405980b22c2a0e7ccb520c1016602c8025039e3aa42868cd107260e8c1ca90411636082477182270cd21c1c580908100a20e341f584eb163a10e458b4227804a3b8c33486671a92058449b822717360f6473a8221086e3caa841c1fb1fc5073e02c80251d522c6c771866f0ea633441c98395039e2abc0288f11071a2b2c27583d91255073e6688059004a2c6c77186690e0e3aa482081cf21033c0c58e41cf804a3b8c33790410cd21c1c78483a307d6073c58e503da07a41ba820c39507263c445804cd180b22c6c01282091fc633442ef8e871dc619a438383f5092a10441eb8d89162d3aa602c802516363b8c3358c571d3a2c6238ac1471d511aae38a80f50d554056052816c9af704ec23440af815e017239bc9190aaa1d2a32dc3dd1fed171e21d865a8aef4104337418989360cdc0c44555899a2c3a29ec53d08761b3a27ac1c30a1111b60928d7a887314dc03c866f0cce19a43a98e750e0e15b423683f2844f009477186690e0e19bc3a98ca10cce082480a892307e614dc73a8d9b092a15542e384cf0996420448e846d087224bc2b68577044e1cdc27a5081886e14dc0b08f2b0922089c304856d09ea1cdc21f8576987730ec771506f87b241ba83fc3d9200d37b66f68e84a0fb0094368507b87aa1d6277fc14108d114ee29d8efea0f33a7c6f45077893a0fd2518c125025228c262cc43d18b141d6028838d20e738fc0e1899084eb09d4064405980b22c2a835c0091b7541a625284430ba5390e15c8e4280b301644b7906b074641a2838c02911d141be29b856ea0d701644b78b1b19ba003c707906b162d41b61df87eea0d70f5c1f88fef0e0d224e29c8892a0d32134474506582221fea80bc38d0ec213fc0af815d03bb077480b505b8df21d327f7c43d19592b0e18c824280b30164585469b86662b0a136c12704da1a6c82246d582aa1b546da4f278a3a0e4268dc53707be1b3a390c53707be1be207dc72101f51d4665a8d1a8b930c743124059a0b61d4402c85c89d4f00843684dbf995a1c1a3b7c53904021dba02cc05915b917d62fa8f268bb7176c1624c7f82aa10f423f4c4d87160e4427d83c68dd7140c1c842c3824e09b615c8fee80b32a244748b1b04da1b8c7b883f107ea125424e80590dd62c5c16184111dea1bb4650844320ce177c51e814508c91bae58b80f108860b0c2088ef50dd61bb40908ca120d61192161c44308c605240fe82c315d101665818059161205246df473b96be033406382a3189909b658d870719161abc37387090cc21c3c2fb826d0e7623a438386e71dea104464590670bbe419451e9069162d1cee4748ef50822419c2ef8c7e84db23a458d87070dce3bd42088c8b20ce177c753826d147241b42218e2a84db008438386e706ce132c77a859d0e1219843868753196a0f54136873aa0db28e48348b02a0cb110c7158a3c9d4f1c1c3738ef508221c3c2fb87090cc21abc64580f11aae)))) (q (q (ReplayFast.packedGroup 6 0x76c0fb89071f622a1a483c1f7120e2c540fb8907004a04844fbd00912133a4c263849506ce326475c490783b607dc1f58fb1159105de0bb8b2913e905de045817713c121ce7f0836682ef00ac0fb81db02ee2724080817f80d2284c135417783ee076c7d889c681170094045817f10e62d8448389f707b605dc576487382fe022c4848b0f10e6300c6ac84c72015300e0bb88ec921327840bfc08b18062d840fb802513aa05fc4848c4d9ab201dc26386690ad21c1c75c849d0bf22daa484c8e102ef0f6c012817302ee3b020bfcb6107d605fc4844c05893a3ae2601cb29161607dc4398b1503ee04844454be5883634d2439c3eb11de05fe1ed83eb004a05cc75c887302ef05dc0bf8e14965307dc1f589e3024a2c566ac84c72011225e37286ef17f2199444b408b81162d844ea889311c20f6c055802500722afc1b38ab10dca1bbc5fc86650dc202347698e8295db01dc3348e50957f131c0fb83db183e407c84c8e3691270fac576408b81162c6243fc3eb165120463028566811721fc408889301162376012836718ae1c246ac8121150e3ae424a8e92912f3a0c6e886e0811707dc1a482670442009409c83670dde19943728bf90116315c38488e707b63ae40488495210d224e01283670dde19943728bf903ee0fac44988dd157e00e474183db1ba2023a449c02506ce1bbc33286e517f207dc1f581390692022c47748119022271c0fb813911174024801860509b20f447ed487396220f6c03b866910e521fe26381f720121fea439ce5111dd20461f589e28ff70fac58d475982ae30a23a5c02b00da35d403847378562042a38fce6d1d7630a45bf81b317ca1c7c7b045978bd619222c3c21d04c90fae101874b11b21d642c383eb040600942cb83670dde0bcc03e812f0ff63f1451d459787d6076c2cb8193098e1fec4088ce507761cda408c75916151fee3ac83eb0b2e01140158f5f16151d661f585970406009421c87459d862c7239bc53300e20ac46b6458787d6165c76182030326009454884390b0e2a1a2cbd0bf07d642dc2c3c3bb0fdd155601290968a7b0d2c1354491825e04cc46543eb91d20ade6af82b686770d14134430d99d229e215bcb1904060adc1f583fb03262a241d7830d1a2200ec580430d83262a2401280790cd61984333874b0996133c743824d0a9e01d41d78b0100761d1402e81c501de1f1410e833b163a0c3411d823d162e026c13483451b190cee37883df1a363ff419d84031d9214f42c343eb856e009410180790e96131c33586610cce1bc45fc824d13ba00e434981c507d614bc2758e6d160233a427d8b1c87d700941d78b01210a1d6215bc2b7217d0f7603c86690e0e199c5fc83db21622ef40bd8eb886771bc438d8ffc856f0adc585430d804a0f7215bc8e90406009421c824d0a1a01e483d82b716010b7e09682ae856f009410180790cd21c1c15b8f71216e014421c836105be2e6c58e84fb189a15fc2458b1685bf08ec58e42b783262a22157c2b91c9a002c08b417387b61c1c38287090cd22fe43308c01177a05cc6ae42ad8cd23caa153c12f1ab10a5685989dc84e7182419786330c6a1fd20c9d08f0326320c84781931c7e09cc1c983eb052a42446024295a11e064c71f8e4704e5064e1398393056e423c0c9827307260a54083901b21510a560c9827307260fac14a909121950a560c9908f04e6406c7fa4193a11e08ec13982950326080c62c4295a11e09cc1538295072642440ec8235194a1d8472342a7a11e08dc11a82730726153c1b082952122391c6fb87611d8a0574218858d09ce16e4153429584e60fac14a8fab18090a5647983a3162909ce84782731906423c11a907f04e6011480e8ec304060abc14a82ac855f1fec81f42ad840641fc84790cf04e50a56847820304e63b0c83f802507d215544494273a11e0d84248823b1c7e41fc806907f211e12445e38037047609cc63e8203038a14e40128c9114ce23b2139d08f07d61244101907f047638fc1b083c1047a2e7c0b8824d0a9e00940888c0306ce21cc37782f300fa1cdc134888b03ca0ab415082af061a0a54408887f112e0cec2cb80b105be09ca83fd08f1a3a124281fd08f07d6009486483670dde0bcc03e8121165e0d5425981a1034a05842ec82b1054d2c867fb86668923124458e4737869e32922aac74b004a10e42aa449187d612444808b1e8923080c83f8b0a87d71cdc863908f16423b0c6a48491004a080c1f588929643423c39b849106c22c8411d8e3f201b0f0c1fd4b218406124401288930ff7009446c903e87d7009429b903f099a2c841f580788e6f1244847900d0e6e0e4c3fd8919820e42a23fdc73707264034248908f123238fc028838d047631142aa87fa8e6f080c8068491211e1cdc867cec3219d1cde101900d0922423c869823b1c7e1cda869c491201a080c867c0250aaa40fc589500d8922423c80d90d3040640348478ec309220094449d0c91125403684784912036080c86790d3004a24dc11d8e3f1fa240347f150cf86c2433a80dc39307420e8c48f8933020f406c0839020a1ab178482e50d3804a43461018438a19f015c30b506da0de40663a9870d1c6d383e68e8b1c8923383c1c983fb1c1e0e4c84784911d863c4472344919c1e423c101849118b3423c6a4901903b6403c62c906d1776) (q (ReplayFast.packedGroup 6 0x99413585f9067e099a05ec3d5189502be72281c1052502b64ee83eb004a093407d80ad00f23a1c3358c5706ce02bc47440ad81f627743fd81a9011607dc05680bd098e356409781e90496234a0f4c13504f6124205ed00b0c9d02b61f58025049a00e405e8d11054e131c1b386e50dde2fe43328d5d015a195c0f486e107ca0bc658b8aad15110a9e8058775200903ee4ee81a901160a9c466802500f219ac62b8367098e198433386f117f23a1c8588e8301f607141788d5314c10bc65fc830c854f022c464802501161fec15384c706ce1b945fc81f713ba1dc43028e3b06190a9e805877084f70bec257852707fd06a613d8927054e09ec01281a900f219ac62b83671d0e022c1f5824d015e29aa153ca0f04f706a41f5824d13ba23a401280790cd6315c1b38e87015e1a1a131c5f909624002057c59d00f219ac33080af0ccd06a613d817f01161fec0d4826303ee092c80584c7054e237213dc1a901161fec131827b05e1193e0ff88e08923124409a88d4817b009405e42f183ee1fec01282f10c9e01dc6ac8669098e1c1c60f8e371215193e09a88e085e30fac012824d017a00e41ed802505e2131c1b38ab10dca02b45fc864f03d21b82178c7fb03ee307c0128abf1f46407a13dc1a901161fec17f826384f6098c0bf427b84c609ec0ff88be84f707dc13d8c011ab219a42638707183e07fc71b89f884f704d44ea426384c6402c2638d59025e271a131c1f704970d24302900b028238ec26c90271e8e09fc13181b38512092a0d4c1a90ff6022c0d98a6b05fe0f6c0fb802504f6225c1b384c70ad217e4178877702e630123bbc1ff144d0bfe805889305fd06ce0d9877183fe294236dc569204a224c23242f183fe2daa13dc1ff119506ce0a082ff147506a604589c082ff07fc5b040f383fe2d9a057d0b1007202bc74140bd9ab231e403b866b0cc2199c2ce80391b0e3574057c0af01e606a2045c02501161fec4ee80bd02fe308c13d83eb1f3a3a1c01280790cd6315c1b3859d0cce1bc45fc8ba31cda2dfc0d9855509e50a5602583b1154109ee13d900b004a01e43378667184e2fe45fa8295157a2d840998776852b3a1c20883db192e125480085f9158e12745eb427b9f0604ec80581010db203240eb827b0b5a382c6b1417f81160094611817e850b0ae4601417f817a27743fd808b02fe21a43ba802500f2199c1fe8bf90f8a0a142ae8f84850b15842a1828500722b1c6b48bca850b15544a0417f81562edc3438932817b0a147e2808b004a308c3fd828503b6022c05e817f2016277401280790cce0a542a185610bbe17e41e780250db61dc41788b608ee3009403c86690e0e3ae4374c49d17511b6e01282f115310a5601280790cce2fe414a90b31b6e359c56046418ad2158c60f826b04ca151432086e888f312745e84295804a01e43348707172a38dc5d340bd83b600ac1d9804b0a5e14cc03786db09f213fc74381ab0822353c80080bd08f10a163fd89dd01160a541428fab004a01e4333891b17f21bc45bf8e6d044213ac3b889378a8615ea3b8cdb7126d18fe2508db288f32ca431f8aec86271dc432081a4850b0a544ee808b01563eac01290b11d0e335c3338bf90de219ac3308b0101f70094741829d00720f847308eeb18522dfc06981af062606b41428d6901f5092e143824a852b1fec4ee808b052a2ff449341ad853a00e4370808d035a11e25fec02521623a1c66b86670cd6198462b8367098e3a0c14e81c50de20fac5fe8361077e42245ca4bfd8b3a335c3338bf9049a33a45dd8543178208840d48bfc8eef0ae40a88c030eee045a626cd6308ce17bc6b0429581160a52601c3c907961a32130c1db041e3ec20bfc13b005604040ed86d90836108c805817f1a7e098422c85608c03083c2b486011a792f96221813b1de12d6609c8349034903e676480d301f12cae233878b0aba0f4a594c0c91e82349c1078d6e95db15844fbc3d108cd26fe1ec8a229213131c4df45558a7e155236cc02b0db11a1e66b802507ba3b5223cc0d106261a1a07cc47901f1022e0ff808b15d121fe1f28e148117022c43f8fc51631224e0908f4290ff07dc012824d112621fc48489f71ab201dc2638c1f11da00948428b2a93ef0d8409081f713c318148059003204a15146b184e49213224c4f0487f90fe224e7a7888b83ee051c44546a389421a8a17dc1f704d60d5419f82650442404401288931f562ab44ea8267098e0d9c3728bf905f61b8448142fb87c20f945ac4267983e15a47ec824a82ef1c9c717408b811605dc13382fb16ca21fc5db814705ff0094484900a85f707dc1f5802505f62d845b382ff0242313217fc1f7004a049463c8d5900ee104426386690e4e1c1c85e846285f7076c01581f7004a3d3c4fb812118f2356403b8411098e199c2b48bf90de217ec17d82ff04c608845bf8b2915da032c009806f07662e52594c3db162b054404849f793ee2c2a576c7710a6614b41d984eb1cda2e52575c1f71115284e5f2846693ef07dc01289f6920f0ecc1c5426782ee022c4838aeb04ce2c3a4afc101005601c4850806884cf2b1c1ed81f7027204041a4819b034a053424a8eb90e0a2fe4048822104cd241e0fb81db120e2d841ed8a9b00560094080826500d2088401b808f0cea19a4373807706ca0484208895e920f) (ReplayFast.packedGroup 6 0x191c58c890b1601079e0f38509123f01a41448d6c9127195c4658893040625ba465c02d076e39a2449c6571cbe191c0228b191126232c4b7491983de002461848cb9cbe0114465809892170e6c1ec8fe3000223767428df51861232e11088cb11ab0e6c58048cb87b2232c83c8a38919713b4836489392da2a1c51d8aff004604bc03e866f0ea614dc1ef84ed1b1615ba433c393098e2dea3b4c20312d11c967848b808d4307fc572465780e62bd2323c073008a3e2457a45b39566366a0c6c20d209101ce039818d04b7320c66d8235046e096c2d9424b8d7e04147e18892831b3b0c58e824b031a01ca125c073049628f2301c201055d092e125853719ca320c0a68221151202840918e6515d20804350448b8d2a045a125c24b16350636014804519b6293c6418ce504b6063403443459ff2269213bc68f0e4a11fa039c07312dd092e03981859cce25ba0bfc3d907ae26c2061c0a10246337a039c18501863394039815d008a0ff40ca817f03ee09ac0eb8aa2844f15942b4854509c905fe6418221068a33940398c83046a083c7d881d7194901ce0bf80c31f8a01cc7a781f706c2139c302900b20064094263854509ca16bc125417f830a030c1b0817f19ca320c11b8869202a0ff47e28657044e036c0828892844f00ac35f81d704b60314323845b019505fe7618b1d018621a41138a3c81870614061848b06c205fc5f68603201d05fe0618361091605fc1de9021069e019413b81f704d5139e0ff8ae884ef2c2c0618361091605fc1de8ec3008a35243b09021069e407471f823517ee053401284e70ed23fb413b81a5024229e4539807d0a7e2c8213bc20f20420d3c785860510ce409c16382770b22163c69a4769844e2efc5e74227804a14fc1138b1689cf139c71f456788ae159a0bfc0c31a92122c03980251d86076c1d982610d121da40fb817f04d6232c32084c706ce315c38483ed162d232e0ff9012917f0d5425881a48ed3320c061826109cf08841a2c02521022ba2061c0c303090c0601286e70159092e6198d588187139c0b28c83046e08d4245836101862fb41de81db1b41030e2738045012e030c0fb8a89190608dc11a848b00e600941b08ec30496181418081db201209ac80184c709b20d142a3836704fe0b1c3778ee1060d092e0bf824b0ee114ce0a38e9289cf139c06181f71906122c03983610a6608dc11a8ec30ed20ef2299c60503b614f425a86da89cf030c5448c83046e08d4245807306c201140bf824b0ee22fb401583bd03b601a47e19052849704bc6ac84c70495030e29984e71512122c1b083bd00ca2fb40618075024a052c3c84657841e195a299ca8900e600947618b0b00f219a43838f7119723f8a273c1db09ce030c273816503b62a246418237046a01cc6d08075024a052c743841108862caa273c48b0766076c54480731d861a24273853d0a65139e0ed8c83046e08d427385b39f863682273cec300e62a2424583b30d122c2c27385f9004a01d403c814b1cdd0c063028443077a0f4c2a285470a0a0b1c1c884850856118421285b31f920d1418047698ec205b41458ce1188a141425f88108caf051c4f046479bae16b42b440c3808a025c6418237046a122c03983611d86110c3028c73090a030c1de83911f960f4a061c605041e01cc01283b30c8209ac80184c709b20d142a38367058e1bbc179807d02420c1c233827f01861afa083c4430946041a29ec20f0a79180e0ed83bc8a672c2c273c479192d122e03987ee861b38dc58e418580e61fea083c5f918e501ce1c983fb21562c640398393008a304c0ed8071020e0614107826b068a195a0c2c1070726076c03880ed182601cc01283611d86320c11b830d0ec23b140a680db02160d1415882a309ce14cc3b4826b0b1a162426381f70862121424582c70c8e0c0c090807d0cde19b465082bb1616180c0c28897893a2c7a301cacb1b362b2223cc49908f117c62f8860287ff080c58242a9824a04a451441078726076c0388c1300e601d41ff81070ec2087406d810b055209aa449c04515451dde303858b0a991a1e729807881e7080c07941078726076c0388c1300e6041c1c98073046a01140ed807118263b0c2db82b10caf042c06d809687ff0e4c0ed8071182601cc186876107fe3b12248c55908c10ffe06d810b05520ac413585330ab60f4c20584890861041e0228106861b2c2c1ca8b00820f027413480db0552042a039c39305fe0c3417f8393008a041c0398f370726011417f810700e6407472a41078726041a19fc91f0742429a186c50d07422462083c107123d0bfe1c983fa85f7106c05380c68237045c08d800b079a07ca153c63f0942199c3728b548117022c58c41a983fe2d9207dc04b07620e2a056c367098e15a2045c0ad1f8a03ec4ee87fb011606a485a82a702fe07dc80484c71ab204bc543424b83ee092a153c2ff054e131c6ac812f20090a9e0fb82ff0497307c80f824b04f732a4133c6690e0e38da125c1ff153506a63fd80ad01f627740458025035201e4333824b0aaa29c42a18e41079e297a125c02500f219ac62b8367098e19a43838e8708223ae424a81e9a00217e4516849d14f506a63b882ff147503ee3fd80ad13ba06a485a826103b600940fb80fb098e0d9c37782f303833ad457441a9811628f207dd0110ad2))) (q (q (ReplayFast.packedGroup 6 0x79c47f4107992e125424e84990a662dac083890484cf04cc133807a856b00bc32b422b89b23a620d4c1a903e3019447741a980ca31a403288b107d6238a033c02f071d017e29b8f7c805f00bc62a8042805f010c017818d161625bc1ce8043005e00cc126806709b60dec20e805f0351019e585896f008600bc0f8856b00cd07c600e839d163607c457441a98c022ba2017cb0b005e06a47198b828353010c0178b0b0352079c585802f130e00bc1ce824d00be2b920d4c1a9130d07c61058438835300741ce90d1170906361be80651b8d03be0a380c3995601ce6908bc880cf051c2108bc909aa13743a18dd907a5017e29f803b07be00740ff8efb0cde199c3358c270de219843a08eeb00ba13c4077875b04560ad40f8402f8086017c033802f0319019e02f853f0732010c1ef806700e6083c01081470c0a02b43728c570d9e1c2421b86991d8101ce0108399049a01cc7138669035101ce1cc8fa100420e640558ef506ce26a42ce8e330a7e00841cc83df1c6e132c78b87070e1a1c1438486f90ea6198420183811f22105427886aa80cf010c02f896d00420e640a38067041e181418086f31fe602b437782f300f22bac587406787320d840328067056e2c42033c073133d017e0218c5500ce25bc273805e80cf14fc01083990076010c05583df16c225b40998c790cfe3564333866b0b3a1bc436786611dd63ff4201805d09de3b2407787110b8e1c6a02fc021073201e43348e2680872a24585876500be019c061806511da232424680431f3d030e7198b1880cf017c58587650986030c03288ed1192238c276839b18be313c732812103ee238403380a10572088404c809b006e053461884c1022d130e1ce80eb1c662902061c1d7072a030c0758a40891b238c67e88ee83d3151c16340eb80761b8c6fd8d5680bf2c2c032805f073a23a206ac2b91379017e0eb87651616244c06a805f146e385c53b405f8eca2c2c48980d500760df401080eb0e0e1c24373866114860d9c02f8211098e071432040eb961600843b2891301aa00ec1ef856b07de3dc424a80eb0cbe1bcc02f8ffd038a109c521821104ca09ac11a8237147e110c0b2848d07a6151c39e862081d7125401086e71dea0d9c20884c703d2290a06ac37d00ca38dc383870519161bc47c784eb01d6317c043808303ee006c6cd8f17098e071406a40eb9c6e1c143788ffd084e3e3c277853707be1c343a987071916153c2b58927146e00c462781f71b36131c767841908b611546c98a7302ca389424683d30152059c30485d50a9a24bc64f84c30442074c0758018924f1b9c0108ef506ce133c6518cac92272c2c01d8d570cc2249a264c3950736244a239c4111f75010e29f84ed004e0e541ef87070e1a1c143738d330ea61bc41b28367080615b47d78d43082613242e5847300850e06378853707be0e024a0c6050601249e3848e36923317e48004765961601943b288e89197131c773476592de0e745448df914791d3e2228f928e8b17e42b4474180763d9213bc1551b6a10f413b46fb8e86128c23086490832184c2ca465780ca22d232ac14b08d1191e26d83728a7b05545df451b841e136c804438f80ca249a12fc39d1bf1096e1cc8df884973bec3a08d5683cf18140a3820f2012409426984d9142501ce0398af518aa075c1cc83eb12dd075e03288e8834700ec1ef86fa81d709a4027873c818714941c78ff280e72a240398b0b12de28f41fe83df1cca128457480c3162d01ce032807301d60fac55240eb954a0e6446d407380ca01cc1f5890f1bf22952039c06515ea0e6447440678a6e0f7c2b7874d0e9e1abc37a8d051b7501963a2806504b60194039806717da2c0204ac6690e0e3c22039c1a300562fb4022901d201e02543b281d71a0603aa033c0650346019c4d280650346019c56280650346011432b8f8900ce2f2c039839b1c6e1c1c38286690de230c400081a9824a01da039c6571196019c03281a31619019e03389610cae232c03381a9133212641cd853f00e506a60228f89134d068e0b28ff1050e367a033c1a30cae0f7c032802b084232ac5e4824b03ae019c0d48dd70192032c090809f19be2a6a0d1c657034613b403281e709320e6c7ff870d1792092c32a84c70a35079e32b88cb07be0194015842119562f2412581d700ce06a45b08dd70266032c04f8cde834701147c48ac7119601147c48065176e32ac1c98f710e0e19a40d1824b03ae06a60228421028e302455141a3835201ec0998b6480e73ffc32d870480cb01940d180731ed22bd20d1c1a300e614f457a41a396162504039804515ea00b404c839b09da0f7c0228065203a088411a8bf7195e01a40ae825f034612547ff870d0ea6412a032c0651cce191c039894112322be472f8b0509da079a48cc6571cbe2c040328657189e07dc4a0853700520f7c2768c831de608841c9856f0e9a1d3c35786f5123125063238b1892170d7c0d58d2b0721224e25d854d0b1213820f3c029008a3b0c449809d03ce1ff2449cec3046a14243fe406580e601944658af480cb25bc485889300e625044f083d900ca14f672f8b0080cb01cc5428a3715f22bc465480650cd21a8429e8a298e0e289e57e89f9893a0fca4f0caf31cbe2bfa4a0c64716162c6454487130e0e19a46548a3c921725bc58586571cbe) (ReplayFast.packedGroup 6 0xe541f54857876a0fea083c10700f510d63b08097009a10d2157c68f0d5e0aba42ac2b915c9145e6828aa8897b12f40d5451586c22a346828ad28a1f145442a850f10ad145628b85151145341654784cd15090e1e5af8019070e03a421a410f80ae043a2f2c2b916d5050e0a185e483bf0a3414381de9a0700846e748b39b9622ca0d6c1ad00b916a62be85790386141a2acc443179210845358d8907a616a42e885590c0d338601986aa996704946594cb980021b42659c7e90cce3b1a652c13b00e5302e6fa8e8a97e734ec43dcbf31d6d21de2d98f029077381476745938076164a2f3c0d3181517961098f6c8b5b20ec5b54581854216b228ec5e50b02179a175c51d18850b6e17582db10ed0b3616682e505ba21ea651c2890522043a64fcf711bfe35a264ccd69192337fc784406f805a0eb4025806e990b2384625c1cb163114ce0aa8c4a831b0634299476b87ce1daa455c4a5115531f60b1906894230f84508457387c615ca0bcc13102f116ae1e885aa98f717541e9486b90d6183404d4c5d872e1fea62cc70707e922ae22188aa8e3f2fe4378871e989b05441ed80391c023b02625cdb50932048c0788d76986714dc1f1856e986300941ca8dec906720cc4764c13844207dc12941e789a6079a602c0310d55300e2fc9025157d2ff61f88dfb1ab914c61d5853087bb00741ee4bef978e08f4710459387aa0e7470d44e18b2613825f6cd9b191a24b2120c6c904812f962bc86c90bad1cde29b8e728b6f012402380710e6e16da5dfcc411ef2319a5bcc4111c592d5621080331db92cae1d783f696530ed46554b2187ce3702588c20321292c3e1ed86d1000238f2247c48f0ccd25d659a815913d12246008801300d9201e35982428fdb236458d47eb8fda22443f58633100d25ce4b984cd12e92bb66cc86748aeb15d40e1827a905f3e5c1d6804b1bc620ba575c74318992b060118c8518f63aa255fc5f91a89157e7678f990abe119a55ed02508c92ace0258de295470824111908a95433f3c2b04a999c0a0f4a538c04b071a2fa40364a6b8942410a52fc42117c92906007805518860dda509c3b71dc927860a18c5c933f3eec051c0a31c7117ee10985fb1c7520be7cb8cb31ee520ae25084430c0a051c2324829803a01f236cc4210db1208e15585a30c8616fa410c821104620bc41482cd105520be16e82d3105d037606d80dd012d1fae31587ea881309cc3fc40bf81c202fc2044937a0b219d2497c03b07aa0e8c6f38fe8924f36bc7cb491384061552486c397183913f622184fc920b306c6ff83f48d6702641928096881b17e471d40e3881a038c054469780723dba2d2c5a50b7d1a3634b86b30d1923fe7188f8e91db01441c6488b8d1e0462419c4eb12551f8e71b87071fc61abc3e9c005182d1b861ed86e08fa3181477f4779874638dc6ff8c9c8ecb07ec2aa475b827a3bf2209c41309e51c962a18e388e370784034471180ca0162367c7db0fa60b2c3f146ab89b60eac1bb4699841e398a28cc5192149198e1d383f08caf08643e2464f8e0e1c143348bf910b9191e31386448c8300946ac8079024239ba30cc4db0ac103ae1ce80ea8c130f54656460183963c5a2f6c39d1aad171e3e887d905ae1faa2cbcde50659155e17082d110f1154600e83a71fc514163838e4f0e0910560788778870307fc2aa42b58756191a04ac125012a3002151c23b126d033606382a301990ab669e85ff0ad1079e26c8d3480cf00bc15a8b0b055a0e044c6806707b232ac221839307e22acc0f3410797de366a033c065020e0f64092806718010e061568b0b056a00bc4c6806507022392083c10712190e0620a84ef003a0e045b842ad855a25ba278c3a7134d06361d1818c855b0ab458582b509e20f646558bc90726131c1f887071916080c6cd44f18a0a01942998e370e0e049433484f08a6740cc487450589de00740c690d089e3080c03d441587b232ac1c9850507e10ab615a8bc5161625bc15684f100ca105438386691d8e238a20ac05107b201944fc8e3712720e4c20a44f189de13c4282c7070cd2049460044f180a20f641f889f907262e2420acec5071a0d8e216842b09f213fc20a42ad89e20194156802511c50ab6156806506c513c6277801d055a1c92277c3a307d51326263855708c1130e3318060898310845e481470886360c1e98467097617c21a5c34b0bda1072246c125087a0f8c69b8076883b193432485b90c320a4a20ac73d0946086c2ca86130b2d0e3e0048fb6856b00bc15a8b0087030ab478442b7856e0f4a1b1cf0912610ad615a8a3c855b0ab438342b596160ad44b742b78862164470442b580a20f64654866f0cd21d4c38383f107260e34275903c84f712fc28242678862039c3b0420b874e09ea0c6c3a71705041e72383ea80cf19a43838b7907e1017e263805e805f00bc5444043803a10e2017c04318aa010c083802f072632aa017c107005e010c03382670319079e29b84211792131c6cd85510416177c0f38ae884cf01945e484db116a38dc383866904ce080c4774267824a01ea0f3c14708cd06a62638362820f00bc0328067020e238c26483df116a0fac4778fbf1066131c099900b11c1041e033802f00ca31a40328043005e019c0d481070cae222c327410780ca010c017806703520f7c15a8267020e)) (q (ReplayFast.packedGroup 6 0x1e4416a87d484930d5c1244c7b8746022a2ebc5d718f6188a520c0511c7e08846e7839087130ea41c58a41071139ce1a6864c991f007464788289cdf081c572403f8a6e00fc2a9438587aa02f46fa838483030b9c0c047f980421fe2734c7051fcd398e49a8e5f959203c453b4723945a049c528463b8e4618ea5dbcac709322eda31ec7190c79397680f89769cab2cec5a184ed168d394638889dc9c872c6458e84ed160136460128d9085430a846eb49eb844a08b44f543c380ae0f0a2d9c1250b6538be0108eca9b9707e47214d33828238ba636c20f1e750a5e14b8c6c9147019448142e5876e228a16dc2e505b529ae2218a6a9a5f00941b34d0b876e3942244c40b0911284600e8a1099bf0e9c7524c3b87c6337a483c28b21810b7e10182de89fb128c27e40b7803e02da38bc3d913f1019e0b880668dab048c36a46c58e2e1b1242dc7510e190d5e14483568e3b00741ce8cd70cd2284232cc1fb0cb11b7e34786af0c051b3615c811a8cb3342c5ff45b3801600245fa8bf90cb1112e22585b28d17012c483449f845a3a3a07bc49f0d1603da32cc1510d990fb61eb83ec8afb15f436e85788a3b072c42d447f9b960dda23bc20908ee08a40008c3a88e334cc6544429875632ea17ac28705120a2c72e41f1968a07c450e429b86360c6404d42718a3a196413841759a5e11fa0b7c2f50641035e06b84710c7205d414d86df02de1c7421445b5888611922c1ce9f00f510a621485830b69014e02983909af335e404e42ab855616922bec579038615f2729c20d19b530e62a185788323036c0c84bf1866204cc61c4aa38412088c5518539000a00040f78bf11e19394601683749c9f08ac6124d2b840634aa726c0251dc5360e3028d829ac7358c4fb4e45888e17442334d839e66358c6c1468787b61a1a718c4b10c9938be2588f489c4f389c55f4de39ee6106420f8f9700960eb42238de30b2938b66208f7906f5389e1158e0c8ca710443294c9399260fca712c22b0ac126763a1899c8e9f1d3c7ee44c59c0a186200ac445088e29bc1b9841f07a21d0c27c84c5002a0e32710c70703ee0c02502c7431409386e3028d829b97372c6124a67872e299a677c5d119dd308e01286051e6615840fb8c2294cf14e40fe8a668913122476f4dbb8a861682040c211010127360ed89cd008d32de29b83db040608b430e8005000232dc6dd47498412366c39f874917f20bcc60d80011dc51dce674867b0ea614fc11683e70ee615ba2aac1f70aa923761cd88dc94e300b45384e0981e22942700d09f0e0937ee702875c9bdb3f5c71b4de787b60e8c7444de5985237fc3894d759aea256a6eece7d1d6d37660e583a71e31222e75b8159087a028444586749ac70f446b18d8e951b128c54647d3804a1f4a681c6b302d9140e01c8d0280ab0154281838c9ba30e8455b4cc99c6e13cc7c745778aee3c023e9c3cf1ced18d6263875c821700e47418673183500fe114873f0e92328401f87010d721c343b582550c6a3c0a06cc0d902151aee22d845508be2822321c543200516de0ed85b71f11178e20f86ba8b4f05b4194857f097f15f425f850681830ff41fd823b1c7e030220bc1fb0fa63c02187c3c71d8905d614d8175061d0ce615586430b4906060c085e3067110061928cc8816b100405a841684fb169c13e40e981d23a5a55ecaa90ec615924aac3a71c6d0bbe0ed82ee83bb313c8278c5e83ab084c0a48605157901260a48efc808f0754024804703b90756035806d03aa2fda381c3db07b22552329c4c70ca50f7e29f83df0e05373e29c84eb07b215ba6e3cbfb0d2d1e2609281510f1111ce6d384730171370629083fa89530eec254477380420e9467486750cee1b9c330877306cd36ce0288fd282c312940b08cfa8ebf1d7c66b4da180823d9a6cfc24301351dce2888e8288ef08a41f38f2886230e8c78c403f87b21cfc38087490d722fe4114876b1836024412a8299062239d423b803f0b961dca646c5c5191a3c3265bcbf11d592ff61eb8fe28fc30f6c6ee83f0827b317c627813d042d1f5e3eb82cb0fc1152e65b800f075632ec2a5837506ee101453748b389be22ca3fcc3a317f91fde01c8ab08feb1fd43fb862b0ff13666024806c8ca700943298368844f089c0884a31840628c26c3c3bb076e04423dec62b0f79360e4fb8f328f9718ac3e54d7787b60e8c70a4d7584062a3a6b7c31b063235026b6c3db20a92ff61ed8bfc9ac3016459b4d5f9e9e25ba6aec4450151353e01488249a8b143c58c4d438746401a6a0c045013934fe5b58b63092e2d82588c1ff210106460c888a5863605b2375c0550dd521661f385371621143e2878859114906e60278096836b06e40da4473872611ca69ec39b0e2637d475d4d37887a2b020b9c01d02e51d1e1d48edd07f3116c1fc45b38a960f4a2afc5b31c6d124670284911d9d118e2218145179210842af84631c56128c2e8874690ff055c43f4c0b80820e6c6058f669a672fec6b44d2b804a35046b442a788860a9a2e6c6c90b9931c60108c7119ad03062a1823d04760a8c73d809b0afa03042b045a18b7631042d085609a370f6c6ee83f29a0b055c5904c7987b61b9462b8bf90de21c24569cc291d7611c41f741b5836a0062554c5d50c3d2a3622185f905061194208812118f1228e1d4891a87d7) (ReplayFast.packedGroup 6 0x2a243938c55147a06f44748029149e0214090814903ee0dfc57447278e4a2c6a268c72709a11cc62218e39028a1af471147278a9e0d841f48c550fee0e541b08a8907d20efc0848a3d0f0603c4474469d89ee01622a0c5430eb9134658c84f7163511565238533166909de29989fe82f70ae43ed406b8042134478b405f951205ec22a8b1d00d62bd402f854115ba39945278c4f04ee2ba22a0c0410d3a15040fb8d4f15d1017e47480eb00bd1c6e2a7824d03b901ae58e8a8908aa153c58c871b0e4e23a477783b91f7601ac4ee472787d234a438fd05111c51c6e0758af500bf28f470e8bc903ee017a22ac395163a1c6c1f4854f0e4e277213bc12103ee0dfa0dec02700820e546ab80f10cbe19745588ecd0dce1c7c3b6417b963609dc0bd8455037a2bd458c8d4d11d106f654483e900ae0e740de82111c3a04243988e1708e629d2398c057077e29540788812837b0e745448b190e62136c6278c5f1d9e06f422f861888ab115458c8afb1a9a23c222aca8918aa2bec2398a4482f709dc0bd8b1d0d1a11521c1c49d17b905ee13b8a89163a1a3456e82111c9e0e0c3a284c702f51cc60208ad7125a315433b8deb146d1c9e017805884ef09dc58d4621943e2da45a380d9179e09b624c826c861b0a0c18684191166374a2a3c6d316920cd459841bd8ab620ea06cc0291b8631540228c830486257414481bd01b201a21c2c9ed143e095c4fa430d9ca238e213bca89163209dc2fc830d0a8e18841088213070a35343988866870b0e1447146218e8a336c26d88e28a8f18840fb821104261c9c398887f13ca274c4ea8547044a0cc4796487f99ca320c6e28f7e8e6308442fc844309460a0c6f089dd005201146e18165124a026405f8243051202ba393c8f111c2237c2a386d78662216a310c3951c3a38bc3a284c70a8e1c1c3738367004e28f22a3c3951c6d11564748e6715b90c362fc830d15ea0e1626d84c51d9d0c361ce8727061909de58c8a89070a151c22a821104260d6c3108e3911d2353413b46218ab618846a6887f0dae2bf2310c83b11c5151e22a821104260d6c3988455088627741e985470aba2c7c4748dc30fce20043108d638c5e200a667c55d1ac5115666d88e8870b2c6454483e9073a00ec7278e77096a0e1426d8e171c2611540fb8b1d163e41dc3868709196a19846ab8a33044a3e9a22ac0311d9e3e64667845509210e161ea83e91a520e1273bc44307a62bd4728c4db1075393e58f849d070538be66d88f09c3f1c1c37380ac9bff127424c8be290cf2bec56b8af7206a2b9213bc47907aa1cc457d8ad715fa2bdc305903504ee219a398c479072a02f4383870d0e0a1c3c3738cb50bee02b43988ae31ff62b7a398c4791bfe1cc2056c60504263e3400d80ac9bff411432d853f15dd1cc64758b25164e336c11281f71f4d0e1657d8afd15ee41dc29f860b0e1a1d4c81d8ad6870700ec1ce83d5004202f41c285930e0e1c1407886e70de23bd41b383830b3a1cc2694cafb005e275a684c605029216d2604c29f04f121fe4eb806515ad219e57289e1146d1fde7288af48fdf278c3888af88d3b08a401f88671c790dfe61581511a1101ae01480450d3a01ac0dd80df0ffa1fbc1bf87f08b2f03c443f4541925a08a42cb4293918e00bc4a142758a821be20bdcc8102f61fda072c21101c904166048293020a09d2393c7090cc20e541b0803b004234a439346d386621b4a6dbd06113a90cf601283a11fc508e63028560843b08e41328269067a08722e2cc8b195a17148338437098e177c1bd85e3141134261578674999708845884cc983f2089429f8d0898df08542b1463d984a08ac31e4c5b81360134194816c97df39f4686411f8446047a346c3db0d19272620f84dd1d9d1c6e6db8dff1c6d07b61148e3c823f0ae421e8159021a19d434786af023e002c0f6468d925a37fc7f545dd984a13dc22284471b5e374a06ecdc5008a00a4672823d0e4a05b414580dd09ee1c6a2e6c5dd058917067eb8fea8677076419d44f78a86309439285c1045613dc2b0875d0b9a30e21efc68d07bd023601d844319ee128c0468cca8c0f2f1c0078083009a399411d8b9f0886112c0b38a090d76074c767826909ba2fbc303408d829a109c0468c6f1c9526f6106882485470a8c27b85c092ab385c56449098256222a34ac69513911cbe1e28fba8e4f00841ce805707d21c1c38286e70de20d9c7c783bf12111aa61ea839d1f6636a47f3892f11fe3c5c25b859d0e1206bc33086a9053a38ba34ac5390402154a320c4431c3d18f610a87268c2326f434a8dca80e732ac0a280728be73ecc6d4859d09e517a60e38cc889a30f541ce8fe71f6636a447f87050e12167425b81af0de2198426884f31ffa38bc39780d30c7917062a18e4f1a3116562f485f286e314fc112905b14d9041e58d896f020e2c720ddc1bb0a3e1b7206ac4950b2a17e426b84df0e86119409084611c0a15940fb807b09b610646d7864120060dc41b5842115d22c5c54480d506aa170432640d58cd21c1c14383510c92184462d80d514ea23344aa8a7881ab199c5fa843d01a9190632086fa8b2b12542fc8499162e0a0c2d78af509ae136c20c86fb0b2a19061a886130b82191231ac5f90db607dc639864107a218d21b4c02106d134166ff8d048fcb1f9438b4dcf8fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x400c0b58c630b5a29fa05ec00d168a02f401880b30a1a01ac0b8800d1f1a2cc409380ad05460e144f680dd01b23e1c5a0438581420df461581a70cee1bd473688131ca90a8e056800d017a01ac059837d0546237c6d68ae285470fa42ee40bd80d600341f480bd166e104c07cc8b3185502f600680bd15ae00340148f8d166202cc035885301f2336c0fb8ae305723e7c46e853f0e0e00246bf40f982e203744e940bd80d602cc00680bd166e24bc47e40bd98aa003451988df125e36b422a8725167102ce035817101f101ae5448c6100d502b6006871880d70df4544813f109a0fa4059850d078201ac05680bd070902b6426800d07d20a8c59880ad087e24bc3ad8b36887f1d6c39d40ad801a0a8c598800d15ae0034570884d001a3f1c0568c5718f21c2437188f8854701ac1f4884d06fa14341e0813f017b04ac3c740b3951200341f482a3070a2cc421f80b30eb6104a059c00d15c204fc426800d1f8e2b7c0208d0d17f21c1405e80b315ad10fe0068385166231543ad8a4c870b399470c8b6685472a241c282a2882735844f740bd91ea23ec05e8e27092e2d221c2c12b027e21341f4837d061b0efc3c742a3951201ae62a800d14923864521400d80d61c6c00641cf8292293a07cc37d00bd00361be800d1512315402f80f901d624bc51b40f9801a0df402f806b01f20f5482a854f049a1c7a07cc00d07aa01ac1f8870517f22a241268c551856104c51b406b86fa01ac02b800d00be143412681e303961eda035c06b06fa0034544824d00be1a340ee800d18aa03e40e7837d1512017c7c380311f1a093415180dd01b22d8c5cc822516490a8e0188f8d11c20df41f4850d00623e34544824d066223ac1e2830d0d01073e0068a8918aa03e47c380311f1a09344ef8725070903e654480311f1a270412688c901ba036453c8a51206a29ca035c00d00d603e41be805f151209341f481cf0546016426842a386fa017c1ea82a31f1a00a44718e1f1fd10a8e1be805f049a0f5415188e301ba2bec57284ed19910a8e1be805f151209341ea8fe90e0e1c3434786af0ea636d415180dd209a093431042a391c223ac6e5872511e1073e1ea83e9117600a43f78f8d13ae3fa438389d50d5e09b441d40f980d6003462a88c91372293c0a48cdb06fa017c544824d18aa0f5410b80dd146e3fa43868a45039e28d2035c00d06fa2a2403a801f8d1a06f2006cc61001a05c462a806b003e03e451b406b87aa003409f884d18aa0fc438386e719161c1429c891520ce3fe421b85df08ce1a9446784110eda2442006cc61001a21340358b85125e23ba035c3e9109a0034286837d078209340f18759001a01ac09f83e9109a14341be83c10eb61e3c09588e080d70934426850d03c60fa41be83c118aa1d64464400d98c209341f4806b001a016457c417b82561e42006c06b02f602844268af9001a17a44f1400d801a231a035c17b05463c843ad8b1900d613dc57d8af715ca215421e812b0c2101ae3ad8f21109a09341ea83e90d3a10fc0358b1c887f028447588f111c204ac61d42a3909a0f54151843f1176275c4f2806b8a7e3fac3828d9300d510fe151817b014201041118cf3001a19d433b86af0dea3aec57d853f1b9624143568ae5092a11bc6848af6854705ec09f884d0ad610fc45d82a313ad10fe39280a1163233cc0068bf915ee1c1471383ed15f905ee1268c5507d210fc0bd805914b105ee21f8c5507aa0fa41be875b02f628dc51a8a450b82372a0bdc75b109a13dc6808a5307820c840bd443f98aa26e44268c55146e17a4464401f803e00ec29c83d50dc624540fe87070e0a1c2447f8f7d087a110421f8c8b0de2198425b90671c9601742cc85e6933f315453b49258b623b3a48acdbf07e11cd66568a588e333154524468d82a237922c2c7350e321612209c54f07d201644dc40b3814200840d38c7902b23bd40598d76834f01045f7400d804e1a3402083d519e619d433b8bf90dce003437a87050eda0d9c0d38e6d1fd2104a45eceb711672fe4734487f824e054461582b90fee19d2433c1510572049c08d45e9925e00846f38cf31dea0d9c33b8bf90b3a198437a87050bd23a0a07cc02100760f543718f171b523ecc38287090392167437886611c9603e475748538082327c46e8adf0e4a2b8a41dc9df1b961c944f248138e4a2d023edc21719b51d660e588528e7722f402c88f485470a8c47f45938076007c07885930bd91a061ad888c8c7b245452c8533171517ce1948dda8b271a046b5437f80423eb2151c021073a0f5478b81af0be508e62a182a3184a18f41158238837b25bc02fca8900be06f41bf859315ea010458b8759193e19d41c9868f195636d451e472781e227022c9c59306fe06f45448b1915ea153c393860703b91c9e58b80570e4e14cc51e4593837a2c6457a859316351c9e4e48031028a10845e4873b1c8a13545378743019d164e2a184db0c323b3c22f8c5e86ff06f454485930e4e2c6457a803110261f6c62a89bd15d220ec464820102620dfa41dc0eb1479204e39281dc8b2706f42c98a888fb70ee44cf459396321f6c2c9860783ae27722c9caf518aa1c944ee8a3d0c0e007c07884950b251f6e39281dd15e913468288914837b2a2426881bd0fb51fde34786af02351f6e1ca8041193e2c5a0dec4d10ad6) (q (ReplayFast.packedGroup 6 0xdfe1098f3286a3158432984608683085420640df805a040409d82fb08422f2421780de82c7058c2e9430d801e2f1a157c33704aa37540c342a3801a2c2a149c1e30f4d09de12788b0848309042bd427583c61eba137cc851661098e5b085470d362a5212fc8e718962b6a127cc4b12c908e614686dd0d9108ce2a1840d17ca30920f8ccab170507ae0ff8fe283af07ec3f141cd900e02620dec1ff0b0506c60fd833c8303108c6c741798886128c2fe8a08829f10ec13a408d881610ba03dc1eb04b10036046807b003a00343008def1c6605e456e8b1d0a86400c273407b829e01ec0bc800d18162c743928b1682f300341ea8b1b0e26044c383407b801a053c605807b07362c740bc8b1b0a86400c57481ff030219a4675418187aa19d4379870715a505e61ea87131bca14e469e84750e0d053e303807a826b23c44f28d49164901ee56e800d0e261c1c357866907aa105c0fd8f01163a37a4618807b003628f457a812119562f242e28d211635041e6368e051c3503d62fc84b1204a381c2b240df89be135c57540d3898e34ba017c74f08cd0036006802f12dd010e22383d2805f00bc126804307d60094354802f00860e540eb808a80872c640218af501be097c0698a3d1c262c6a069c04301be00bc00e803b073a09341ea909b0cce19ac33481070de21984383846b1dd6392c02e86931c6e034c07a81af039a16143534107873a19a43838f71162d037e0178b1900862bd41ea837d0c0e010408388e90d3e28f4011812f19523594334814d0e0e037c4fc8b1e820f2c5c3038041193e11c41c98cab1479010e57a8043005e2a2458c813511d2053c1dc810702a732dc58e4135873a2c64017824d14221c743348c0104062c6c709851b147a04d4574414f91d2353458d404395ea00bc58c8a890086080c58d851b09cd010e0a786070086383c4ee414f873a181a08ec06513b9037e1dc8b7b005a0dd420c8a6f09aa13740ed84a30bd6184c37d849306a20d0406f89a2820f00b44e640f989b6035e6fd826281670ae4574402f95ba0034017896e815b150c637402f805e0f541ca8025210500be56e802f15e9011e33486af082d00be58c808d005e2c7402383d516363534474839d003a420a023cb19001a0df42a78209015a02cc4ee8047151223a434f83b916f628f4263812f020d011e2a788e9005a1a7c1dc8d49008a2dec1ba8a3d00da011c26384e31ed635bc0af810710ee1ffc3f887e70f4204d406b40b38a6e08241ea8041125a08a45f686750cf61ab4327866919161c8465a83f300f641742e58255053218b42cc8180805f2b74046802f01662bd2075cbb7179502f61ba80bd06ed02ce0068b19047202cc01683b91dde0dd405ec4dd09aa2812059c8e9015a2c6a017c02f13b902b61ea839d003a017a017cb19016600bc57a8d4d163602b456e402f816600344c3800d1a9a26a4777800d005e25f2059c08d016602f459988df15c21c740fb8e10817b237c101871c816702340568af5001a02cc47785431c2218643028214816700741ce83d51e2a1b8c7f18705049e39fa056c3d515450236006896e80d71f844b2405f84123f8a006c00d073601d41be805f109a06f202fc00d073a31a41cd807506fa31840de402f8082131c1ea8c8c803f3184544400d80d6023400680ad02e231541ea837d00be1c4c7198ea70e0e1c140758bf9146e29146158031137226f46278b9f15d207dc0a68127055d00360598e6501660034035808d003e05c462a837d00be1c4c38386af005e00a4032808503ee26e429c8ae9057202f40f9800911b900be0b8837d00be1c4c62a83e9119222ec451802f017902ce00680b30292293c46f40bd8572080429c81230e0e1c1435782af023a07cc0a9814f03620014119826f02f102ce006806b0a9e085c66d88de803f02340b8807506fa007a046c08d015a0df45448e6518c204fc1f4884d15d204ac18640ad801a2b72046ca89011a01ac62a89b91e4228fc21e8c55109a232430487070dc50236544813f109a01ac2a78c5507aa02b47328cdd18c2021c00d81f7119202cc51f84a511561a9404689cf0822177c64586e720ba3bd452d408d827e0232059c0410a9e0f5445e843d1a1a1cd433a408d9156023467786a480d7003403580bd01f202cc02b8029137a02145b381f710fe07c2059c27701f202f4059850d00d605c41f4837d05460dfc1498533125e36b45f08b8f1c72224c6e9437f80d602cc07c82770a1a31541ea83e906fa23bc01d85ed0b2624bc32e866108221bc43848e4b20ee109c3978b910c8218f2151c123014230ac6d381a70cee2fe449d86f50e0a368475d90771286109c320894484ef267c07cc0bd19fa0a8c05e82111cce02cc035817107d203e413b837f005e23c44978d2886ff399c10880f906fe24bc6d68a0086ff399c10880f9118509de1088e6701ca1c9460f84c706fe24bc13b437f9182301c46240f9824602846158da7034e19dc5fc86f50e0a368483b837f01f2245a1bfc725081a24fa151c0bd0422313c05e8e67016601ac0b88c5507d20a8c1bf8385005e29121c2c8b91c6627121bfc2111cce03943928c1f137622e44e184c706fd0a8e1f480b30a1a02f4733837d07820844035817118aa30ac33b8bf90dea1c146d0907705461b8c46842a381121c942a18e3b081a) (ReplayFast.packedGroup 6 0x524302881100fe0b1c05dc07f050e0c5c635830880ff0c1c182829f18d5000e03d800311ce01fc056807b16c2000c220825f03c63094222844718c201cc6d785cd0a823b3c131835b0d76107c140881c80ff01ec00180ad08821c9403f825f16322b6c57989db161a00841d28223017501fe03d8b61000602b4220825f03c61c9461285cd15b607e415c884500fe206c093812b150e04dc51d407f827e014403f823d012e0bd466180e71d1a06aa05dc03907ca3a0c339808e80f713dc03d80ad0e4a000c15185431632239458183a707ae02ec1098825029220447cc801b098e3ecc57840bb854601ec00188e5015a2c641d380dd15b2312c0f18ae7184a17742e680ba81bb386407282111512276470e8da7147102ee15c839480f71c94612844500f6104c0f3854080f702b42a1872500062c6403d8143042617ec4128811003600c426380bb0eb6037205dc0bb1f6a238a06ec3a701ba0f5c7d98a851f0e28da06ecaf7151611e4439407b800602b4220807b0e4a037447588df11c222ec08fc1f9023d03760568003088201ec58c81e30e4a037456f83d719be0d1a03dc0ad0882309439280030b9a01ec47588df11c20ae413688d3026e04fc23788c880f72c641d380ad184a150c2e680030882078c22284470e4a11d462583d500f6115442a87ac80f70f5c3928441184a17341d3847500a210dc0108fe91f661c1c38684c7196a150437c807b0132304c758407b80f607e423683eb152501ee5b58a83066e01ea1eac3d516c511d65988adf057211d42368a8088eb04dc09f8a3308df04ac3c6446d9ee23a841614455806236bc1bd845388a61582220cc250e4a150c1088e3b081a345c2808be4884f088c4ef44138a8613ec5f243d585721eb2159c281056502b60568b0a861f1efc3e082cb0f8502b61518b0112de150c05682f389f630e4364830e815b000c05688e881770f5c39288ea815b02ec05682f2868f3adc4e94341874e007485242f396320e9c00e8c25088a111c39283411b5e2b5c0fd82f28683150c0e842f397fa2bda056c0bb16320e9c056423387ae2c5a056c7250a86308c05684c71a5e1bbc1798bff03ee159411985011a2d02ee32180bb068e07dc60f83410d410d1e7918b19074e007466b86670cd22fe438383d50e4a429458c83a713be0fb41a389e687ab02ec79189d71d6e1c9457b40bb9e46190c58c83a70a860d8405d81f71c76307c2ff84c709ca34bc6ac84b90dca15ec5fc82210dc204b44ea40bb9e46190c58c83a719ae02ec33489d50e0e04b41ea89e70e4a0fb44ef440182ae04cc1cd43eb8666125c66a43478a820d0626f84d70e863092187c54307a634e4115854083a3158430280ac820b05b4073830e81bb312c3db40bb80720e8c00e8c710a32349200bc42708f5000e585801700ca037400b83410802390458c800307421c940e880bb020a049476383d50cd211e462c41b1824a3f52082c1b1151502ee0e88c25088a1c947208b1900060e84022897107ae256c7b8815509323e1c38280bb12ae1bfc4b38e6b028e109c3758e951a6a108c359810483630f5c0d84003984a1c946f1896915ee0f5c0e88a85024a3c2424c800283a3011403281d080073f5438380030d1e11b20e8c23f19ca07446a3434180ca2b7217acd03012d0746612844709120b1c61284450a863a5469a8d170ac238ec2d88215068e430a0cdce4107d5005e58589dd0802390400b8b1881771c2c05d401785ea005c220872502d600a47c683db0336399c1d08fe90e0a2fe46fe80011f66131c2a0854706b611e40a884b5107d066e200844103360d044fe419b8802150c22083d3002e378c542854307a6378c39284371cce012c0e883930716109c5998af702a2104c394867d033507462a183d31bc61c9422a815108de0744382446f87ea12645c044558a860f4c6f18e671665104e1ed8157093211f21a0c0290682150c1e98e671c82012c7b983ad080e104c1c544418802005c22a844108de39044e38a1b0742049476383d50cd21c1c83b89e688df253c22ac72512de11042008e4108aa2c641d083db02a2049428283d508f23ae222ac96f088210047208017158e150c1d08c2315162a0c0968edb0cfd110657a84011bc6309221fc3a11631105e0df839086830eb423f42f5802e2a220e8cbf90337088c747410d893a12645d740ff92d607fc57340c59cf20cfc5b94017909a2c2c4ee84011c8203fc2a180170c0a031457a8b19004a0f6c1d0843b1f523eca062c987205e190c7e383db07e21c145fc896512e2088c08640178802005c72080ff018a10fc4b740c592d21c945c0834115ca105c57e401788021c9400b896f162e2ba451e81ff0e65005e025802b020204ec35882f503a2031400b80a5033510fe1ed8b1915ba2ba4102833c882f04b420b443b804a0e84852441787b6125c3f48ea283c308542b440ff9a9a10041d6804b1ee60e2c02a841901fe07847e389270bde085471d441380aa0786274806f03c20a2c218440b85462e52200c2a316010fae1d68ccd186e015460643d58a82103426381f71b21066e080802b1cae066c20085f3195d0ee67e782390c4615f2150c1011792108409d86d9054203220dac1b503c10e762c080c88737126c81541a7834e1fa40018cf8872b0f0442740dd909a03721c2c35b0f2d))) (q (q (ReplayFast.packedGroup 6 0x223a124c0510c160f5c24b824884b304cc60042498e0a005c2b986ff044213ac5cd8481072107ae10784408323083c01283f31faa1c1c09086e720163d2c70d417b892e1fca0afc15f161a057c0f58003032209241398af716c60ccc0bd884d04b105ee5b182e705ee04dc09f830502f6233a182cb630746216c71b42f7916e372c1d18dec85cf26c409b813f02f629f2139c15f032209245b1827312fe04dc09f817b149509ce0af81911c32269212ccb63057200343ef8321131d09263ad89708323057c0f58629000606445b182490666081400682a5004a2ffc3378cb504b209540e28221060a10e41c982e71a821f9c17b807084932d8c139802506720924475811b825a07fc15c8b1100fa088433786671a82309c5fa814d023509261ec824886732c44110800d060b38fc5d6427396c62cd4096806512220ae439587df06422dc20c8c15f03d618a40018605028209cc152819105ce0fb4400831710060c1431683390fe627dc411856085cf0f647f781d68323009400681410c0a13543148bad1e0219ac62b82e7127a0fb422a8ce5062e0c1428082890322169485742e78c0a0e8c2728ef4854b00347838b8d16e2075c023805107261d348314273800613540af8b40849307fc6a1415f8492057c21e83e306e10656023874c82bf06540af8b3c832b057c1e681eb02be000c26a8b610492182c173862900a2408471f901d069e183444a8b61057a0654444827305960a9444043cd9c322662173c1ff0a7e2bfc21e82b9025a0f7a171d021041e40420afc1eb0c52000c17184e30c4a17243b1860d07da057c5cd8e49077e391c44c889b0c6e223200bc051092e0f8c305870d0e0a15cc3a986ff09d629b41c883cd002d0b8e0f586290006138c312860d02be2e6c15fc00d15e106567858e3f0ec220dc0ca889505c60b9c167886f115a0afc44445018c521d8483a8991032a0ecc14485c30fd5138e7e0824886430c843b043ed8c4a18340af8d4084930bb4124800309c60f5c24b8afb07da2bbc4bb8137027e05ec52244e38006092424b83d715f61d6c4d583ed804a324a124c00304922eea194c3a3192d0926124800315f60ca41eb8497000638644bb81eb00ca000c47883a3203e325a194c003168d09260f5800304922d1c3ad86290006083c1a4869904d61834271850d07420fb438386e7135618a469784c7065215a2271c20f163200348089021160d09260018afa83d7138c58684e303d6145c28085150c1627ac31480030eb62d8419985190c1a092444a451990ea1724438451789c6140428a85190a2d13a610284e88a33276c3b2896c8a2f138c579451583d6138c56d450185da138e27189df0a02000c0f584e3179e08a4282c2450f9914060f58b4109c7138c24b83d709a21d6c280850513aa0ccc42d83f28a0b182c1eb849704520fcc38687530a7e15c2280c1eb13a607ac27184d1109a0f5c24b83f30e0a2fe439c88de89c7138c4d281eb09c6000c5e78adf13be13b63b28af689d31b045ff44e3800607ac2718add12de0f5c24b83f309cf011c38344e3892e138a272cc23082227da271cae312ee2bec4f2802503f61a1a0f5ce1903d513760508c3a83d707ac4b744939b8e335a176c003177507ae58581eb05da2c5c2868c7b00061344305849311d113460018b1c85db2bdc00184d509c6125c7838b870c162b944eb88e3003a0bb41f941eb8006135426884e509ba2d8c0128b2516320f641d081ea89bb125c01284d509ba279480f868689cb000c31484d109ca135427388eb164a277c3b98b1889cf0f5c0018b190742139c30583c71139139e478901f1a85134657b84e309a11396554861f0ec62a82271cafb09bb182c24944d189a22bda26ac6290c0a400c0a0820f0692409c5548d270fd513462688afb0c160f5c24b8ae513ae238c58c801d0cc60bb67ea86870e1a0bb4171863a89a318a430290032016083c1a48aa9044e168c3f54493900618a42e4861f0ec6183464d8589058e32241344491807208b475642e9858e172418b42d985b2209c42f82d510c90b6624882e905b221e2248c83105a620b223fc18d0c2d0ce640088030c5618b43ff83390fe511ee5ce847b16f909463db87e704a21f3223ec461032e119a23dc9a10cb2285223ac2290f9911be312861f050e16242de446d8fe61ffc318880284c7176c131445580ca3e2a224cdff15a9111e2248d80852f167c14b42718b3609c2220c1471b0510ee1028bf0886f0f44248441387422c3a00ac3ab0029102e1aa8e30816b167c05a440986d629c21f5c5150a2d0f563e387cb0f910316062833f16d90e560958958868f0d1c4ff8151154d0d1e0ac815513950cbe5eb83a117110cae0108027004a22ba194cc51059909ce1978273081218e440243178ffe200c3158800861f228444f862f111d0c264108b3081cb03945b043078fce1f7c1688800860b1f9c6b1880085e70b8c16c87d885b70e9463842cd8fce1ffc3198802858f20043ff86370fcd037606e830e854707ec21d426d81c60062131cbeb1eaa0af2109c7bb0f7a1ee20d5c3290bad03960728b648287164421840e587422d3a06ec0dd05a63afa06ec7cf05ba1f62056c5c70aae1f5a03dc07b10c20b6c43e82d3110901ee19582cd10c1000e03d840b0a860bcc0568c25088e150c00181430426) (ReplayFast.packedGroup 6 0x2afc70686351d221d0c1c98ab3067d0d0e50c8047179d06761c99075067d014e25881011fca1afc09d8c65077a2afc706819d06860d4c2448be900a5011e11483e70a7e07ec023861d0cea1152299c6690dce0c1228cce711f3d09fe13f83028a2f0c743234515845a104a280ccd11685069609c81a489db2a5c47b80f1149113960068b3a886b0f5c21a40b181622b72271c0270256028474e8993190d066e1d189ce8163066c0588af4890303c452a42e985d21c1a237c39309d623b201eccb50ea62fe401e433d954627f2188c02106210b1e012833d074208141638da88337066c58d42e7893211ba0cdc19b00b2279c13d830b027e0164585848103362c5c1eb84b1118600841d18da90a7207f45bc4241892a346a0cdcb17161612040cd800d07ae0904173850d09c61f841d190c489c723cc3bc8b2e85cf236417b88f2833701640cd424181622c2c185848105ce09dc258813f00b2138c12083930fc1138e47487791639120624084e180b2277226ac00d13b1120658b8059061621340cd447d85322f7223bced116c911be6828f0288ab000460d44359972326218ec64d063a1912211c00d17490cde5e983a7126902c60588b1a84ef0034580419b82b205ac3d040b183ba2c2c0ba81f1033602c20f8c00d131902c658581f1001a05d44c688b512c202c41d581e304ee1eda058ccab021202c44ac42af893225820f8c1f1135a2c2c0f8800d162e24e45d483d717660abc33783ab0ea60cdc510829917ba10262a58c3e866f0eac19b8f1117b90abe00e805f074e2f5a0f8cb0b162e25bc0f88209001a2c041578670880b1cdc2ef8c7683e323a40f1820907ae0d84625801d108e017c10f8393074e07c40a08a750252207a1efcd9d08690f3607886d486e312c40a0834d06e23aac62381a486e312c42fe8e72869f1634270419b9ee63e5c0cd840883771b740dd8d98866f0eac47684eb00a2362c619431587ca2a8a176c3db20f90ba600490b885cf236483242e187b62a8a16ac42308362672120c4fb00aa32ec74082410862101471142c788223aac5b342af802a34ca155c00103d90a864248d78853311dc0e2822904121d24263852f09d641bc3a687550cd219f442e427b82d63cd43d041e9845241ba0d7c029076636e20bdc00d174105d61048656807b082429b822907ce1d2423b8c1b0ed624b459082990ade06bc782803d062a1942058c0f10f0901fe314817500061d8c7e0800d00fe05d40bd80b1000607a2139c01503cb2a6415a41d59f2e10247b940b182f618a425a80030c5205d43b18fc102f6000c31481750ec617fc058417580fe075430c862909b605d40bd84b51c0a3b3c4fb814103c10756001862904f60ba20bac4970c5205d425a87f282eb05d424b807f0c52000c139860b0542075445081e51c2617fc22e883718c60a04574888905aa22020f2c0030c5201fc0ea861907a2079430c83d1115a3d04702888108fa22541708ae8854309cc30582a084f701fc31480031ef231042d085c30b7638b475e837305160a242c6800f078a10c413d8390854318a400182a10ec6200a150c0030c520a8440185c9058d0a86237880284e709cc0fb807f19fa05d41eb8497000626ac1f987070cd2335c6f48a45054223c2058c45d08b216ec3c882cd03320be43c280c90faa02c453c4273800601fc0ba8cfd1cba1f120f4c459056a2c1a0f2c7eb1c0a11f20eacaa90ec618620bac1750c52000c1078abd092e12d415541758006135203fc62902be05d403f80bb03aa2aec59f833704e60d6c0018bc316c6089415c81e483ab0b9c03f862902be02ec24e81d483cb220c79c8870817701fc0ba815f000602ec5e18abb13362cfc19b8191844a07ec0238d12817701fc173815f0c5202ec1ad85470fcd061e099834e8177000c0ba807f05ce02ec30281870e2e1c1c33486e7060a25c20c3c17500fe0b9c00180bb13122cd415284ed13fd02ee006849d171a2d2c4d88bad004a04947638fd50cde19b41ed8cb50576288c02881fb055d01fe0ba8b0d032205d40af800305ce0dc424e82111c3a399c314807f16c60cd409380bb093a003438b870f0bee062c0c3814d03ca24740a88761118907960788a63189a1d844e140bb8422399c176800d1b622eb400781e480ff084470e86052006402c0a4807f017607a21b8c17517010cae0ff86cc861f0f9c6d2419182ea06445da42f780420c3a0c8c17502be000c562849d03222d8c19a82f70656049c4d2834f804a1f92195c9b1004a3b1c006866d175a0aec816814d02a2288c6658b9a85ef0cd424e8989171a04b43f28717003a1c3c48885f700ca0d1c816419182be18a4302820f204a06440908fcc8323000c0ba815f158a083c17b900b098e2f3c0c8806508820caa0c8c3d9093a1c5c0c8870512a22fe40a8849e86570f6419587e5116e0c3e1d18fb28557083c30290250c5211843fa82ab061d0bde4c48b8d0882049452b80230fc90bb649e8c4d14450b9e0af8175158909ce31482f682eb0b9c13982ed0a7e0f8c305849b087a05540ba433982ae3e046b8839a86432fd46da427382be0b9c55c41d5896a07541394305804a2ffc33f81f7024215a48128f4c85ef12d40ea41e580ca38fc3b082f5046a0d6414580e717ce09ac762852103c90b9e0af8629096a05ea139c35b0a8e)) (q (ReplayFast.packedGroup 6 0x2fe4248413591da01440188fbb010606fc09a876084db03c4530421f87d22dac03f8b6283db0ffc64a41bd963206a60d483ab085213ec216842b0a9615e4364861b03a629bc29741a9875614c420441a58e8237d47ff41998aa22e0a0c8c2030aa105d6101834082c72364088879c82bf05042f886a4826b02fc00c40f787ae2f3a058c3d708ed01be0068a38807b19bc01e866680a72b7402980b100de000c0ea405380de000c029815f1a92213412280f7170e27f4023898681ef3f1c07b8a1f129e05d44fa40f79f8e11d44d5813516d102c60588b3b001a2cf4058c06f016203dc6a4805300fe35240bd40f781ee135405840f780de000c04480b1001a2e9c1148162816301bc07b8d4d005a014c3148e2d0162000c50780451a920fb42368317059a18141ab81991a9601a20b1c0030a0902c6044806f0006091405840f780de000c029815f01ee21347e38d49001a058c4a58a0b13e605d6199819082c721340b1804703e1058e006884d1f8e26545ae8b75026b0ccc11184e881ef014c037815f1f8e2d84199884d1a92000c07b894d0322285207bc05300de057c7e38b61066621346a481350452058c07b8b6c82c724b43a8867a81ef13a44c540b188ea2c4a037cb1b00de04f41858adc80df21340378b4500de2ccc037897d0e222c2c4f6800d05da2cec489850080df01bc5c2806f161626a43888a1d01621c4450e800d174a39040238bd881630a8c5e9406f80de05d44c3406f92de1c44585806f01ee0ecc72089dd05322c72037cb0b1ba21c44136405fa0721f82029c84d00a6017c03789ad000635245108b49008e2f72037cb0b00be000c05881d500de1392058c06f1616017c0298d4909ca06944be8f451f8e110c5468abf166227a409083db037901be02f800300de0754585800d131a2c2c02f800300de02c400681ed174d02c66a681d511aa2c62037c0531616017c0018d4900de02c40b189870e0626ac71b87070dce06a43b68da90556251a0d4c4110505058e4c389ab1c6e1c1c37381a8816301bc029805f1616000c058406f80a6017c585806f034a058c817898682c701bc02f80031616058c02941a5895606920b1c04b095635241c98f1b071610b42158163043e27f4152c3a11435087e0238207970e0e845ea40b19a9202c450f81ed87b2075a058c0b1045238dc0f6864f0e0e00040fb866900ee048460140b1951a2bea037cb0b001a2634585800d00be000c0298d4900de281c1ed81d7023501be00680031a9201bc023909313f501be8668b7480bf017c5a2805f01622c2c029897d169235244f684e5040e01bc10f42079a9227b4103821f996e2d1a103c4e51a9215ac4f68a49166635b4280405f96362c2c02f8053040e07c44d6806f03a9081e58580531a920b845108053161602c402f82e11a92081c0378cc709d6270450f83d9004615da103c00d1a92281a02fcb0b00a6017c4d48b851a9228745ed842307b612ac0258443058e3cc45e983b30d160e34216842b0549017e0588b0b00a6352402f800d040e26b4104832f14ba280c011821f21490cbe5108025041242941c9832f1c8211f202fc96f1616014c02f833d1a9227f2152c4ff09f20a9219ec3db1a920cf202fc2091a9237445ff866f1942110c02f8f3105c2012c2558d4914360ecc3458e41071a10b450f84ff08090a966608c7704363c9202fc00d19e2009402f8aa3212509b61708a1a81ef00341708a0681632b7402980f7163e12ac058421f87260cbc14c8e411725081e4cb8a0d16ee0f6c0128cb100bd03de07b8bdb01ee2dac1038053020202ac2358171094a015c10f826c81ef014c255846b020202ac0b880570f0a03dc3f9426d90da03dc407420587163c7c13641a587661a2c78d842d0856058e27c84ff1982165420e4135800611ea06fc4c906f501be25583ad00de01545fb844302c501be7208615009612ac1d6806f07160154325842d198102c61a681010349014e42680b10006014c0ea80df03e204d20cec00d132904d64cc80df80a602c4585800303aa000c6a681350236003406f8ba914c203d401181f711aa10e209ac00d1745037e6d180de82370034583405380a6046c0588003134a06744d58959026a04840a084dd1305067609d81359c4e26b2029c11b12fa046c4c3811b0162000c09a89a5135a26ac029837112b2260c0508395187504d608d81350162000c0ce8970835317e4258813b1af606a4706419da05e253c4d582291ea238da09ac99902372c2c102811b001a2c0402283b3202d046e102813516922ccc1b88b31004a046a09ac0b1040a2c2c001813515fa0a94006805316de29543b0843d029a2b0209acb0b01620814044800300ae06741ec83d7026906760588003040a06740129083161508160588b0b040a2d24258833f1c4e04ec1a18b3512ea34dc52343439c4e04845a0867f0cce1fa44f6433f96663d1400185411e8a0f5c31a4205961602c4001833f0aae02c400183430162000c58f84b10bf2389c090813b028219fc3338bf50aca011c4fa8ff9040a14d43ae822b06a1159653c8d3b143d0cfe58580b100060cfc2abc9fd08ab011c5c3433f81620cfc22a45418c6a11de1ed89be88ab2f2c50c8bd107420f6c1a9c4b10c690cfe05883d7067e04840a0867f0cce19a43838fe908ee286a19fcb1f0962) (ReplayFast.packedGroup 6 0xcc65584211792033405383c4813f05340068c010cde199c6138bf501462b04301811914c22d5c04f8033028e033206fc443089600341f48003013a004c007804f01460ffc1ba837b19ae0f1473d8a6f0cde15fc2078ca10906037a05eca89001a03e41c983a719562e8c15480bd02ea003c6c240f99512007407c814d024a05d2053c0a714dd05d60068c010cde199c3348c2717ea1c1c19589f916ae05e45d440f9801a0fa40018cf70dd207b207ac01501ea005406b896f02be03e4119876703222b1c04a8bca81f308ec5cd876707d2000c2218e39014614d42a4817b072605d407c801d04063cac67386690bbe1c1c7de8a0881f315441f887070cd2322c600812101f228c20bdc2671d8905d611d8b9b029a1d9c00e8175079205ec795866f0cce19a46138bf50e0e41dc5eb82df02f22ba20bdcac11e5628bc33786670982309c5fa82df153905d600e82031fc5057e1f48f231a3a0f145e3800f047a3474791837506ee107c20c86dd0d0a285a06bc0d7001a0fa400a8003170a2dbc0af801512de035c0bd818d13fa0f6c0c8817482f713ec4fe801d07b614e41018f2b0c3a199c334822117f21c1c5de834707b638d45138aa482bf035c0068b6f01ae27f400a896f01ae0fa40018b8502be080c1ed819882bf057c10183db19ae199c5fc8bbd02b22e020afcc7d09f6241c0e983db07d2000c3b48cd70cce2fe43708bbd044205345e089290a9210ac0af858682e714e41018df081af00544b7827707d2000c06b8a1d0352041c00e8a1b0a72080c7958cc50aa219a42ef83d70e0e28641fa8443092a282206bc3e90352035c001817b066e05cc564417b87b606a40c8803907b605d41c98cab158e29d42388ca9025e2f2c3348f530e0e05344fc8cf717ad05d6563820307b9035e06b80f587d203ce0018b1a81af035c0de8175040615441eb8a1881af12940de83a707d2000c4ee801d07b642940cf834901e502fe3b78982806b0144221842b07a615142ba8b9b090a035c61080bf030200d400c40d5878e02c2065c05103ce10ac7938ec4816340844768ec505160a24696406789620d540288df7204240742dc85d8802b005457a402f8d4214fc84a401584ee02c4033801502f625bc58d802f019603d407b824901aa112207ac3d901ea0926081820b11da0dcc12482b5988609ee5cd81e58522411a081c41f0832381469a83d309ae114a017c01d00a2408471f87610516040c1638221029a07940178249072609ec72e8fe307922b0453c427b803a0fa41ec820b01aa2c4469f424991da31141b940ef883e10647028d3509ae1d72065c051006610845e480ef09be135c69a80a700320b34065402f841e18140a0802e83cb014420c80a9086200641b68ec4820700cc2108bc90276040c17d8e451b5d05ee00a817b02860792105c393003a32541f781f70e0e19a4600812102523484804877083cb2f640f2824917a6082c53b424988860f4c4498bc883cb37dc547417b828626a206bc44301ad050e22183d31c0a151422180511c7e1d842ba839101af10ac2428d350bfe118200ac3ab002a09cc4768ec507a613e40f2801507a60eac47684f909fe3b141398143178a10b42a685d11352030c5ec801d159229dc5ed812f0fc9030e251873d0839019e0bd896f04f6030c03382031522335c334870701ae3dc459240c38a9e40843b0828b04920ad41018b2507ae030a15acec507264064520427b9bee2c74033c54f07d20f640338d750aa22b1a133c443085612142d584610be2365c5e4814a8493122415b417b82f60eac47684f9002a0f4c762854f03cb15342c8826682f7153c0a1801507a614d41d588ed09f213fc2758ec5178a10b4215854d0ba205ec58e801d0a9e0fa41ec80671aea331466b866f0cd21d4c383856d1e06125431685b5159a0d2c0a5417b93560fa4033896082870eac47684f9002a0f4c7628df720420a2c0a1854c81d719bc33487530e0e41bc2378e36816309dc4ee80b101d62c7422182a303ca2c6a0b9c1731d15041e1d38a1a818715445ea40b1818607c405884d5001a32dc5d340b1801a281c0bd81f1001a041c5d380b11c020fca083c497174a03545d440c3818603ae07589dc81f310845e488cb08cd03ae0a9896e81af0e9c5ea407f87d226bc03f89b48187035c58d851b01620fa406180f9024225bc00e80ea81f318141078107096a0c5a061c51b0c0a083c058814101f2007418b84951faa0fcc3828bf9028204a406189b90dc208b452240f9828218141708495062d035e58d896f01ae09ea07ac2ed01ab125406a875d1c0a246206bc0d719c20ad407c8333043e107c2f7845f05020b146e740d7816203d412480d501ad09261f48d3f0616092433487070cc503d600e8fd507e61c1c3348cd703ee03d40fb812902421dc42108bc909be135c1978c63043e0bcc17c82d88667131415a432f8e86119a157c2af13490c5e3a7846481d730047ea86690e0e198c075430b825a3002176c4791526125c54542e189e20fd43828bf9129e12444d542499796125c5eb415d84921c5a057c0511c7e1d84359815d132241cc144839116be02ba166cce100a20b1a0d9c1b3015d033606380cd19461d5a065c03318ce12f46eb8ca301950b1e145828912150aae1d38ac685470f642488bf916321c1433142998e0a)))) (q (q (ReplayFast.packedGroup 6 0x5b40738be71d8a0bac3a2835900ce15d42b383d280cf148413540119b62004410880871c7e38e405d80cb055a15a422f8446802f315400b81710212025200bc06701622a2471f82211cca3c8c75881f7163a0e8c06a801716c62f341ec90d50a6e1cfc7fb8b1681ab2dac59683d90a6e045459340b19e422a22033c0510d661d84791836107d202c403380d50209019e0338a88816338fc11a80510d6631547328f211c7205946e684a30e7a042405880bb8aea36ca058c1d30b72086c1594035819200541f480df000600d4058800d01de1a2407c810d1d821c1c3348ec7001a0fa41b080bb132d03e61f480030d120034083898c81df02c401a83e9000603bc07c80ff026a37fc07b8ec10e0e19a47634135874604d40ae81870e2e2d8c383820f128104d601083a3026a1c1c7b88f9f17bd04d633486e70cfe0d9c09984c720162daa07fc36107d202ec1f48171074612d407f87070cd241045ff83d10456348a07fcf7117a103e608383d907d2000c07b40ef806a02c41f48361017626b41f4800302fe05c401083a3055e3b0438387050dce0d9c263875d0a6a0d12058c03507d2000c1d180ef15121a24058800d06a60fa41b080bb161102c61f4800301de06741f48003006a0d840778a8901fe0e8c1e080f907460d841f489ad134a125c4d381a5016103e61f480030bf212c41aa83710c9a1924191813504fa03e209ac4b1027635ec62388be81ff02ec4bc85f9081616e467140f9801a1b3c4c040ef806a0fa40018021074603e409b80ef01fe2b3c1eb8fe305ee07fc263900b153d03fe1f48003006a03e409b80ff01de0e8c1f48361096a0f1c7628e370ec21c1c244904081ff0fa4001836101fe04d209bc3e900060d8405d813702be2b3401083a3204240440ec81f71d0e2ffc64b84110cd6125462b8d310285057e1ec83d717c5050e800855d1a320f4c27c8457062614b209bc3e90006019c09ac10707b20f5c56741078bf20e8c31a84951d82388419440f9806a03e41f4836112c203fe00180d481f300d41f4800306c202ec07c806712c103e61f4800302fe258c4d989b720420b8c29f8e3f2022087c11081f7022900d607c83a3020e2a3401a800d07d2000c37481351d820ca438381f7128203fa09ac00d1a0d041e006898d006b03e41f4800306c200d4065900b12de2ba41f4800307462a3401081330cfe19bc3338c2717ea07fc09a8383020d04d609987e5163d041e1d18285192d03e622183e9000603e45448a2b02c212947e8816518ea118411b8283048d03e66fb8a88802f005c71b40df802a03e458d40c981922772068cac512122a6a064c0c9020e00540688c550746369c01c83a3193e28fa068c0c9020e03441068a89026e28f45748909162d03467588a888193277400a81070192037c10881428193005408380d102be083406f8b1d026a112c221802107460514398849509463b3435e80ed1c563d6c064415f802a041c06f815e813f027c573415f802a050e70e813587462a2408ccda7147903460688b1a81bf3864732813f1156129404386a5082207dc2ef8ef50dda1b9c650811901be279482e89e281bf04fc35288ab19de037c27e411980420f6c0cd4115887a3962083c015074625bc045850d07d20d8423f40f989de25ba068c3d9074638dc3828bf900421b4401c83110ff238f45de80d1053a08c411786c681eb01443b082f501ce105c66140ef86c20fa406a40b1878e26346fb80b081bf38e42a4813f1156129435285ab19de10ac32040d79aba0a2c14780e1054103366528caa814700c435581dc802b005456e40359b660f1c1af80351d8902461398142802b0054474401f845a14dc1ed8e371c7a1c1c38280090d5e2fe473a81f5022a024200ac277002a007c0518af4817b24dc04740a781022a22051cf2313ba06a4630803907b62c641d383f10e0a2fe46fe8a88813f049c0a88dfd0dbe19d200fc01f04ed01be140841f1249007e00a801f15ea1d8471f8c4f19fa317c09a81f7041a09740b7839318c23154084806f1cbe2d9c3c0877f151e0b4416583350f0e1df4759828080df01bc04ac785010303c451e406f952238dc3ef87e70e0e2a0c16890ac803f005400f8af5012a00345038c61151201bc0068031028a02045824095801a281c0068ba718c22a2404a806f88e601ba04accab179238741c984c703ee157a00fc01515ea007c04a809f020e31540188cdd137a2874040812113a21c9c4f280a3093a12645108a1901de0a0a051cae9137202841fa87070e121c3c03186af0cc217dc05b8d5703160ae416e838e813f385c50e4095812a027c2398a3c813f00e401889bd195605141c9808108c6327c59140958062337404a809f159600c466e814502420aac54780a3144a222c54540a388860f4c21b849505320fd204fc03119ba255204ac081151d007e04a801f13ba00e464c8b16812b025458e809f0546041a04fce370e0a2fe424889dc812b00c41d586b51f76131c00f89bd08c6110c20c83d314de173c2ea8ae9012a08041ec81711b3621dc39f8495093a2fe476b8cfb085a05340b48bbd051a030c510409594f211cc50f4015812a00345b780151e46035a04ac01501ae25bc00683e90006057c07a8ba50476027c544800d012a2e8204fc0bd07960f2400683e90896037c04f81210552) (q (ReplayFast.packedGroup 6 0x1f6c0084059802a27f200fc03f003e0fa4077805900be253c0088e41205e01aa02fc00d12f6017c4a5403f803e03ac00a801100ca00fc01489bd149e112c71c808502420b1429a81f7013e2a2406583db01463904033811111b21f742f28ef713f1028e71c8535001a028c5ab409f802200a404281f71c7214d44de844b058a293c09080651512027c0338e41002200a44de8065002a044405989f110c60ae43ee40b3802200a404281f7137a00545a783db002a28a434786af10cd027e0068015169a028c4fd403f8022007c07580ef03e239044b9895b205e0044032894f07b63ecc1f88001020e1c1200fc0eb003e25bc1f4803f013e0164008802908862b8c08d804b07a614d450f83db03fa02cc1d9868b1e3613e40df854d0032174407182170292090423240b3802a23641038df2813f00545c3403f807e073c008403f807e09dc56e8a89013e0fa4270409f8452104c29b801116320ecc78d84eb1b5500fe00a8011007e03dc0d783b31e3613ac04f8e6f016627f41ec822903d21d543a986b90cfa1c3412a8b2102fa0fca059c015154900fe00880f7013e036400a8e6f007e27f400a801107d208a4059839301ca3c6c19684eb0d6e1c040f440b387b2005471b855f19a641b43868511196a0cb45a8403f802a0fac01f89ca813f005456b401f8022007c729896e803f004403280eb0886005400f804b017e00a462a82ef010a293c1e98111040a07dc09085350bb60e4c04f80c311b202cc3ee40c3802a2aac50080a316a5027e0088065002a157c04f8862817f26ac0088065003e04141d9868b1e3610b427f8ae9129e080411681030e7e02fc82e89ad0bbe030a082c0ef002201948178115021a13340828952822b261428a8948821b08042af410797f237f2082c201013d040e5fc8c3520d63ab204fc22d0a6e38dc1748e3c803f03ac544801100ca040c0f88029010a293c0fb8121003e003429c8a0b07b6001c15c8b5c803f0044014801103b60194006801f072601b401b89d907b2027a00fc01f13b1040e00881f1005202140fb80f70236236421f855e81ef005415f40ef802a261a075c011109a25ba06bcaa3152d03360298a88802b0334008801504ee390458c40cd84ee004400a83e90006143441740cb823a0042051c3db017501fe022809702ce02644ae891f048500560068b0103aa0046474807f002203fc00a407f814601fc4b740a381de09dc0088015049a028a03fc27700fe004400a80ef019603345d9866717f22c742a580d704422f02066c0cb0199035e37089dc819b004400a807f1766199c5fc8c9d13b9032e06580ef0ece2c72065c07f00a2004400a8bb31b1603aa03fc27700fe23a204ec195019501fe58d83e900220054126807f00060914077827318960272057c225143d02760f187a90446277203fc07f163502461268d5f0432312c149407f81de024403f8011002a09341f48003015e0144066839116be035c702841907a610c424488490139035e018805100323b3c086827b0979033603980af006201440df8019019a3b3c70280d707a503366028c45056902be01880ae80ff024407781050022005412683e90006014403f80971c7e1acc7bf407f87d2000c06680f700fd03361ec807f8206004400a824d03c6312c028810711da0e4404c8b5f019a0fa40018849086216342c884451eae0f4c086836f022a1254258820b0b76143c03f411588c21f442fc855d0502087c428884705a6212a086c37b1b920062083c0cd07d2004400a824d1c7e000c2ba872d188a070c2c5856304860c7c10a8287063218140a0827e820b03bc1d583e900220054126800320e9024604880ee81970f6406581d681c7387407140ff849a312c07cc1e30f6d03be0088af4819313ec65d8e810861004647480f900220e8c3f080c9001a2e94010801101f237640648bd3019203bc010801101f22f646f38ef507460d9c2ce8dd909f60c440e384f30ff903e600880c907d2093427040ef91d20fa4008824d019201643bc89dc81970e4c41940c991d2032c00883d905ee131c077854f019207dc80440c987b20bdc1d18e370e1a1d4c65a8707004203246d440ef802203bc0fc8ae881df004401083a30a9e0f6471b82f71b521c1c3868cb50ea603262ce853f0192100c37c40c9844a24ac12985110191037e8308a8881ab07ec21c40cb87d21342064c53b0df215c42b785cb096e1bf205dc2b9000f05443fb86751bfa0024003848b03e5019e251864119ee1854216842b02d217d403340b18a32022a033c31b0c9100d642482f4802f05146678e1c80232b7400a83a306c20fa4064803518aa00440338e19002d019e00a80c9006a004462a8e650746019c05880cb1512003408680bb16ce2ec45d58a6502620cd43078f7081772a24006810d18aa39941d180bb02362e7c11d8bc7029a0d64007826901060714090826d0985032e7328cdd001e407415e8eb1027e004404c825d06c20fa41df83a3111a221c41a82cf15d102c61f48015019200d40088c5507460d840588016817700341d183d91c6e14dc81b8b0281630054064803500ce337409f84b1001e22fc5e3901d06aa17641588ce280cf004462a83a306c20fa47908017951200341df810904da1e0a008ce6506c20fa479180511c7e1d843598235002e084470c80870022) (ReplayFast.packedGroup 6 0x2ada066c0bd0cb21dd454b40cb820a2c04013804b017a032c32c8b44819704bc6ad80cd019619645a140cd808211c432c8b40817b0bfc3fd4027809604140838027017a25644268a2c817b009c0448171017a293c0a48a4910d23cd40b580cc817b2564013c027017a042c7e2884d158e2b2454b8a67155d042e4d4802712fa26347e2810a817b009c0448171017a293c7e2814910d205ac79a80cd16822cec5a18db5072e1a4462b8e9b168903360b888d7019902f64d4898d12fa009c05e80cb0217299c4d340bd8082009c4d28d69044607f4533867b134e32d405e8fa71359041e1fd87751f8a21a41fe8393021625840838958821702245278e531b0e1fb422e8ae901de05ac79a8843107a0b4416b8841181220e2083c0271352269c4d284cd06ce0c84372410591d203267ce804a80ab01541d78ee50191040e47b8d951f5624ca080c2231b2a2b1c7878fa72189005e1a48139002d03fe2b080fb8a86136c2be82390bad03de3ba800281eb3de46208ece81df176c2e683d281d710f41f2812b02b50326064858d197901561d7805509f6354c608852a81d307ec68740e581be354206cc0030a863f1468a8f9d01b23e1402f40d58bf212b423280d51c15037e2a180df07a5038e2a183d3149e037e228805e81b3150c1dc856081ab11942348e91080e1092066c24d0f3612b436983848197128484640c5884229aa061c4a11cb503061dd81db043a1d2a05ec3bb1e1d00160978d7280030f9c11688590406001400080bc817f0e4c31f40bb84ca09ac18c81b281731434676808a8167015c07f40b180ae13b2057c12d065502a61e88be481433d8c001409f8512408a031c0c10005017e1fe800280370fec001401987263b9200bcb59034203b40a6801d1c29003604e896f001a31540258a3d11d2054418780f1014202e409186750cf2377420880630d1e0aec58b80b7022e060c35182cb20ad00360068fc5009500364ee8019002e2c6400688e915ea2b746258021074a042a00bc019001a15ac014804b013e2c6457a8add121a2c02006c56b002e003400d8b1915ba23a4580839f183900360f1856b001a091402f87a8802f005c025401993ba02a462a801911d22bd458c83a5023100660258c55003223a458c8b01073e0462054c029137a02140fb8ae907ce14fc09380ba814712842da409f81f63c741d88f1f1dca0e1a04ec067151101ae1da85b680cf1dd4025400d801a097a02fc00d13d501660068b6080a700345dc404b801a2c2a01fc00d161900be0068a3a803f0034589401b80620e241d48edd1e3e10640748ee508610066018874718bd005e5278d0b076e0fe200ac00d1679004655c800d80be003401f8011013a09da008c01713b90036008801b00ca005400f802f12de00a40d78f8d15ba003400c402f87d2004400d80650199006e00b801f0022014c00d8067005e00a47c689ed13ea286436b8f088037004400a806b0766012c1c684eb003e014c033805908860f6400b83e9000600bc0148f8d07a614d4057801b13e901ae0068017140d014e00b801107d2019c02989d080cf007c00b80111cce253a00dd03120c1005600a805e8033095c5734015807e006c00683e9002a006403383d9007e075c00d40198032006c012803f002e0a9406a401b87d2004401f824d00a6007c0018015003601144b7802901b2315407a83bd181e0a44653401b807e006c00c8017003e00441528e370e1a32d401780291f1a36da00dc03f07d2004412680cc803300fc00c84e7003600fc00c800d002a0fa471b8067813a031200cc03f049a019c00683e90022014c00f8003002a03bc0148f8d0036036407a8225003100fe01f8adc80b3005c4f6403f8022005c08e402f802e253a00dc01700b100665cc8b4c802f017c0178017008e2b7200bc01b002e00641738b16803300bc00d8adf192201aa00bc2770022012c01f83b3003e110c345838d085a10ac0df896f00520f4c00c8017015101ae00d809f15bd00fe01f801b16323e7c3868cb50022007c017817112de00a47c68add01be2ba202fc3e909a2007a017c03f005e009400d83db04ee017c44b81b080bf007c2fc805f07e614cc383405f803e00440258495093218d458b83930742017c58c402f8146004200dca89016601ac00d83e90022014c00f826115d2000c1c08b1c8037007c00a83e90022014c130800d07b6000c57d8af105de006c017406b87d2007c0018b1d016600fc1ed802507d200440298089003e2c641d08fa51f3e36a405890a5098e1c1c208812103ee19a4180900b00d6070451e406b802204041ce806a816703ac54440a3830a007e00f8b1a80bf0e341b1838a803f00441f4803f0e2227740088277003e00fc8518e4102a5007e4b7801f00bd027e0ab849e803f25bc00f801100520bbc13b401f803e00fc4b78b1901460f5c46c809f00220fa43888067093210d477c89d281472c6404f83e900221c444ef8413084e2b7a04fcb19013e004401489bd15d1027e051809f00220fa438880b3013e00441f48711002a31540b589b902b2058a059c3a1004e3a7462b87091ee21bb465082c9099a138c34a40a38146315451f40a3899a0e8400883e90e22009c7dc89de813f2134008406b802a00441f4895e80cf0fa40668010807f005457a401f807e007c02fc011039e))) (q (q (ReplayFast.packedGroup 6 0x3dec02f8d151f0a03fa00cc01b11d200640168af50072027485d8d10803300647d5804a806f215c58c402d80963dec00c401b80963e7400cc09d0096019c05580f7003603042b58019011e01bc01b804105ca2e8448d81571f2a00b403581bb00da2ad45d183790f321e7c28987a280df11c458b80198096006476c804b0036284c250844301563b941c9806e811f03041f3803901962bb404740cb845a030601180c11ace110c5d38055184a2e92060c0c101ee04bc03380af01962eb449183e502ae32fa065c067015e01042388bce8183030400dc0cb00362dba07bcadd160204bc67f401b81ee006c59d80cb8046359a00dcca90cce1bc403383610036012c080804104b611c40658faf072e0a9c5e740cb8082032a080cca90cce2fe403383610036012c5d3886902022e82065c04b0112022c1c98ee50096019c0658fc5179504061168dde81ef088c654866717f22dfc033836100361d945d340f3803e03ae02a80f281cb0e945e940df979a064c5c040d9977a1a5c1f38bce81af008458e40d583962b72068c3fb009503367b18020818733b402940af8186015407980211ec60224066864315d23cd409688e903fe20a43378667184e2fd405740cd80aa2c6a002c055126a00e456480f3004229a459484951cc6001453b40c3804201540798f6301861dd4066864319fa260c4d2896110f60b0a066c055004203cc3ba8f63018626a45648c5508e629da061c93519fa22d205fc0d115b9015601080550a9e3d3c0258775018600e466b866717f202fc0668ee507522c02066c039019902fe06a80bf1dc9030e06188e881ab2fe4066ca891ad22c5a061c02101833d8c025406f919a033448d405580420154630896e80ab012c4b780210a9e07740108031011231544de8c5f10d20ff41318ae900de3cd40b5845d0f4a1e5416b8792805f049465f402195ea000e00180f30eea006e0108055000603cc00d84a108862cac0178ee50726410432f805f004a24d45e987fb1d06072c5a2402f81e6030c00d402180aa0084001808902d6009c2a1802f00be1e2422883d2805f022479a88db158a00e406c4027959232cc5e64021800600bc07940038006006c02580551f560094771866f1942365458c40038036012c0018021052a01540c988f71f56009c5a1402181aa006c02a804b018209347d580251dc6199c3378c27194208240818dbd0b66008206ac01b00960ec402b805501823eac0128ee30cde32d4650820906fa0402060c055004a030406b80d5168614e41018f2b0cde328461740d5809601542a780d481af015406b8a9719662d0206bc04b00aa02f62a780bc8183030402540d1989623a2060cfab003500be7ce801b80ce012c00180550182034400d8b6f174a2abc0a88ec70cde199c6138bf5105602bc5ab401b805e2b2400d8aa4805f01041f0800301ae2e140a88dfd0cea20ac34786af015e2d3a00dc02f0726006a068c0c100aa012c0688b6f155e3b1c3378667184e16cc2a782031b7a2cec06ac0190ff503462a783e101aa034206bc0251acd03560a880d48183015404480c101ae2b245528ac5155e010479a80d987ca00946868d650cea04b433486e71536181418240d78182015406b80891e6a30a433c82bb0cea19a40018ec7170a2e0409281a703ee11042068b4f08022e22060c0550096153c06c8aa5158a2abc02080c1152e3f7c5fd8d0c81b3022479a805501aa035e06c8b6e81ab0f8461481130ce9034606b80c1954a01d40018c5d0ff62b1c1cc80c111b501564b78c55000500be2a1810480230f840208d5480070044392802f000629545c08bf300062954017801101ee0342017c0eb000600bc487400380221c940728011000601545398cb30eea28b202ac0e500aa0044539895901ee28b400880030a86037c1bf80d514a21c8c19c8a7a81cb015407280390022000c094867f0cce2fe45fa877501123cd45ad40e58022000c3ba805501a3022400880030a863cd40b580570212039408380df06fe03541ad80d101e2151c4044107882a2582072c54320062ba40728909134904163e983cf03ee1b940698c1e80ab015407b801080ab0154075c7250021015602a802f11b632cc49840d999662e8202ac0110a8600bc45a893101be0dfc6a88903023e23da017c0d900232bd458d801110d2012a013d09d0a49008654b8503158d00460138021002200bc01c877514e634ac516402f80221dd40108027005e00e45628ca90cce2fe45fa8ad0805f009c5f98020802300bc013802100220c5401f40118022064c00a401180720044238803e8043009c02b80eb0a06012c083802114ea093402a8a608043009c025810707320f840108775145a04145394107804e03ac2818b19004e03ac0258107049a015c3ba810b00aa2e82085c24d0042015c02a8aaf0b2e042c1c98f0f1751041e0258107004d042e07881571f0235c40c440eb804e012c075877507f60e4c08c8a2c81d72b7458b87750042042c1fd8e650726165c0758a9a82171dd44b08f810cea1a3c6da4107962e1dd41cc80210b2e2a22082c1571f02320433a8677099e132c37386f506ca39840a7905e819b123c65440cb926211c446d402791d22bd408280270096032c05e8a610cb22922065c04b004e041405e80cb019a2e9459d8aaf062a2e842548ba3218e) (ReplayFast.packedGroup 6 0x203c00188e9012202c2016c4ad005900e600181e2805b000400188691f2a178c1b98eed18ce0dec1da800f03c608f435985d7005a12bc10c8d5f0f1600e42c585490b763e141ea8f3d135900e62d4850713ee3d746a24029889a309200dc0030431006619880570a1a072c13a8003813a0004001804b10d2018c58b8b1d0a7e00e2001c04b0eea000458d806511d2006442b8f7b0006006c5638aaf034610f44348ac48037000c00c80291595000e00c80291ef6006c5d3800100062c6c03288e90052007409280770cce14e432d8869179d00a67bd8857008200a200dc01916363dec17f8b010002019447480031bf200ec29b8857003a049401c80770cce1bc43a0806d14ea2f2c0628ae88033345458d8003017a00644348aa502aa2e0200cc00100060194474801d154a2e2409280770cce19b437f82bb10d22e0400c839b170e2ba411d801b067600fa01cc00100ca23a4001801d091900a6039804c8037000404f823b00e63c8c04d8d8d009a020403f8dc10afd00661f1860b093631fa001c96f0096000c014801b10d22f32001c00118aa0ff400880191b620844434800280530004025846b12de315404383fd002200646d88211000700a4164800f01de000c04b8d1506b200e2043cb1b0037012c3ba801a80e7000411f8d1d006a0ff4480807280830004791804080ff01fc000401b803625ba040c00118b60262026c001013e08ec5e3809b009a169a00dc04b00363994574401b8002153c164806518aa0ff408488e91a2a2c7c2f08a890102117400d830d01050206040881880ff0264134809b009a229203dc28b1af9010e31385d5008501ce000809f1e4608ec04d8f770a0e163c2a48f9a80e3205c4068511102900fe0008f2300ca00fa037c0ad0aba0372036c1ff04b2092c3338a7517ea01b41618bca80db012c490855880d7136c0f1405d81021e0202cc165086501565638b971591014e7c2856080930ec4474404783f614f201fc03f20190106490809f04760ff404d8f77090e12fa01fc3fd1ef6027c1fd8d1504762f1c04d800f0bc63ddc73d837a807b12b42fc80268037006c7c24039810e117403d4035955a012a018c3fd009500be6168acc805b150c031801101f60742015c291009a0732014cd511b62063c67a40278db607dc5ff8c730cd60f4462b80d30ac1009622184a107ee0e4c639402180ae0422008c04b0062020c0088ecf08b60ff2008cc4f0ab60f4c1fe803108a2020a002c01900623e3402c8019002200c40008ce5190602841db8004803f0c9c2eb401180623dd467e80108033012c00080491a2a0064108806500c6354470c83fd07f6027c6d8886908ba003c2b4809705ea0bac1ac80e717ce09ac293900c8033000462a801900520114071884d00fe005a00cc775000201244348b63166234541ad80191f560fec1fe800d002e013c00381df150605543d0809304a100362a18c25047a02a47c2800c803301240084017806a0262008c26f01f1003673d8560800f0734026816d1b3d000600089dc800b0114032832512ba01b2000c00100aa001a000c00116361c940034001800225bc0028b1b001a00c466e8f8d162e2b740038a8915d201cc0718331147a0f34474400d8042001e0008089001a2c72002c00101122c6c0068cfd01ad000e7898279053e09aa000c04b0002000c002801707ce006400888cd105614fc481812d03fe0ae4556800711b5004600886770cc219d4334801d0072000c002800100322ab4772839300ba007c0408a2c803f20ac1858ae8802333a400b400180060014008800100a62d14250801f170a030c3fd401f8002000c49a8039000a014c00c8a77002e32ac52f8b5516520e4c5648ba517a63cbc187401b8ba21dda008c01707ce000c00c8229002208243af88cd0022005c3a484c71792005c1f3822904121d7c1268003121e006c7264011800624d40298011003e005c59487651709007e00c8a768037005c001803d11ed00060008017800600140798b1d00aa00845568017126a2b2400e8f7b1ace2e9200bc003163a1c9400240119dd22f4a001c00301e6033458e400380963d8c57a8019147a000c00881db011214340458393112201c42b5802b01fa155405d401181922c04020822d16fe19dc37a8faf1631000e00883610006005c00f87650029005e56e801b002e00440128361000607ec7808659044619bc3338ba7184e2fe414a8acb0b6607bc1e58b1480371d94008401780220d84001801914f21d9452440118032012c0088b3319b22922008c04b1ec6008422a400591d20044701800480233d3c00b801b0022384c57a40118022005c57a4011800a012c58b801d00720f9c2b58019004e0e4c1d48b191c862c043a08c1900221bdc0ab86650cfa06b2013ccab0035005e1b0800507ce022400b80471682009c06f8ac51e6a00ba013c017000a011c5a0803f003229cc1f380890eea2b140f58b6302663cd465f4017800a011c0ac801b000a15ac06c8675092600b45748017092607dc2208001004d005e37381f707ce01ac257806f0d8602240c9801701720392037c4af0fa2104480484c706d101ae00a81930882014a016c381000b23a458e80050eea03aa00dc019147900160108055003a006400d8ac9179a29dc0028cab015e2f4c1c9851d1689006e2a180eb0042)) (q (ReplayFast.packedGroup 6 0xc0c0878147007d002e02588690eea07940444009809621a43ba800e800b18a4025877500021814016803b10d20fec024804d001a010404c4003809600043028003002a021c256801307ed000e02587750012000c01b886907f6012400680168007001400481fb0096000c0058b890002181416d84c71c522cba005c00500122f7427b8b18800b001401340099a2a012a002c56b0096000c0008605000a002400584ad07ee0e4c01e801100321c540a3818108360b543ae858f0972134c28b8029115100460258003146d002e0fd80050096000c000860500162f4401a802514b9002e004801d0a7e1232004c56b00961dd400840058ad607ec0258775004604bc03e866f0cd6309c3308683182e00240058005002300dc02c808110d200ac0b640058156012c3ba80010c0a0b242a780f100b602dc0e4827100422062000c04b006205c400880050002013c71c400180620004047817100e61f9a007c003001d00060028011095a0004322831d008601c471d4001802200040028003005d00a6145843100520f0a017c09300e2168c11340018002001400883fb0a46024a002c03102e2004462a88691a2a01cc0478005005a008402e4005800a0fec001817100f60134019802f0042017a018c04b00620bc2027cd89014606040a540318022013c0188e2507a500c6025804f006212b427b80011a4e1dd4039801100ae01142df84d901260014077806e80af012c0278063006212b4000877500e601461fd852904a1013e013804b0eea00c4256807308d60044026c00307f6007c03d87eb00a236ec02285c2804f00c402584ad0eea2b32009c393004d004602583fd0026113c61285f900961dd41e98d1f0aba004460a8289050e001a009c4a1009500460338031000217e460f84b500060fec015800f80f60242000c0d1009634541d7801107fa128404d80010bfe113c22c8f851a3e1574296804d001e004c0bb400189ee12843ba807300021fac5b580ef060d0046008804b075e13dc453850b009e0142008c545009600441e94055800a25ba01cc04b0eea00e4016805518aa008404a40558eea2a2201cc03920e2020c0a48056807331543ba8b1b0006018c08880210072015455240398072018c625877b0f6a2364240405780a601b4042907100ae018a019d07100b20204019816c80bf018c198878080af312c01c87a680a7018c0fe8b1a808f147c01c40338516038406d809700650116144828700ed00ee01b80508073015c01c4033806623a201bc04511d10036006805e8033006402540359056012a019c04500d100b67e288e8805300dc1c8401580f2000c00a4019828e17f4051401187a208ac02983fc801f309404e400380c6003c001896e801f215c7b188e9189600e40148171001e0d840088c4f18be3dec1a783fb06d600d43d887b300320b244f082fd02121eac3bd82970d8a02d200ccc4f002201b2001c85700063d8c016400380c6215c58c800f0066019400185af08322c6c26b8d34800700a401980750076000c3028d89147a011c58b40039ec6003c001802902e20424474806100e601ac00c8e0880c312b4030406b82e2023c039880a80c317e432a403b8066019458d403380523d8c4748cab16aa10841c980330d4629ac090803a806701ac65583931ec623a400e800f006603b4030865f0cd23b8c58d842109ae137c3a180cf1a6900ce01984211ec632ac1c98b55005205c4474808d028e031c00980a501210236092803b83f6323c01d843b16ad01ae0078b55011a0f4c25d806b0842215c1a78d971b1210ba046c443011901ae2108b55001e347c6c4809a80cb01ac7b188e904121b2c0328a6080d73d8c4748bb30cd619841048029003a215c078805b00762c640328b008007000c035400190d60002003c003000e000200bc003002e000204ec003039a0002006c00d0001026e1ef80008133000c5614097800606d2049c00303c1024617a8000811f000c2a3408b85360002044c1b90001021e0018b4881031acc000407f80060c7a03dd0290001013e0278000802b000c00a407980062cca03bc003048501ce001835a80e3000c10a406d8006085a022c0450001016604b800080a30264000403780a20002014ca8918c20fec00183b51ec623a4014824f1ec60ed401c87b6806b000402c83de805300dc01480e9000600a41be801d152e00d45a380d5183100d60018035001e131c48080fb02e62d12032c00107523b1400e800f098e01e43378c3d194208842a98b9b0a6a12241e940299ef62c02007c8571632000400183fd001e12cc2538f9503c600a47bd80650a1e01b40388c6711520a1c144807b1b3d01c600188e9021202c4038400f8002000c0368f9503c600a47bd806507fa23a458c850f01ea3cfc7bc8c49177e314c2dd8f5d06f601c42c4800f0162025c04c818f1eb20b0410a830880db3e5405988e880cb000427a8509009e0262031c00315b900ae000800300550136000804f036e0262020c00305120a341ae401f800206ac00f809a80530ff40018029002204f40018f9500520044627821711d22784084803f814e1e12016c003017d00a65e48001000600b44348f95007e065c11f8901031e215c2eb8097001e0dec7bc802908b21fac5a4809111d100fe001802d1f2a116c2288373184a08641da8d5f0212) (ReplayFast.packedGroup 2 0x200e400d800100a61f12000c00300020b2402a400381a2000c00280630c52012c000860510d2007c00385431c5213dc6dd8579008e312c10940078006002c0258869000a018c3ba80010c0a00ac004800d0116001a006c02b0c5221a400f87750fd60144693804500fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26727 : (runProg 6 (evenMask 217) (s26727,get4 s26727 0) p26727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h56 h72 h77 h82 h85 h102 h103 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u13 := (R (R (R (R (R Z7313 u18 18) u44 44) u77 77) u82 82) u108 108)
  have good : Claims4 f s26727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1104 21),Z7135,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u57 Z2067 57),Z3202⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5649 u56 56) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z7399 u18 18) u82 82),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,Z2407,Z3413⟩,⟨⟨Z602,Z6830,Z602,Z602⟩,⟨Z1548,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z1548,Z1548⟩,Z2632,Z3668⟩,⟨⟨Z793,Z6983,Z793,Z793⟩,⟨(R Z1786 u33 33),(R (R Z7749 u44 44) u108 108),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u57 Z2915 57),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5089,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z7157 u44 44) u108 108),Z1148,Z1148⟩,(R u110 Z2161 110),(R Z3259 u123 123)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z5849 u56 56) u120 120),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u91 Z1422 91),Z7444,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u110 Z2463 110),Z3472⟩,⟨⟨Z671,Z6853,Z671,Z671⟩,⟨(R u91 Z1591 91),(R (R Z7557 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2683,Z3722⟩,⟨⟨(R Z827 u72 72),Z7014,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1830,(R (R Z7777 u44 44) u108 108),Z1830,Z1830⟩,(R u121 Z2973 121),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5262,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),(R (R Z7211 u18 18) u82 82),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u37 (R u13 Z2296 13) 37),Z3303⟩,⟨⟨Z496,Z6738,Z496,Z496⟩,⟨(R (R Z1496 u77 77) u89 89),Z7466,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,(R u121 Z2529 121),Z3551⟩,⟨⟨(R u110 Z713 110),Z6879,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1641,(R (R Z7668 u44 44) u108 108),Z1641,Z1641⟩,(R u37 (R u21 Z2720 21) 37),Z3811⟩,⟨⟨(R u91 Z979 91),(R (R Z7046 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1867,Z7809,Z1867,Z1867⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5441,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1238,(R (R Z7258 u44 44) u108 108),Z1238,Z1238⟩,(R u110 (R Z2376 u102 102) 110),Z3353⟩,⟨⟨(R u91 Z550 91),(R (R Z6795 u18 18) u82 82),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1513,(R (R Z7509 u18 18) u82 82),Z1513,Z1513⟩,(R Z2589 u82 82),Z3619⟩,⟨⟨Z759,(R (R Z6939 u44 44) u108 108),Z759,Z759⟩,⟨Z1712,(R (R Z7705 u44 44) u108 108),Z1712,Z1712⟩,(R (R Z2800 u102 102) u120 120),Z3854⟩,⟨⟨(R Z1037 u82 82),(R (R Z7091 u18 18) u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1971 37),Z7846,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3173,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4926,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,Z7142,Z1111,Z1111⟩,(R u121 Z2100 121),Z3211⟩,⟨⟨Z300,(R (R Z5704 u56 56) u120 120),Z300,Z300⟩,⟨(R u91 Z1380 91),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2421,Z3433⟩,⟨⟨(R Z613 u108 108),Z6836,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1552,(R (R Z7538 u18 18) u82 82),Z1552,Z1552⟩,(R Z2645 u123 123),Z3691⟩,⟨⟨(R Z802 u8 8),Z6996,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7753 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2931 121),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,Z7193,Z1158,Z1158⟩,(R (R Z2193 u44 44) u59 59),Z3264⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5869 u56 56) u120 120),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u91 Z1426 91),Z7449,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2470,Z3509⟩,⟨⟨(R u13 Z676 13),Z6858,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1598 91),(R (R Z7561 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2693,Z3757⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7019 u44 44) u108 108),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1845,(R (R Z7781 u44 44) u108 108),Z1845,Z1845⟩,(R u121 Z2977 121),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5341,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,(R (R Z7231 u44 44) u108 108),Z1199,Z1199⟩,(R u101 Z2313 101),(R Z3314 u120 120)⟩,⟨⟨Z508,(R (R Z6750 u18 18) u82 82),Z508,Z508⟩,⟨Z1500,(R (R Z7471 u44 44) u108 108),Z1500,Z1500⟩,Z2544,Z3572⟩,⟨⟨(R u110 Z717 110),Z6890,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1646,(R (R Z7672 u44 44) u108 108),Z1646,Z1646⟩,(R u101 Z2738 101),Z3817⟩,⟨⟨Z1006,Z7071,Z1006,Z1006⟩,⟨(R u37 Z1879 37),Z7816,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z3112 57),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5460 u56 56) u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7264,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u110 (R Z2381 u102 102) 110),Z3373⟩,⟨⟨(R u91 Z558 91),(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1517,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z1517,Z1517⟩,(R Z2593 u82 82),Z3635⟩,⟨⟨(R Z771 u77 77),(R (R Z6949 u18 18) u82 82),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z7716 u44 44) u108 108),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R (R Z2805 u102 102) u120 120),Z3868⟩,⟨⟨(R u21 Z1043 21),Z7108,(R u21 Z1043 21),(R u21 Z1043 21)⟩,Z2011,Z3186,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5015,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,Z7147,Z1137,Z1137⟩,Z2117,Z3239⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z5747 u56 56) u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),(R (R Z7409 u18 18) u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2432 u103 103),Z3445⟩,⟨⟨(R Z617 u108 108),Z6843,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1560 27),(R (R Z7543 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2651,Z3707⟩,⟨⟨Z809,Z7005,Z809,Z809⟩,⟨(R (R Z1817 u97 97) u103 103),Z7767,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2940 121),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5134 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1168,Z7199,Z1168,Z1168⟩,(R (R Z2219 u108 108) u123 123),Z3270⟩,⟨⟨Z471,(R (R Z6717 u18 18) u82 82),Z471,Z471⟩,⟨(R u91 Z1430 91),Z7456,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u110 Z2477 110),Z3524⟩,⟨⟨Z683,(R (R Z6864 u44 44) u108 108),Z683,Z683⟩,⟨Z1620,(R (R Z7636 u44 44) u108 108),Z1620,Z1620⟩,(R Z2698 u120 120),Z3776⟩,⟨⟨(R u27 Z947 27),Z7029,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1851,Z7795,Z1851,Z1851⟩,(R u121 Z2981 121),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5359 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1206,(R (R Z7241 u44 44) u108 108),Z1206,Z1206⟩,(R u110 Z2359 110),Z3319⟩,⟨⟨(R u27 Z518 27),Z6762,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z7482,Z1504,Z1504⟩,(R Z2563 u18 18),Z3578⟩,⟨⟨(R u13 Z726 13),Z6896,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1650,Z7693,Z1650,Z1650⟩,(R (R Z2774 u38 38) u56 56),Z3823⟩,⟨⟨Z1021,(R (R Z7075 u44 44) u108 108),Z1021,Z1021⟩,⟨(R u101 Z1901 101),(R (R Z7826 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3137 121),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5538 u56 56) u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1329 u18 18) u25 25),Z7270,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,Z2389,Z3380⟩,⟨⟨Z576,(R (R Z6804 u18 18) u82 82),Z576,Z576⟩,⟨Z1524,(R (R Z7522 u18 18) u82 82),Z1524,Z1524⟩,Z2613,Z3642⟩,⟨⟨Z777,(R (R Z6954 u18 18) u82 82),Z777,Z777⟩,⟨Z1758,Z7736,Z1758,Z1758⟩,(R Z2830 u56 56),Z3881⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z7118,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u110 Z3194 110),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z5052 u56 56) u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z7153 u44 44) u108 108),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u110 Z2148 110),Z3247⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z5783 u56 56) u120 120),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1399 27),Z7435,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2444,Z3463⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z6848,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2663,Z3716⟩,⟨⟨Z822,(R (R Z7009 u44 44) u108 108),Z822,Z822⟩,⟨Z1822,Z7772,Z1822,Z1822⟩,(R u57 Z2951 57),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5241,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1183,(R (R Z7206 u18 18) u82 82),Z1183,Z1183⟩,(R u37 Z2287 37),Z3283⟩,⟨⟨Z481,Z6731,Z481,Z481⟩,⟨(R u21 (R u13 Z1455 13) 21),(R (R Z7461 u44 44) u108 108),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,(R u121 Z2516 121),Z3546⟩,⟨⟨Z709,(R (R Z6868 u44 44) u108 108),Z709,Z709⟩,⟨Z1629,Z7650,Z1629,Z1629⟩,(R u37 (R u21 Z2710 21) 37),Z3789⟩,⟨⟨(R u91 Z970 91),(R (R Z7039 u18 18) u82 82),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1860,(R (R Z7800 u44 44) u108 108),Z1860,Z1860⟩,Z3096,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,(R (R Z5412 u56 56) u120 120),Z161,Z161⟩,⟨(R (R Z1227 u8 8) u56 56),Z7254,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u110 Z2367 110),Z3339⟩,⟨⟨(R u91 Z541 91),Z6785,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1508,(R (R Z7503 u18 18) u82 82),Z1508,Z1508⟩,Z2578,Z3603⟩,⟨⟨(R u13 Z739 13),(R (R Z6910 u44 44) u108 108),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1655,Z7700,Z1655,Z1655⟩,Z2784,Z3833⟩,⟨⟨Z1033,(R (R Z7086 u18 18) u82 82),Z1033,Z1033⟩,⟨(R u37 Z1961 37),(R (R Z7830 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3144 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z5594 u56 56) u120 120),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z7276 u44 44) u108 108),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2402,Z3386⟩,⟨⟨(R Z588 u44 44),Z6824,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1539,(R (R Z7528 u18 18) u82 82),Z1539,Z1539⟩,Z2623,Z3661⟩,⟨⟨Z783,(R (R Z6958 u18 18) u82 82),Z783,Z783⟩,⟨(R Z1762 u97 97),(R (R Z7741 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u21 Z1097 21),Z7126,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),(R u110 Z3198 110),(R (R Z4888 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1105 21),Z7136,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u57 Z2070 57),(R u110 Z3203 110)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5659 u56 56) u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u27 Z1365 27),(R (R Z7400 u18 18) u82 82),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2414,Z3415⟩,⟨⟨Z603,(R (R Z6832 u44 44) u108 108),Z603,Z603⟩,⟨Z1549,(R (R Z7534 u18 18) u82 82),Z1549,Z1549⟩,Z2639,Z3670⟩,⟨⟨(R Z798 u8 8),(R (R Z6985 u44 44) u108 108),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1787 u33 33),(R (R Z7750 u44 44) u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u57 Z2917 57),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5090,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1151 21),Z7165,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u110 Z2162 110),(R Z3260 u123 123)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z5853 u56 56) u120 120),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u91 Z1423 91),Z7445,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u110 Z2464 110),Z3473⟩,⟨⟨(R u13 Z672 13),Z6854,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u91 Z1592 91),(R (R Z7558 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2687,Z3750⟩,⟨⟨(R Z828 u72 72),Z7015,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1831,(R (R Z7778 u44 44) u108 108),Z1831,Z1831⟩,(R u121 Z2974 121),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5301,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1196 u85 85),(R (R Z7212 u18 18) u82 82),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u110 (R u101 Z2304 101) 110),Z3309⟩,⟨⟨Z501,(R (R Z6741 u44 44) u108 108),Z501,Z501⟩,⟨(R (R Z1497 u77 77) u85 85),Z7467,(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,(R u121 Z2532 121),Z3564⟩,⟨⟨Z714,Z6881,Z714,Z714⟩,⟨Z1642,(R (R Z7669 u44 44) u108 108),Z1642,Z1642⟩,(R u101 Z2729 101),Z3813⟩,⟨⟨(R u91 Z980 91),Z7048,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1868 u108 108),Z7810,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3103 u108 108) u123 123),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5443,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1249 u120 120),Z7260,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u110 (R Z2377 u102 102) 110),Z3355⟩,⟨⟨(R u91 Z554 91),(R (R Z6796 u18 18) u82 82),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1514,(R (R Z7510 u18 18) u82 82),Z1514,Z1514⟩,(R Z2590 u82 82),Z3620⟩,⟨⟨Z760,Z6945,Z760,Z760⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z7713 u44 44) u108 108),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R (R Z2802 u102 102) u120 120),Z3860⟩,⟨⟨(R Z1038 u82 82),(R (R Z7092 u18 18) u82 82),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1972 37),Z7848,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3181 u46 46),(R (R Z4849 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4941,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,Z7143,Z1115,Z1115⟩,(R u121 Z2102 121),Z3219⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5711,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z7406 u18 18) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2427,Z3439⟩,⟨⟨(R Z614 u108 108),Z6837,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2646 u123 123),Z3692⟩,⟨⟨(R Z803 u8 8),Z7001,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7760,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2932 121),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1163 21),Z7194,(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2207,Z3265⟩,⟨⟨Z459,(R (R Z5870 u56 56) u120 120),Z459,Z459⟩,⟨(R u91 Z1427 91),Z7451,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2471,Z3512⟩,⟨⟨(R u13 Z677 13),Z6859,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1606,(R (R Z7562 u18 18) u82 82),Z1606,Z1606⟩,(R Z2694 u120 120),Z3763⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z7020 u44 44) u108 108),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1847,Z7788,Z1847,Z1847⟩,(R u121 Z2978 121),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5348 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1200 u85 85),Z7233,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2316 101),(R Z3315 u120 120)⟩,⟨⟨Z509,Z6753,Z509,Z509⟩,⟨Z1501,(R (R Z7472 u44 44) u108 108),Z1501,Z1501⟩,Z2547,Z3574⟩,⟨⟨(R Z718 u77 77),Z6892,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1647,Z7680,Z1647,Z1647⟩,(R u101 Z2740 101),Z3818⟩,⟨⟨Z1008,Z7072,Z1008,Z1008⟩,⟨(R u37 Z1880 37),(R (R Z7823 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z3117 57),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5462,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7265 u44 44) u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2382,Z3375⟩,⟨⟨Z560,(R (R Z6801 u18 18) u82 82),Z560,Z560⟩,⟨Z1518,(R (R Z7518 u18 18) u82 82),Z1518,Z1518⟩,Z2594,Z3637⟩,⟨⟨(R Z772 u77 77),(R (R Z6950 u18 18) u82 82),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1752,(R (R Z7717 u44 44) u108 108),Z1752,Z1752⟩,Z2806,Z3875⟩,⟨⟨(R u21 Z1046 21),Z7110,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z2016,(R u110 Z3187 110),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5017 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z7149,Z1141,Z1141⟩,Z2137,Z3240⟩,⟨⟨Z343,(R (R Z5748 u56 56) u120 120),Z343,Z343⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7410 u18 18) u82 82),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2433 u103 103),Z3446⟩,⟨⟨(R u13 Z628 13),Z6844,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u27 Z1570 27),(R (R Z7544 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2655,Z3708⟩,⟨⟨Z810,Z7006,Z810,Z810⟩,⟨Z1818,Z7768,Z1818,Z1818⟩,(R u121 Z2942 121),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5144 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1173,(R (R Z7203 u18 18) u82 82),Z1173,Z1173⟩,(R (R Z2220 u108 108) u123 123),Z3271⟩,⟨⟨Z472,Z6723,Z472,Z472⟩,⟨Z1446,Z7458,Z1446,Z1446⟩,Z2481,Z3525⟩,⟨⟨Z685,(R (R Z6865 u44 44) u108 108),Z685,Z685⟩,⟨Z1621,(R (R Z7645 u44 44) u108 108),Z1621,Z1621⟩,(R Z2699 u120 120),Z3780⟩,⟨⟨(R u27 Z954 27),Z7030,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1854,Z7796,Z1854,Z1854⟩,(R u121 Z2982 121),(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5378 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7244,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u110 Z2361 110),Z3322⟩,⟨⟨(R u27 Z522 27),(R (R Z6779 u18 18) u82 82),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1505,Z7483,Z1505,Z1505⟩,Z2568,Z3598⟩,⟨⟨(R u13 Z727 13),Z6897,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1651,Z7695,Z1651,Z1651⟩,(R (R Z2776 u38 38) u56 56),Z3824⟩,⟨⟨Z1022,(R (R Z7083 u18 18) u82 82),Z1022,Z1022⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z7827 u44 44) u108 108),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z3138 121),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5545,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1330 u25 25),(R (R Z7273 u44 44) u108 108),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2394,Z3382⟩,⟨⟨Z579,(R (R Z6805 u18 18) u82 82),Z579,Z579⟩,⟨Z1526,(R (R Z7523 u18 18) u82 82),Z1526,Z1526⟩,(R Z2616 u59 59),Z3644⟩,⟨⟨Z778,(R (R Z6955 u18 18) u82 82),Z778,Z778⟩,⟨(R (R Z1759 u97 97) u102 102),Z7737,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R Z2831 u56 56),Z3883⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7119,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3195,(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5076,Z35,Z35⟩,⟨(R Z1145 u85 85),(R (R Z7154 u44 44) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u110 Z2150 110),Z3251⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z5784 u56 56) u120 120),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1401 27),(R (R Z7437 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2445,Z3469⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z6849 u44 44) u108 108),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2670 u56 56),Z3718⟩,⟨⟨(R Z824 u72 72),Z7011,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1824,Z7773,Z1824,Z1824⟩,(R u57 Z2953 57),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5248,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z7207 u18 18) u82 82),Z1184,Z1184⟩,(R u37 Z2290 37),(R Z3288 u56 56)⟩,⟨⟨Z484,(R (R Z6734 u18 18) u82 82),Z484,Z484⟩,⟨(R u13 Z1457 13),Z7463,(R u13 Z1457 13),(R u13 Z1457 13)⟩,(R u121 Z2519 121),Z3547⟩,⟨⟨(R u110 Z710 110),Z6875,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1631,(R (R Z7653 u44 44) u108 108),Z1631,Z1631⟩,(R u37 Z2712 37),Z3791⟩,⟨⟨(R u91 Z971 91),Z7043,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1863,(R (R Z7801 u44 44) u108 108),Z1863,Z1863⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5431,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1228,Z7255,Z1228,Z1228⟩,(R u110 Z2368 110),Z3341⟩,⟨⟨(R u91 Z544 91),(R (R Z6786 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1509,(R (R Z7504 u18 18) u82 82),Z1509,Z1509⟩,Z2579,Z3613⟩,⟨⟨Z749,(R (R Z6932 u18 18) u82 82),Z749,Z749⟩,⟨Z1656,Z7702,Z1656,Z1656⟩,Z2786,Z3835⟩,⟨⟨Z1034,(R (R Z7087 u18 18) u82 82),Z1034,Z1034⟩,⟨(R u37 Z1962 37),(R (R Z7831 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3149 121),(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5596,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z7277 u44 44) u108 108),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2403,Z3388⟩,⟨⟨(R Z591 u44 44),Z6825,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1542,(R (R Z7529 u18 18) u82 82),Z1542,Z1542⟩,Z2626,Z3663⟩,⟨⟨Z784,Z6973,Z784,Z784⟩,⟨(R (R Z1763 u97 97) u102 102),Z7745,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),Z7128,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z3199,(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4902 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1109,Z7137,Z1109,Z1109⟩,(R u121 Z2093 121),(R u110 Z3204 110)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5661,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7401 u18 18) u82 82),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2415,Z3417⟩,⟨⟨Z605,Z6834,Z605,Z605⟩,⟨Z1550,(R (R Z7536 u18 18) u82 82),Z1550,Z1550⟩,(R Z2642 u123 123),Z3689⟩,⟨⟨(R Z799 u8 8),Z6988,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1788 u33 33),(R (R Z7751 u44 44) u108 108),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u57 Z2926 57),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5091,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1152 21),(R (R Z7188 u18 18) u82 82),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2167 u108 108),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z434 65),(R (R Z5857 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1424 91),(R (R Z7446 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u110 Z2465 110),Z3475⟩,⟨⟨(R u13 Z673 13),Z6855,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u91 Z1596 91),(R (R Z7559 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2688,Z3752⟩,⟨⟨(R Z829 u72 72),(R (R Z7017 u44 44) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1834,(R (R Z7779 u44 44) u108 108),Z1834,Z1834⟩,(R u121 Z2975 121),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5315,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u85 85),(R (R Z7213 u18 18) u82 82),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u110 (R u101 Z2307 101) 110),(R Z3311 u120 120)⟩,⟨⟨Z506,Z6743,Z506,Z506⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z7469 u44 44) u108 108),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,(R Z2537 u97 97),Z3569⟩,⟨⟨(R u110 Z715 110),Z6882,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1643,(R (R Z7670 u44 44) u108 108),Z1643,Z1643⟩,(R u101 Z2732 101),Z3814⟩,⟨⟨Z989,Z7051,Z989,Z989⟩,⟨(R Z1869 u108 108),Z7811,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z3106 57),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z183,(R (R Z5450 u56 56) u120 120),Z183,Z183⟩,⟨(R (R Z1250 u72 72) u120 120),Z7262,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u110 (R Z2379 u102 102) 110),Z3359⟩,⟨⟨(R u91 Z555 91),(R (R Z6797 u18 18) u82 82),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1515,(R (R Z7512 u18 18) u82 82),Z1515,Z1515⟩,(R Z2591 u82 82),Z3632⟩,⟨⟨Z768,(R (R Z6947 u18 18) u82 82),Z768,Z768⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z7714 u44 44) u108 108),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,(R (R Z2803 u102 102) u120 120),Z3861⟩,⟨⟨(R Z1039 u82 82),(R (R Z7093 u18 18) u82 82),(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u37 Z1973 37),(R Z3182 u46 46),(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4948 u56 56) u120 120),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1135,Z7144,Z1135,Z1135⟩,(R u121 Z2106 121),(R Z3234 u59 59)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z5713 u56 56) u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z7407 u18 18) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2429 u103 103),Z3441⟩,⟨⟨(R Z615 u108 108),Z6839,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1558 27),(R (R Z7541 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2647,Z3694⟩,⟨⟨Z804,(R (R Z7002 u44 44) u108 108),Z804,Z804⟩,⟨(R (R Z1814 u97 97) u103 103),Z7761,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2933 121),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5123 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1164 21),(R (R Z7195 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2214,Z3267⟩,⟨⟨Z460,(R (R Z5871 u56 56) u120 120),Z460,Z460⟩,⟨(R u91 Z1428 91),Z7453,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u110 Z2475 110),Z3517⟩,⟨⟨(R u13 Z679 13),Z6860,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1608,(R (R Z7565 u18 18) u82 82),Z1608,Z1608⟩,(R Z2695 u120 120),Z3764⟩,⟨⟨(R u27 Z941 27),(R (R Z7021 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1848,Z7789,Z1848,Z1848⟩,(R u121 Z2979 121),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5352,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z7235,Z1201,Z1201⟩,(R u110 Z2356 110),(R Z3316 u120 120)⟩,⟨⟨Z510,(R (R Z6757 u44 44) u108 108),Z510,Z510⟩,⟨Z1502,(R (R Z7473 u44 44) u108 108),Z1502,Z1502⟩,Z2553,Z3575⟩,⟨⟨Z724,Z6893,Z724,Z724⟩,⟨Z1648,Z7688,Z1648,Z1648⟩,(R Z2748 u85 85),Z3820⟩,⟨⟨(R Z1011 u18 18),Z7073,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1885 37),(R (R Z7824 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z3132 121),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5490 u56 56) u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1307,Z7267,Z1307,Z1307⟩,Z2385,Z3376⟩,⟨⟨Z565,(R (R Z6802 u18 18) u82 82),Z565,Z565⟩,⟨Z1520,(R (R Z7519 u18 18) u82 82),Z1520,Z1520⟩,Z2600,Z3639⟩,⟨⟨(R Z773 u77 77),(R (R Z6951 u18 18) u82 82),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1753,Z7733,Z1753,Z1753⟩,(R Z2827 u56 56),Z3879⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7111 u44 44) u108 108),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R (R Z2032 u38 38) u56 56),Z3188,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5043 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z7150,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R (R Z2140 u44 44) u46 46),Z3245⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z5749 u56 56) u120 120),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1394,Z7426,Z1394,Z1394⟩,Z2435,Z3447⟩,⟨⟨(R u13 Z634 13),Z6845,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u27 Z1572 27),(R (R Z7545 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2656,Z3712⟩,⟨⟨Z813,Z7007,Z813,Z813⟩,⟨Z1819,(R (R Z7769 u44 44) u108 108),Z1819,Z1819⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5153 u56 56) u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1180,(R (R Z7204 u18 18) u82 82),Z1180,Z1180⟩,(R (R Z2221 u108 108) u123 123),Z3274⟩,⟨⟨Z475,(R (R Z6724 u44 44) u108 108),Z475,Z475⟩,⟨(R u21 Z1449 21),Z7459,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R Z2486 u108 108),Z3539⟩,⟨⟨Z688,(R (R Z6866 u44 44) u108 108),Z688,Z688⟩,⟨Z1622,Z7647,Z1622,Z1622⟩,Z2700,Z3784⟩,⟨⟨(R u91 Z964 91),Z7033,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1856,(R (R Z7798 u44 44) u108 108),Z1856,Z1856⟩,(R (R Z3075 u44 44) u59 59),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5404 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7250 u44 44) u108 108),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u110 Z2362 110),Z3326⟩,⟨⟨(R u27 Z524 27),Z6782,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1506,Z7488,Z1506,Z1506⟩,Z2570,Z3599⟩,⟨⟨(R u13 Z728 13),Z6899,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1652,Z7697,Z1652,Z1652⟩,(R (R Z2777 u38 38) u56 56),Z3825⟩,⟨⟨Z1025,(R (R Z7084 u18 18) u82 82),Z1025,Z1025⟩,⟨(R u37 Z1959 37),(R (R Z7828 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3142 121),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5583 u56 56) u120 120),Z247,Z247⟩,⟨Z1345,(R (R Z7274 u44 44) u108 108),Z1345,Z1345⟩,Z2395,Z3384⟩,⟨⟨Z582,Z6819,Z582,Z582⟩,⟨Z1534,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z1534,Z1534⟩,(R Z2618 u59 59),Z3645⟩,⟨⟨Z780,(R (R Z6956 u18 18) u82 82),Z780,Z780⟩,⟨(R (R Z1760 u97 97) u102 102),Z7739,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z2845,Z3888⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z7121 u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u110 Z3196 110),(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5077,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z7155 u44 44) u108 108),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2152,Z3257⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z5785 u56 56) u120 120),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u27 Z1402 27),Z7440,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2455,Z3470⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z6851,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2676,Z3719⟩,⟨⟨(R Z825 u72 72),Z7012,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1825,Z7774,Z1825,Z1825⟩,(R u57 Z2954 57),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5252,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z1193,Z1193⟩,(R u37 (R u13 Z2291 13) 37),Z3293⟩,⟨⟨Z486,Z6736,Z486,Z486⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z7464,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,(R u121 Z2523 121),Z3548⟩,⟨⟨Z711,Z6876,Z711,Z711⟩,⟨Z1634,(R (R Z7660 u44 44) u108 108),Z1634,Z1634⟩,(R u37 Z2714 37),Z3799⟩,⟨⟨(R u91 Z973 91),Z7044,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1865 u108 108),(R (R Z7802 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z3100 u123 123),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5432,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1229,Z7256,Z1229,Z1229⟩,(R u110 Z2371 110),Z3351⟩,⟨⟨(R u91 Z546 91),Z6790,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1511,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),Z1511,Z1511⟩,Z2581,Z3615⟩,⟨⟨Z755,Z6937,Z755,Z755⟩,⟨Z1657,Z7703,Z1657,Z1657⟩,Z2788,Z3839⟩,⟨⟨Z1035,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z1035,Z1035⟩,⟨(R u37 Z1969 37),(R (R Z7832 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3150 121),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5606,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1356 u89 89),Z7285,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2404,Z3390⟩,⟨⟨Z593,Z6826,Z593,Z593⟩,⟨Z1543,(R (R Z7530 u18 18) u82 82),Z1543,Z1543⟩,Z2627,Z3665⟩,⟨⟨Z787,(R (R Z6975 u44 44) u108 108),Z787,Z787⟩,⟨Z1765,Z7746,Z1765,Z1765⟩,(R (R Z2856 u103 103) u120 120),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u21 Z1099 21),(R (R Z7130 u44 44) u108 108),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R u110 Z3200 110),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4903 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,(R (R Z7138 u44 44) u108 108),Z1110,Z1110⟩,(R u121 Z2096 121),Z3206⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5668 u56 56) u120 120),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1379 91),(R (R Z7403 u18 18) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2418,Z3432⟩,⟨⟨Z608,Z6835,Z608,Z608⟩,⟨Z1551,(R (R Z7537 u18 18) u82 82),Z1551,Z1551⟩,(R Z2644 u123 123),Z3690⟩,⟨⟨(R Z801 u8 8),(R (R Z6994 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1811,(R (R Z7752 u44 44) u108 108),Z1811,Z1811⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5098 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,Z7191,Z1155,Z1155⟩,Z2170,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z441 65),(R (R Z5863 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1425 91),Z7448,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2469,Z3508⟩,⟨⟨(R u13 Z674 13),(R (R Z6856 u44 44) u108 108),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u91 Z1597 91),(R (R Z7560 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2689,Z3756⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7018 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1837,(R (R Z7780 u44 44) u108 108),Z1837,Z1837⟩,(R u121 Z2976 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5323 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u85 85),Z7228,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u110 (R u101 Z2310 101) 110),Z3313⟩,⟨⟨Z507,Z6745,Z507,Z507⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z7470 u44 44) u108 108),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,Z2541,Z3570⟩,⟨⟨(R u110 Z716 110),Z6884,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1644,(R (R Z7671 u44 44) u108 108),Z1644,Z1644⟩,(R u101 Z2734 101),Z3816⟩,⟨⟨Z995,(R (R Z7068 u18 18) u82 82),Z995,Z995⟩,⟨(R Z1870 u108 108),Z7815,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z3111 57),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5452,Z187,Z187⟩,⟨(R (R Z1251 u72 72) u120 120),Z7263,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u110 (R Z2380 u102 102) 110),Z3372⟩,⟨⟨(R u91 Z557 91),(R (R Z6798 u18 18) u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1516,(R (R Z7513 u18 18) u82 82),Z1516,Z1516⟩,(R Z2592 u82 82),Z3633⟩,⟨⟨Z770,(R (R Z6948 u18 18) u82 82),Z770,Z770⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z7715 u44 44) u108 108),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R Z2804 u102 102),Z3866⟩,⟨⟨(R Z1041 u82 82),(R (R Z7094 u18 18) u82 82),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u37 Z1974 37),(R Z3184 u46 46),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4962 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,(R (R Z7145 u44 44) u108 108),Z1136,Z1136⟩,(R Z2112 u97 97),(R Z3237 u59 59)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z5734 u56 56) u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z7408 u18 18) u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2430 u103 103),Z3443⟩,⟨⟨(R Z616 u108 108),(R (R Z6841 u44 44) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1559 27),(R (R Z7542 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2649,Z3696⟩,⟨⟨Z807,Z7004,Z807,Z807⟩,⟨(R Z1815 u97 97),Z7766,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2939 121),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5127,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z7198,Z1167,Z1167⟩,(R (R Z2217 u108 108) u123 123),Z3268⟩,⟨⟨Z463,Z6714,Z463,Z463⟩,⟨(R u91 Z1429 91),(R (R Z7454 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u110 Z2476 110),Z3519⟩,⟨⟨Z682,Z6862,Z682,Z682⟩,⟨Z1617,(R (R Z7566 u18 18) u82 82),Z1617,Z1617⟩,(R Z2696 u120 120),Z3775⟩,⟨⟨(R u27 Z945 27),Z7027,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1850,Z7790,Z1850,Z1850⟩,(R u121 Z2980 121),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5353,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,Z7239,Z1202,Z1202⟩,(R u110 Z2358 110),Z3317⟩,⟨⟨Z511,Z6759,Z511,Z511⟩,⟨Z1503,Z7481,Z1503,Z1503⟩,Z2558,Z3577⟩,⟨⟨(R u13 Z725 13),(R (R Z6894 u44 44) u108 108),(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1649,(R (R Z7690 u44 44) u108 108),Z1649,Z1649⟩,Z2753,Z3821⟩,⟨⟨(R Z1013 u18 18),Z7074,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7825 u44 44) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z3136 121),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z5505 u56 56) u120 120),Z191,Z191⟩,⟨Z1319,Z7269,Z1319,Z1319⟩,Z2388,Z3378⟩,⟨⟨Z570,(R (R Z6803 u18 18) u82 82),Z570,Z570⟩,⟨Z1521,(R (R Z7520 u18 18) u82 82),Z1521,Z1521⟩,Z2606,Z3641⟩,⟨⟨(R Z774 u77 77),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1754,(R (R Z7734 u44 44) u108 108),Z1754,Z1754⟩,(R Z2829 u56 56),Z3880⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7115,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R (R Z2033 u8 8) u38 38),(R u110 Z3192 110),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5047 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z7151,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R Z2141 u44 44),Z3246⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5776,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1397 27),(R (R Z7427 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2443,Z3449⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z6846,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2662,Z3713⟩,⟨⟨Z819,Z7008,Z819,Z819⟩,⟨Z1821,Z7771,Z1821,Z1821⟩,(R u57 Z2950 57),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5189 u56 56) u120 120),Z88,Z88⟩,⟨Z1182,(R (R Z7205 u18 18) u82 82),Z1182,Z1182⟩,Z2276,Z3277⟩,⟨⟨Z480,Z6726,Z480,Z480⟩,⟨(R u13 Z1450 13),Z7460,(R u13 Z1450 13),(R u13 Z1450 13)⟩,(R u57 Z2490 57),Z3545⟩,⟨⟨Z708,(R (R Z6867 u44 44) u108 108),Z708,Z708⟩,⟨Z1626,Z7649,Z1626,Z1626⟩,(R u37 Z2703 37),Z3786⟩,⟨⟨(R u91 Z967 91),Z7036,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1857,(R (R Z7799 u44 44) u108 108),Z1857,Z1857⟩,Z3089,(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5408 u56 56) u120 120),Z141,Z141⟩,⟨(R (R Z1226 u8 8) u56 56),Z7252,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u110 Z2365 110),Z3327⟩,⟨⟨(R u27 Z531 27),Z6784,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,(R (R Z7502 u18 18) u82 82),Z1507,Z1507⟩,Z2573,Z3602⟩,⟨⟨Z733,(R (R Z6903 u18 18) u82 82),Z733,Z733⟩,⟨Z1654,(R (R Z7698 u44 44) u108 108),Z1654,Z1654⟩,(R Z2778 u38 38),Z3830⟩,⟨⟨Z1032,(R (R Z7085 u18 18) u82 82),Z1032,Z1032⟩,⟨(R u37 Z1960 37),(R (R Z7829 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3143 121),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5587,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1346,(R (R Z7275 u44 44) u108 108),Z1346,Z1346⟩,Z2398,Z3385⟩,⟨⟨(R Z587 u44 44),(R (R Z6822 u44 44) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1535,(R (R Z7526 u18 18) u82 82),Z1535,Z1535⟩,Z2621,Z3651⟩,⟨⟨Z781,(R (R Z6957 u18 18) u82 82),Z781,Z781⟩,⟨(R (R Z1761 u97 97) u102 102),Z7740,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2847,Z3891⟩,⟨⟨Z1095,Z7124,Z1095,Z1095⟩,(R (R (R Z2058 u102 102) u103 103) u120 120),Z3197,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5084 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1147 u82 82),(R (R Z7156 u44 44) u108 108),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u110 Z2160 110),(R Z3258 u123 123)⟩,⟨⟨Z406,(R (R Z5848 u56 56) u120 120),Z406,Z406⟩,⟨(R u91 Z1421 91),Z7442,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2458 u44 44) u46 46),Z3471⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z6852,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2677,Z3721⟩,⟨⟨Z826,Z7013,Z826,Z826⟩,⟨Z1828,Z7775,Z1828,Z1828⟩,(R u57 Z2956 57),(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5261,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R (R Z7210 u18 18) u82 82),Z1194,Z1194⟩,(R u37 (R u13 Z2294 13) 37),Z3302⟩,⟨⟨Z492,Z6737,Z492,Z492⟩,⟨(R (R Z1495 u85 85) u89 89),Z7465,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u121 Z2525 121),Z3550⟩,⟨⟨(R u110 Z712 110),Z6877,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1640,Z7662,Z1640,Z1640⟩,(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨⟨(R u91 Z977 91),Z7045,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1866 u108 108),Z7808,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3101 u108 108) u123 123),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5439 u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1232,Z7257,Z1232,Z1232⟩,(R u110 Z2374 110),Z3352⟩,⟨⟨(R u91 Z548 91),(R (R Z6794 u18 18) u82 82),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1512,(R (R Z7507 u18 18) u82 82),Z1512,Z1512⟩,Z2584,Z3616⟩,⟨⟨Z758,Z6938,Z758,Z758⟩,⟨Z1658,Z7704,Z1658,Z1658⟩,Z2797,Z3840⟩,⟨⟨(R Z1036 u82 82),(R (R Z7090 u18 18) u82 82),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1970 37),Z7845,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3158,(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z290,Z5611,Z290,Z290⟩,⟨(R (R Z1357 u82 82) u89 89),Z7286,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2406,Z3412⟩,⟨⟨Z596,Z6829,Z596,Z596⟩,⟨Z1545,(R (R Z7531 u18 18) u82 82),Z1545,Z1545⟩,Z2630,Z3666⟩,⟨⟨Z790,Z6977,Z790,Z790⟩,⟨Z1773,Z7747,Z1773,Z1773⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),Z7132,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R (R (R Z2063 u72 72) u102 102) u120 120),(R u110 Z3201 110),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26727 ok26727)
