import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 9445795937305731367006) (lf 57349)) (node (lf 26940786663433) (lf 1134992877669023772) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 1044933529370951694) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789159081) (lf 8707745986390446866446) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11544002704) (lf 3359079) (lf 11544002704) (lf 11544002704)) (node (lf 12819226767) (lf 1080989265095852056) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 1071953475719815216) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107241) (lf 8560289133987883630618) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805780631) (lf 963877532842246168) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 9150359772062875484200) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 1062970466325332060) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 7305793455477668479024) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521357582479) (lf 878304193998700596) (lf 88521357582479) (lf 88521357582479)) (node (lf 103915996946589) (lf 9298276004821570879540) (lf 103915996946589) (lf 103915996946589)) (node (lf 7852630117) (lf 891787498379329544) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106302) (lf 9445624786226239815748) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 1044936280432255142) (lf 864790094165835828) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486430125394151096454) (lf 806241101060374560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 8191345238716696985614) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837191354310790) (lf 3285391) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751783085) (lf 9297915703657241051164) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 1062952878165819452) (lf 121510330785989) (lf 121510330785989)) (node (lf 811059) (lf 8191201133424225517600) (lf 811059) (lf 811059))) (node (node (lf 85232590957988797898440714) (lf 1116999920441557020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 7822284270745919422504) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 639585919246123016) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 1044931877553176624) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214846493) (lf 1144021520219095098) (lf 2214846493) (lf 2214846493)) (node (lf 8523341883) (lf 1026938376207237206) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 9445723832432693313544) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 8781695121958818873412) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124066) (lf 16107765904) (lf 128655344124066) (lf 128655344124066)) (node (lf 647179) (lf 1112510064977739808) (lf 647179) (lf 647179)) (node (lf 132507057823917) (lf 7305631313796454940698) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1728659) (lf 3375485) (lf 1728659) (lf 1728659)) (node (lf 132504104607889) (lf 1135017067730141212) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 1112519962998456388) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 8560181050895361425440) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020239958042) (lf 109964250382376) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548349) (lf 8412679160297501147176) (lf 1548349) (lf 1548349)) (node (lf 1144036915530023070) (lf 720650712538939400) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304224768221) (lf 8560172059089269456956) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 7084274890716363292816) (lf 138551888470140) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 806232303356608520) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143297191) (lf 6493974567954688507918) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162371) (lf 8781650087062056714310) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3211601) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189316623) (lf 9297870665461944008728) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 1112497971423395888) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538449985582) (lf 8560172040397571784730) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080563219) (lf 107214867136570) (lf 2080563219) (lf 2080563219)) (node (lf 1098981675520925874) (lf 9150395795362336374814) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 1153030364848906310) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 8707863089876363362336) (lf 16443547861) (lf 16443547861))) (node (node (lf 1548445) (lf 878300894926897196) (lf 1548445) (lf 1548445)) (node (lf 95509714816837451367415836) (lf 7084387488397454164012) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8657805345) (lf 9445525674049088651272) (lf 8657805345) (lf 8657805345)) (node (lf 9445872513900345000124) (lf 8191345264005464424508) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773132750418941853700) (lf 1135032463510175844) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 9445602264933595545776) (lf 1112510063367127048) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 8560081961807954444302) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326223) (lf 1071984262045827152) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 90119) (lf 3260721) (lf 90119) (lf 90119)) (node (lf 3825541129) (lf 810740301567524904) (lf 3825541129) (lf 3825541129)) (node (lf 1026937276964839618) (lf 1153019920428040206) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9150666052579047833768) (lf 8117459183229922230286) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13691617436) (lf 3539303) (lf 13691617436) (lf 13691617436)) (node (lf 131404458745999) (lf 8412426952121298173980) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 1153019922709741616) (lf 14966972559) (lf 14966972559)) (node (lf 132507192074417) (lf 7305703374689027883040) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 1135014318682636312) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 8412526037910170271784) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 1044957166320730163) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315284664) (lf 8560172052492199690288) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365609119) (lf 1026927929504596020) (lf 122608365609119) (lf 122608365609119)) (node (lf 7084401006900703232156) (lf 1026930679088971840) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474425541) (lf 8781541966586139164680) (lf 128108474425541) (lf 128108474425541)) (node (lf 2105473) (lf 1062957271447371844) (lf 2105473) (lf 2105473)))) (node (node (node (lf 565253) (lf 3522875) (lf 565253) (lf 565253)) (node (lf 1044936280432255112) (lf 131953878761530) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 110514274869385) (lf 882803943993278496) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 9445723835731228196878) (lf 1941613) (lf 1941613))) (node (node (lf 88520417992841) (lf 3359091) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751783057) (lf 1080958479038251036) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804037) (lf 1112497972765573188) (lf 14832804037) (lf 14832804037)) (node (lf 2007267) (lf 9445579730438756728864) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 963877533244899358) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 9298023796645367906344) (lf 16711622825) (lf 16711622825)) (node (lf 6376054815) (lf 9445372551661757775880) (lf 6376054815) (lf 6376054815)) (node (lf 16846119099) (lf 8191345257408394657840) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 1026927930309902400) (lf 2214830105) (lf 2214830105)) (node (lf 12953575599) (lf 1035953272043389028) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 9445732839631948070920) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358969537) (lf 999907975236288582) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 131956831551590) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 1062937480237834272) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 8560009910810986151962) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147990681) (lf 3473789) (lf 12147990681) (lf 12147990681)) (node (lf 8855301943827497287824) (lf 1135039057962696732) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108007568553853078) (lf 990900781685899334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 990879885126402080) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682651) (lf 1035935127954047016) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504349) (lf 9150611973642008690728) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657821789) (lf 8707583853505326350344) (lf 8657821789) (lf 8657821789)) (node (lf 139105067049149) (lf 891816085681651772) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 864779649745617040) (lf 131955624009812) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 96718788228421268288241712) (lf 1112485874110955528) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266164902) (lf 720654011073822734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 9445795924111591833670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261177481) (lf 3424599) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 1080956279746527256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1941709) (lf 990890336124108848) (lf 1941709) (lf 1941709)) (node (lf 132507192058031) (lf 8191246166121964421146) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 116561319952468) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 1026930676807270430) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 122057803939920) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 8781695102167609573408) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 1035935128222482476) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 9298023798844391161900) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657707041) (lf 8191201120230085984264) (lf 8657707041) (lf 8657707041)) (node (lf 2089087) (lf 9445723861019995635772) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927599370633220) (lf 1135033563021803622) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 9445602263833815416992) (lf 1112516660436992008) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404873) (lf 7231970431693979353102) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244315) (lf 1153052355081388112) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 1026913083681701928) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736546106338197510) (lf 1112477079225761818) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742819) (lf 8781541969884674048014) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593097067773902854) (lf 3342697) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416622125) (lf 6862945485923151052828) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 891816092325429308) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347121) (lf 8560081971703559094304) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269787) (lf 878300893853155356) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 9371756729744811786280) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766869) (lf 1112519965682810988) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523849851) (lf 891809488611885104) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 1135014320561684532) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 8486466149786613104704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134705812644037) (lf 1044909887320621064) (lf 134705812644037) (lf 134705812644037)) (node (lf 8658083961) (lf 8560280149878373056580) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 12550774947) (lf 963875883037933632) (lf 12550774947) (lf 12550774947)) (node (lf 110514207752328) (lf 1112497970349654048) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639370194860933164) (lf 8707908115977032499214) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11879587985) (lf 3375481) (lf 11879587985) (lf 11879587985)) (node (lf 97318390276241) (lf 9150422815860589019164) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761367) (lf 1112510067393658948) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8191237162221244547104) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952629915) (lf 878296496611885096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 94905178124558541550665754) (lf 1035937876733116456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 693629114774667272) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492573) (lf 9445723854422925869104) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357631641) (lf 1135014321366990912) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325087) (lf 1117019164847833190) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563297027211302) (lf 9445795890026731372552) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224686273) (lf 1153030364848586822) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 139654084034686) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 1071955128343183392) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 7231916395095520575514) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966516727954) (lf 3408255) (lf 98966516727954) (lf 98966516727954)) (node (lf 417811) (lf 1080956280149180446) (lf 417811) (lf 417811)) (node (lf 5839167513) (lf 1112511167039520838) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 1071944679627030560) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345243) (lf 1116985074618007563) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 9298275998224501112872) (lf 68723839311925) (lf 68723839311925)) (node (lf 778273) (lf 7231916385199915925512) (lf 778273) (lf 778273)) (node (lf 141304224653533) (lf 8781541995173441486908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 131955758227542) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 1112496869227397128) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 8707583856803861233678) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260681) (lf 1062970465587003472) (lf 3260681) (lf 3260681)))) (node (node (node (lf 900812294115631238) (lf 3195229) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12819243183) (lf 9297996766251510611992) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 999895882286219312) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 1044919782925271066) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546503) (lf 16107724944) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 9150611968144450551838) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 129754385449040) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 9445804910420125663264) (lf 2040055) (lf 2040055))) (node (node (lf 34636831121423) (lf 1116999921515298860) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 1080989266438029356) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 9445579717244617195528) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711701987074490430) (lf 8781713131959281877052) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11342766243) (lf 139654084452478) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 1112477078420455438) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 8191201123528620867598) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 9445732885811436437596) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 128105521225897) (lf 1026915282704957484) (lf 128105521225897) (lf 128105521225897)) (node (lf 118210990497927) (lf 98416626106394) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726115) (lf 1044913185855504398) (lf 15906726115) (lf 15906726115))) (node (node (lf 783713206245908614) (lf 3260781) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11215908654132681343016) (lf 7895963154052764991516) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 103362079621180) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 7231970441589584003104) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 50029859659795) (lf 954870333855924252) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526453) (lf 9150422822457658785832) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703500) (lf 6493893499862860808200) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 8523833403) (lf 8781541988576371720240) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 1035935129162006586) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 1117024661869101120) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040516) (lf 8191345235418162102280) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70926889590849) (lf 8560289157077627813956) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 4764852231) (lf 4764852231)) (node (lf 102266259734690) (lf 1116998270368809024) (lf 102266259734690) (lf 102266259734690)) (node (lf 127556839309448) (lf 135800424103968) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104396091627) (lf 9445795893325266255886) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1080969474154692636) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 1112516664463523908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 9445615759235775758368) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 878304193193394216) (lf 33537319477275) (lf 33537319477275)) (node (lf 16845873339) (lf 7896161319033439420456) (lf 16845873339) (lf 16845873339)) (node (lf 140202699579551) (lf 6493974564656153624584) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 9445732861622180626480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677910161) (lf 125357748936804) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 1135039062794535012) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 7305604285601620901902) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564759124410560) (lf 8781641079862801956934) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 9740061028098481635332) (lf 3244363) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685025453) (lf 7084252369413516525592) (lf 12685025453) (lf 12685025453)) (node (lf 1925315) (lf 1112496871911751728) (lf 1925315) (lf 1925315)) (node (lf 61030076833839) (lf 8117414153830718210074) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 116560313417880) (lf 3211649) (lf 116560313417880) (lf 116560313417880)) (node (lf 1466515) (lf 1080958479172468766) (lf 1466515) (lf 1466515)) (node (lf 991317) (lf 1112518863621029958) (lf 991317) (lf 991317)) (node (lf 16712114357) (lf 8707854082677108604960) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832378013) (lf 1134999473396146216) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810909) (lf 7084360466799689891884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1056861) (lf 8191147077034557440008) (lf 1056861) (lf 1056861)) (node (lf 139104664527037) (lf 1044938474622943292) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3557138473) (lf 1035953271707844708) (lf 3557138473) (lf 3557138473)) (node (lf 106115288670369) (lf 74774777298952) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621353597059760168) (lf 7231916388498450808846) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3211535) (lf 1062971565098647632) (lf 3211535) (lf 3211535)))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 131404458762415) (lf 1135017067461705752) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 1044931878560006192) (lf 5302181903) (lf 5302181903)) (node (lf 8855513644349823500462) (lf 8191345245313766752282) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 900814494748737576) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 140749501890640) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 8117414165925346115632) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 1035935128356700206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472885) (lf 963880283097710638) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693667) (lf 8191237149027105013768) (lf 7315693667) (lf 7315693667)) (node (lf 141304358887615) (lf 8191246189211708604484) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515811) (lf 864774701003046936) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139394) (lf 1112497969141694478) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835899561) (lf 882783597659455502) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 9445795936206219739228) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 9445804944504986124382) (lf 90117)) (node (lf 3825606697) (lf 109961767157790) (lf 3825606697) (lf 3825606697)) (node (lf 8412670172896167502018) (lf 1112516660839645198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835670185) (lf 8781532962685419290638) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13691486352) (lf 3408231) (lf 13691486352) (lf 13691486352)) (node (lf 16040583343) (lf 6346391615862070296604) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 1071955129416925232) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363565) (lf 8707863086577828479002) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893321) (lf 1035935126880305176) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 9297933724652820332584) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 1112518865097424988) (lf 8389369947) (lf 8389369947)) (node (lf 141303956185273) (lf 882802289357127728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606352326807) (lf 878307492533633076) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971885) (lf 131954818629690) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315693637) (lf 8117459179931387346952) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099733975230) (lf 990899676335702084) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 106663500726406) (lf 3391803) (lf 106663500726406) (lf 106663500726406)) (node (lf 1044931881915957384) (lf 131953476108340) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486466154191170060422) (lf 1112485875721568288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 8560280120191559106574) (lf 1958123) (lf 1958123))) (node (node (lf 9731956873) (lf 3309935) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783081) (lf 7084324429206577840156) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 1112518862949941308) (lf 14832804051) (lf 14832804051)) (node (lf 111830139851395718072385586) (lf 8560136014899087638560) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897410068490) (lf 1135014318951071772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 7896071247040891846696) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616360984732) (lf 8117206978352254140424) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 17114816747) (lf 1062946276331094064) (lf 17114816747) (lf 17114816747))) (node (node (lf 2214846489) (lf 109964250579008) (lf 2214846489) (lf 2214846489)) (node (lf 4228243487) (lf 131955758268502) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 8560289124092278980616) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002353) (lf 8781713136357328388164) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 131955757809750) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 999887084515123232) (lf 876611) (lf 876611)) (node (lf 139104396091565) (lf 720660608143589402) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320616) (lf 9298122869240100470812) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553951430) (lf 108863664291910) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056518695862450) (lf 8707755003485306273824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279072875734892573) (lf 954870334661230632) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 35738222026805) (lf 1080981569588084776) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144036915261587614) (lf 8117288043145546956808) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304224768189) (lf 8707746011679214305340) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 725166411895472272) (lf 139651400097918) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 70922862567473) (lf 1112477078017802248) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266394310) (lf 6936696425724523053070) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195139) (lf 9445732873716808532038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499207) (lf 3244369) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637904994319) (lf 6641584554839210524696) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679557) (lf 98418102501424) (lf 1679557) (lf 1679557)) (node (lf 132507192090855) (lf 9445615755937240875034) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5838725143) (lf 105562780467211) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 7822284265248361283614) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 1153057307581481030) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 8781650066171335786528) (lf 16443547829) (lf 16443547829))) (node (node (lf 1810589) (lf 878307491996762156) (lf 1810589) (lf 1810589)) (node (lf 95509714830349899516968988) (lf 9297996777246626889772) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1056849) (lf 7231970428395444469768) (lf 1056849) (lf 1056849)) (node (lf 9445872513899808129212) (lf 8560280145480326545468) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927599370633250) (lf 1144039662764933220) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 9445602264933595545760) (lf 999897532694511624) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608659657) (lf 8707655914397899292686) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391763) (lf 1153049056546455632) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 7046766601) (lf 837761899331797032) (lf 7046766601) (lf 7046766601)) (node (lf 1630279) (lf 720660606197432346) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 8191246159524894654478) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1080950782456741916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 1153057306105086000) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363505) (lf 792721500716531744) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393353) (lf 756690503801831452) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 1080962877890134056) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 1112518865902731368) (lf 8389369885) (lf 8389369885)) (node (lf 1121531563521933496) (lf 8707746005082144538672) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218076311) (lf 1035935128759353396) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 1117002671636545600) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 9445624753240890982408) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841401) (lf 1071964470836330564) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 11745468579) (lf 1135009370343440442) (lf 11745468579) (lf 11745468579)) (node (lf 128106595147913) (lf 1112496870838009888) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478821) (lf 8560289127390813863950) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 97317584773263) (lf 3391859) (lf 97317584773263) (lf 97317584773263)) (node (lf 132504104607919) (lf 7084360458003596869660) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 107764152664132) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 7305793446681575456800) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 1026927928028200990) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 9371810772940340330536) (lf 16711622809) (lf 16711622809)) (node (lf 8523603999) (lf 5903651732698609958920) (lf 8523603999) (lf 8523603999)) (node (lf 9372081034554964132026) (lf 8560280138883256778800) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4362346525) (lf 1035935129564659776) (lf 4362346525) (lf 4362346525)) (node (lf 12953575583) (lf 131956697792612) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 8707908112678497615880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358904001) (lf 1044943972181082182) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 1135033559599251558) (lf 7315365933) (lf 7315365933)) (node (lf 1679555) (lf 1062947929088426016) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 8707583863400931000346) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295474329) (lf 3539325) (lf 14295474329) (lf 14295474329)) (node (lf 434227) (lf 9298275991627431346204) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 1112510067527876678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 999887084515360800) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286299) (lf 131952669949963) (lf 1286299) (lf 1286299)) (node (lf 68723570860085) (lf 1117024660258488360) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376103969) (lf 8781370829800298774536) (lf 6376103969) (lf 6376103969)) (node (lf 141304224719085) (lf 8117459208518689669180) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 864779649611399312) (lf 1117009268907638868) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 96718788228421268288241696) (lf 846775145363636232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870067985174806694) (lf 8117288046444081840142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178761) (lf 9445804931310846591046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261243017) (lf 3227993) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585039) (lf 1080958478769815576) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 990888683031461936) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 8707755000186771390490) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 117660831580246) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 131954818400286) (lf 1515687) (lf 1515687)) (node (lf 104576584825608357357961242) (lf 135804584968272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040503) (lf 9445777888822361391136) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454287) (lf 131952938418187) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472891) (lf 1026930677746794540) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 8560136001704948105224) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 8781650081564498575420) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 1062947927477813256) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 7305757407988951777294) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277083) (lf 8560289170271767347292) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 128104984289447) (lf 131952670801960) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736550504384708614) (lf 1112485875318915098) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 9445624756539425865742) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105863866925062) (lf 3178861) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622121) (lf 7084306414808068325404) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 1112497972228702268) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 8707655924293503942688) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 17044376608787) (lf 878304192388087836) (lf 17044376608787) (lf 17044376608787)) (node (lf 3825541145) (lf 7084387486198430908456) (lf 3825541145) (lf 3825541145)) (node (lf 121510733455517) (lf 1153051258992459884) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 8117459201921619902512) (lf 8389615707) (lf 8389615707))) (node (node (lf 7010483411371519295630) (lf 1144021519816441908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 9298122889031309770816) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 1062924286098538504) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023808577) (lf 8707854102468317904964) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 15772115117) (lf 1026926277821235264) (lf 15772115117) (lf 15772115117)) (node (lf 1044945627757707400) (lf 87966299349024) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441399517228) (lf 8781695092272004923406) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 97317584773257) (lf 3408249) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030833321) (lf 900825489059872796) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839151175) (lf 999906881429028932) (lf 5839151175) (lf 5839151175)) (node (lf 2023635) (lf 8560172043696106668064) (lf 2023635) (lf 2023635))) (node (node (lf 981886983818403986) (lf 810740295393411083) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751532957909018) (lf 131954818482216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245099679) (lf 8117261021547782684680) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492541) (lf 8560289146082511536176) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677910173) (lf 1144021520621748288) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325179) (lf 9150548947436481200212) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 9445804897225986129928) (lf 131407277777123) (lf 131407277777123)) (node (lf 141303956250817) (lf 8191345269503022563398) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1548461) (lf 1144052853481914492) (lf 1548461) (lf 1548461)) (node (lf 1794255) (lf 1071944680231256096) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 792718202181648410) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116558702772370) (lf 3441023) (lf 116558702772370) (lf 116558702772370)) (node (lf 1482931) (lf 9297915704756752678942) (lf 1482931) (lf 1482931)) (node (lf 991319) (lf 1044943977214443590) (lf 991319) (lf 991319)) (node (lf 16980582645) (lf 1153009474127659040) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730843) (lf 1116985074618228776) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 9372062974519473537064) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657821777) (lf 7305703361494888349704) (lf 8657821777) (lf 8657821777)) (node (lf 141304224653501) (lf 9445624781828193304636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1859747) (lf 1117010368419266646) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 891811141637423112) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500754985) (lf 8781370833098833657870) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293449) (lf 1071977664975962192) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812294652502150) (lf 3244381) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702671) (lf 9298023787849274884120) (lf 11879702671) (lf 11879702671)) (node (lf 5436465167) (lf 1112511165563125808) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 1062934181703188506) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429708439) (lf 136352529252472) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 9298275992726942973982) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 135805524607056) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 7231970450385677025328) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165839) (lf 1135014320024813612) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021021) (lf 9150611975841031946284) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985967) (lf 9445795918614033694780) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 806241099852414990) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 8707709957593427836942) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211553) (lf 8707908158857985982556) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 131952939237420) (lf 128104984289417) (lf 128104984289417)) (node (lf 127007083520135) (lf 135800021450778) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846266603) (lf 1062927584633421838) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764486) (lf 3309933) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369121227842879528) (lf 8412471988117571960860) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8043744303020015894674) (lf 135802303152188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731804336) (lf 7305757417884556427296) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 85231410240267290920763402) (lf 1026927927893983260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622761) (lf 9297996775047603634216) (lf 12416622761) (lf 12416622761)) (node (lf 995415378645057692) (lf 6936615357632695353352) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 17114833147) (lf 9445624775231123537968) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843072142) (lf 131954483085370) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 1135039060378615872) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004484) (lf 8560280116893024223240) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 8658067521) (lf 8707863109667572662340) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (node (lf 128654538801314) (lf 1135012668878323776) (lf 128654538801314) (lf 128654538801314)) (node (lf 647235) (lf 990879885126164512) (lf 647235) (lf 647235)) (node (lf 139104127639781) (lf 6493974574551758274586) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10109185075051814371347) (lf 3539321) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 106114751733905) (lf 9150449837458353291292) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976631495) (lf 1062957276212330564) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 891800692518862880) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 864783491727163403) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 1080980470076440616) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530088654) (lf 6936696422425988169736) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 114852675792889672658288700) (lf 8707908134668730171440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 106113677893785) (lf 126457260564582) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 1144050660901109880) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 693632413309550606) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564759124345024) (lf 9445723866517553774662) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1188972293469052934) (lf 3293515) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15906250925) (lf 7895909108658213191704) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 891809487940640816) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 882790194729222170) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910035) (lf 107212585435160) (lf 1677910035) (lf 1677910035)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 696345) (lf 1071965574978715718) (lf 696345) (lf 696345)) (node (lf 16980549861) (lf 8781641058972081029152) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894365) (lf 1135014319756378152) (lf 12684894365) (lf 12684894365)) (node (lf 95507501207548606221221916) (lf 900818893063749676) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 761889) (lf 8560081958509419560968) (lf 761889) (lf 761889)) (node (lf 139104664395965) (lf 1062952873400860732) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6778363945) (lf 131956696973323) (lf 6778363945) (lf 6778363945)) (node (lf 141300197695649) (lf 135798813491208) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621361843598311464) (lf 792711605111881742) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3244303) (lf 1071978764487606352) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11611119761) (lf 3514795) (lf 11611119761) (lf 11611119761)) (node (lf 131403519221903) (lf 7896161310237346398232) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 1112516663121346608) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 8560280126788628873242) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214797321) (lf 878307490654584856) (lf 2214797321) (lf 2214797321)) (node (lf 2023615) (lf 8412490009113151242280) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 140754065293392) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 8191201142220318539824) (lf 8658034793) (lf 8658034793))) (node (node (lf 88521357615255) (lf 131954482987054) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 1117002670428586030) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430971973) (lf 8707745983091911983112) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358756543) (lf 8560181070686570725444) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15503581351) (lf 131951597060120) (lf 15503581351) (lf 15503581351)) (node (lf 1459212463387459588) (lf 98415820800014) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108474212521) (lf 8117450176030667472910) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227941) (lf 8707908159957497610334) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 1026907586123563038) (lf 3288670217) (lf 3288670217)) (node (lf 954875284611965122) (lf 1062947927880466446) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9150666052579048063144) (lf 9445615749340171108366) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13691617424) (lf 3424615) (lf 13691617424) (lf 13691617424)) (node (lf 16040452239) (lf 7084261378811794538524) (lf 16040452239) (lf 16040452239)) (node (lf 13893165199) (lf 1071953476324278320) (lf 13893165199) (lf 13893165199)) (node (lf 132507192107185) (lf 6936768493214165762080) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929289) (lf 131954482806808) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 6862999535715749363752) (lf 4362543157) (lf 4362543157)) (node (lf 6241869853) (lf 1071977669606621276) (lf 6241869853) (lf 6241869853)) (node (lf 1153058410315284712) (lf 8117450194722365145136) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014166282383) (lf 109964250480692) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 9298276008120105762874) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678076773038304280644) (lf 8191246156226359771144) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881518900173848766) (lf 999906875724660804) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 1044936279962468488) (lf 1135006071808557108) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466157489704943750) (lf 846764694902824992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925347) (lf 8707854072781503954958) (lf 1925347) (lf 1925347))) (node (node (lf 10805715087) (lf 3342703) (lf 10805715087) (lf 10805715087)) (node (lf 97318524493969) (lf 900814493943431196) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 1071960077420576828) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 8707709967489032486944) (lf 2023669) (lf 2023669))) (node (node (lf 120409073885339) (lf 878307491057238046) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 1080969474959999016) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 8707502788712033533960) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 1071953475720052784) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362346527) (lf 954870336271843392) (lf 4362346527) (lf 4362346527)) (node (lf 8523341855) (lf 1117010368754810966) (lf 8523341855) (lf 8523341855)) (node (lf 57731273252903) (lf 8707863076682223829000) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002305) (lf 9445795923012080205892) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 4094042157) (lf 131956697333860) (lf 4094042157) (lf 4094042157)) (node (lf 876635) (lf 1044923081459916832) (lf 876635) (lf 876635)) (node (lf 132507057627309) (lf 8117288053041151606810) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 8855234388183685070992) (lf 9150611967044938924060) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108007568553951382) (lf 135802974240838) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 8781541979780278698016) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813403) (lf 963877533915988008) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026781) (lf 9150548923247225389096) (lf 35738222026781) (lf 35738222026781)) (node (lf 778333) (lf 8191075019440519381000) (lf 778333) (lf 778333)) (node (lf 139105067180253) (lf 8781532987974186729532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 864779649745649816) (lf 963886881576763476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567457) (lf 792708304630841352) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870068535266394278) (lf 7231844330904412749838) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 8707908146763358076998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3293521) (lf 92919001391241) (lf 92919001391241)) (node (lf 61027123601455) (lf 6862945483724127797272) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906611405) (lf 135801497845808) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735787) (lf 891797393983979546) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 107215269789760) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 1080969474288910366) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 120958292295760) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 9445732852826087604256) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832607389) (lf 109964250415148) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187765) (lf 900825490133614636) (lf 106115557187765) (lf 106115557187765)) (node (lf 663585) (lf 846751502105542664) (lf 663585) (lf 663585)) (node (lf 9335178535360133824700) (lf 8707854098070271393852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348923201055637508) (lf 131956831969382) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 9445602264933595480224) (lf 1112511162878771208) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608659625) (lf 8781442890692871716878) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162395) (lf 1071986461069115472) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286727) (lf 3326257) (lf 286727) (lf 286727)) (node (lf 57727649128457) (lf 864783497096069160) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736550504854511682) (lf 806232304564568090) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 8560181040999756775438) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 3228009) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 6346436651858344083484) (lf 1450033) (lf 1450033)) (node (lf 22549241934) (lf 882808885621522483) (lf 22549241934) (lf 22549241934)) (node (lf 141303419347177) (lf 8117360113933724549152) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715631349897) (lf 878294296783290396) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 9150395800859894513704) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 1071984266676387944) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186360) (lf 8781532981377116962864) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076303) (lf 131954483036212) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 8486457142587358347328) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 990866690986868744) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658083965) (lf 1153029265336959044) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1006706695) (lf 3195197) (lf 1006706695) (lf 1006706695)) (node (lf 12550791341) (lf 109964048859200) (lf 12550791341) (lf 12550791341)) (node (lf 128106595131529) (lf 891800691847618592) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429613) (lf 8707863079980758712334) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10805715081) (lf 3539315) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849681) (lf 9150395794262824747036) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 135802840023108) (lf 16443416773) (lf 16443416773)) (node (lf 2007219) (lf 882793493264105504) (lf 2007219) (lf 2007219))) (node (node (lf 837756402579759250) (lf 1116999920575774750) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 963880282695057448) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 6493947543058389352456) (lf 52232909938719) (lf 52232909938719)) (node (lf 2072701) (lf 8707854091473201627184) (lf 2072701) (lf 2072701))) (node (node (lf 4362346521) (lf 131954483134528) (lf 4362346521) (lf 4362346521)) (node (lf 17114341567) (lf 1117018065336205412) (lf 17114341567) (lf 17114341567)) (node (lf 108203214755541699262988326) (lf 9445777875628221857800) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224751857) (lf 1062958370958999622) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 12685025453) (lf 136355549151352) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 1112518861070893088) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 8781370839695903424538) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670937) (lf 3359103) (lf 14295670937) (lf 14295670937)) (node (lf 483379) (lf 6346436652957855711262) (lf 483379) (lf 483379)) (node (lf 712789) (lf 999907975236206643) (lf 712789) (lf 712789)) (node (lf 8389566549) (lf 1044923081460154400) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345243) (lf 131952670171176) (lf 14832345243) (lf 14832345243)) (node (lf 68723570860061) (lf 1135039058768003112) (lf 68723570860061) (lf 68723570860061)) (node (lf 778321) (lf 9445453616455050592264) (lf 778321) (lf 778321)) (node (lf 141304224719069) (lf 8191246184813662093372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268019740704) (lf 882780298319126536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 8191075022739054264334) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 999920069864292432) (lf 3211529) (lf 3211529)))) (node (node (node (lf 756688309946753158) (lf 3539291) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11142328850567662002214) (lf 6862999526919656341528) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465223) (lf 1112510066051481648) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 990876586591518746) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 125357412974692) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 1117002669354844190) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 127555362160720) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 8781713116566119088160) (lf 974951) (lf 974951))) (node (node (lf 52229017165851) (lf 131952938606636) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399665309) (lf 1035937877001551916) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 8707709954294892953608) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747966) (lf 9445732868219250393148) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6912548903) (lf 136355549569144) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 1071955126732570632) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 846754800640425998) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293467) (lf 8707863122861712195676) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1134999474738790440) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821735768159698950) (lf 846775146571595802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255299691) (lf 990869989521752078) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105864873598986) (lf 3195245) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416605737) (lf 900812294920142876) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 103359462211635) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837160) (lf 8781442900588476366880) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 32437673631771) (lf 878307490923020316) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 8412553059507934543912) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 1153052358504087662) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 8191246178216592326704) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191075032088930599054) (lf 878307492936286266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 1080989267780206656) (lf 4362592315) (lf 4362592315)) (node (lf 9003074085041039229124) (lf 1071931485487497224) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8658083905) (lf 8781641078763290329156) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 12550791331) (lf 1035933477075992640) (lf 12550791331) (lf 12550791331)) (node (lf 1044945627757707400) (lf 98417028759584) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944845590572) (lf 9445777878926756741134) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 792721505079378056) (lf 3424633) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751766673) (lf 7896071240443822080028) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376054855) (lf 1112511166905303108) (lf 6376054855) (lf 6376054855)) (node (lf 2023603) (lf 8707745996286051516448) (lf 2023603) (lf 2023603))) (node (node (lf 981886983952621714) (lf 810740296400142376) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819341499) (lf 1117002670025932840) (lf 12819341499) (lf 12819341499)) (node (lf 140202699612319) (lf 8191047997842755108872) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889361469) (lf 8707863098672456384560) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357598865) (lf 116561655914580) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819226783) (lf 1080990369707769956) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643271) (lf 5903651735997144842254) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564759124410608) (lf 8560280150977884684358) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1188963496369373188) (lf 3162443) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906349229) (lf 6346382606463792283672) (lf 15906349229) (lf 15906349229)) (node (lf 1925327) (lf 846775148047990832) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 8560081968405024210970) (lf 1957999) (lf 1957999))) (node (node (lf 116560313385106) (lf 3473791) (lf 116560313385106) (lf 116560313385106)) (node (lf 1532083) (lf 7084324430306089467934) (lf 1532083) (lf 1532083)) (node (lf 712729) (lf 1112516664597741638) (lf 712729) (lf 712729)) (node (lf 16712114405) (lf 8191345248612301635616) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319069) (lf 1116999921246863400) (lf 1319069) (lf 1319069)) (node (lf 68723839311901) (lf 9372080988917983051816) (lf 68723839311901) (lf 68723839311901)) (node (lf 6376005665) (lf 792708306576998408) (lf 6376005665) (lf 6376005665)) (node (lf 141304224522429) (lf 990895278289190972) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3020234787) (lf 1135024766928781398) (lf 3020234787) (lf 3020234787)) (node (lf 106115557105825) (lf 1112497968739041288) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738601) (lf 9445453619753585475598) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 1153042459476590672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652559497) (lf 3277149) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16040468655) (lf 963880281621315608) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1044931877552939056) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017742) (lf 1071941381092147226) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 138551552508028) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 6641602578033813061672) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 130853897093200) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 7305757426680649449520) (lf 2023655) (lf 2023655))) (node (node (lf 52228882915343) (lf 1144021519279570988) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 1135039059036438572) (lf 106115557138605) (lf 106115557138605)) (node (lf 8634112179769926238370) (lf 882780299124572168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985951) (lf 891820483728162884) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11342766215) (lf 1144050657881211000) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 1112485874513608718) (lf 1859779) (lf 1859779)) (node (lf 132506789388457) (lf 9445579720543152078862) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277089) (lf 9445777921807710224476) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 1135001673762045996) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466157489772093634) (lf 1112510064575086618) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941739) (lf 1071934784022380558) (lf 1941739) (lf 1941739))) (node (node (lf 927837190414786694) (lf 3342701) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1369129474381430828) (lf 1080956280014962716) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 990895284127760444) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586608) (lf 846764696245076000) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 85232590831888008332066826) (lf 1035935127148740636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 9371783751342576058408) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 7231763262812585050120) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599019) (lf 990888681219424304) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 1116999922454822970) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 1144046259633373248) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260036) (lf 8707854069482969071624) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 8658034753) (lf 8781650085962545086532) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124076) (lf 1144019868133081152) (lf 128655344124076) (lf 128655344124076)) (node (lf 745551) (lf 990890335050367008) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 6936696432321592819738) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237139) (lf 3187075) (lf 1237139) (lf 1237139)) (node (lf 132504104607913) (lf 9298023790048298139676) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631447) (lf 1112518863486812228) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 8117459193125526880288) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569883) (lf 864783491928686632) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845856923) (lf 9150539916047970631720) (lf 16845856923) (lf 16845856923)) (node (lf 1004422578034032798) (lf 7231844327605877866504) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 114852565098911132447113276) (lf 882808886426894396) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 106113677893777) (lf 16107765955) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356260913) (lf 135805524607027) (lf 35738356260913) (lf 35738356260913)) (node (lf 131407143526599) (lf 8117261024846317568014) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564758855909568) (lf 8560289158177139441734) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 1188972293469052932) (lf 3342667) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15906349229) (lf 9297861658262689251352) (lf 15906349229) (lf 15906349229)) (node (lf 1053962173398220994) (lf 891811144321777712) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538450182222) (lf 8117450182627737239578) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080579607) (lf 107213659177000) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136882) (lf 900815593589293086) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 991257) (lf 1112519963132674118) (lf 991257) (lf 991257)) (node (lf 16980549845) (lf 9445723845626832846880) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832378013) (lf 1144021519011135528) (lf 14832378013) (lf 14832378013)) (node (lf 95509714830349899919687724) (lf 1080962878158569516) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8657805393) (lf 8707655911099364409352) (lf 8657805393) (lf 8657805393)) (node (lf 9445872513900345131228) (lf 1071960072789819452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6778429481) (lf 131956697751652) (lf 6778429481) (lf 6778429481)) (node (lf 141300197630113) (lf 990866690986631176) (lf 141300197630113) (lf 141300197630113)) (node (lf 1621361843598295080) (lf 8117360104038119899150) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3260687) (lf 1153043558988234832) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13758603409) (lf 3457381) (lf 13758603409) (lf 13758603409)) (node (lf 11745419407) (lf 9150539907251877609496) (lf 11745419407) (lf 11745419407)) (node (lf 6375989263) (lf 1062947930162167856) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762097385646) (lf 8707854079378573721626) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825475609) (lf 109964250251288) (lf 3825475609) (lf 3825475609)) (node (lf 1368215) (lf 8486276985408123666472) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 999920069864292403) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 8707709976285125509168) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357615247) (lf 1116999921649516590) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 1080989266572247086) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315726437) (lf 8781532959386884407304) (lf 7315726437) (lf 7315726437)) (node (lf 140204578824415) (lf 8707755023276515573828) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1384489) (lf 864776900026302492) (lf 1384489) (lf 1384489)) (node (lf 1459221259480481796) (lf 135799216144398) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803273) (lf 8191237152325639897102) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 8781695136252470034526) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 7046832169) (lf 131951999713310) (lf 7046832169) (lf 7046832169)) (node (lf 1026932878649893058) (lf 1071955127135223822) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8855486620552901755048) (lf 891790796914212878) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112161730035856) (lf 3457383) (lf 112161730035856) (lf 112161730035856)) (node (lf 131403384938639) (lf 900806797361922076) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 1112519961656279088) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363561) (lf 7231916398394055458848) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805780617) (lf 1116999920173121560) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 7084360464600666636328) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 1153042462899437660) (lf 8389369941) (lf 8389369941)) (node (lf 9445854497302812360888) (lf 8191237171017337569328) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326799) (lf 963877534721294388) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905906333) (lf 963880284305670208) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132963) (lf 8707754990291166740488) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 1044942872669454404) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034123400) (lf 864793392700719162) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 882793492458659872) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056427) (lf 8781641049076476379150) (lf 2056427) (lf 2056427))) (node (node (lf 11879456911) (lf 3482023) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849705) (lf 8412490002516081475612) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206597) (lf 891820490371940420) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056437) (lf 8781496943784004911136) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776339) (lf 109964250300446) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 9150449844055423057960) (lf 12416524441) (lf 12416524441)) (node (lf 8523604055) (lf 8781289765007005958152) (lf 8523604055) (lf 8523604055)) (node (lf 17114816699) (lf 1153018270220681264) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 963877535526600768) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 1135024767264325718) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 8781650052977196253192) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358969585) (lf 990900775847329862) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 7315267629) (lf 1135032460087623780) (lf 7315267629) (lf 7315267629)) (node (lf 12175328519692063621130) (lf 1044923082466983968) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127590573) (lf 8191075029336124031002) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295441555) (lf 3441021) (lf 14295441555) (lf 14295441555)) (node (lf 8855301943827497320592) (lf 9298185919634883772444) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108003719927611542) (lf 990900775847247923) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 9445624766435030515744) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813403) (lf 1026927928699289640) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311931) (lf 1080989266169593896) (lf 68723839311931) (lf 68723839311931)) (node (lf 6376104017) (lf 8560009900915381501960) (lf 6376104017) (lf 6376104017)) (node (lf 139105067180221) (lf 9445615774628938547260) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 864779649745649808) (lf 1026937276360065108) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862469153) (lf 806241099449761800) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076843046387410583718) (lf 7305631307199385174030) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 8781713137456840015942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 3342673) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060943) (lf 900812294651707416) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810637) (lf 990888681219186736) (lf 1810637) (lf 1810637)) (node (lf 140203907735783) (lf 8117459189826991996954) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 13423370384) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 963880282023968798) (lf 1515699) (lf 1515699)) (node (lf 8255168603) (lf 135804450734160) (lf 8255168603) (lf 8255168603)) (node (lf 2023543) (lf 8707908125872637149216) (lf 2023543) (lf 2023543))) (node (node (lf 14832607389) (lf 1026927928967725100) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187757) (lf 1080969475228434476) (lf 106115557187757) (lf 106115557187757)) (node (lf 1056801) (lf 8117414143935113560072) (lf 1056801) (lf 1056801)) (node (lf 9445872510601273245884) (lf 8781641074365243818044) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773348927599370584068) (lf 1117019164512288870) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 9445602264933327044768) (lf 1044933528968298504) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136905372803303) (lf 9445525677347623534606) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195163) (lf 1153051255569743952) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 548871) (lf 548871)) (node (lf 57728185999369) (lf 109962438246440) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664488512300269574) (lf 720660610760835098) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 8707754993589701623822) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 3309929) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189365801) (lf 6641584557038233780252) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933395) (lf 882808893070671932) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 8191147090228696973344) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828750302635278472) (lf 774704902311346204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543129) (lf 9297969753449839362088) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 1071986465699643500) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 9445615768031868780592) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 1116999922052169780) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298010295745849426076) (lf 1080980471687053376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132933) (lf 999873890375827464) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023841345) (lf 8191345268403510935620) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 1543577607) (lf 1543577607)) (node (lf 15772016813) (lf 954868683783176256) (lf 15772016813) (lf 15772016813)) (node (lf 127556839325892) (lf 891800695136108576) (lf 127556839325892) (lf 127556839325892)) (node (lf 1639378441399517284) (lf 8781650056275731136526) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11879456905) (lf 3252619) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766697) (lf 1080966175619760156) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098999269653364932) (lf 990899678147739716) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056439) (lf 8117450185926272122912) (lf 2056439) (lf 2056439))) (node (node (lf 981871590655615122) (lf 1144021518340046878) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751533025091634) (lf 1026930677478359080) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451359) (lf 7305604282303086018568) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727732019261) (lf 8781641067768174051376) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10625612834976808796184) (lf 1116999922857476160) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 1135032463845720164) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118569510) (lf 8781713103371979554824) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304224751809) (lf 1071965570347958342) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450157) (lf 138554572406908) (lf 1450157) (lf 1450157)) (node (lf 1925325) (lf 1071944679626792992) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 9445453626350655242266) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670941) (lf 3383707) (lf 14295670941) (lf 14295670941)) (node (lf 417827) (lf 8412471989217083588638) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 999907980940656710) (lf 8120885333) (lf 8120885333)) (node (lf 8389566517) (lf 1062937480238071840) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861595) (lf 131954482937896) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 1144046258022760488) (lf 35738221977629) (lf 35738221977629)) (node (lf 1056863) (lf 6936768480020026228744) (lf 1056863) (lf 1056863)) (node (lf 141304224719037) (lf 8707755018878469062716) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 319523) (lf 1026938375871692886) (lf 319523) (lf 319523)) (node (lf 106115691421857) (lf 882803942382665736) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 8560009904213916385294) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227913) (lf 1044956066809086032) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900803498022609030) (lf 3178845) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142328850567594819598) (lf 9297969744653746339864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6376005711) (lf 999895880608145456) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 999883785980477466) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429642899) (lf 126456924602470) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 1080989265498505246) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 135805256138832) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 9445795903220870905888) (lf 974935) (lf 974935))) (node (node (lf 18144022421519) (lf 131954482970668) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 8486529189186280128556) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 8781496930589865377800) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711704186634616894) (lf 8707908141265799938108) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6912598055) (lf 138554572824700) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 806232303759261710) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 8117414147233648443406) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490077) (lf 8781650099156684619868) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 101716705222793) (lf 864785696119324716) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 882803943590625306) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 999877188910710798) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124972175) (lf 3244397) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215908654132681343016) (lf 7822176177757792567324) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 103366106153020) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 9445525687243228184608) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50031738724379) (lf 109964250284060) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639513) (lf 1080966176425066536) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 5903597689503081414664) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833435) (lf 8707755012281399296048) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191210140627843104918) (lf 1026927929907249210) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 1080990367291850816) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 1152996279988125704) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 8658067577) (lf 9445723865418042146884) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 15772016803) (lf 131954281414720) (lf 15772016803) (lf 15772016803)) (node (lf 127556839325832) (lf 87968916832288) (lf 127556839325832) (lf 127556839325832)) (node (lf 1639378441399468076) (lf 8781713106670514438158) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 8412580074508629049372) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839052823) (lf 1044942877702815812) (lf 5839052823) (lf 5839052823)) (node (lf 2056419) (lf 8781532972581023940640) (lf 2056419) (lf 2056419))) (node (node (lf 1286173) (lf 878300894658461736) (lf 1286173) (lf 1286173)) (node (lf 12685107355) (lf 1135017068535447592) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579599) (lf 8707556831907562078216) (lf 140202699579599) (lf 140202699579599)) (node (lf 68726792364093) (lf 8781650074967428808752) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 106113677910169) (lf 117661167542358) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 1117024664285020260) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 7231817309306648477710) (lf 131407277777095) (lf 131407277777095)) (node (lf 9482770506747171700928) (lf 8707854103567829532742) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1188972292462395396) (lf 3195211) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1941677) (lf 6862891440528599253016) (lf 1941677) (lf 1941677)) (node (lf 1794243) (lf 882803945067020336) (lf 1794243) (lf 1794243)) (node (lf 69826438324327) (lf 846761397710192666) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 116560313417874) (lf 3539327) (lf 116560313417874) (lf 116560313417874)) (node (lf 1466531) (lf 8412490003615593103390) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 1062958375723958342) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 8560280130087163756576) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684894365) (lf 1134999473395925003) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810925) (lf 6862999537914772619308) (lf 68723570810925) (lf 68723570810925)) (node (lf 761937) (lf 8117360100739585015816) (lf 761937) (lf 761937)) (node (lf 139104664527069) (lf 999902477678149692) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6778331171) (lf 1144031966183538774) (lf 6778331171) (lf 6778331171)) (node (lf 141300197728417) (lf 98415418146824) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621361843598311524) (lf 6936768483318561112078) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162383) (lf 1044957166320730192) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122891) (lf 3293533) (lf 122891) (lf 122891)) (node (lf 105015240155279) (lf 1117002668952191000) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 1044933531652653104) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 1153006175592775706) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 878288798956634136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 7084324435803647606824) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 135805658841168) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 846773492338098224) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798358) (lf 878307492130979886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557138589) (lf 954873083842953262) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 8117450172732132589576) (lf 1876069) (lf 1876069)) (node (lf 141304358887647) (lf 8117459212916736180292) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 882803942785318926) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 7305793436785970806798) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293473) (lf 8781713149551467921500) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 828759099802173576) (lf 131953073455150) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7896134315035445444742) (lf 999897533902471194) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943843) (lf 1152999578523009038) (lf 16040943843) (lf 16040943843))) (node (node (lf 927837191354318991) (lf 3162479) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1369129474381414440) (lf 9150341751067296202780) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241820741) (lf 1112510066856788028) (lf 6241820741) (lf 6241820741)) (node (lf 811091) (lf 8117414157129253093408) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897477251082) (lf 131954482839580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 900825489865179176) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763637916) (lf 7305550239107557474312) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980599003) (lf 999895880608383024) (lf 16980599003) (lf 16980599003))) (node (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 9298276011418640646208) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611204) (lf 8781641045777941495816) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 14167680482238421467200) (lf 8707908145663846449220) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 128655344107682) (lf 125357748519012) (lf 128655344107682) (lf 128655344107682)) (node (lf 876623) (lf 990879886938439712) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 7231844337501482516506) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269907) (lf 3219847) (lf 1269907) (lf 1269907)) (node (lf 132503030800529) (lf 131954818383900) (lf 132503030800529) (lf 132503030800529)) (node (lf 118211661586583) (lf 1071964475467087940) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763))) (node (node (lf 51131384602653) (lf 878307491728326696) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 9298113868637915480104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088606) (lf 7305631303900850290696) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224768237) (lf 8117450201319434911804) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677861009) (lf 136352865214584) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738222010417) (lf 806222407751811080) (lf 35738222010417) (lf 35738222010417)) (node (lf 131407143526567) (lf 9445426598155821203470) (lf 131407143526567) (lf 131407143526567)) (node (lf 1157563659344281792) (lf 8707863110767084290118) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 84122371432583) (lf 3178833) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 900806797093486616) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 891809491229130800) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 8191237158922709663770) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838675991) (lf 107214464483380) (lf 5838675991) (lf 5838675991)) (node (lf 12685090997) (lf 8412526032412612132894) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248285167640) (lf 1153030368271532102) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980549813) (lf 8560289137286418513952) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719763613) (lf 878297596391964716) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899919622172) (lf 9297969755648862617644) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6241787937) (lf 8781442887394336833544) (lf 6241787937) (lf 6241787937)) (node (lf 9445872513900345131196) (lf 1153024867290447932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6778429485) (lf 1117018065000661092) (lf 6778429485) (lf 6778429485)) (node (lf 7121298999747529801888) (lf 990890333439754248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132506789404901) (lf 8191147080333092323342) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293455) (lf 1062977062656868432) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13758734481) (lf 3539301) (lf 13758734481) (lf 13758734481)) (node (lf 16040452263) (lf 9150548914451132366872) (lf 16040452263) (lf 16040452263)) (node (lf 7449731087) (lf 1112518862144634928) (lf 7449731087) (lf 7449731087)) (node (lf 9372022478413690945710) (lf 8781641055673546145818) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3825410057) (lf 954870333587488792) (lf 3825410057) (lf 3825410057)) (node (lf 2023575) (lf 1080958479843557416) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 1062970470351863900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 9445579739234849751088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326811) (lf 1135014320159031342) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472861) (lf 9150422829054728552500) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 9445615746041636225032) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099734106334) (lf 8781541999571487998020) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2751782921) (lf 131951865495580) (lf 2751782921) (lf 2751782921)) (node (lf 11953940565910645915652) (lf 999897533097164814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803241) (lf 8560172033800502018062) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440943) (lf 8781713150650979549278) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p37215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d4052809b0ee3011426341eda2a6336c0f645af814a0a1404f41ed88e211bc8aa856322760a34235843f1f963f2467087630c66029444a809f149e22fc12f869d0cd219b440285cd1496294c14e829b03da16bc1cd8771110a22dc4694cdb88e2454c23580a50136027c0238045050a337466d9117038f05540e3515388e611c42b1846f08d645348ae915322b6157c6c1515d8aca45728b5c55f1f6d45a61e0846b112a22fc402829d053e097c106867b0d0e459e2af8fb4a2cb188c22e51638c66458644a88bf100a457e102829ea2bb11c42b1846f08d63b1c76191391d7e3b143bb8897113222bc450884310ea1504235846f1d7e11c4762877722ae3af4618843d08ae113422d84f91c8204f4287849d050a028433d867f008e1a1c76090a120ba1024755515b9b0a36246c5915989da447a8abc4ed0a81455612282471e9d454e6e3914d1a7d4546233815d09da150428d851f0efa453e36e875ea29b00f4051809aa29702fc3b35149807a02a404d5147865a45163118240a28702fc8a0c4f9025d44fe5b4807b147544f67a987771ea144de21f8fbf226e3d3289dc467014a420289cc43f1d863a6c89bc2490c6544d68798698a267440c4325131889a1124897c6f70de614ea896c44f04fa074411d512b85e61afc2e25129889e11242db86890cf1449e44783fca24b09ec04e4817830e0634720437781a60ddc06a47eb8afa3ed20bcc8a10fd5038608f812101c2205c0bc51238aae44862b28eaea23f1ddc2a047438e861d3c361511d808610a4210511b889e112434385b70ce9202e43c880b2233081414d4877913621da88bc3d307b60c0288ac44b22270b6416b8022a22308140f0510f8aae159476a510d8b6e109c210510b8e5a18ca884c7bf0cda1ee2883c285013944162ab8dfaa20721e440551018aae3e5287fd0fd21fe15342ab8ff0a1ff43f47ea85451fb943f62a785630ab23f3287dc469011143e622f84a9080941462329050a1ef06040c28300a1eb07b4802489b90f2226a2a1c463011114fe2a184530a7d43ce335866508b943c607784c4a13f1bcc1d9909e8f071bcc3c1437186e21c843af50ef80aa43b63eb88bd0f9543ae17682e90339217642e8446a1d3210443050e7863e0342872c3ad07c1419e3789066a1c7015c870c8af0f9d1c3637883250bfa1c32858c6f10e19233685888cca1bf1f6486ec8bf112940ce3789032a1b70cac81950d18bfe434286cc3ad0f560f9a198c2cd022a0cc286bc2cd0661435617682e90325434e41988cf919e2332868c6f106521c1a867c4e902ea0472866c1bd07c9210645f8840a19741e41fe50678c06419a864c0f3218f124c26350c585fa064a861c84f115e1f6a41dc83b107a232a409c8b7102520864678820a1830ba411050bf8bd642f60fb85c6a177161c361419983320b7284ec6f1213942e60ba8f98a13b0ca484e50b78de2427285ac6f106521b4c2ff8706a0db0edc33c42bd86420eb415e83e0902f0b9483687f08f8f1f1c40b42dd85960b72859c6f30e361dfa858c8cf116142be41b88b5916e22d2856c6db0ec142ae2f9869ca1531c6c3af4199902222ca0cac19505f20662853c6df0ec142963e3883a910f229c44350a38de21b5485082eb0e0d22a637886d9063e1c1a3e4c7c911521a8a850c56d0b8d20464628810a13f1c9c3c148198f9220641724881919e220284ec6d30e0d426e16a86f30e4e1b0a170c2d305c1426638a832f859a0cba84bc71b0f011d9e279812e8ec71d9c3538762a12b2a4c58383491625424e188830b160d424637b80eb09261312847c6f10daa29fa846c6db0eca422e35b8596a1131b743b25087872e0f34811c2e5204620ca59ec6f116792c8e37a81f90ae617122cfcb271646133c59043e987d238a42ab8e1e8b331664354859e87d3158c2ac8e1487cb0fa417483e4a10b0564254851aa10702fc097508182ba020a83fc155010541f682e857b111f211c2ec87c58f8a223a83dd05b20ba41e644b9077915e210a83ac2f707c141ce2338163010541c6192870ca0df1ffc836c8b7103910861f88420a0d71bc4833506988c60212833c3290e19419644a88bf1115418e35386b9095d20064538800845303ac087422384460bac1144a7f86521c2a53eca7b14fa133453f4b4586561c3259ec32b0e152ce659c8b45099a2cf259cc4d309b22ce253dc4d309b229ea830c6d50e09405604d809d00e201bc07983b5064e405282fc2750cf141761f5857b004e0ff282dc57b0c6141664508874a0af0fac2c1802907f9415624a86c2a0a700941058056a0a3187422e504f8c2e1172826c1d30d85412e12b864ca093041c068504780520fac1fe81e7208b211c3fec8790ff9410e27a86c2a08300e481fc267012540f627c845ca07707c41105039805240de10290358066015a819c6d30e11024e03b8092a06300a4103857f03c940be1938220a05b0c8c1f348ab918a22aa815c8bd109540a63fc9027917e1f32812c2e5101e408e4678818a04300e4049501f917a1f5a80ec1050601406e45e87e4a03322bc3fd50178afa18c2366c5070d9a1cea80ac6f503ee0c02809c3b30e4e0cfa808c48b0141403e2318406a01b0c8c0df810ea0171bcc33981fb0b9540260fb85c4843303ac26242138432084c180500780961092802c56b0b55) (ReplayFast.packedGroup 6 0x431e37b90c6a347188430f86c2a3430234396919f89da4676233919b82c6147a8ccc02b00a9465e0c3911ea32b1ccc39a8fb6a3273eb439b8fa6a323383c39b8e08a31f12a4291518d84820064050518b865a09028c4d0130481461e18c83dea30b45643bb8519219214ea8c1d1611f5e11ec7d4516188e211bc7e041ed8b0618c2046c1ed011a3d22813c4ed22b242a42a0408d83da45840464a4b80ae0d768138894811b0d7452581ed087e3eb4703863308fa22647d488a110ea02343eb907f1f4e10f422684631eea4604732813d093e143a8c0c17f15b7051c84147d788ce4202046c43f03da3eb43198899114221d444a88bf100a1f3444988bd0fca292c703847d1f5211fc7d7835d08d602b46c08adb0fae3e9c311808d1cca05fc0a384f9025e007c22e408d805a110421e813d0a1e1274102829b011a047405b800500a60554697c0f901a51f5e56d81ed1496381c1ae80ad1b0200b421f8fad0c66225445f8805112622f43eb847d1f5211fc7d7846b02ba13b428f851b0dba46047d8875f0786188414e825f1a5d460636e8e0708fa3ea4276847f1f5e330c662846b08821d043bb91590a7605a40c4817f0926023c19f86c304be187c8bfc1d304812b6e0f68a4b1c0e0d740568d81005a10fc7d68633112a22fc4028893117a1f943eb847d1f5211fc7d7846b089a113c233807f1f4e45fc88f8fb10ec60f0c56d808d053945fe703847d1f52110421e816902fe023c732825f027a047c196823ca10b1aa435b87649a5f13b428f851b08ba1b74010875f0e4209025fcc7770cf5205e22f908486bb07b48b0881717f2292c0f68137078204fc703847f08d610fc6628fad198634bc7358faf1f4e18cc05f84f908ce226409988a1065a20bc1ae82db01ae188c19e84ab09461174734c3f50d85205e0f69161149607b47348bf9102e097c703847f011a0f0421f8fad1f5e18cc3118895113222fc45087f3100a20bc0d7829f06be03e40fe832d0482081400c806d1b01205e1e0843f053a201445f8895102d45f627691649cd3292c0f68e6917f145ee00e80d0a2f303e40294e69878210fc7d68e070c6611fc44a88991f5e22fc45086230fe62014417829d06be0d8c12f808d065a0b6c11e8241035e01ec00e8e68a2e7051c8b98082905b22fc416517796360d0c5875175912a18ca6dcc32307bd292e52581ed1e91292e52581ed08d636e4052917502fa399409e90731f4d45d609b80a52276026c7d38017027a020c7329173889a04ba6dcc1ed22c2292c0528db902d2061c0be846b088210fc21e8fad1f523994319847b11263ebc8adc8bd0fca456c08f4db983da292c0528db90776071a8b8c10700dd45be1dd829ca2d300648a251559cd63aea525c1ed14962fe4735c5511f5136e68b08db8949707b47a48a4b03da45540c68d2f9d7604e47324a4b83da3d240f6843f22c245540b4818d17f20f048b48d2f1cd618cc44a88bf0fe6292a8b4c1ed22c210fc40b83c108d6110421e8893112a226445e88bf11421f943f98805105e21d408e81af053a0a7c1b180b701f2097c16d820522d2027401e907301aa360c8b6c49d0a1d45a60518d80a2ab07b48b08bf9078245528b0c2491f5945560f68db99b72455209ac4f902694556235914d1b0136e621f9161102d2fe60f68eba902f18cc7d641ed887e11cc8aa81ed102e383c6f586331132228443a8897115e210c44a88bf0f9a224c45e87e508e611bc705843b0aca371c0bf8db917f204dc09e8e0909da119c83990850a3602b46fb849d1a3e44de01383fa97f311cc2378e0b02fe36e42388e1102d211ac220843d023a02dc002800b0c4605545fc8e090a1e44dc24e8d1f020e034a5fcc15503062fe4276846720e6337422e81b91c260f0c48a5137887a143c24e80d301f20152734c0f901a1205e0f6816908de11c440b818702fa3f047a691371cd2224c45e87e508d6110421e80a522b6047c09e90731f65456e19682850c46090400c809c902f07b423788171e9a3a6c0c78c9308e23d442378f4d08d6157c7a58cdd227315a47a94cdd8eee13b423381630a36337429d4817a2aa11bc23588171d7e44dc1e08895117e201414e825f2272361466dc03d19b544e640b846f1d7e44dc1e0915522c1292e07d81ae902f4554525881722b644e28aec8a10fe9456e1e0843f22c615a47e451399496205c2b18ec6949715945254d2f88d610fc7358d2f0c6600f40518895013a22fc12f88050539292e525846b1a7e00f41428cdb8146027240bca4b0eee336c40b9155087e44e4319916a90e322fc43851398c4645a240bc1ed02d2110421e9139102e3af44498895027a22f445f87e50f9a0474002800b1f8b081402b4cdb83da06348aa816914961ddc2358441087e10f466d8633227239ac1e081391f8a201440488bf11421f9c41687f5023a0d8c0d780b705b603e48a9c16301a13f1614e829f04be08347e28fcb8d0e3386311867a99b7119c3bb846b09da14ec4498895117a22fc4028cdb0782457a66dc7e50dee13b40c7816908d6110421e8817050a336c08f81370a36337625184c699b70cb4529c6230482008422e4a4b88e2159476241ed88e611c4237846b0ac607b47088e0b1c2645642ab8e0883db11c42b1846f08d607b47a68f531ea2324c89e91591e96157c74d85410a7e)) (q (ReplayFast.packedGroup 6 0x2014417835f065a158470f87770a82116c8e18ab58cfe19ec120868703a607442e34671826e04e409f91431cd9080623583c1049211dc236843f040219c43198899114220bc55a467188da11ac8a682490e6e19c46c6420188d645341e08249087e3f4c6ca873722c50386124826f011a11dc23c846d08d6110421f843d1d92372476887370c66224c44a8897113222f445f88af11421f943e687fb105e21d40708169031a390c09e811f023a143c19680b70022001424e82850c4608f41208cdb0032350404e820500f6078416d80d681c3023423684771da211e46e4826f1d9211ac10080e1156b0d7c1b0c32d050a188c8c64201826e04f48a18e4281c3023423684771da20f0c7698777187209bc764846b087a143c24e85410a7e116c27c84f501c2131c07580ef01a503862368e43077a0efc23584791b9245346a0803308ee3b446198c3708ea110421e8ab506c2038409082db040202dc002917901a92ad61968285047a01ec04f48d989ae2ad2421c467235120ae25584a3234519c610291bc84df023423c847508da0a346f583e508ce09bc70b8dc909da0f041b881370272147c28d8dbb0dba02fc3af872102650dc623a846d08f2385c27684771c3a119c235862302c6245422e426f88ce0a341f2847508da11ac21f826f1fba3f647658733078609243198893112a226445e88bf11421f94402882f227205a4338813702723d3c73784f3017e146c04481330dba0dc2338c47508ee11b47ed846b088210f41af836305b619c42798e6f023a02dc0b180d70a222af2338c32d08ce44f2137c28d07ca11b41378ecf0782091423684771fca13b4233846b088210f41838169031a39cc09c919d0e5a0e74337c35f023e406c415439d865a44f2183c5410cde19b433889ad08b909be2768467051a0f94236846b087e10ec124826f07820c1c3198895112e22fc457880510861e7c0c6839d026e04e428d9073093a12a40518e5b226e34c21cec3c108ce0a34235839d0d32058c55e89150a36117436e86210ebd0e761ce8a368f3f0a348e1866f8a82027c050801b226a2b921cecf5316cd0c1e233872d233509be12484ed051a0f9423b846d08d610fc7698ed10e660f0c3198893112a225c44c88bd117e22bc45087e5100a2364421882f04de05a40c68e4308da30dc233846b08760a7c14e825f0172336c09b8d410a36127425491371d5909be2768467229a15046a087690f3e1be42768541053e0a740fe820d04be3b34050801b08ba43cc3378b9b0c0a1b6c81340b983d611dc23c8441087a0d7c1b182cd060e0e7408e80b904dd3d361f7842d21f137ae046847708f211d4236846b1bd633c47ec8e1b1fca13b48ac8191031a119c8e08741067e44f2137c2e520de09ba6f5c08d08ee11e423a846d08d637ac7a68bfd1c2e3874276877722b214ec0798cdc9e9b119c21f82490c66225445f88050fe611d4236846b1ea233a46758ecb1e9a1d343a09185026e04e473784f30a36463e2519189a2d61b0a8c2c3c108d644e40b4829d035e097c66d80fb1b1d44e61e0914d22be363a7a8c43f049218cc44a88bf100a11dc236846b09da3d4489c877722b214ec0c786f719b944f61428a52a2730f04235829d053e097c66d82051b292b965728b6703423d4e03d8ab89ea311dc236846b18723b448ac818f19b937ae046847708f211d4236846b0e5a119c6f5872d011a467c7a6c46d08ea119c7a68f8502c6463a7a6c46d08ea3b2c7a684671e9e0f0423b8fdb04920a34235843f233a116c279828519b6363c83d81631fae1a1c33d8779032e0bb41ef8ab89e9b11b423a846719d633a423b8fdb049211ac8a68d8f1e9a3e148c8845b09e60a1405080191ea21a1c8df8fd69ea333a48c4867a9e9b11d4236846b229a363c23b8fdb049210fc7a6907b0d0e3f5a7a7c1370272147c2798e6e9e9b11d4236846b19d211dc7ed919d08b613cc14280a10cf600648c44deb97fa385c70e84ed2309332e3bb91c4992722843e8477181f6016a046cccb1e9211c42378f4d1e9e023489c8f4b0e6244f47a984731bd63d44649846b239602940c39197013614fc27a8770a3973d2c2af8e9aa39306348a151c7912a22fc43051c58f761ed419283df03220a242a0845b0cf5470e12f829ca273332c7a484731bd611bc7a684711ea20234396846b22763a6c2339139238345640c791a4a37f08348dec3c101f6017614f8807115e1f3c02dc05d0002016a8ddd00d064646e617c83dea36f0a7c8d9c7cf115e201a865d05b0af6432a8c8c3ef232214628d0c4a70942468a8cac4a908130fbc204519387721e0a8c8c4a70942469a864c6f7219121a645b8868a2d70fd4312845c99af189c66b515583a6008a66bc6250d85332e046872d1996464c8cf8fa908fa381c89d915499970234235847308e211bc8d09191236645ac8ca872d014a061c04f809b008e0114665873719b2335c7e391b71f91332e0c38cc919963ee47dd91b7a22e0a243bb87b903920cac18051b39f661cdc7df516b811a46848d9916b1d8546d61428ce0a3671cdc2b28ebca34311bc239808d0e5a119c8d0815d235a44ec70551ad89da147a8d0d1a1235946c60a884f30a3d46be0519072a35b11bc2b28ebea35705448a551a982c6148448a84ab0946469e8d1845ca34b13b43bb85190a76) (q (ReplayFast.packedGroup 6 0x1172425c2810601210e01e806c905f1de4144867a901b147c28d87210dba463a220c3ab0882066a19fc2d507620cfa3fdc28520211fce35b86210b8e19fa3f2c805053d1e7e16a833e898f0a14311823a88830bb41ef443b8dee131a209c6c323460fd422e43e98e661cdc76e43718a3e22fc3969174838f0f0414e40b981f60152046c08d08da071c23580b908f237b423a8f57030e11dc2d78f5c838f02e4046847708f211d4236846b038e2ff470b8e1d1c360fa40bf81831b760dc409b813d1c2a337423384ed0a36147c36e84a30ebe131c3be853a86e311b423c84751c2e05fc6dd81690492110421f843d06e2385439b86331126225c44c88bd115e22843f287fb10ea047428780b70022001424e815501ae034c16d8107222234821b8c46d08f211d470b84771c3a060c5fe846b19ba41cc70f81b907860dc21f4c08d08f211b40e38e1b049211dc70e84751c2e02e4235843f0cde385439b86331126225445e88bf10962014209846d08f211ac23a8e1708ee38741f4911f089a41fa209c46d08f202b469084131c3e0f0c8af441388da11e40568d21006611dc70e84751c2e11ac21d8777223e14fc22d84b10ce219fc2d084128ce3097c88c466fa2b245420e3c0b9011a11d4236866f038e061c0be8e6f227604f47e6466f81720294046847708ea11b42358441087e10f40e38169030e05f47ed8fd91cde44ec1228fcd0e6e18cc8ad8892838f02e4052808d08ee11b4235809f050a071a1cec8b71109071e23580a5013e097c89d843f1fca3f4c12487370c66225445f880522de071a1b1c62304790c1e418880c81c3124c36140b9811a11b405c8f5b048e02342368479017237b474e84771eba3d6c23a8f57193611ac21f80e106c63d54183872d0c66225445f8805073a063c66e85671ebd0e7623384ed1d3a3d7414691591ebe0f941e3879e86c704dc09d91c91cad0c1e09b846d08f237b474e84771eba11d47ab8c9b192e0a3423584ed08ce14848e08f5f07ca0f1c83984a90956128c05184312346268c22e40e1811a02e4070830686c3156c74e430788da3a74137c55b1ea90806085806c81c302e4046846d08ea3d5c23c8ded01c2063472b816908ee3d747ad846b088210fc21e84ed08ce08043968633112622f43f2839d023d0806233808d08ea11b405c8f5709da11e46f680e1031e3a7423b8f5d1936325c146846b234a3d7c1f283c710850386046846d01723d6c0708f5508ea11b47ab826f09f211ac23c8ded0402028400b814b025d09be2368e9d08d611e46f6914d1aca11dc7ae84751eae10fc72b826f0c66224c44a88bd117e1f943e688050ac23d7c3bb854108b60c1c0d2829d053e097c106867b0d0e3d62183c46d08d611e46f6914d1aca11dc7ae8441087a0c1c08e8687000a3d641afc20d206909be236873104de3d7a183ca8b15b201ec503426f88ee11b47ae84751eae1ddc23584791bda45346b28c9b051a080404f80a10032011c311823b0cf619fc03d868704463d6485082050afa2a6a100c46d08ee3d7423c82851bd90386236846b08f237b474e84771eba11d47ab828d09da45642338f5f07ca0f1c18340b9811a11dc23c847508da11ac21f843d04de03847e68fdb1fb2385c7658737027e09241e086331126225444c88bd117e22843f28805105e21d41b1835f0a1e0b6c24e836102d22ad423a846d08f202e470b40e184de023423b847908da0a3423580e119e63f4470d8fe51d9e04fc1e08245040205a40c68e730ce219bc19682850c4608f41208cdb0032074c6c9809d040a01ec03f913d0a6a1fcc33f867b07ca42fc549466f888210f43374671811a11b407084791c3609bc100818d1ce611dc7f282451d9e0f047e8813f08d61cb439a8fe70eee19c43f9ccf315c919c623684771fca11e470d828d08d60a1466d8d930ce208346658fde840311b41228ecf07823f4409f828d040213e43f983e50ec63f9c39a8abda27e2af23f9c46d08ee3f94235911e840311ac23684791c3611dc7f283611d9e45346c983c1027e0a14100835f105e2284404829f0ac208347f38fdf0f9f1ddc7e5420188d611b423c8e1b08ee3f941b08ecf078204fc39a8fe708da11dc7f287771ce611ac23c8e1b229a364c1428671041a0802338c441087a0a7c4028807117e22bc3f387cf0242001481a42019f963f7a070c26f011a11dc23c846d087e10f412480e1078208043388e151c3a1cdc09f86331126226445e88a10fca20bc43a836306be143c16d849d0ac2387c3bb87f3156b052c05f80d68fe70cb423b847908da38745fe816908d6110421e8dbb023a02dc31180d5156a039c1da81928ce30804236818d0ce204e409f8e6c8ce308040c68169049211b421f86710fe618cc4498895113222f445f88a10fca201441780b9878211b4235829d053e097c66d820517b202e469847f387820924146846b088210f439687330e6e3f54736877716ce047c3f288bd10061fcc7e78ccb8d0e332a3f9c46b0fe52d9e6738ae5865a0a143118ab48fe70a7414f825f041a336c6c646718782092423b846d088210fc21e8fd31cea1cdc3198893112a226445e88bf11421f943f9882f10ea04741b1850f016e0b6c24e80d501f206ba100c3c1049211dc23c846d08d610fc338820117fa385470e87370c66225444c88bf1142) (ReplayFast.packedGroup 6 0x45b637085968c5707942bb862b22da1022905c7310c6548263e68056a31707348c552078aee0792902cf55231e3594001913b1bda00b43378f5702ba4814048817516cd481683980b11dee463c6b2913b1bda480e01692018fb643847e2c0251f8947fe8e08332a3e7034c64cc6e3192b0c74170487b896a1f2c815840e8cdf121c33743998892020a001c3991bda02944618f4907da3d6c7ae860f23e605548fb8f3d10f6000c64c487b9eb63d7430791ff1eaa0e646f680a511863d241f691f302aa47dc79e8c9509ca138c72b887b1ead47ce1cc8ded014a47ca8ffc39923fb44ec6f651cf87d632662c1916e901702c48fa43999eba473c77b91fd10160e6264ac7e3112607b241dd18d00d9202e13380ad1aca47c440587de873305548fe8f5d239e3d6c41d819f0732395c05f9172873347dc79e83eb1eba3bdc13380770c1e325464c84e5103a1f8c3ec8805112618cc3988398a3fb3d748e791fb9eb6091c77b51f9849e02028e7cf5b0c1e20ec05891f300ee05548fb8f3d07d647e48e78892a3f307b47ad51f788c6020a8fac24f20d147ce12191c582aa020241dcf5b033e3d548c78d65238a099c8f887d90fbe4374123860f0c6618c4365883aa3e300b481f51ef88f611fc7ab81871bd947b622d8674a3d7127c1fe44158cfe14fc2d084b1082947a62d08410a3cf127c1fd51e589ca047a8f1c4a50d8547860e681e4a3bf074c2de8574a04713e44564399812a024c14d829d006e00d41cc830d20460f2a8eec6d50bc215b42cb51db8eee1eea8ecc043085201c28ebc2e511a5475637282e0a3a7168c20851d18822197c43c8850a39f1f8c27084e52106395a8e6c10700d9465622f9194a397109c8b151b58c46458624191598b6e19e28a5c02d012144ae08081090601449e241841ea23f02ac13d848b013d44360168054a1eb12140249106907721e4881829d053619841cd830d0f1e1c441e5883b0e7543c624280490141433e01c9027896a103a80ac2672041229e0ba88a700160242802c60f04ce19825b3d14b1cad29ee2db8420842f012441e42118422085c18048c58072103a461c4850092026a441c88310b61cea45fc46b0156027c04d827b00923d7423b8f48901b0b5440648bd87d6449a45bc03d20291fce35787f2915f11b4246482f891620ba456c487223d229e03c90ce913f1bb487a488d89ba29ea2d8c6ed200916b637685ac8b571bb42d843ff8dda16aa1fdc3eb07f50ff61f583fe87f30fac1fc433387d60ff2166c2cd066512e637784b88dfb1ba437e476f8dd61dba3b6c6eb0ed910561f68414824701e4091411b80f2046a090c0790241047e03c811e881b0fb4206441187da104208ec0790239025603b8094811f01dc047409180ee0242207c3ed081d21b6436902690fb122c8da487b89122d9a436c46d22c120f6241910c9063121c8ac4829907a20a2172c8b705c91f8641887e0903b22fc40e4015917e00523fcc8bf0ff11fbe43d87ee90d7229c43e40bb918a02ea42dc8c51185208e462882290b322bc4464857915e21aa427c8af109d1f8e45e87e28f8322f43e04855917a227a351c8ad0d4513ae43684ea888f2164223481d90ae111a40dc85b088d1f8e42a844685cb207417247c390360b9205dc7e3017500563e180148f831f0400a502188f201dc81050db8de2436a386c7b30e1942f637a90bca17f1bd485f4499893243c284bc6f3212d428e2f090a2a1431bd485042bd8f560af2849c31521252d163788b44a0c31bc483050718de241c253fc6f114fd10961f88424883b0fc420e500787e2401a3bfc6f30efd1e1e37987868f031bcc3c0449b87e6126a385c6f10e151c1e37887068e0b1bc4382440587de10123c2c6f30f091c2637887088b8f1bd42e345cb8dea172a2e1c6f50b85402637a90088b8b1bd42e245c98dea1722211c3f10845107e1f8841e8aeb0fd42ba440387de100a203c3ef080d086637b821889871bdc26144cb8dee132a262c6f70989132637b84c8850f122c14346b58d6a44aa85ac7ad2169423e2fc908ea01f0fbc80751c5a30a3bda8e1c01d046204ca8e0c8410f9946fe241845ca0df13c483751bd8ae2008a451c44908a6146a43cc879114546a62c485910d8546961f78437080d43e61f790f8a24b122c892519f82b2041c0e55175820e45d28cec721047d465e03b87cd0fb2015404880f902d2070a8c6c03f231943e621b90f8a3230f4413c82c8a31f02b43eb518d80820c028bad17501a5461605887d6a3071cb42bb86368baf168c2eb508188be02c4840517f85ca207445b87ff04d945e624384ed0a7945d600b806ca2df0ff483c8630a2c70fbc87c47d590621f528adc45f210145460a48766a287086c03a513f8db61d7a89ec62304ea08ea89cc033017122ae17286a31156206a143c047050e027289bc6db0ec944d619180d0a2230c6c068506f89de1b0a813d18308ea11dc7ed5013a34619d27e5c21d0601324e66d827d04030c0410e8200903f0b9441e881e8fcf22fc3f347f599261fd27a9cf53027a04fc7214f539d9204e47364f518c4a45fa5b3c4f9031a2d9a7a7c20d00b5327e64e8c9f060137ae1f9845c99bb3cfc3988f46999709045ecc2d5202522864d98791135d21d643a88a110892d9e097801701352b963928782912b1cdc3194885845e)))) (q (q (ReplayFast.packedGroup 6 0x4aa623e817301214a9e3078630a54b11943ab84ab0a412d9e0018e9d02d205ac5b352a3841640d2950c31d021d4a7e07d910c8b5f15dc2d7529d8c4640f253dc48314f54a562349294a537095c2a15297814a41fa001c00302aa11a494b8088a53302b4041529784ae000a94ac25701114a4e8768056a52311a4058825b010d4a3e0e98574a4c31b64930528d88c2163c20351438166450a206c4b508194a2e1908220a51311f40ba8094a50f034437280d2a50b1c8419f5283830e12248a452818152122c14390f7229149fe054927d807a441e2459106a4f70c6c170440d88ee168c20646198c361864361526988ca49a293cc0d123aa034a93bc7510c9d49d6208825f0b4219e23f4c7df04ce1fa2939c0bf24c90a0614080a0a4e341bc361861b08b949be2c79194a4db0a14120526b87de118422e52698c9a19443a8869aa4cf428433c526589fa0cf4099526384a219328acc61709061a048ac4053a3e243b4029524b88fa492a930c31f0e11497e060849aa4bb185c8df525b882249668619020a4af48ac02a525583c20b6c06c525389e213cc3cf52518c3a094411d463b88c2162c2c9840120de148431d845ca23f13ec36140ab8156447c13d8287030a060487b821307b20b22927c4650c9249363ab8deb8e8a41bc6f586c2a49705d404848ad8c3a0944456524988d202b4923c25701094916245914c84230844036524388ca1d443245241805a015a91fc7bf0f7a1c6c3c3523d87661c9c3c350bb8b1a42ea91dc56d0b8948e622484550c9948de12f829aa46b026c0228300a467124c26252318c2e1a14326522f8d1e166a8f8c47f23e148b630b86810c9948ae8e083faa45302dc090501d821a4072913c3fb244b40ac41f51fd8afe0cca8fdc1db066547be0658404a3170ebc3cf504d824a13ec27e904d047d42fe23085930ca21b742044f5f8dba1d82525d02b0f9522b6230868f0b1e1932089c6510a2e1022001cf5b000610fc23581131eaa22b405880ad014a35946f6847f08f211f47ae8f491eae462c5258f3d20f63d642db91ef112e482c7af87f3037242fa8f7c02720ee479a8c5c8ad016247ea525c4791e9200b477b843f1eb600948c58205149618c285fd20b0c663d7c39687770d0e1eea456c00308d622b40aa91f71e7a044c7aa8003087e3d6c23f847908fa3d747a48f57243e3bdc12380290b06020c85f920b20b63d7c7ac911b8eee446a8f5c631217f225c83b8332915b37b445691ef030e3d747ab828508ea02740248f48915b22b400148bf8852010c03748ad917e230c0468ef68fe71a1c456877723d9044e001846b192e326c233815d022647bc7ae9073014a37b423c847d1e923d5c1f884ed235a146c22e86dd0c42468c3af84930cdf1ddc29d4113800644ec6f6847f08fa3d743378f5680073d6c00181131bda05f4052815523ee3cf48f5860d0c1e3d7490f848b050e0a1477b8cdb013a359400c804904820cfc5ec86a70d6e1fcc43e867f0b0608142ce90bf0bd22cba8f5d1fd1eaa3d6c0898ded014a05548fb8f3d07d6000c0c38f5702fa395c2748079088e41dc014858323d547f608991fca4471ca419f521781da03c40114113800605a408980ad1aca02c477b9205a406452a089c00302263d6c0b4815523ee3cf49028d650102090c1278ef70052160c1998847242e1ff4006802b007207948188f4903fa3d642158070a42f000c0b4883f2427407c0485205a3ee3cf47ad914b0b061f64420922482f305e43ee80908227000c0b48f5b1eaa463c0ae8d65005a044c79e80270b0641cc05881b501223bdc3ec8247040a1fe442081e907fa0b6c24e80d88b5f1cb431a4113a31e3594016800302d2420477b92010121000e00192130892044c2d78dec8227484c22681131eb648140018155243e3bdc8418e572446090c03f80290b06489c80f92171aca041c0e152178b0600b404881751eae22b490b8f5f0f9a43749105227907e47aa911d20502aa487c77b81131eb602040568d65244621042c19225804e47aa911c02d0f9a485a910c7310c6d487e05891f8a433005c03752138006484c90c8d65243b02b483f521b849e44f290cc02d0226009c7ad920502aa020c0588ef70b06485c3e6884123d5485e102802700ad48562db841c8227000c08992139bda18ae24585ae82273cf42318f5b0c5604dc8fb8089016202b41218ef71aca009410281130026110c1f68f49231648460f29019112e18c28c5c5770afa403c2138f58822704dc8fb80b11dee02b46b284631eb64814102800307de188c8c580250c4600b403b811100ae1f4c3e587c5203e40ac049809104be05d47ab84872422044c5ec9213039a4512908c67f0b4210447a485b71eb248262be85d8921713dc262462b9e7a118c1f78003192e326c0aa91f7016202b477b8d650c460814315890b07da088c7a484830b6e109c22e8407080a17d42c88589092a19d439286c28c57000c9028f3d07de118c311862b2317395c81e85451ead40f6243903c8c5705548fb80b11dee02b46b284631eb648140448243005a08140128003242218ac12f90e381261f7c3f4d103053518ae016802509ca1fa4311807721c6004490487f910e218aa871d213231604823f4d0e30fd1484e01287c10f96015a908c4e5005a01dc40e9208a41f097c049520d880a) (ReplayFast.packedGroup 6 0x2afc5c18a7d08b6114c33c827f22aa1ed437981c507ae0f4c1ed8453231e4ddc212801724f14dde9bb937988ae0bd40279112a6ef0c0405e9278a60f0a740469103260d45565c187b50de613bc27684570932131417a80f5183f45548374b8388b6114c3d487b30ce92afe0e283db14fa13cc27883d7212e1bd45d9867326ee19a42768b8320de2afc60f854d18314dde2f6870a97071bd45d986730b661c2a575c29d234e408255fcb83157e04545754bb3a28a3d4416b906e8ce719cc33487b494fb071422d84530a221d343d787a50f6219d49bb888d94fa223426a84db17652e868c7840908612cb62e68435044e2e945d085d516594dde37a84ef09da131417a906f0b7a130a9bac60f08e21f8a9b9c1690a794dc6056806ea6df138c237881c8a4700e4208451d8a3a1134291433b86760cf43c0536d885222da9b5c25726d3187411f487590ea143a1ecc10707a20f541ec9279231a02f4108536788d2020a16fc10b05be0342108c0b304214d96227844d066e04cc00e823ea6c700cc2075361a1d20fea1ccc39919b54b9e23492e6a6bf122c66d4a7f8d4e1c22329c60314fd192e325844f0ca51c7638e871f08b94d761448185013d4d6e215804314f54d661f7845f08b94d5e233935582ba146a9a9c71921ad425e1d3879e97630124242809c975b1e8c1db866d212d2ea63c78b3587360f2a598cba9166a2cc42e78b2e97532eb42ea85d317512eb65d885d117594d4682e907b20ee4d3e21f886309194d362398867891a219c049534b8c2e193a9a4c71b0f05203603b817509d22034048534789da121c22e534588e212329a1c8af10ce408299fc5a3267d4d0699d91d2a67f176499ec7c510a14cee98a88aea673146c29184e10e5a4bae3f188930c65420e975908281571a24055531389da4c4a99bc45b0c9905260a4933589e6146a999c45b0a354cc60b18088a65f12b48f1532d89f24cae0a59082a653438489c532789e604ca337c4870cdd484e90987caa64b1bc430253238b1e48b2990c489030e026a433c7e110cd4c7e058907ea63b009498dd2a3263322bc3e1c7d510cd02ee05d87c2a4db49b420853178ea2146298ac84f10c5499e30b868504f6122c14392670c994c4e244853ca62318c4987d1c7115d468e92f91a2a60f2194246530389ca2072936c5d12069479e14d8095234f407c401516f87e215c42b68023084610842408498a197440c14f4f5d87e2469a7adc3eb21953cf627c819a9def009c8f34e9d8fb221041fd4d658c2e19ea406c7e110b9025e229809721050d8637182e084df188c9364003901a0d840018d650146020c8fb8081089211a479e824319b63d6c1f580290b060a147ae860f22dd000e1b0930700063a74137880d06c2020c0538ef70112090c9818f3d261b009c2c182050666211c42487fd0faa0794985c00d00ad4c1e94a8f5a9e93009c7a4530388c64c0a980c437201d4b76390879ea48f009495a5029a0520792915c469248d40c601490309eb341140f24273814e093c1394f578faa015a7aac18f013509ce1398085013a113c00c823a9e934c1c81c436182c60d8272bc56d0d85189e27b86269bdb13dc27a92de9937226c40d4c978052160c1fe482b807211e40484447909e111a406c0031d3a2034137c46704dd20361b08f551bda4c0c79e882b1cae052c05f800309e61d9c09983b1192e20345b3c19b05da039c93c480d96ce326c9158f490902203264bc82b1cae02fc0a584f30266326c235880c9057000c74e8f5710560d82439c86f10e6406c83b811d000a0fea415cc97193613b47ac846b08fe11e47ae8f4907e2117441593009eb341cc0578ef702c6022412184ed00063a740b58c97193648ac7a483f10086120422e860d260212ac251861923463d6c7ae826725ba02542d087d908424374215905b1eb14c26276851aa457058c276803901221f64420851b093a00a41fd4f559bda359401680031d3a4c0c79e802726123d5424f922b01714c266f68d65005a000c74e93031e7a009c0b19073011202d412d80b91eb64c1e3e6858310820cca981c0031d3a4c0c7abc5511ead4c163f092a8a3e702fc8f98ab4a51b10b4946530380063a7413784a9260313b497fc1630a350d867aa800306c14bf60a592d4a5874b0c29052fba29a0ed466d52f9891206448a651a78906469a97bc26701294bd6097807b047522de2428043084222dc20f503f88fe40fa979c46702a2020a978c30b0df940c68fe904520614bbe28f851b0dba1c7436143b38e4e0ecc3c052ed82d2452a975c3b102654ba696d80888e73216c39c52e7815e4b9612d8084a5c7091c95352e189fa13ec96fc58b0b261b0a313c62708b94b760b5847f012a197c43c87dea5b7093c05a52d9899a103a96bc16b22954b5623192d3849e0222968c463259f02bc966c24f01094b2e2c192a6a59310a48b152c78952465406980d70dc6042c1704fcb842a3f2a962c6910c9d4b0e2b792c18db6165a95fc4ed20a14af623d87e2909709f442552bb831e064418052b9829a4ade05f8132a56b44e4019887b88ea21ea950c0d32542035a25ec4bd093534be06084bb093502de05b8d2ea56705b4274811ca56301140238300a3a711dc8e9417989ca05ac0bc811ca55f042c8c652ad8afa2a9a955c67b0bbe19fa92ec3f124b9)) (q (ReplayFast.packedGroup 6 0x3ad29d0c49301a94e7e311867ea5474a8c049539d808601c29ccc03923a54e5e01e8399036202629c7c27b014e2ec29c3c44f047d4e162f9859884e7093c1395373a6e640d681a8eb4a6e74dcc8c28f92a427484c02a53738aae3e2299bc25904e54cd62cc8a3e8ecf02fc56d84fb0ece4c5e94384af01a54c16105805aa5471f7c43c8660a53f00645918420a4eb0094951516b8b86172435b8f5122d60bdc27c879ea4db010c21052578ada170a90ac473005a12348ffc7c300ad40d62b28f88949700cc81a8a4b23a505ee0ad82590101030e061817b025d46fe129815b010144ae05e810301a94426238846f1f39421e22693369cab05cc0804e3182e2452a6f0c02710c2217c4318841205643849368332866f0cdc11e48c588f22312601c8d30edd2f169c09384974b00e480f902b24ea024a139c0a7010a11241394ba187820a7a5c5d0cf00724c144294b89804e0fea5c1c42d080d2316815901f0072231404884b126e52dee26d9378882300cc2084b798b16164c837851896ef03cc2624b69814a2d8e0c388c296c313b498b4b5f8db20c7c1704b5988c610125abc151266900c60188818966311dc2074b2d803a035253bc027253d20e6154823a90030fc48df46ef805a11cc8a590ed26f11ba60248485083d19ce24192148b7f03ac21d42e985f20ba408745b988224c542464515856a0f92289c45f08111446258839388f223121c6c17522950c5e18b857f0b0638c218bce010afa37fa141c46702ce022210cc6e9062e037417241eb898a2232080c02d2426015a078c2d505a64e5a074c0e916d22d7c1a18b6281d303a45b0834b16b103a61a3835116ad031e289874d0eaa03c464a844d0a26145490f918f0e9a1d542888751050616e406380f101f213bc2768453033e04040849073043244ec06b81bf036a005c00e80e904be09fc9cd821f0dea1ac45c184250b3a1a1c5d08b3117d232e46018ba519dd03a627884f309da1e2432a838d228a03a4837879f0b7e19cc2b685bd0726087c21c880114ee2cb45bd8b770dde2ce457681eb061a0a4c0718bc5210d200621c821f16ee2de45bd8b3903d6083c10683cd04da200441c4b7b97162e242ea8b1e96f32ce457682051bc239540ba8f3296ef2ddc5bd84cf16f12ece01391ff26f12e96013882e8a2703c42268513037e41fa289c0f1018e4e3428984f309e203345d99387221212ac5d24bb387ae094c1c84aed95da134c573428389520a0a5c3cb8b09a62e1a141d38d273216e4078844d0ea21d3492b84090b2e1ac42b6828301d313cc22d845317662f6433f40e581d203940114283850609fc895525788b61a1c9c88b8320dd16e616c82d30b722ffe0ac84a901ad16e635682d5174a0a1412f80f101f213cc276925717fe32ac5fd8ce91832009c01685b897ff2ffc239802d01261f6c8709379273d2ffe2a68bfea6f3009c02a52f184a6000a92bc0f109da041c5f1854d17ad43be2398092905f11cc01690ef012516e602a90ed2511067616982d901ad031e07880f909de13cc276845b08ae114c378832b271e307c0ac810702021c2c10c868726f2147424e84a9018e008c01585b9105e013c2db92150cf2194c2fb825f04ea0a0c9cd92f1033a4e749cf8bbf004a495a5dfd34d177d4e7e9a68bf6a73b33c45eb8cab17f633a460c8c63040a05d42c18ace905f116c142882f17660b5418045b988b6114c2dc827f0cf14de634386f108b6114c3d0887d0cf619d413f939b0b6e4de29cdc27f05060c029ccc15f0eaa14729cbc15f07ae1d541c55395840e2d1a9c9cc0517f62efc9a88bf6a72316242d9928ea71f1d3436b938d82b21472078c15901e14e2e046848ca713217c24648a7a036407c23e88a6a70f2f6484b87b8a70b15ec19950eb8d064d2a822c333208a07a281dc58720dd401e0778022983f0b5c0e9906e974b0e345d940f1a27603c253bcd9114eb15346d1467388b6114c34385b30cf10f4e2de8424871b116c229822b8dea1bcc33f40f189e60f4c078822b071a488a115c0f109da13cc1e990eb08b608fc00e838d24f103c611584ed09e60f4c875867301e21d3428e8a750dae072c88487bf05624514343903a8ce7115c53b422b87a613cc27684570ce608ac53bc3b10462485c0ce422b8ce60f4c078874d14ee1472078c4f309da115c9c2819d05fe03c40768bb30456008a53bc3d30a2229d427984ed08a6129c36b87b90f7e1de43438667033a03cc8c7900714ed29d622681b9010519ce1e984f309da116c229838d244608fc11e801905ae074c141819d05fe03cc837874d0a3a129c36b8673200e44240dc806d086229d21c6c4f309da115c1eb875507220e3428e82d30dca0ec40ce82ff01e203b460f4a77886629d2047c02d011d29d653a84d509a629da53aca7509ba2e929c2c2fb076a2eca9c1c57d165d29f62e38b3087a729f428e84ab07a54e06874848ca5e3116c22686830c910f4e53e844d07a61a0c12b934a9a171b249784cd58f8e232a63dc82111812e0e22d8453157f1bd4379867487a729f428e81c508b611342298abf17060f4c34387ab0cfe09fc254929907ba0f6c1eb8453044e10e493c8599002e0b6405e8421222e2cc466a8be918f632e47a48d0aa6ff1534716537d804a49029bdc47309194dde0258420a2ab00b49a643d3838a) (q (ReplayFast.packedGroup 6 0x114422a84890046090404c80ed024d0a662b28e92839f102c2428cdb007a0fc488980a3116e10ac0e785650aae41cc76c41cf87ee166405183eb039e1594748857b20ae211c41f889b050a1a5c74a89db0c1e4dd482d862f0a0637d20e7c25f0aca522c2bd90570052091c45e8207108e47ac818889b22061ff43e286110c26183c0e78637053207a42ee85ab0f320d4436485571105522e0148583048e47ac30782851dd14d3e82b80290b06091c83b934f23d5522630791ea917b00a410388bc9beb37d47465471890a51c2a43c89b25964d7c67b4895849222528a3c4990045048e00881cd228e048a975c60f25d55216a3e8636a797119c9e55483a6ea217aa40c4f9031a122414280a1013e005c00d812f00fa4592a3fc89b0c6951f6a3e829ea6cb094c0a79365011151f686e8804a8f705442798130a8b701e4a2d54798b06091c318547787560f7a093c3b1024e065aa02c14b280950f6233943ca5731d3483742c789e64ae213bc277013e0eac1634f55808a3d52a3ac3f10866239aa39c44d08b6193aa38c6f50dee0124212546f892612baa36c47108da3622421c107108551ae6a6855d1a85498e30e9262a8d311c42368ec4a8cf3bc42a98ee2a8cb151c2ae8ee4a8c71bd42125461885e01c2938c46524e1510e2249442a8bf11dc9b1545d88de516e27487e2a8b311c42368fb8a8af13942718e6ea8ab0b6416a81329fe315542b48ff0a89b15dca2654538aee50eaa28c33d1cd1447e27e911ea89f00f40549170a31708fc8c5823aa89b1874328544b8912061c04f53258d4e1adc2cd5235a1ee48d28b7c6f5264912fe36d859a81df03bc25f4f5980523d623b3c1450ecd1ac6358916e901b11f44064179827605e2826c45b20992e2e23c8b8a9cab11f472a51f3a3e6511a3f9c4870fe5512601380b8a19f11e486753f5805247f29f6c02523f9488e12a9222a3a711a48e95173814a45ca3b7c39b0edd05ee058817a8a4711e4291539187424fb21e9c48307a5189631293908733028c1cc535387424d4a9aec48b26b9408e0bf9022913f174444f533188ce4cc21bcc37927e9511e2318408a51f1894947544581d6431a24cc6f70931510e22a864ea6f743a49bd5441808645c2a1dd43b091950fe1f8845ca87b13cc400543ba1d20ccaa1cd34510c221048fe543789020fc495f543586664c5e8749344897f03ac25f9316a0db41b433a54338ada179480454318a421cb431b542f8852101aa16c03326f110462368410a597091c965541389e6054c29052238c3a0cd411e51d384ba0212820c03908f2474c8204f7386561c227b4c5a314913aa62bb92309beb090c23380849ae337d46b88ea9231e504a754d4251d513d1e240845c9dff093c05780809beb3dcc7548eff1bea3d1c89d8f68a33311bc7b6d38120ad3d1e9118f47093e3dcc7548eff1bea02949118f470006009c5c488490faa50b42a38f6d030e4c848cc81c2a85b3dcc0aa8ea89dff3dcc75481551dfd50ae4209056a32f00b48cb542988ba39a61f98e68a84f08347ab905c992b1c743af4ab588ce058c05f84f3156a034c29086df192947260a591c8a447118c7b992231d513dce7b98f690abe000a7b9d4251d5244ec0ae8f731be950962b28002a847088c5095421804a507e102937293f727ec26b8a42a83b1b5c382541b974a1f2aa0cc00d03c9505e311868920bd460627c9180a82b00cc8135223a44641faa09cf692823155c001540f8c3a08eaa06c4290809502e10593b4a44702940aa8eff1be92d5e2338b56825304a49114f599eb20cca7b9cea91dff000c94a8f7308e61234430884120ae3d1c8fb80ad016235c49d48efea81311f40484f579eae2122a03c49309854af627192bc8cfb15dc8ca46778cfa115433b5405817e04b2813c475204d500e38a873aa8031b4416e53ff8d8e17549fec3150df94fae1d093eaa7f7208484c53f98dae194a9fbc6cf05b941ae2ff906aa7eb0c649f9c6df05c14fbe3d783252065057e0af93eea1af1c5486b476f8f1e0846388876e8313060c0c48210a7e31cec42d88b2a54711fc95153ef8eaa147a9f6c7190edd4fae38c852b0edd0c7e36c831ea7d34fa408e4035806a00dc172431f863e1c2a5d2c47917494fa621e8090a7cf1e942a053e587e20fcc2df441981ea106486353e38f4240ca9f0c3250f5243928b9c17d028e45cc04180170892026a9efc6d716791dee3bd81890a81474e86191d2a7bb0dec1f253db812a4f668d3829ca7af059c28f53d5a2660a729e9c5471f354d7e142935ea7a33e245b1cb630aae3e4a9e7c29b061a0a725b1c5651d6a2d8c8c78d7aa79b09140e353cb82a202229e4d01f278f217c45753c580de180403653c3a3e24f0680f885f26891d6e3ad86c2a52705d40804031a52647c2017c02f00614efe0248022a77b147c28d845d0eb61d242518e68a33303e48cc53bb8296020a9dcc24517411fa63f491f0a76f407c9c4438d88fa0e329dac02524294ece1f8917ca763059c23393af84a602229d5c4590cfd48a61969228864f0c9c10f53a58e821b0a9d1c86321c21dc29b9c033275d2d8e01293731e1608147c493ab1c024e942a68f9b27463e4c2af8eb516c64c847be802b275f47fc45753a3a2764e8a9d6c7b103954eae9b98f0b275300949d3c20524294e9605293a38aca) (ReplayFast.packedGroup 6 0x3fb2091c123175e02949ae8287091649fc5e48bc7246a0bb41fb91732276355c88380190092354c2188285237e512c8a28d4f1ab213243cf8737096a1c845d34baf814a49f46ae4123a97249fc1fb94ad009210c42a694ad003245cc052935d091652a409182850c4646fca2591451ad22f643cf87370b064aac3908bae8247122c05282852896027c69a8da302d2048aa54d13b014a52a46cc54b9a4fe52de89d8cd8a96b166452254b39e563c4c2d18f2ea8db11c4237946d16d2369a8becd691b4e34d46cc824922f94ace03c84e525d535be12194b320ae160ca4888470c1e226c9598d6ea2fb01e4272917ca9674e046cf54b1810a11342278541047e1c9c8c554af84924aca7b5cf6b20ae160c1238737229952b60529106a9570294a54c285289506162428421118616ec0c28181294f3f2c80e8074a92b168c2ec51c7a4fe1a5a2d5c1f304410a5e8e38636839f0ea41f04097839e16aca4a82971d16025c2ad8f1ca5671cdc31b4ab5a6ca394a04bcf2318ca318c23394a71e3e4acc72984f302a24d948398ab5017e025c25184ab24ca4622959d05710921f5441f901b004e4cc497881392566002c05c54a7891213b42338f2320ae21243ea8583004e529412591391e220fc422e860d23d552969d88002a9470ccca50d0790c690a5ea4a82970fa23b3a628c3c31da50a5e14b94950fa23142a4cc16d2931527e0b491aa852f0a5c3e89494a93304e40d754978c1e11dc3f1530b8c1e11dc40e47d1804e415c2c18247040a21247ac87d526150a5ea4a8ecf01f6081402d87cd10823bdc7e8949701f6081402d87d122ba1f4c881848908ce13b4998816304864ec400183c102720a5c0d7825f02d243c405093130a3601148635497a39239caa4acd931aaa52549c08d94a92b3504a4a85511b1d525624583f7290234c4a4a855b1b195256311846709da4ec40b1880108ba000c2188139122d4f5e124917d8e6e4baa626c3ad0f0916ae0e78c4d292a45f49eb8027292e10fc2388e950b0616ac2ad8f2e8b5716ac99854979eda52529ebcd391abe525c2af8d570c1e13b423390570052160c42391eb1136092c3178d4f0e5a4f5a8bed495189a45f42b291991d1d45f62459495189a52642b2917d293b155c746549b84be19daa4cc565024e3a22a4bc5551ab152566268298a2fb0fc4233917c989b4d3c62652fb915e27ee236886110be218c420902b21c227ec5c44f5b88721082626c5651eb64bec9a28eed290e3b0c626948f8aae3b62a43c46d274700cc81c87cd0f96210481592d917114bee43190e1004e081402b800d00b621844208b890ff24bec77b8ed8a5f703e424e8205004e4bea9cfc8411ded31361f8846718963134246846f1dc213b49a3861f0ac63bbc33784bb02c64bba994c439165d08a624c80d701a60c74114510ba6622ef4121910aa5f74cc40b1824324a94be60d38a9ca56f090c9984f5b8aca4d3c6a44f5580f2523a688c5471a8933662ab8d9c992716dc2124c8784921cdc611c60f0c652ef623381630a4128f60a592b6946b4ffc45cc887117127ee9b184d12859238e03c945c8f934e8c9a246e7915e4ca443145a790822e220e7c1cf0b4e33cc6329057290e211a2d3c1cf0de61bdc05185a718fe308c1008c870c1e00a42c191eb048615540428c730892113429d45a7a69e028ca3883eb19b211b41008d11268a217c2d3865784a6276a2d3cd11177a313437986f10dce0bec17786f50dee328c1ef83c11462238c51b8a39147a28b451a86970be6180434c86570b4e28cc50687890fc61b1c9ff84910e2e1f24458420189161bcc37a8285273d073e0e782011e464d7c792860f0146160c01491eb0486092c0408161000508060e789fb26be324c7ad8cdb04fa08049c092f90aa23f6a100d2fb014600f47aa938119ea08027add2f9014612247ad52f9a7023b427add07327023f4c2a58fda99274d7c1fb86970b323d6c0518c929eb74e047f04c938af62912091d057107e406c12380291eb640c4222812293f7073c4fd8ece98a315447ec49fb814641cc2ad8fd0839f073c64989fb18a24be2a47c4e526e94be605180290b064d7c74a860f23d6090c125808102c23a12628c9fb26be4be4a478c512922183c2a68ee298a3028c2448f55021652443078c511095523e0518cdb091241cca48860f1dc6151476d52f9814600f41fb806d00de10bc9e285fb25f14e063079490a5f3028c2c18a44a29b211c44d863693f74d3c05189fb26be37d4233948e93f74d3c4fd80a3007a12247aa8cdb050a4e0488a8c83010a00a42c1860f0b5529362c1948893f74d3c051803d07ee01bc217803d014601bc03686030bf64f14a4a92f9292e3f2c4fd914d248a1124a4749fb81e627ec526549781464bec224848b291f0214121948ea5f3028c24492f91eaa3f2aa4ad1132927160c4ee54918052160c12391eaa91f00a42c191eb0c1e155479b548d85b20b4c06a4df58aaa157c7944c93839e37d42b28c93291715347704c939896028c01e848925f23d5464953818216212a874c55719fd416e2469133053537d69af869701460fdc2178a4093b7058404040bd820602f406948bd915e22ae87493f491071c4c45545ab848647aa281c0e70601071e12481c688ab00a45e24127a0ae11b49c040f7820602f407b40ed813a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0410282d505a62824505834314192f06647934f1941285e14682f105ce0f7c179821f0d7e1ab41698bc1179609141e08a172aca288451986470b3955aeab5807b2a9b0b9c17a82d305b25532ab6c34f160955ae610828d016a55a657b82e705e63084146821f187a0b5c16c805919762f3c1238205004a24c49b993bf194d28ee0a7812c944f0bcc17882d705aa08e411f86230515288616a82d31442289c1a58a3a987b159461e5567840a2fb29b5c2672699469e8d381c695ef0b5c16a936a941b0b541698af7212a01ec5065565941a0774510556384ae08fa61ed4eb0aae30f2a75c4a92aad30862b28c20a8ab052c0964f3d88ce4b3a659c2e705ea0b4c16c816320e60344057810e982f0b5c16a94ea825b0bc417a82d505b204b479e9454826b0b5416c816902d605cc60b8135196530866108557187a55861279330aabf0b5c16a825126d1557612f9144aab7119492e555984f6122c30b86850cf1555e0b1819caaab0fc40219112aaa7016423495518146020aaa7c03d2a51500e3679402aa9b043c068554b84ba43eaaa4c2532999551e279945498431594610554581a60c7406b54b1825243c2938c58d24e1451e024848507e252c494f9146a6eb00240079374aa8720fc82b530fa61e308aaa0c577262113ae40f84eaa077163481d53118c1e4c42a9fc0250dcd54f6307824b262154ee2298520aa73096483455378afa092ca9ad2a72a67226ca6c418d831a0282a98c61d24d554be24492bea5cb11a49724a4b804a082c525444787da138c2239414aa5b224c953552b829647daa94c3ef2225549e8fb806f01962d62a92c69124c5548e2538408aa4300049a0551f8afa2dba4b0c96103ba259a075c0eb099150e612c89daa62f00a4a1c4b73a62e415a526c029149912fe1fa844b08b2193c25f864c96df2dbc57d85d316e518f63a287570c7a50a2073c0e7032d1d6e2cd86e30dc22cb23a4c7490eb53fc62af8ff0849b093411d551d89460304069551b87020352a8cc47f2425545e311934696b74dec9fa4af995f207745ad55159c5e4d6c70541c5805a20fc424901f0faa0712a89d19d231554465af80d4aa031a3ca80550f8da61d82a86c2510c9d4d562769354aa1705b46dd550988b61482a83c4711c5d38c696b8e31017554160e88240aa0702fc0a280d0aa0315dc93154ff86de035aa7ec42b083d02e63ea80b8a9f71cfc36141c5a21a11cc04880f903891ace35984aea4731a3c91c549b8b42526aa7cc4cd072553de83b9056a9eb1bd43788608a9e712240c6809aa0bf188c82f42c58d1209d416254f184260b12a77d0330e121b5c290462b85a618aaa76d0e1289153ae13a9144a9d31ddc67054e78346452a670c27519c153961b480d0a9c740ac9b154e185aa0b5c12054df8e66308aa6ec87329b721e4a6cc8652689528e2c194a2a9af16dc33993770cea41b426286b90f05535682c850ea9a7010c21154d18b6a4a3a8a6d14d06652fa65f48be70601484e0169212823705a408d5483a9064d12a67c01d01ad533616982d50711532e39994c6a9931ccc52754c78b06453482b54c58de21bcc3de54898af6522283dc60f20f5530e2159170a88310aca2047799ea21b0a13cc693090616dc3bc937704f2084a3bcc6930ef14d869b0848ca9831f6ca5fc84f219d4e76215939c8ef3120c2db8a7b0c124ddc0268703060209e613c87790ced182e30586090ada16720e2c169038952f624185b7282d464e1f888010cf64d1c2789192a963012420f46eb8dd61bb432e415389e6054c28f5255801a49529d0c4992742131291bc1fd246d18561028b3289cf185427387e2a8bf07ec2e4544b8db61672439c4711add18ae18c8300824715fc7ac409785aa0b5c8a240598246025c02c862b22e639cc72993811ce918ae02c8123012e122c05291731ce6415c41f902b050a336ca258bb11a6239bca0a8e6480b3025c052812322760164439862b297a52c28e7c49f239d21ce02c809722760294091816928be52c427291bf000604f439b849f10e6143aa2fc097030e016489d80a50246517ca5ec4e5093e46fc001813d0e6e52ee43a9056a8bf3f3482b883f20560a148838bb10056409c7d351cf90ea3bda02cc097227602940918f231fa2127ca5d88c3239e3eb401483fb107e212481587d5050a3f942a28fd925064c846c9802b040a517c26a8058a97744ec7e88187297315147ec54b7818212baa58cfd327023c7293fc15501a1473e052809f089241fa6b7c60f0cbd21de43b86368247025c091913b1ade49fca5880a50aae009c797860f02aa020412191cea96352ac2a6913b2953155c794527fa69e35be6b7913b2233155c7964d6fa232155c6b75119a276155c7f68b69290e3eda6b7c46f091a2194881913b014a521c7db8bb104be05540408243223134d60aa81ca975f026c00b80d106320702091c09702462ebc69a8d6f24fd51b68cc8d58a4ff44ec8bec5571aad35be5d781231a6a51b40529173227649fc6b7854707d646fc8be4d6fa27645cc6b7527fa2762ebc0918d3524fe4aae2a68d98a4ff44ec8b98baf024634d46b7c0a50912061c9908019237e35bca584d35a506463c69a927d8aae3dae2a68f289a6b4a0c0528d35237e151c9c08f6a9a6b46648c7928327023fba5d7d4b70aae463c9418ba78a9a) (ReplayFast.packedGroup 6 0x128c01386e70c3250fc78d47578aae3cc42338757243a32562b28e968eaf155c798907329a63ce423384ed02c64cc40458c891916358405a802726aa46b424e84ab171220fc42481c520561f541be910d09aa0e4c78d83f1090218f464a474589024eca31cc7450c721d5ca1455bb8c2e121c93555778c4655e28a4c5571e6105f60be914881cf0ba407354f1a456016231dc4530c75534e2a68f26a8cb562404f544382aa33fc052805923ee3c3a808c28920214fb692087cd10824fb2a01c31b27e517862f0923a83331b240cc8d0aa15f42bc685410f85d60bf408753d5808610a445f8071212250cca6953bd84ae4a54834815d01694e5e2319550a06f009481b40738852010c039414d88be05329b6c34b28054cd60519396897f0fbc25f52ef8abe51928f9c14b23e522de65388b6a00b11fc8025083864a510a0e4c15b03913dc605f90829edf0e84abb4d2f89ea34ba7b2d54f26d903de01f80f6908702a44214c35826a30d2678c19d19e13d0e31493069dfb05949de4415890e105231dc3ef0c753a9622d92ee9be71c8c22e40ab8156000a6b6c4a5235102ae0558f4308c6155c7b285651d4a12a49aa8ca38a9a09da650c4f3102d02ae055847127a909ee2769356815753c46b68efd0aca3a9405883f7194632847b895bb1be602ac13d8f6f266956ee23993d5a7aa1232a7cd02b29f14f56a788d6d0aca3a9477e80b110c22104add427b815609ec9ea55bba9e235b477b95baa9e353c42b28ea4ab7741cc7b254f1a31e155c7b251f9816205548fc54e38a5209daa4bc0390eee121c92dc67b0cea097c2d0925a9dfb3bf400180591df637ca8f6c7770cde121c8f654258a52538a7b7c57f0b063dba938d21924f1449624580a5050e4d7491a4ea187da525a6b4c14b010109de0018d69284a3a848c782769edb11cc7b648ab915612327b0c58724e11fc612b865082ef1fc40bb4efb804e4e9a6f8c0a700b135a60018f61284a3a840588efb1ad244949d48df0a6fb08149be51259ec2000c05285651d411f0e24687c3221909e621382789ec356ec001846704ef155c7b04045a24a011413d868904ee53c2933d1250092499a8fdc02721c241dc8fd9240a05300948149240813f122c04f55bd805a02440d1910cab7741fca128ea0ab73183c64d92a6ab6f1af42cb55b5848e0792ad9d2a721be4052ad8c67520da2b92ad7d1f1273e1f62ad6c3c71ae1027e8838623050a006400d845d013e04a48a252f788fe4bda9bbd377246556ae39887371ae156a6169831b21ed569e26e85dc95b705a456d55a586f6568e1b4823e8d83394478381751bb10ede33683b70f010ebe1d7823e8b570bd436084c485470a8c19081ce854f0a9c2d555a182964a52acfc4a916ad53b6a7687daa9ff094c2a15413a85e10a402192c78d62560a8adc0a522b5053605f814d09524b1ca7f9412ab3b0d84324559b8aee511aaccd4470a86191c290510ba6b2218430690dd0952442a256c4ad288d565e243867f0cf21ddc34e4f4789f20fc47a3559589da205aac9c2430a85564612e8282ab1f04dc94a558d82aa4a52a79c03d29e5562e2408043084250cc038558982c2020a8a8c17f22a153a624394e89caf13d427b845b090e1ddc34190eb0c9a19d43a58e56ab0f0fc41f7842f11cd02e677b8027005a02e442451a1a34255e2ac2c25d0ea643aaac1d42f22da50325b0caa100f628522b9c46516c107e60fc85730b8d56060b5882aa9ff059405f94ff058d55fe0aa957d815a47daa21c7b30be21c1a359d4430cf51a9635286b2aaf71b0435684aea1930a148ac4de1806611b46f0848c906313b433790c9106155e61f7845f268d026e04e83b5013555de38c832eaaeb11943a890eaa42741a42a1817982aa02d2002c02d02d605e40029212a81300b4a0455738dae1c22ab8c13519554cee99d8410aadf0e9c395556b8092121421055698fce0472a46d07302aa1ab436082d305b212bc06b53d5976210ca5fcc48717f14efe07c927f85a60b6493f419d95ee06729bcd10329b14a5e1058207178d33fe2349296994f0b5c16c83f1277d308630b8465268d301635686c105a60b6408380d1291a0564257419d826a0b4c16c819d27aa2faa5ffc27300b106766108c7d033a09cc60241c985aa0b4c12c8ca6833b04d46108c7d01622ffc65d8473005a067441f8849203e1f54048937902d203e40e481c307ba057467f419d826a2ffc65d8b89093a05540ce4c2197fe32ec013828d00b23014239802d1842024c3ed90e121d308149204bff826a0b4c16c8af717fe43a2ab2c13505a60b649eac10724fd308612f826718414da640581348b1f11842c74d13814a343e231907e99ff344c2ae8cfe8b1f163c2138406994f0f541c44c4b8c3a538204bc25f012d30f616b82d504dd308616b82d5228a343a5fbc20719a52f2e9ea848c9783090c5064a1784aa283616b82d526d128264c68343133504d657b8a092aaa30f4610828d142e30a465d8ca708da28345fb8a27026a00e41298091191e1f7c88181c705ae0b5412f8267228a32fa506cc29051a0bc4173803d01464454889808504a6283250bc56518424d3c6254a0d87be323c505c3c111c928265048253141528265048a0b98420a34ab48a269413308461e956b142e0a3417882e707be0bcc10f824304ae)) (q (ReplayFast.packedGroup 6 0x18a40ce8cf918c60bc417382d505a6285c50683e10006190c1e18b0716260d2c594408f95ee33c460b8a47011e0bcc17382d705aa089c04b8c7717ce33b409a8419014a300401684730362482a20cc1350d7e1ab40d885971422160c6878cb6812f0b9c1798a47011e089c35f86ad012e10645848be90362165c5084b09948e023c04b841905ce0bcc113820d0d7e1ab42cb8bf688332f1c631813526a2343c62b409785ae0b5404b8bc718c604d40528d0717e5025e17382f3044e1afc35682d505a606c42cb9383177e54a40158097083215f48298afb16122c543e687d300f643748818a9b0c6e0a7c1a4872d07760e2c0014419aa52511c20c81b10d5a0b9c09a80a50e164454aef8b4109a62d2204bcbd7026a029404b4bbf85ce0bcc11381b10d5a1afc2cb938308660fc48898ca700564e4c62e8bd7012f025c5df4c5d804a322c90a8caa97ef15f45084a4797ee023caee8c9d148e317460b8bf298bb0b5416b84792aba5592523d5dd19e2555435f86bb0d5a31746698cc3015e1a2c09a8cdf0b2e463c0bd857d19921d746488735148d5596810901f10be123460b8c6297ef5554047956517ee18a40ce95e097ef55545fb80ad026a5786661803908f257825fbc28d2aaa0bcc17395e3011a025c11095e5005600e48898bf711b957969a695e199da025caf055e3abc6118cac455e399e21afc35685952bc615f41298a18abc733b49a78cb6aacb023cab2828d05e60b9c5fd8ced007a028c889820704422372af0c20721c52fa617982f105ce0bd42be8be8abbf15f460055dd8c521a14aedc19d18c5576661e8a26993b09cc64e53d99a1e52329dfcbff2a9e32aa64ecbff2a9e315a604c15b23ed06c610282f305e20b9c17a820717d1023e3448681036233c40478c3d193a4d3c0d88c09011d482eaae90e2981330f416b82d518122f3ca94802b2aba2efa604cc3d0d0e44542b18c08a3ff081401291fea22b0b5c16a8d07805a55749a64c9d826a2fcc5e38025277e1f0a235d01f1939023e61e81b117ae1a246318bfb012e00b4047820521c5023e3448c63012e2fec0d88bd70d0e33e43408cf11a0e15643ef8ce5011e05a423c8cc307e211f4674846b08ce13b487991569a0f10fc16a82d31136440c319920b053a1cb43998ce50776000c0b3838a993b557487741b18d0e1a043448c9d17fe00f4922954f014655c488a93c50362020a64ecc9d0dce318c09a918f0aba31a264ed35b19e21aec35682e705ae0b548a28a2704be094c0e7875f193a330c67c8bfb000640841e193d8993b0b541698135231e02b464e8d711a0e288439b8a25068628aa64ed5d90aba3272aecc3c31441575e2138673089e18842028407092646a2886c02d08e61f34426910d09aa103a5d9c02d176556fe74795bf1d1957461f783f508b2166c2ce868d2ba157563958e68aba70bdc110522fa45e1672ae8c3ef0896193c2ce55cf87520aa41f355cd875a1e0aae5c3ad0f520f9a359c6170d655726a058f90ab8f0eac1d480988f8711cc3e14b3f80b23c2a54bcb3f0a16141c54b4b3f967e142455055c58896116432855c3889607c2198c39f06610e9629583a50421570648b8022a75711449d54099807a0262adfc54b0a8e3a2a53ec5cd14f923364669390ab1711a4324553b889254eaa91d523015604fc09e8e4aaa5b1534887552381563b6409c8e7caa1311242268540a9f7113ca844cdda9f6337405554fb8e6a1ccc7c9462b8de60eb431540ed80420902023c1d1008e03b2a77c721212d07d626688ea83e307d40f8543f98f63dba7b2c0a31ec9071600181c5287d535626b8392a62b22bc98a8392a8873d54a96541182aa554a938c4d50725444603a9219222249c29ead58b27a94f9e276848926b208bc66d41c5838a41ca982c42d007a549a97fc6232b2d3be62988674838b0714a088ef89deb218c8709304838b071413b854d00053a168b2862509e213bc83791a92a4507160e28ef31baf13b46a7c46725fd071600181c5015a159474241c59a9e535474280a51bae0574a218ef5004e000c23394ef093a2e240e281b90ac615346b88277235a13b424093e6a9df09ec65154d5833e02d464a8df0a9a7054494a54a388f20e4ca4b84b108b619ba97fc4a925fd510e00188af1a9e27ec001543f8aae3be29a4d06d2691496e01c847924b51c1638290610da61922a14c0a30109509e0b992f6a80320fc80f902b105614a41c953b3a13e19da9aac27506c507c60f88022a6670d24a0052a58e461dfa0f1c68d03c5413e245904ea44b095c9914739889e4cca325c32529dd18663648d0b0e7222ca0f4c61d0479078e0f186190e96163432541e38c9a193c2c6858729f5001e0f4800703c54526394918aa117422c79582051b35422e103820b1aad3ce62c1857d1f213cc6867922520ad3c9e2be8ea29bcf379c7594f1b8d4e422a35ec6bd0d6e13fa44cd4d511313c3e1fb85831bce3b9a23ac0292945111e23a844697231af435484ae971b2e342668b909d2f05cc0b58e809bcf15f42bf8eb49ac30584aa54c9584ae4cc2645c027284d1b9e3738f26991337b484346e7a2921b9c78794d31e72565464a475782c253fa373c7571bce510c74b86e70abe3cc2373c05908d2510c74b94d31e7212246448c8b20e64cc40b184ed0c7a028c9528bbd1ac2) (q (ReplayFast.packedGroup 6 0x18c4449901f049e483c11c408f9956023c35a80970d7e1ab417982e70a0a1c1c91782250a5e096c676857f16dd14be282808f0d2914161c480970d222f5c676907b19e10e8604b813507421066058948c874304d4405809687170bcc17a804f2a510e26047838b07122fb21c5c08f012e0e2c1398c068717023c04b8cf5026a02c40e48ca5033a18a435d86ad05aa0b4ca058d0d0d2634543af8733143a289451582b7068628821c4c08f19ea067409a8097231e07246828ca50e6e0e24a638cbe871355fc09a43718afa2daa171c78b136506c631894f7112d045e133847f21c5025e047809706e2045c17181b086e317ac35a42e385e60b9c3008220822f045c631808f19ea025c0fe8bfb04ce11fc871802d00722f5caaa8cc28363045cab58c63011e33d404b86bb05e20b9c0d893bf007a513c8898c3505c617fc346878119f20f9c1e389b312c626bc197c6430f1626c2171ccc319da089e2d189ba83630bcc173821e822f025c04782f305ce067431486970bea087c09a8c0505e60bc4aa78b830516113ca70409588e2183c44988550dd62274183901f04ce401481f8095053a4f3c1cd93750a5e00d438b8c0281e311c430786eb203e099c802903f012a0a749e7871107364dd429780351805025e0788097011e0bcc178811719ea08145eb81b119ca0b8c197828b17f6089c655928d085a55546788bfb1986403c2bb95b2865f33949df88430d1a30d42b08cf885c7081c6764227844e160c6258cf0844f023c67a8c4b08fe01dc1f582d519e2183c95388930fc613842728a3d183106c667a81b122c64b24aa7842d19862fec8208cec836332ac16a82c7183233d417982f105ea0b4c16c8163231e41ccaa980d1186a019c1458bfb0326099c0b58adc822f03c404b8135022e056409a808f012e03c408b82f305e206642339073014a0a2c0ce82d705aa559c120860f268a116c1b8886083330b4c16c9048822f04d42ab927f020e08145ef40f1811e320c631819d0c52183c34c80f10332226c4328116833318cc31887370aee31a48ca858318ad045e9a28c6281e3318c09a81c507ae055caa4409785aa0b4c04b80f118c604d408b81c507ae06641298388833306c40e24117811e03c4631819d0c521a5c2e680970d761ab41a0819902c631a43b28737044d03c604b808f01e20674314869705c6045a113c22714c6285c59442e382aa04d20d8c1570269045e2e6819d011e0b5c16a8199022e18343078ca504a608fa0ccc2d505a6299484a87b3142e06641a5834d151d066616a82d3160a0d6454841178b9a1e2416a82d3022e06645898b0515221eac3d987b1163a2c6458d87110d92342c28593f08333045c2e6819d0f120cbc1c585050362106417183a103322c9c3d58b528a0b1e2439687b10f461eb4319893d12762cac593889326a6342ca2e88cc8833045c197838b0832426459444198f563dbc84c8b5483631e243d987a7165610640d888c0871717343c48825105222d44658d0b08322c9c3d8838a88331e24531855726d90e2e3c48a9f16a2142c9b6432f8f120b4c5838a8f0f561ecc3d88b11161a2c3c38c83a10d8a142c1978c7b0e75045e09a819f0f120b5416983bb022e2c141ca838b161e1c54197882311a220d41e59093161a1e9c588854d0edd0e2e1ca87890f461eb45888b0d06220f2c41981b1919e15349c841178776173409a819f033a1e2418281b1072a0f2c41b8833106a22d441088cf10b6342c08b872d0f461eb4319895112a62d4c449935328ba4e4208bc19d0f12023c17982f105ce0bd416a82d3071632942388419193e4db4aa3895712b22a8460a811725d5106684c895712b22a8428292ea83630eec2e68135033e023c17982f105ce0bd416a82d3152206c458d838b0832142c64f441987760b5409a819f0b9a06c458d83050f1210643d38b1d0a9a1dbc8698b3488331aec17887b90f0e119c8d641b1860a1e243d187ad15a503c604b8789011e0b541698cf515ee33c434b860f0b9a10641dd81b10d9e067c3aa8a65000603c41c58ce50f461eb4319889312660c1449a8ad3963a2c648578b34926b0c141ca83cb106e20cc45a88cf1a1625444a98b53257a4e42499c2d505a624cc49a8b05161a2c4495e8311166a434c9c84a6585aa0b4c53283452ad9299616a82d3151e0d0c54847558d761ab40ab8003044e05643b246cf883230d41e080030776025c16a82d302c20e2c3aa855b19c906c620c83bb05aa0b4c39681b1000605841c54419811e2bdc34b809708321b3c2fe87b3163d1b3e2e68ad300061e241698a650f120b5416987ab0d9e2bd45828b0d16220dec38a86c516122a3a367c2d50d9e291c5808b1916a60dec38a8a9f1613142ca1f873a95a71e241698a6315a61ec45878a4716a12b4e531878905a629965838b27148f0c2c0cc4419812e10645238a638f661eb45944a47812e2bdc047869708320d042e686bb0d5a0b541698a17212a2ca459387650a2e13645904a1786821e2417882e705aa0b4c3d587b107be2d5458d8b0f16a20d246858aa1116206cc46793eb15a510661a082f105ce10643d983df05aa0b4c50b8b05161a0d3454784dd0376298a50bc34b06b22c6454881bb09ba299220cc2d505a62c1c1a58b12844f0b54169917703630b54169834706a22c1204bc08f0d32) (ReplayFast.packedGroup 6 0x370c534824f12e629ec1258dd094f70fc46e3845908960fd432786850d1e374c6e785c30b4627a2534cdd51b8637041f283c313611d1e3a387591cd129960e8827d281d298e12b861d09160a14a07823d003200840508129127928ee1028025006128b6234814b2776287405a4a2b8e3a453a513c467011128962998b76944313b40af4a1d84b643ea50bc0af04360b1612782c480df1a2410d80b3232201ba506c247038925661238957840a1fa2298c4970a6213fa4a9d5130c9d25469e4882a927b1874234845c92771ea43c043318e2a0cc249ac20d2429233e4678933848a02aa485c0292429233e1218283291e3b3a466c8c5107d232e02c80b491130584044486784ce4d0a367c02d23f61f6c877404b8d9e38ec02582471c9609146b08e3c90bb08343f44755805a322a025c04b1c851afe37d8b4a8b83088c599404d809a1704210404b8096392435f8db50aae39143aa940b1a551d5635f8db508e61d5471f846307de1b3c71d804b1c92081c2a68e4710ba438c14d800d000200e44028e410ff2481ca17485d8d9e38ec13395171c991afe35f87551c7e118c1f7804b1c9221746958c951c9615f498e8e41090a153472384ed08ba45943068e4d2a6618c242ec463285215349f38e468eab00a40258e490afe0ccc42391030d9e38ec1039031039a4d3c14d8e4b07ff097c101c257281d012e721804b1c96080c72686cf1c760ffc720915926b6097c69587551b6a00b49be90ed21dd1d561018e4d0096432472543ff8096392c23482031c9a0ffc9128e3e87ff1b3c71d80290eaa36d41ff941f1a551d56014804b1c9611a41018e4d0c2e1a043aa8611866615dc12b922c84071b3c71d82031b6a11fc13386111c8200e44338e428c23390c1f8804b1c9611a412b86111c8e120495f86be8c2318742a985471c9e391434692768407012c72586cf1c76080c10282d71a55080e72186cf1c76080c6da826726f20a6a101c2031a560ffe0258e4b05af11a412b9428806300b40184203804a390c10193731c81080e72186cf1c761fa46da80250096392c234858f1c7e4d1443088651082440c199829b0aee097c12b861d03d243c432883b105ae4a5204ac2671126227404a8855060e40143ca829c80971b3c71d804b1c7e4d3c721404b8d9e38ec0258e41040634ac012820526e6390a101ce4310ba39342318b830aee012c72085cd0d9e38ec6058c0f08da232c051848d1b6a2184432885f007243743fc9103203e40ac9a6863110560e4c291826304c2184407183ff1112207c1018007060a0a7a465c6cf1c7610b48348a410d0e094c72783e51c7a0f0c516485d90ba36d4460c0a3260921760258e4100721b3c71d8267269a390a025c427201e15dc0258d2b26b6390ca9a8e4c8097109c8078b5908c61b3c71d82050096393442e87e91b6921763678e3b2ad620d6a1985df0c29012e21383ef1822303453d95d70ce6120c025845d0926242c8d448338e6e531a414c25b2661037690a934d091a1f0c0ff820910be407c04883a301ba45fa412c46302c64b4a022c48b00891d5641f94010eaa2e923c3c0332836015a367c6cf1c851d562438e468d9f093c99886bf8aae3912281d2f914d1111e1da850288331b5c7b9438b870a429a07ac0f5200d0b5e1b992dc8473086c9ce4215893a566a037c06f008200fca53406f80de01c410a901c8393183c2234087810e1b3c1c5414f8c1e11fc42e40878eaa106400181c9186a18a4235838b0d7e1ab417882d705ea0b5416982590b3a160c0438c19029e09cc11c8bfb032605ac5028adf054a0764567414f8716096461a8cb302c2339409d8aa6810f0b5416c8a3b029e37c4099844d010d07260e4838a883311ac1c58419071609cc3aa824b0b0611ac35f86ad0c52167461a838b05e20bd45fd9455032630640b5824f15ad1d5609a871988d610641c5471784962932297c38b05ae0b54127852e8d9f557c67846b58b4221ca34ac57d168d11ae1c580e9a6d21aec35682d705aa0b4c405955f049e47d46788239055232cc3ab876501d2000a1c5c46b0d9e30141c5446b8716118c631921d02690e2e16b82d5178e1ad463b8c63033a18a41c5869518ae016482b8bf3107e00b42354695aa52118c04782f305ae0bd416a8623228a0a1402784270b6e19cc241880116b23be4919438b8d6a31dc34a824318c606746418a4d18ae1c5c21381351a260e2a38bc6950486318c0ce8c83149a315c631819d19061c5c9538577201d1c5e631889b10ca4d1464146b58d7e1ab42e686b515ee165a35ac6b50afa576a35ac2f305ce087c94b808f168d1a5650686bb0d5a0b541698c7d18c604d434a90690a8605740de815b18aa1d94074c24b01d11a5638b8c56811f1c6434a8c63026a1ad463e808f0486092c0e2815b2bb253341eb86988e33023c1218a0d011e091c678471780b2289a367c13518c51ad65e0808e8d2b557c047824305ae0b5467886950496000c11c82ad28711a56121813501621414a46452fa70e4b3a282c0b120d10e8602484851eb50e2624280490dd217a42124097aa66308a047c09704e6023a112c0a720d1023e04b824f012e023c05782d705aa4e1c042408f811e025c127809705ae0b5483482ad0471023e1d08389012e0b5c16a808f0d1e2fec5eb8cab19e211fc016860f0b06)))) (q (q (ReplayFast.packedGroup 6 0x3bba5c2c78716ff05845bbc44b275d1e1e14686111ae20f941e089ac8c232dfc05283f1177e18447098b850dce387c05694871a5118465c286e716fe0fbc1f886110b9a02b42198223040e2502308c787170a1b9c5df80290c224e9c5bb4611970a1b9c5bf8787177e4d3c01480ad0c224e9c6d8461196fe02b45f4861117cd2fa65c286e707de0fc46d68433040a088c4a04be7977e00a45bf80ad0f0e2f9c5c286e7274e36ca308cbbf0052116422584510d022e9441f86108f0f2f9c5c286e7177e2dfc22c845107e23ec47f18fe9015a365c0138f49040a3f9c340878697cf2e143738a3b08fe2e143738b7f16ee405480f885f091a02b46cb4bc7804e2d425dfcb850dce0fc41f78f811f1a2dfc05280ad1c0a35fc01c93191f892e160588b7e97031b9c22592cc96ff112c83f4b7788960fc490e8d8a96df0fbc1f8843111cd2d561f883ef085d267e4d889910686267a4e5c9cb16a70fcc1f884dd09a623fc2df89c496a3082c9f64af3815e35a2578c04329f91f3e24387ce95c313ccaad4ac589da0fbc25384a116512ac628c80cf0a3d2ab606c94b701a129ee2628f47087529c6420910c94df18f4230840694db0fd48de4a6181aa29ec5af487796b2403c24e857710ee143a339c4270ce511de23b91d08f431c6c36987a10ebd296e38c808708d630a252bc1bf1b71294e390876492fb3a342ab8e8a923725fc3cc897c918f4fec45848278c8e44da40ac5172111204e1c194028fdf06ec6dc478186420abc1ef473b86320dd41ef47238daa420a0a0d0d702821fbc413470fa5620282184c30927ed1ae681293f68263094c098466b921a24440ee891a8ccb0c943844537837e40b20a1c73b118e204c9fb413185820eb43d58b490a2a0f849f090cd033e06fc0dc830316a2199438d8131028614dc26e8a568a6f13743c08a6c82872dfc5588b850a160d649fb88150fde050a098c6650e4a0b041d687ab16920af4866851503722d441f0830327c214dc098866b189904c6392871b0e1e1df4098453d803e0342098c1310d3218a432086450a3e14f454f8ac503ba2ab229ec53d069a0d245c0453d9ae2000c5a9855d022a2bc45708af30da24ccc66a873c8a6f0b041d687ab16920f8433287250e461c6c35c90cd0a2a06fc0dc8b5105da294c6268a7116a204c428f853d0a6e137452d8a6f1ae22d543cb8a6096ab04545a94a6f869a0d245374b539ae2000c2ae8e5894b7134c52d453d8a7a11741f8843a94a71c94335c66d0cd601fc5294a718c8a1a623c0cb5314e1199616087ab075a433428a81bf076e1e040dc8b510cc92d4e3cb83591ae1199633283ad0f562d248bd824096a31c9c84f8bd90f02450427c801f00fe43ca5a4c31906ea0f820fdc6f503f60c025a0c5f3085d2cae86a94769653189c8c44b2783f2171c1fa80229643185c34086748827128c2558412963b118c051958896373ce47c9424d84ea093258cca69209d2c562bd914c8a4313c438e85209627117ca0684a1094e50bc021842908a613c42ba95550d621b0a588d061283a144a587c68126952c3680f860f0fc6003c81f45758dee1bd420e440388be13bc27891a90806129c229845b20de16d42ba801908412c26342934a960f081c5094a7baa36034a534c4ef08a63d8231ecded2b75111e2238253088e18f422c844b0042265ead180889113096444444478c7a11642258021088e093c41c808492cf0fbc9c244479b8229a46e8863d07de37140109057108e226c9658dd31256111c1ef492b874e0ea48a24447888e0fbc53483f50b3a1b8c370863d003e0c8c06a444794d2374431e801b003e29ec2238dc3160e092c4b3824f1b820f7c6dc83190642251c1028d1701a201ec03644478c7a11642258021088e370412c808501120aa41b48240888f0fbc6e28a691ba2415c423889b14f618f422b8021003e2fc45f782472596259c6e9837b06ea0d9c8a2891b0266265c13f804b022a24ac86a844701a12c1e31e8af588b2008457a4a7b94d229ea57ac3a7151f0ea41204a6984ae358422580850c7a0fbc6e283f11b8e11645f88bef14d22a441f292e70582345c6e4864d004e11b4a294a6988960fcc5f88bef14d257140f1857715ea373a31ecdc90c7a0fbc6e28029066641dc43183f1115e371a31ec3ef1b8a18f45f88bef0aee160c2bf8dd11b9e2a3c346868f1baa37041e18dc3160b1d1c12e95c4951f0fbc6e285831ba215dc31e845908962fc45f7864d0c921d1c5488dc31baa0f0c5474b01804e50ea57ac3ef1b8a0fc46e3844b17e22fbc54890eb1ba63724a90943495bf10cc4de4add86da08fa31ec63d07de268c4d68add270a26a256ec63d14f737441f785831b8918f631e896314f637046b08ad3848a370a53dc63d08b2112c5f88bef15a61d1c32786850d1e29ec6e74ad38c7a11642258ad3258a29a2569c63d08b2112c1fa802107e62fc45f78ad31b9e1a3c326858d233a1b0a569c63d004244f453dc5cd07e2371c1fa8a7b1ba52a3e1288dc08c7b18f45474a7b8b8629ea31ec45708960fbc1f9845117e22fbc31e8dcb15a6269436e84ae95a70fbc24f8dc4951f09545474a918e7e1d2c7344a8f84ae29a46e184590896193c4b18691048a370253dc5a3135529a66e18dd514f629a439982571ba129ee6e18dd514d21cd49988dca94d3) (ReplayFast.packedGroup 6 0x279c3cb89e8989b0fd41f885c307ea0fc485e866712aa256c3c5895c91df17341fa83f111de171c17590b0982b256c3c7895c982327840ee895a91df17344548bef04fe262c4778643213a25a40ec894891df173413f822713d223bc4f5878f20e226aa477c27f13d22fbc22c844b17e626ac3918651026223ba5f9c79b044d2fbe2e6827f07ea0fc44f285c705d62fb45f9470597de27b213fc27f0b9a1164225870504fe2fce5f989ec97ef0ca45f64bf38df6089a476c6f30e3639a21ffc2a3057a4eaa13fc8df0b9a0ffc111827f17ee2fcc03488ed0b9e23ca5f9cbf313712fde83583ff84fe17341f783f117ed09fe2e6827f18060ffc13f85cd18060fd41f7801f07e2166c37186e1182a30442198c4b80ce035260ac2270df62552608c5d3137d30361f783f100d210ca13fc8df181a17341f783f50b361b84371864108b2008400f823b04fe40bc06a4c0f937e27043c589c2981b1734605c8df0d35301e1f783f11952168c660491b923625da602cbe912b50ffe1ff88dc98070fd41f786d50b35237e46f802125ca0ab49284bf797ee10bc4dc4bf787de0fc42e8842f12812fce2e789be91bf237c12884be97e327b44f28bef8ba6253a5f6c459089642dc38386d50c912efe5df89e897d324fc3cc8954977f279c3cc89aa970b268c4df87991381237e347822711be1bc437989f10f2227b25c0c2b511e12dfe4a78a0b83ba26324cac9ef13da1e644d648df8d1e116422588df2a1924964f7879713d9237e1f7828d11c2237a48bc9f10f2627b2475c7951325238638c957091bf237c22c802104a208fa46fc68f08960fcc39090bb24c5236e4df88cd89a626da31cc8fd09ba26fa308c3f307e223cc26e84d311b616fc47543ff8ba623ca15fd0c32b01068e0d181ad1249089e3088457003e0afc7698cfb19f20ffc31c86e7044e01ec1298d7107ca0f0448a8139027e39dc7ea813316ae12aca284227889602240b086390dce0afc1138fe70c223b4c6b883e5078209244b14639857e18e411383ff1be2387c7f383f11f621164010824f0476097c8108889a8561f621ffc44b010a093c2258083010a0afc3088ed30dce4f7447283c125e1089e15f86111da6089c97291d311120ffc373422787e20afc7d883f507de233405788df0d1e1a147f184330b86089c7f448df857e233412d8d6119f233ec22c844b07ea0084228864d0c9e1b6c6f5919d0ec1233612b86e7057e18447698d611ae20f941e08b849113112c042808325ca4f723c3c373047d1b3e4c1834b132918e615f83ef1f190ffe5058d70857f18441f783ff0dce18e412d82bf1d724cc436742bf87fe1b9c31c92e5014e096c9738787057e157c9988e28857f0ffc373863925ce096c97280a70f0e0fc423988891b16009c15f883f1092407c3ea95bc91130ffc373863925ce096c97280a70f0e222415f80272662157c6d048898aaa115c228883f1092233480f87d51b5220ac0d1942c857f0ffc373863925ce096c97283f108b2112c1f783330aee193434782bf086625940ed89408f0f0fc4308845908963b1c6a68447004e00b43c383330aee48c43268ef10d1e4d0477547878c220fc4763845708a250044668ee48c730ffc373844b111218e2367c55f1f2d18e61ff86e711be02bc3c3845907de00841f888e10d9e3e046bf8e05006618e2367c91707fe1b9c46f80af11c235c43c38459004208ec12f824b1b621b3c71c491787fe1b9c46f88e108b2008411d82ad12dd23861ff824f0dcd237e1ff8b808f0f112c00d8451014e02740428083054208b412c88e511c235c41a388f502c61d8a31cc23b04be4d321ffc61107de18e475c8bbf0c2218e41f88ec708da0084246885f203e0ffc6ea878705ae35323c3c61107e218e4763846d07de4e8c75c43ff80720ffc87746398f0e0a34308863911be35846b883e5078223945c28d7108ae112c1f7864300f626c448a813f06b23e5c558898291bf2dfc14687870d32195434e8bed1ae118e61f8863911be4d3c7e448df851a1e1c31c86990caa1a745f68d7127621e1c31c828d0d3a1a6432a8bed1ae211b4246885f20562194881805908b2112c01088df17d2265c47c8457003e090c03d836702620a74099825f275616842f48523122e38a409d8dbe91f3112c042837b0105237e3c38639051a1a7434c865517da35c422583ef11f2021404188e707024e1430088df11da077446e48f98c720a3402c8611016a23e45f7894100ca06b447e4bef88da123442f901f051a01645f748f9851a18e402c8611016a1e1c34e846d091a217c80f860100ce23e45f7c29320424d3c71c48f9835a23e25f6c28d0c220d041e083e517d3268c85586010bd217f44d4893f135626bc51aca35113d18e694a863908da1e1c246885f205618441468d6107ca35c41e089a311ca1164225807b12c62fa44d8865106ae15dc2f98983287622a40648001135e23ec26b840e97d3239403d845900422f9e0a595128c7318443c38d61026a115c225845107e2338c5f3863923352f9e1f88611051a0f946b883c111ca3eec09f891500f62e1612289628f0f2e145f38d610f0d2f9e3088be71baa0fbc75c83f11d8e11b4478848d0146218c6a690e120712f9e30883f11d8e11b422c8451091a217c80f8ba5202a3bc25c2c61107de2e1475c8bbfa69e)) (q (ReplayFast.packedGroup 6 0xeb484d8b49133626341a5825d1de50af64d183c70bee2652151c27f11be089c1f783bb05460af478486d10bdf0f1c2f746d1854617e612b95c4878f17cc2f88b84857b0af415183bb044e116422583c70c9217be4ca85f713790f1e15e8291044e0a8c1e385f10f3627840ee926113210f1e1ab8226857b089c148829305460eec46f82bd078e246c197899486af1e6c1ab43c7968a22a4a0e801f01a90cbe336869a857b089c14882950546007c15e85f9115250745a280d4857b1e4c2f7897485470a4446f822707de0a8c15e832f0da21d1c62b83c718511b4662c83c718550cbe0fe8706857b0fbc197874718b208145e842a3852207f446f822707de0a8c36882bd1de60f1c74c8707820e006c056806c8da3237c113845908960fd41f7845107863164926833b87de1564782432f98ae08145e742bd9de608146b142a398ae0f0c647429186760a4436986f108b2112c1fa83ef07e6114400f903324c2436c173924d095e0352148c2a306760cbc148827f0c52089c22c844b07ea0fc4383873d175a402c3268605045a204c3ce89df13ce26744c7856b060a0d0c36882bc8e7b089c14882a30e0e1cf43c789550c0226fa3c7c79312ba18044e1473d88b2112c32685ef13d91c1e151833b044e18fc48b833b0c8e0a442c6845907ea00841f98667a13608fa151c2a3052224fc4d685858c02268a194c32920650cee1518291044e0cec2c289950c022e122fcc9f50f1e27ca19dc2a30522089c602894f0bfa2502197c2a305220cbc49f8459004208ec12088ef0676190c4a7433b844e30545ec894f0d020cea2e3c6f108b2112c1fa84510e424934a87432f852211641fa802108a2538412088ef065e1bc42ff85f90b0a493c390950e865f23bc22c8021048208ec1518291044e171c1978bd906761a044d6432f935e26cc19789ac8b8f0a4422c80210476089c2e385ef13ea27b43c7864313e517be3cc879313ee190c4f845c791de1164010824108a22f6419d86810cf217bc4de458588b2112c2ff85f90c9114362868ef3078e3a62286c3c3078a3a1a151c8df08b200841518321054e0a44151850d04aa1164225864f0bea5712286c2a30642237c22c802115ea0f841b5837d047d0a8e151894f0c8618fc498894706f2077c49b4303833a32aa151c22712b60a8c3cb895485470a4446f894f12b609fc31484590896179c2f88325129219444a3856b0d96161443588c90cce0c941a0837b06ce243449c87150e7a1434ab9894285230a4415185c70e0e0eec1814707844e26545fb894e8b8f0a8c148827f11be0fbc7848cb71972089c3a38f4107860c0e4a7832113590a8e13f88df07de3c2465b8cb9044e0a8c18187470c863d044bf83c312c50c0e15183032b8a300c11382910e0e256c4d8832906af1e744f9430385460a4418185c704fe237c1f78f090c52089c320835706520c6c5df87c713e626c44f089910d920f0c2b582bc8f8f0a44151864106ae0ca411387078f360ffe3cb89ae86af0a4418185c704fe237c1f78f090c52089c4a48c05127e256c4a388a9078615ac3658937057b161443f87c705b90a8e1488227064a0c844aa82a312b61e2c4ae82bd0262237215ec29106420c944aa82270546256c3c5895d063224dc13f83ef2b8a24c41ab93251e820edc47742a38c8625fc49842918b8e09fc46f83ef1e1232dc65c822705221d1c7a083c30e0e190c4bf893112c625a41ff82a3057a3e844af865b12e925fe13f83ef196e32e43a38f4111be09147844707844e09fc46f83ef1e1232dc65c87471e820f0c4d688df0ccf116401082a7839e199c1f04291844e1164225829117da193c4ca8af511be09541f042918b8e1c1c605829107fe0a9c477409d8036114404e81b901410a463838c0b04fe237c1f78f09044e2c143368bef1d6631541e18f41189a25fc14889ba989b1c1c6058b050cda0fbc13f88df1e122fbc6268eb298ab26c4626c27f044e11641f78021003e08ec120825517b2427c7a091510e6a3e425f7c227078e239460689a2960b1c1c60585c7054e4eaa4ddc25512e51c1e13f88df07de3c2465b8cb9044e256c4dd8c05127e1c1c1e186d5160a3d024ddc8df044e2bd41f08c0b11de19b43c6895c91df116401082550475199e1d382408b8f0fd41f890bd129e171c1f888ef04fe0fbc65b8cb9044e31348518b048b8f0fd41f885c705ee0bac2d0827f11be0fbc78482271e820f8433348ef8b4209fc46f83ef1e1232dc65c82270e8e31f47a086678786318a13fc8df07ea0fc42e6827f17de23bc62a86430c7e31dc62e86670baa26ec85e894098ef0fd41f889e713be25c485e81db12a9199e5f78c550c8609fc2e688df07ea0fc462e85d518ee320c33385c29907112c4a4822300d2021263bc08f044e31dc3c98c6318fa252464193ab0d35320e19082a698fb0fd41f886f50b8e1d1c63dc2eb20e931de1fa83f113d642f44ae4c6387ea0fc44d590bd127d317631f808f044e0fd41f889d90dea170c2e386670e8e0bac17b89e307c21e4c4d44c5591de2fbc13f85cd044e0fd41f88c5518ba170c3338c6318ee17544f0878b13c531de1138c6993e61e344fa4c6388b200841f885cd07ea09fc5f788ef18aa31742e186690c8208ea62ec3ef07e2279c2ea89d9168226ea62ac8ef17de09fc2e68227189a) (q (ReplayFast.packedGroup 6 0x89c2fc86bb0ebe0e1c36845f98de20fd41f987490f4207744754381870227042f389ee870309fc1c08a0b013a0fbc9e8827f0c5a0cec2f3896500f6239a1c0c64720d6179c4a0427f857a161404e822707020fd41f7827f28961e744ef427f87ea0fcc37886430f2a277413f89e287030af4113838113c21e644ee89df0bdf26e42f3c3ef07e217f42174381844e0fbc04e8599039e17ba15ec1cf013a089c1fa83ef070216742cc86db05790e062c2833b039e26a433285f91362145c4d28381127e42d42f34381839e26a42fc89b1013a0fbc9e8833b0e460e1c1c086d08e47073c2fc89b1070a073c04e82270dbe2d7c3af89af0e3619ae3c889b28bf302741f793d1039e18b44b1833b039e01ec472438583ba260a1c0c385070226c431689628bcf13644d745858676179c22c81cf0b0a17e44d84585839e027411383ef0b0a16644d48b1b0e624f422c2c3ef044e027466e81cf0b0a190c4d48723127e07740ed866a8e47180c4d1458587de089c04e8cdd0e5a073c4ca8585039e089c04e83ef0e5a4f445f48723057a26a2391c62d03ba19ae4b183811305199e1c08adc8ccb073c4d645e797e6179a323c94f20ce26f22f3c4590bce0cec2fcc09d0ec60e1c01087868bcf179c19d822713e61e4c4fb81cf132a116401085f90c8e08ea325c6e30b39191e22c8021076e1c9c11f45f980f623d22f3c5e70bf2191c19590b1138217f44f7464787de0fcc32386d7095d191e00f8a608c870fd41f786468bf30cec04e83f507de190c2fc86478daa1672321c45900422b745af45f98bce27844b981df1321179e19d809d08b200843b186d30eba1c841c3823e86fb0fbc9e8433b86fa244419d926112410df600f82db01a20cec4908b451ee61b5448f85ff0cd50cee0e789150f3a089a13fc08f0e921e820e7c27f0676073c04e822707de1d8c66e89ee84ff09fc0ac81cf11e20cec13f801f037e0344943831905c10cee0e7837d067609fa1bec37506f60df42e5c227003e034406b8419124909fe22c80210b9608ec0e7827f055223c22e5c27f039e2e021d4c021227909fe00f83e504fe4f741ba8367075244d41f343a988b20084547427f88b2008413f83e7075208ea13fc3e506320c8c22c8021003e539411f41cf88b2112c01081cf04fe0b041f28997039e09fc160825307c91456336869884ff112c47c8085056e0f920e7c27f013a145419285e706760adc2e588f927c2073c9d586988b9709fc28a833b056e179c192809d08b2114409886990cfe094c0e745158a2a0cea29ec6dd01ad0cee225833a8a2b14f400f8515037a06fc1bc80d08a2b027428a853d0fae1d8a29ec515056e027411384590896008434c832f026219b404181471995145615b809d044e1a641b3837d08b20084197866d04810dae068832321b109fe13f836b05570adc22c8021055608ea1b5c09d0d3a09fe478809d07de0fc413f836b0a2a14f40568ade8a7b0ad434e436b88b2008441c827f0896433404442a393ba18b44f7429187de1662147c22708b2008411d823f2b9e19b41b58325065d09fe5bb84590042569204ec8df051e02741d4827f0a6e0a4415183e7063214f41b485ca854706f4aa5429191be0a3c04e83a904fe14dc00f81cf219a0c64068427f85460a440fe8642813b0a3c46f85f907de09fc1f882a31ef60a3c14881fd08ae114400f809d1bfe190c0de81b9025e39847c388af10be407c46290b91055190e1f7801b07e25184a3a45f991de0f922e5c4590042095411f432f98d21e443cb89f6854f0d9411f42a38b96163415185f30c820cbc153822708b20fd401083f30ccd172e19785f88b8f0fbc1f88430878f44cc457432f85460a3c14886430c7e0de436842a78546023c22c80210de20a9c32187470b8e08fa153c2a3051e1c8c378808f11be1164225801f0ca20cbc73486d70db20a9c9ee80d6854f0a3c192802111be116415382a3065e0a3c391845908961944340845708a20dec1e7864b12760f1c0dc854121fd0f1e15185fd11cd0cbe151828f0e461164225865111be09541e342a3851e116422582a30c921634332832e878f0c9422c845727c255bc1f0432f8546249411342a385460cba19dc089037a0212197c28f06f20a44171c96f03b307644c642a3851e237c22c802106fa0a8c19282a68547237c147837d18f60a440fe864707ea11441f886050546172c6b283a9169226340ee89dc85470a440fe864722de0a3c1be88df08b2112c1fa8451003e0eb438d8b4907c20b9c191924d1ebe0352147c3c704aa0f1c19d82a3052209fc46f822707de258c1478977135a023c1718cb90e8e57144d88c03135e1e2c19789b285c7258c4d68459004208fc171870783b626a21e3c44b04ae0a8c1e389ad044e1164010823f05c61944ad0951285c70fd41f985f10c7e16344d789b121360b8a1e3c2a30676095c4b1827f07de09147a0433b878e0cec2fc46d192c207640ed898886770fbc46f8c5718b2114422583f508b2493419d8226878f0fbc46f8c5918ae09fc784845900420fcc85d83c70c8e46721e3c3ef11be09fc784858d0546089c22c83f500420fcc15e83c70da217c432086678cce303a368c227054609fc46f83ef1e120af44de83c787de237c13f8f0907e61634113845908960fd42fb85f30c9e27b44f7878b13e2) (ReplayFast.packedGroup 6 0x24a21eac14b23150c9e1fa83f30c9501960328326854b0a9411d439f80e204c43d582c108b200840db823e861b325c83c9478835b26f4047863f035a0c343d3861106ad06b64d189c3035a0c364df863907e213644da9445119906b63ca82270f5a27040d6834106a22d7c4c241ad8f2a089c3d689c1073e235c85288d110b61c44010801b003e1b344da830d175206ac0d695c1019623f2186c30d061e250447e85ff27bd0e7e3b7839f0a4a149c49383d5136d18fe038863f049a19941d687a50a6e26f4047864111d9199631f89c3137a1ec4113879127de26fa126c24d00e1077e15481de849b0aa4126463f938203b431f87ab1379093612680708c7f270407680f311b61ecc4de45958c7e17cc2ca464b85a61b7c36142bd81e60af41ff42b3856626b21c3c3870f0d191e12488ce8c8713644e546418dba1b4c1d245cf8d8e173c37e462d85de0bec1ef46118da623b22e9c6dd11d90b8e0fe83f507de05fc36d859d0c7e0b8a1e7c9f10cb627920fac9df0ba62762038c3cf00362dbc03693e503ea0f3c00d8b6f00da01c447886110bfa4f7c47445e987de0fc42f4842e8bf30fbc1f8868d085d17d66d58d6b0e6e366a2f8c57f0b063cea2f7c9550b9e251a2f6c3ef07e61b9425745e7a1ca0eca2e5c459089656722b8c37b08b2112c327829087570eac4cf451587ea0fbc32543ab87561b3a286c6f10de61eda273c9ed13ca173c4ee44cb80b23e221e7c3cf11e110661a893f6874b272c26d83a5120d0ffe1ff8901099a23fa1ffc4d509b627121f1c7b30f560f8607983d987b2135426e89d287b3241c269890081e7115c1f9845107e2130c21d80f30a810f561f983f101e6132a1e7d5870c02239a1dbcf030b063c8a1abc35701da26c21d9c0ed083227da1d5c351068e26021d4c19907b10e9e1d6850c874b13645a9404784fa011a1cfc78d07490e06230932286d7021c4704369892e2892026c48300990d9e60b95d881db1cb4076433185a238c2197c48323250cae23c94968647120ca6b410982122eba15bc44d1cad0aae2278ea48543117cacc428f8ae21d6a0ddc47b09cd05061f6930a81db050411381bb124a03b416082aa81db0a8411381bb124a0cbc0a080ed08b200841f282b7051e0ecc11f42b7844e06ec155c79711e50a860a0822703760cbc1d6892501da007c15b93dd16920daa126c4590042077e15a823a837705040768419064a06ec2f389c321b20b0447341bb82820c94076841903760f8c1d689f08377050419280ed0832116401087090d4e27c41d695cb049a24ea0bfc6d1128e24dc0ef893082830e04113835707fd04560ba804a81db0d5c08a80ed135a050419589a30bfa42c20a0c9ad11f6050426d89a482830cec4d140ed822a106422b83f308a20fc407682f905e20eb41d583a70a1a0f3c4d0892f0a821b64265899313ae0d2ca7140ed81da045419283e102fe050408a836701da106422c80210482095438685151385050608a80ed0282106422c8021047e06dc1db89751326077c4f1417f81da045419283e108b200840bf823f06d2116401082a70b9505fe0768115064a0f841bd8b490b9503b620c82ab13e20f4408a832501da29fc49d40ed88b20ea415080ed08320aac4f883d5022a115c1f780210036114400f83f117b2427c1d9817f20be44f409782b5055e06ec03689bd0bda10ca08ac2270f2e0452184c5f50c8216620dbc3a706320d941f0411588320d5c22c8021135e27d41d68115063206dc5a482a707c106de1ab89af044e17bc492411586ae26bc08a81b70bde172a08ac98f06ae26bc08a8359064504564c78331022a0c244834323924206de0de88f2822b089c4928357135e10644fa83ad033e0c8c0db81bb07c224b4490850b076e26741cf8114876f116401083b68663089c1ab89af083227d449283ad08b2008440788210be2241c19181b703760f844968921066226741dbc72706ce0edc11d45f181f20d5c4d7801f11e606f40684419844e1da420c832e8bdf0b04479450d88b2115c17d83a72ba9106611384190a1916164c689dd03ba253a286c78d13dd10660a085ef07021c341c090710bfe250493081dd13090e061ab89ad0bce268a1abc22706ae2fcc1c089c10bee2d521c0cbf313de2fcc1c085fd13810e065f988a91382419c6088990867717f4a0e41418be2300a08ac1150281073e32189ac813b0cec0e7809d026e007c06b841901a10cee93081ce84ff17e445041cf839e089c13f833b135e1e5c4d8433b844e09fc1ab432984a62f6213fc27f0652073c11382d30dbe23b433582d30dbe23b42fc4329813a04dc0e78227003e0fc406b80d1288a1e7426989a6857b1b741f783f3095d09fe04e81cf044e26bc09b801f0bf21bcc38d82b3011e39a436e86df01ad02762c2833b04fe02740b28b5e813b09fc15e833b013a089c1c083290dbe42a42fc438188b200843334329844e0d5c15e427f857a089c194835706520af4113827f05671e744f6427f844e0af4194833b0b0a17e4379827f07ea0fbc1f9808f0e921e744c781dd03be0e044b882b302ba14322fcc79d0f2a27d21c0c79d12a90ca615e809d044e0e0436985f90c5a1e8419490d10f2a2572194c329129d190e3ca89f08c5b1bc42c283f507e61d2417390328bf30e04369833b0b0a09fc2bb82bd013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9404786d30f62025c160800305c224c44b18205078235d40568eac85c3000c038807b05c2021c1f78cad003e0c74390853c863b199c4d4838521290b8600f86df05c20bbc18e80ed01a50a962d082a481db021c04e83ef07e61b7407684ae86cb55ec13f4303810e11641f78451157e33020f7c1f503de0d944aa41ef810e02743c481ef135228d449f41ef83de021c04e878905260c444a385cf117216c20bfc1ad0b420a94369845908960084129817f15ba0222160c087013a0fbc7c386931e050ab604383ef07e24d14246846d1efd0a8e043809d0f5601c416083bb0c5211641f7845107e23dec34b8f871e1219fc236825f17950a564ae8293136507660d6807108b2112c010824303b20a4414a82d505461b4c11d823f055a0224171836d02fd0b8e1258a0c85ab021c1be42a58d9e06b214ac1d903ea090c14885a1010e02741fa83ef07e60b8c14a860505aa32ec65e87430156090c043807108b20fbc0108245054a3c2a16ac24308b20084123830305aa08fa181c0710486116401082a5071d0a560ec8243052207d417181ad010e02741f7808f0da64f443d187b10d260c0c1c782950e0d0e3e043809d07ea0fbc1f98c590e86092c0e2430383b207d4043809d0f12251c4aa895d127e1b1c188839b0dfa22ec852824b048e0f220fac5a1035a139c0fa86d30bdd0b8e043809d07ea0fbc1f98cb9196e3e7c3a1824b1e810a46043809d08b2112c1f786290ca2193418186830d1a2a446038cb883b3090c0d68087013a116422581d9071e07641488087013a1d4c39f81ad05e2090c1f984bf178242ec17793f305c50e3e2fc864e83b30e7c148851503b10a46148838f073f259c0d6438f835a01c44a785fb18190a461488243035a021c04e845908960fbc1c3864f129e17ec65b8cb915210e1e0d680870bf20272148c243035a021c04e82910bf2173425f42918b9a0a421bfc55f0a963e121bcc08700e2116422b83ef0042007c6ec90211056097c0b492f486cb0a4c4d743578c1e025431841a387e60fc415385bf034623dc0d288fa8567021c04e83ef0d261a2c7d0424d810e02741f78f090d0e3c320e7c0a91c0506fe9b2804a82cb0f3c4bd40ed8e8239a2043c36501da021c12683570f760acc09881cf0dfe112c22c81bf0c9214341f983f119e239a43ba84c307fe0fd404380ed06ae04c40e786ff07e609343dd909b0566112c22c81bf0c92143422b83ef08a212bc5588efd02ca02aa17ac77508760bd473443658c9606b2159c24d037e524a126c131039e17f40d641df804e1f0a0e7c27f035a192c1f783f3003e073c2579063250e01c422c802100f605841ea41cf810e115c225919a837f04c40df85f3035906fe09881cf010e03b43df835682cb03b404383aa82630fbc1f8842f035903b60b2813101da06b432583e282cb021c0d681bf003e093431c8459010e06fc09880ed02ca1ed41d68071004219ac41c80210cd601c40de84592b4601c41f88a570642431c1ec4165837e021c038845908ae112c1f7802107e61b5c19283a7095e147c0b281bd03be0f7a098c087056627cc4f78087037e1b5c1d383250de201c404782c10f6639a41d983e70bce1c9c09881bd073e0e3a159c08707e60fc426989d50b7e137448442a787e60fc429c84c2849b115c22580cf819e147c2f641bf86ca0e9412682b3075a01c422c8021003e06fc52b837906fe0a9c06b437f80e206fc126845905660eb452b83790042568a1bcc01f0e760dec06b43658566021c03884590042077c3d480ed139a0eb4038853706c90dde1bb89cd0a12248a1bbc50b0a0e24621b2c4db12110ad6038845908960b0415a864e8577007c06a82bb230d0cee03d891e856706b4038864105660e92190c2ed23710ace043801f01aa1bc422c845705a61b64734872b06ca0aca15dc01f06ed0ace00f951084ff0fcc1f8864313960e9426685bf13a5089e4d583451331073e2fb81ac810f01c41f7801f07e206b42e980870566089c13f81cf0bfa0cec21988a918950ace2e9808705760acc15ec321057a1164010866b047d0c8616a87210d990aee15e845900420e1c0d682bd00e2116401085f905761c4403d81472a2507d60fa85d50ba2279a178c6db0b290aee0d6807100ce1eb431f4087810e0af41bf8071037a06b403482bb0642232c1f282f107bd021e15e837f00e206f4043828d07ca18b41bc82f10e1a2a421bcc071057a06f41bf8087051a0f943d785d3035a232c038806707c1021e15e837f00e206f4043824d07ca18b4548807b06f11c8e6ce855f1a910de635d837902fd1c4603883ef07e210cc34988ca8e1b0b9c043828d07bd0af60d6801f057a192c37286f101a20c9c3a092608dcb06b4325863f8ba60f8215ec1ad00e20fbc1f8863f0ba60af21c1c38327e51b4e0388601181916561fa83ef0b291b4617783608d9f01c41f783f1085e10c403486048a7b14f473446cd8de21b4c73446bb87ea0fbca25466b80f601c2333c66712220d144c04667869e0d0c4894665803e18e632580d08ba706b41f886390ba60bd417390c70c964f8c1ec464b80e219061f783f10c7d18e60d6807107de0fc431c863f80ce10c231cc01f0de61c6c19380d48c233d4c00142f185f60bc454843a785e20e9a2ffc3212ba61e02159c2b30f7a089a292c52b0a4e) (ReplayFast.packedGroup 6 0x4cc427980ce8263029460440f3a382415a076cf0701ab01646ef40cf803602fc0978f710336470c90b40cda64e0dbc0a940cb8b3a165c235845f235241bc250851a8143006c5728df30f05027623685b880e3254498a934301c601c204bc57d2a69021e0248bb1090a097c35a842480e30e8c8bf4021840a082c799401f860a106200dc021003606b4043809d026217f437f8071003e274426a84cd120a03344e4407180361bc4043809d07e60fc426182f501e5008600d81ad00e20fbc1f880690c0610d200fc087013a006c37f81ad0bee0fbc1f9801f0142025c257802122a502864c389cf03ba251204bcb7f099a271a010c02108ae112c1f783f3095e032c28f4021857a006e372801b012e06b4043809d0bf21efa00dc097010e027400d875100421bd40674021810e027400d87a5012e1d443d8807100420aa40b281ef06062a42010c087013a006c3d2802113d6025c3a987510142033e0f78a908143021c038845707de114437b912f0c5a32d40dc85248037025c0d68087013a01c422c844b056a02843d58649019e0354076801b039e2fc200dc0a10896116404b8087013a1eac32480cf01aa0eb437982b507ea006c00f83f10b862c9c3b982f31cd205fc0d181a700e103b6050844b08b2025c043809d0f56192406780d5075a1bcc15a807108ae0fd41f783f1196e03b42e187731cd205fc28c8f9106ee069e0de85710fde0aea076c097010e027405087ab019e0eb415a802100e20fd41f989e9131603b41a083590696295c48e8999037a426c0bf82ba81db00844f38087013a1e2404b80a10f56033c4c58d0b1166204418589e90d8a0b7206ac0970c5200840d68087013a1e241fa83f30b9a16342f1909b13ce27a44c589990e2a0d2c30c40cf86321164225864f06ea172a050c097010e0274098868d0f69025e0d680970bd2021c1f7809700e200841f880a112d20ae40678f011e0611b499d848d1aa2217c815852301463762067c021019e27a404b81ad010e0fbc038809d08ae112c1f880d501da247428f850b1eee3e0c99d8d7700ce0f8a076c071014201ec4b440d58042279c06789e90d8a01c404b80a112d20ae40d686d31292021c04e878913560a4c4bc80d5045a19b44cc8697068e0e542e688c727f9035601089ab13d2279c0d686d312920c54043809d0f120fbc1f889eb0736192c48180d5034e0d541e58837168222d49ff89d881ab01c44b4807b1239033e04b8021014225a44f381ad0da6252418a8087013a1e2417887a30f6227644f593ff11764294067866b1239033e4d5839b010e02743c481ab166a0f341138293045a25e2050c1ad0da625241cf81db13b1025e0d683ef07e210bc0388021014201a404b85850bc6279204bc515035a1b3c37a82d308ae112c13f80ed019d008604b80d5004206b422c844b07ea0fbc0ec82910c9e17cc371859a83b301c403d929481ab00841698087013a025c3a98a9105de4fca04bc09705a9008604b8087013a01c422c83f507de00841f981a301aa076465d8cbd0e8601ec5f341d981aa068c2d08087013a01c422c83ef08a21d443a58753070e07bc54888ed157e3304a6281d902c907be1f7836483b306f4154862c81ab068c038807b012e021c1f793d1035a021c04e807108b2112c1f7801f07e20a4432785f30866019cae886e101a9073e0348222834719940d6417f88b2112c36e86e10c91025e0d683ef07e2025c5a080970c520764043809d0f1227b44b78515131a05fc38286bb148e27bc4c6807106b20cea0bfc1ad07de17ec2cc40a18b8e06b204bc2a507de06b41f88431010e02741518687056201c40fa83ef07e2025c78082c1055a217c80f902b01423a1c0518dd906f2560472840a1810e0fc41f78f01035a01c403380a91bb214441ec4097835a01c40338087013a09340bf862907e202340e7860f03de028404b81a30cc21da43dc41a3810e01c41f783f1114a21e418387e110ca071c9a28f751d5a40540548df8812f021c04e82a30d0e01c40e781d902fe1e241f78c8d00060ab404b886510be440c43c80f1014637a2050c1ad0da609340bf808707de006c228825f0cb6099c14a81a305661cdc6f483d9054e0282159c95b052626c20d1c25f010e027422c83ef00420fcc00d8451003e0fc43dc83d9054e068c26180a1088e37ec120915117b107be04383e30139073e0d6807100ce0a8c043809d0d0e1b4c0bf83ef1e8a3e2c156886510be440c80f81cf07c607ba0e7c3ef07e2021c7bf8071038e40840e78eb685470ac40d686d300e205fc0fa862903b2168404383ef07e23dec7a08f0905463e1c2198697011a195424681ef10be4c1c80f83c120423acc0548dfe856306b403883ef07e20ac40578432849b07d40ec872d049a0a3415282c1012e0aca158c1d90b42021c04e80710d2625bc1588604849b05fc0fa85a1010e027422c83ef08a20b841268c8f1e823d1434386750eee23b413b874d0006151c79f424d85c21cb40bf81f50c5207642d081ad010e02743c483f1063a0a9436987a30f6209340f7808d1e8612341df83bd10c2219486e91030c6618dc14d8613113e220444388b111aa173c3b689f4863b021c04e845907de11447c38cad1f161a1c33a87730cf225bc3d2822d064e28244d642e18e5a05fc0fa81d9035a021c04e807107de)) (q (ReplayFast.packedGroup 6 0x7e00a80a3042a4ec469d8015014634fc236820f042a04d40bb8bc3003e352469c848d10ca440c43087f921ba122c124802f1a8e073e2be8207039d007e00d8463209e007c27784f125be4c0210ac01502ee083c0518d3f042a012c6a194811a2108563ab8d4309ca11b469d813d14c635241718737091a218443890dd0a1e085431b420f82ee4d7c107801529e234f2113c5571a85083e0bb8015014634f402c81bd9ac2298a0bbc1bd02ee155c8398ebc82ef06f483983ed041e06f4113906904a6090c0bb826d04fe3a340e287371846224c7aa804b29e656fa13fc177037a089c8348253041e09b401e94692a560fb48348243009601e4a93842d04fe1394a2192eb0e6e3c9a13fced70b46081c2be85d920ca4a9a107c1bd02ee005469c8d4b1a7e083c8398d42844f05dc3148059037a00547558e871d6e34f411390731d5d099600d846728521224276888519b5089e1f68227009653cc126c5471d61089e3078f551126225432b8e9882ef06f400a81772456011c6a48ec31dda00f41138ee70d2e17247b44227885a549a0bbc17705ae2ffc75a4177a8d200546a481771a7906f600a80a31a72352c0de8d491be234f400a80a31a7e083c6a193b11a7609249a2886121ba19f4953420f87da4d14307886110be43747aa889500964d9469d41bd802a028c12b85572662350a0bbc61d04ae11a401488ab2876351c2bb864d0d1a4cc4a35414184a6027a06fc61d12a5007e00d861708d2413c340848b184206f453485b32b16490c9a48b20802b007c98e801501be31146238227051a0a9c06e8dce81bf007c107931d002a3114623822700a209cc5b993451b9e3acc0bb8ed727624c0475185772a7900561139561044e0054107801f054e037c0a081d584b205842a1414181be118c344828d0232093c9aa81410336069e2a3910e8337006c0d3929d17b1050632a8c3f1876037208cc5571b95037e13f80558aae3aba022c48b014e1a240228085089e2afa00ac20f004a089c00f803308da0fb400a8501054e4adc1268a4d268a4c3c98893732676218442f88630aee075c0ff82090dda407c81590e126c6015406f81d500ee4d34415814103361f041358491023214b438984ea83ab46546e241bf84b20a0a05dca7120ad00561078025044e007c019846d07da0a9c0ea826d268a4c3c98893732676218442f88630d9615e40eb81ff04121bb481590e126c6015406f801504ca02ec03b934d0282066c1358491110502ee1f681be802b00cc9a2886321c20154236885f20564d8c06f901f26761bb443083ed0e6e30ec6e58077269a20ac0a0801504d612cc08c80ba84db155c76d41d5804a00cc23683ed04960934307934526e64cec430885f10c607fc10481db03aa1bb486e901f20564384317936300aa037c13281bf00ee4d344158141002a066c1358491023214b4389817709d506fe6e58f55037d099674f8c2502ee370a126c28d189e314c06e8dd2844b1684a0b420f841e558411342199b9a154c6ea420f841e0094113801f049a086498d8ee68433118c12d82250432155c13242698a8e3732132d231004a11b409a8ed71882372c93a820b0c7a1f2c08094251da905de03b802508da0fb4430885f203e40ac810882b08224d8c9b982690cb209ac0718209103a4af40bb424d841e009400f82651d6a3b9c787824d06650996107822704b611a41328b0924621b6c2cd856d2ab2155c0128ed71d5e2d446e54265803e08662ab8264841f007c1138025267622bc9b9886110be07fc1048841041e0864a47825b07010866344846d203e07f42d082191dee3ad412d84692ab22c3c30b8dc520420a845d2825f0e36121c16187a52b9908667578ed92876096c2348ea8841f11b4457885f20564d8c019886321c2015406f901f10c24cec37683ed041e09cc4568dd118923b647768077204220ac32c826b26de20740bbc2e509ca05da107c46d115e217c80f886110824cec0288219041e09b477b8eb484db09cc23683ed08d21a3c5169263009615dc03c84e5287620746e28659204108667578ed9287611a4a80420f9dee3ada038d15512a20e8c99d85a500664d04457886321c221943e286ed00e209b410787ff00b608642ee42a784e6089a150c033203e40ac877949b08210a4e95d870e844f0a841498e93044e007c1538e87115e15344308e8f21ba13b499884a9232a2ef41219182854f3a4c13fc02508da09fa152c4ed0cdd0a8e465907285430a4c00f8227003600cc1508e9124ea292c3e58e95205630848138e8e85434bec9378e86852b2d845814293a842007a148d1630952058c8ca863b054109fe2c1943a84cb3b6c5258ed6849b470493a4227803e155c012941f1d1906f600d86170916119458c924e803f07bcab0801e81bb00b4239802501b9007e7448205004a30c40288135037a3b0c3e892151d56371c00f848b0aae3af487c802f8036118c742401f848e08140128c2f185a51a4762848d10c2219443190dd0ff2440c8708c2305360a7c7e2805b04ca0c3c006802f03c2203c00f41f58a9a3afa0dec257037907be2ab8ebc83b3218443290dd0ff2440c0e7c637000e0d4414f41bd8aae4cc475e41ad89ca012a0d3c48719c1068e00d80bf0045066e16782d10f8105fe0fb85e521410596906840681c31b84070415382c6) (q (ReplayFast.packedGroup 6 0x10c6208840b062a343c68980b10826446451d84198aae3892209c5571fed1046205958d06290636244818c87ff118c15043f59b7a016472e43f380b23e4a1f8c49f07f10fbe23484631f250fa627683e389160a9a0a0c46701460504a1443e18c1a058c99884a9232a53ec12185ae87b3121c276912f08ce09fc310816308261ce21eac0af01050f3e23383cd89da0a9a1e5c4670793188c13f43c584860a0c17143bfa66246541219540877b02d483943b582722ae21d9d53f00290c3e18786e7078a07121d6c467075713b424481f4874f1a3c18e43a5ab8e1e021cfc5690aaa400a1cac0af28710e3e70082731e150c0e311848704d20c0a1c3c16b27b50e1624382a704d241521c0c5551c410df61fb85830b3210cc51f43798eae07121bbc4870c4a0d96153826906c90dbe80a8267234d0db63b194c886cb13d419dd1a90673511c25691e2866b0164712934f1bb9029e243829706050116234825b014e0114933432b8aaa3faa193c55f00290c76234861d20950c562b28014861f0f04ad64305850a08ea181c487157e410c0fa42f5840a4ee2178c1bd05df02d491542e580f24c0a168c48704d10b3e0b4825f0829006e00d8520857b006c59442bb803628aa07ac01b01e90ae600d893c83e3006c0f840e58036039215ac01b209d0aa600d952e854f006c8b242a180364a7214bc01b0e3909fe00d934684d3006c3134227803640f2101c01b20a107d600d845c8047006c01140a180360954ac286170916413c142922306c6503c19c81d303f21b0c33f84f5014107be9778edc8227006c610409d90ea0fe200ac01d20e6007408991f5003a044c834825304fe155c08980151d1a0b9404e4113803a07bca1c801503de05dc00a81ef0226093c90d82750c464b3c9aa844917b2338433f868903f1069e34594e88227007408981ee82ef093c5794113a5ca155c7578edb16e63b6207bc253010103c62538591288d007600e9561003a02bc00ac015044d007e457857d052d007600e93b101e23a2400f8dc10072007423380b5038a03dc74381131d26153474781772aee3a520bbd341268a3a444308b8321ba15dc12592a68227006c01c928d1d2215347478c2126823a5207bc0f11d12007464a820281e300749d8801d003e02d40bb80f71d36371c0898ec30c8e03c476286232af207d2078c473185a0254a6f8c23091a219442f910310f203c2089c01b251a3b0408982691d89044e74d8245040e007c6e3846704ce045c14d800d0002158c4028ec70ff21d440f28257289903de00e817701ee325431195791946191c089854d1dbe069c77041d98a9a373207bc01f016a00740bb80f7192a0b4408988670c8e3ba477681a7915e15f410381d88227007c05a801d1e9a05da07bc01d003e02d40bb84671b86374c0898dd10c8e4d1443090dd01ee4a9a089c01f016a00740bb846704ae187494a928d0226495c150417782ee007475581a70576006c134c4670c464d1c75f82572aea154c76341a782ee3a6c7558ec5034e007c6e38c2d1d86191c10cc0952595069e64a801c82ef006c00e846702ee069c3119347041f153475841a78036007c00e8177034e083c2338623268e4d3ca45420f841e006c6108eb11d32091412b957527960f9475c804b032a0f0c0ba8ad4841f006c610846d08ce095c94a93cb026e012c455802908da22bca1d885f0aee229c9168ede834f007c00e81771b8a0ad400d8617184211b445580291b9e1a04a1d8577248608620bbc177192a0a9a0bbc01f08da05dc6e98dc5192a191c5268dd0803b069c00e8e89041e1d5c743420f9ac2080e0938e92803b069c00f80b51ac2083c3ab801c8027004c221921081ef15dc2be8b831b9d007615e82b904a604d40b080890892188c01c8473091a4d3442f825f203e40ac1b1823b1056148c1c98335003a07440b485a109620b7c07b867f0de60c020d3c97d04060b3c10782a905ca09a4177801b08e6118c246886121ba0bc444a860d207a069a178c01b08c64a7465142ef8036118c94e948a85cb09a475e801b08e6118c246885f20564a741c984b51da909a600f8dcb0036118c94e82688573007c15c42d18072118c7538c2501560b445c1857705c3091c1ab42a7915e217c80f9015054d0b561348dca85a33a9c9a08ea2859f5684101c01f016a09fc0f7897d013b155c101804b003e3af46e58ed900720b3c4a89343013a05d412f85a125fe3b52167ce9f0492372c231804b170615dc311803908da1234430885f21ba407c31b924b07d23b54160c6870655080e00f82031d123704746855d0dce0accadf42038aae4a3430b801f1d7a372c74f8ed708da00e412b8245040e438c12f820306c607e45ec86770cfe1a0c24390fe83df09fc00f81ef1d12370474680390a8e3a3c2ae86e70566188c1958687269a097c04e85a12b2d0ace30b82b283df07bc154c55705510af675582bba69e3b0a15ccdc5056b4d3c6e842a99d5e4d3c76c41ef84fe07bc2ab82a885671a0c19542b189ea42ea156c02928750aa6757846d08d2095c01488ab1dae514c91642a79d6e4d3c77642a19ba62b4c6e785a3040e2db40348afc84ff5274107c1ef003e51a42ab820e84db0ed4862828a842b452411f41779b8605dc753420f9b963b6c0bbd3b72029007e1398177041e118c00f814120d1) (ReplayFast.packedGroup 6 0x50a458e8243043a011c04f85c90d2e29247b494b31ece22bc103886522062e8210ec03b05ae0446205801f0076344c00a855708b204248458111043a4c746ab421d878e4ee43ab80ab048e0902088c109003e118c20591a50aae422c01d8d13026a005422c8d610222355c525821c8223044453193b91ace292c7b341118aee201c8708859292a155493a8be11b3e18f46cc403b8aae116400e801f02223894457885f205621943e2910310c21fe46ee840b0afa091c98e803b1a4655fc00a411188160444177401f8aae00741438f051bf60b2c1f98459115e217c81588650f8a440c43087f9003a0a1c6fd810908162c6c12384470076007c00a42cb850e155c782840b003a0a1c6fd8cff002a358479f831108b101c61238932807711b41038ba10bb2001c2ee829f05361bb42d282cb0d920c2c16e8397101e206401d84b7081d007e051815510860e641fa8080803b01c400e845d0aae00e4143840b06ee25449a0801f08c64c7c00a816b25aa052c98e92cf1a65007e084859916363e5498e8d77015e50e45228f3f0d16092c21a801e86ef01c400e845d0aae0a1c20583ef263e0054969814b1cfa56043ed90e124ea4b3c6ce4311915e081c4328199a2064ee2038c109050e155c22e801d033201c42058111aafe0c52038c109050e155c22e801d0332118c045840b234a15dc03881550296058405a906902224c74699407182120a1c2ab845d003a0664231840b234a15dc04591f70a8602d4121875700e20444120801d0aae39f48c08ba68223422c088807198ce01c46ab4111848600e423690e304be0444120c8af263a21844328d6721ba1fe488181ce822341040888243007211b46ce8ff7004a414c814862302021f2c0e6816902ea40ac1208fed065210520cccf93195e3c1458d88af12a2091c98a934310c2219407183a3003e098486e87f922061f140e78310803b11742ab82870212102c2348377143a4b94973931f02960074314819d08da102c1f891a5033234cc5258490895f09d49aa8bd90ced12466998e7f183a009431e820b1caa39e21f8cd771cba00940b5820b02010dde234840b06ee0fc222ec55708b30a1c084840b062a3e44231957f263e366ca108f2a88af15f400f8311840e0a7c00385dd06220b2c35c4451a3f20c9a21dc59927050fc604582efa52a0554177428787e20a1c205836506290fc645e83f10aae04247f9934f1e550fc6205828706fb11a41bbd21d06290d960aa8efe850f102c1438314866b15ec1f84287882204241fb840b0866155c19a82871bc20fdc6ab84471b390cd62ab84110212102c7f9833501620df219ac1090aae10447f983f7088e3caa143c0b10b3215fc51f426b88160c5210eca631e5d06669db9580830f0acc16887608213102c18a8109243a11a4abf819927a2102c18a8109243a11a42278449015a0664135815517fe106410e93c68213102c18a91f908160c540aa92950aae061c0848039033236749bd8b8929f21f2c5bd41878aae10440cc8109033a09ac7c98d9d1e5a340c81b87cb20560d948678fec82130664205831502aa0424143936700b2061a143c40b062a0294084819902aa4a540c3cde3290e3492084c199033a09ac205831502aa0cd424580a51a2633fc1f9935d050e32f491a8109030e4f4a19ac55708750666135840b062a05541bb921d020e02b4224844f03321a2455f83a903950666205831506ee48742278449015a0554135846d03324e2410ec107203e40ac5d2882b2042148c9e2816904be168400b803f0082070433f862b01a106662ab840b062a0ddcabf8155033218a41358335196237ec940821d10850dde205831502aa487c1bb444b8a9a35e21bbc55706ee111c0938f04888f4d3ca108d7686ef155c1bb44438a9a35621b2c62508c60d921bbc44308c609ac2238bdf17c215341bb8d98888f09ac32a942118d6319c06e4365890e0d92221c55708160c54689843b9bba5084691431389ee07d2135c40b062a0c4c21d826b243a11a4209426b88760c4c13584111b5d10ee205831502aa487c2ab843b0626102c18a8443243a11a479683f310ce3892221c31304d610446ce443b862609ac205831502aa55f42088cd886270c4c2058431a3f20c52189c40b062a09ac18985571e5e367cabf934f1f290c4e205831502aa487c2ab831287eb090c91b4379815a46fa189c26b06f2102c18a860f0c5211b41f6934510be0c4c218917300b20fd46bb945b25063e3a189d34510be407c80a831286f3102c18a81552afa344c68780b10876150c121860f268a218442f90dd203e18cc39b8443202a0de2221c7571a3510ee69188671aad09ae205831502aa487c135443599ba3e5a218cb731bf509ae208843104d610d42ab92fb1f2910d621a80590aae508478244358aae4d1421a89fb1bf510d69a2885f203e47c4189cb731e0909ae218803308160c540aa846d1a1e344c2a180b1048610d49a29311261e4cec42f856b0d961bb42d4902b26c610ec3ab9421038a3774633872f004a12dc259934d242a1f0c351826b0626207a21dc431086a102c18a81550a86090c9878d0f01621cdc3ab9421038910d620583151a1e02c42ab94211e5d10c62088431086a10ec139805927a110ee205831502aa10ec90f911888774d1442f901f202a106221ac4110825)))) (q (q (ReplayFast.packedGroup 6 0xdce2b29249008a0dcc089805526b62d6c2a68ede849b11a412643738aca0dca126c25d049a552a1b9c04526b649241b9837d8aae3b5a1b9c47311560156022861708d22004924805506e6044c5898dfd0aaa37121b9c629033a01346e2855f1bf50156022861708d22004973935b24920154570959102262c4c27881950aca11cc7598e871d323ac41038245022a479c12f8257231607a456681d121821e7a126c6171002120c19b90870ca20a5c1b984ff092e109433481e880ab4924022856500a901361be804c80ab18a40ce824d00aa0df6241837c849b01341268eae809b185c234880125ce4d6c021940d085212540269126881f155c4558ed686fb10a42ba8a6e80e7155c7d94045a4920df40228ebb00e6044c7354073808a3aec2ad8fa6809b0134848807304420bb426243b3885222fc8ec804d205d0b7e23784731c150ade30b8487056e07d20dec2df04410286142887d220e2f648b44045837a0a34161840b008a0ecc05040459ac2103c0de828d05864b9c0228a2d037a102c0bf440f837a102c948814702fd0dae4158115003a103c76542f1a03a450a0bfc68504ea0944257935517b23384359817f24710b0e235836a82ff53bc0bf82c2837b56341788c9508d2028430b81bd090e07d427a8434837b3254234921d037a00742a2855b1d9510d63408617090e2afc2348af704ae0b4485d922c882b00cc18843a9a762298a1b3c3bd02ba4a5208ac17302290c0e01c84148567386437d8e1e828b02fc0a29278837b06f4177801d037a3854050846919ca1a0490e8ec92b420c7473685870b1a560418187db297e3f320c3c15b0005033685d831c81430acc00e83a906ce3c7431480a1011611a46b0825b082228749188b091d9228b409b86db030e39b42078fcd02d613a406687d8882b530492543a9856600741b392e71e3907061d481c0882311a498f440f8072007495495811cdd0d9e00e836705664a5409b8d612b4205540018e6d1d9256040b583c107eb1f6c3ee884f22ba49c40d742b386ce4a540aa801d0ab615642a28ed305663b2a1b3c62901410d5621b85c0866f4c94187c6bd09fe1aac2cd40a1803a028470d80a12b1a00746e4855b1c290c1697081f4814302840de8273003a3f7c79184cb1a263b3c9af8d93041a1d5c05583c1236e49d208fc11f0005029e18280a71b210ad658f8b3706aa2a5208fc30f18a23a2a053c305040e3552050c01d014209cc70d8243003a185c34282b501d2118485f92311612162c282854325ce029c70c8e151a42372451681371c2e49d46dd84e30f9a05b4066c7e7019a047a15ac01d25ce38646fc857f0569028600e833701420d9c70d40a184860074050854302c202ac1228f22866f007419b8e1b066e00741b3cddb1ac209140014337803a132c050c24308160282182c20504163c8215ac01d1c3237e469080330416009c7ab8332814311a415a861709160a141b38a6304020c140508337003207e435586a709fe1fec29a867e87e7407c5d2882b08a62b6a1f8c4a920de468c9ac43138c360c4a1e3c49709850efe06388168767119430b868504ea0944931940f161255d436d81f903a609d49aa80a727650e8e1dc901087331124670406f8d120a3438c821b29ea01ba1cbd08f0f7d0e3e3118bf8859f00e480f902b01260b3c41543778e82147a188c87b206d0b7628f84a127490b2e1f98e2485170104145428783f212ba04fc0a5013d09ae063815e84c7468413d4241a77a378a10ecb3f1bc504c60b3955082131274063935681c719443a9869a81ab121c15386230429033619693548187056ca7f40bb88c60294098809e809f44ec8d58b57017e13cc998816320e6119c8c780c3036a034406691c323aa008c175804e803b042400e840b0765007610e80e3003a461489d80bb04820354130c54d1bbd0356071821d017609042a680d484831c6400e91852662090c0b18467235a56541ec872d261e3c3206ac0bb01c600748c2821d02123c1c6388c6f077e037205dc0e30e32007489d9185043a104405d8b731bca15341ec80d481770874084802701750876135810901c6104400e9185043a3c2caca8240843b00740718411230a0874120c54d1e690876013913b230a378c13d849d14e22e22093c16320e6044623392e88213102c18a80e3003a463c8c281091aa25654221410981c610440938d5c81c75084236840b003a104408480e3062a4cc4121918f2276349468e84a9232a12342bb886121ba18dc396938c81c709ac00e8109022200e49a6826708da123442f901f105605a481583930962463c12085230dda038c43287c5220621843fc90dd04c2098c99882430a9a08740e78456848356548bc8d7c843b4cc4121816317c6368c6bc8da717ca00bc2549195230654ea088c109082200742058315231e35ecaca803a821311b49d1801d08160c548c7934f082241cc6f884671a4a219c6d7862304fe00ee2a68da4803f058cac8907322c612a48ca829100ce1b4406c401d82120a1c00e801f08ba00ec08880af04e647d46fd4111803e09cc084801f050e007422e803b263a348a01dc03b015e47d4057943904e64b9c146838f1bd2093c2cc8317008f092c50c403b8076102c231931f064d00ee139931d1a39007e205801f0076344c00a84630aae116408481110146) (ReplayFast.packedGroup 6 0x385c82b883f203e054c1b540c79e3e3e1402c8fd909fa031c16ec7d11b1d031e7e68f8507d602b40638e171fb611fc78f826700ee287c8df82770492321c9eb8a1b113a515c1168307028e28a414e834513fd031e70b8f851e3e4d6c7e680ad048e188c8df82770e6e3ea424f905708ea20fc4228445174a41642878449026e4a6204fc0611e3e3f7404f8397227605748c78e170a86363c0168243018e3f6c1028116818f33ac674802f82ba03c422f8625005e031c16e88a2872f3f6478f8ecb1e9a363c1238025040a4ec413b83c1053e201c870913923963ea204fc0611fba13f478f8fd92afe363c06182770492081404f8fdb0fd2344c70b409f9fb23f34abf8d8f004a3c7c10280c304ee1cdc04f8e17005a0e5c21392411f521f343e584790c4621c481583f31cde515c09e83bfa5b2143a1cbcfcd018609dc6758ce9201e2d642c48397026e04f499792731cdd0e5e7ec8fcd1e3e55fc6c780c304ee1cdc807862316b212742c88589013e385c6758ce902aa4cbc3b983971f5216dc2418674872f0094102925b24822b0422987cd14a628f443894570a1d027e231809e8283118c05a958880c33c7c7ec8fd700c205047c280591c2e1d546c7918f1f0a3f647eb857b1e3e3b2c27d827704920f042cc8207172a2dc42ff8b468283018478f8fd91fae05047ed93b104ee09241df8ecb07820e5c10387e51fae15f478f8207049243743fc8637000e0d640b191af04462a721dfd13b231e385c42e8d8e8283018478f8fdd276205041df83979fb23f5c2be820704ee092476583c1053e201486e87f90c6e001c1a5835902c646540a98aaf15723c6c84b41419e3e3f5c1038fd904ee092422f848b22b60504765822307822bfc1a48b25046224ac92982a6855f120c06382a680c33c7c7ec8fcd072e01847c283eb00b2385c03b847f09f609dc64393d711261384a2b901f265605a497b40618caa3c7c7ec8fd7055e01848428463211a081c2be8b4704464024ac18bb50b463ea2157cfcd1e3e3f647eb846300c209dc39b824916ea081c5a68223243a3b2c15783c1173501862318fd90c1e19547e68f1f1fae091c103857d254e226c129936520d225b44b58aff16e2515c40d822300d20184963886c829f4bdc3f0814e872f3f6478f8fd7072e1cb41fc8f8509ee09dc124802916290fe61cb8fdb1f9a3c7c7ec8fd70eae421413b908d040e15f45a394af0446224c1fc902b08c6511c8078e172b064fe40358fa9176e535454043f988c6122ca148297104e4224a2343979f9a3c7c7ec8fd71fba0fe428282770e6e09245ba82070afa2d345dc82232afe0abc1cb4505818613f6765855b1f990fe67e683f91e3d13ee27b8f1e87f33f647eb8f850af6127c1fc8847113652bc00184f79fb23f5c7c2857b09e31664123825316e113ae11180a7169d139e952877f0e4a07d2271c01d1aa5137600e8f0089ab369c717940b1ff9132e6be8e0328163e8225fc4bf0f3a1e545dd44bf973a1e445cc44bd9452293c1a58a22856f140415b44b388a656c2236c28d05c5035615080d4855f0abc2ff439f873e519a037c42d00dd038637b80e0842b116c10a42df88da0b7a1f7c46707dd031627a80c48963119492644af80ee2c3224ad45f22d5124622f8ac488bb00a48224459808a565a22bc04524d110d63c48cdc8807109c20143b388024f520a7c077029d0ea67878de6818b031425e4367802a3aea1a9c54d1e0d0d3608a950b1b910d1e1a38dfd1d6205ac72f4347822a37140b68db6861f37d4adf4291946e28a41a38a4e83df296446c8aba82ff1bdca314133817e447c099411395822a941a98ab280ab3fc40f740459ac20114531825702f201540bf40cda9d60a4202ac04500aa03341b383a900a9033614682c3022501566b080cd00a9027624f809c819b2bdc06640559ac201541d94287805a11f492090ed012501566b0828d058611a4241825b16120a5c918925d050e0d3402a830e822711a492e84830226185c342825b16122afcaba924d0b7a56c2066c0cd08690e0e3ac86c2856f157ca35428788d2185c24381f505a21a1412d8abf056d05fe1a6817f04b61a14143913c869b096c1b9434994262bfc58b807b153a0d241a2834d16162c945a68319070510d6234925d0906185c2db8435164200645ec9562819b11a492e84fb09fa120c30b8681157e0332221c5630dcd0ece531804505dd05e623490fb02f2021215bc2b7076510d624185b716421094392853087671934856947286e7052c87d43058abe3442128c00d1f8909361028a1283b3088c30a405588c2185c3428abf19c209449aa9263060a2f62022c2d7192a0112026d35b0765011602a804526b649240ec804d25ce093470a8fcf1e3a081cad084351cda05ac6b08003048a0dca21ac1372a9618421b9d3f5024620fc0068011203e406c9f4424d8ab60762026c1d900aa0114aaa804d0ab63e0a0ecc055008a4d6c0219249187230d476481d908d24b9c745922b2b42093412b82b70ab23b4a126c61708d220047668ead0afe37247658195049a0cdc08a80030c222a24122807b15ad07669248c35009a011202ac04526b64924973805506e6110cac8811303b210d42aa8e2a886b10d40ccc02923fa081c2aa8847033209da223c5571c45110e92483730aca046221ac5551bbd)) (q (ReplayFast.packedGroup 6 0xa0c1ba802f1e36015403080a704460ca4231822f030e2bfc01080c300060d24119822d04622ccc0958401247a0524275833f0a562b42141cfe31b2238643f482af1fc108be030802f0446029c02a818708c60ca41aa80c300060a441418223014e2bfc1ba8b331e360ddc11782dd0692188c1168231025508be0529173090a2ec427f822f03e90a460018d8d05220dd21d9d08d16990d560c38fcf0186000c141c737169a4234a2386dd05050ca60178061014e0d52148d08d0e6e2d32141ca5306910186abf8055804200bc02a8061050610542549073288e02d402484851d9a350410682231676091c57f807b045210945a191dd099e2d2a141c5510041018621b8b59280e2e8c2a8806080ab118c017941300a90136231940d285e01341d94167ab8e1fba02ac02f00420a0ca03840d23ee41a402a8a430a2e059c97980030a52149c5038a5106520ee425e873b0521103614194070aa23b341b384b51746100403483758afa4e52141c28320e60152141d4470aee118c051840d0506025c22a807b06ea0d9c6e48303219e012c42684f321ba50c21bacb5900ce01a41ba944688ab4f2c1a6819515b10dd61038aff00f6140c06c8b2506ea106e18c83608507151414144158a8a3b22206cecd1f562e2c70c43778d5656da19ed33f08190a0e7d38ec917163852030c4b506cd00be010828308c600bc213900f16b20184229833d02ba456c25085430486105420d82050fd233dc67a83771fd1106e5fe8e1f17f60dda20acd9717b62f5c1bbc40306ee46a219ec33d1a26151416e433d8a8a363216ecfd312b23852030c427201e16445ac846305ba128403080b525e606541a68a0280c351c42428ca70806018216ec42716b2114c20d85451faa33947e98247040a0b743f48e14805f0a0c010845509f60cf40ae85430486456c10284151f62330c6628e070fd200bc7d7433d882a15147d34133867a04ca27dcd9717b636045eb84b50a8a36348ad8d21007200bc6ca90150fb6213c59844558506008422a80f10836465425481630b1208a420a95571f6233148378bbd24be4e9226ac41506cd115620d854508a907c60f8821e88ab3e9c9238ec8883715446a04187848609240c3854287e703e492a4283aafe00847a680558a8a015204bc24304920a0c001406199ae07d202ac5511d910086030805500423cd4799809701da0424783424d85c620ca084c47308a9025e030802100aa3ccc04b8d5907e652a48ad940b1bbd025eabf801d1e2a4b24187402180aa018427d8021012e3fec7cd85091b49025e01084fb00aa018412682070a15008627d806102120154010900108c63fec6d2801d1f7e141c0528e2d1476155c7ff82af1fd9008603084fb0212015411180210a0e081c0528b33086e2ccc23180c304ee09241a48aff046608b4118812b012e1352095c483100219ec33c8329083604ac01140218446368c01080251426029490a8e2a89f7018408480550a2214547fd8f9b00b213ea28ac0ad0b3201cc522857d1f311446abf810980c20424286c5651dc1142602c8027126a38b227dcb5b1c590426030810909f61422285c59904461a52284d34f1d6109369a78f988213018402a824d0211141e1118b0687f3403c5ac956b0ada45b2126c3f908c615946a282230a0e02d41264507802a12146a2820d0446091c57f825304ee0d2427ec233045a52c40fa43f988c61594a0980148213018402a85651dbd01ce2c194b480ab01840398f350dce015400e8f150212377c1fc8f0709fa2dcc79b44fd87f23c1c00e8f1518e61c649ad8d590aae3ca40aa802d20ae160c41f8bb3203e03e4877951d04be458430f82aa87f3007478a842708c6101c2bb840508a63cdc0d9d3450c1e218486e81552b2618c2084c08b014a121402480ed23ee2ec4461883d0136118c21381b3080e55ac91f827d0bc101ce1fc807300aa018427e90011f360164716918f1b4a4dec9e18b8902123ffa27ec06107f201cc02a913b231e13f49a78dfd1af200b49a6936b04be46d47ce45058a3e12843a091a887f3018400e807300aa472c8ad918f199e3f0c6688d851c1600b49b5802f1f8101ce030807307f113de056944087f3155c7f6407380e6015403083f909ed13f600e8d850fa23de227bc5571f1e1f446cc43f9815a031c00e83f880e701540308d1300e6109c807857716b2114c2ab8cfd1c420b847f74453884e16dc24193770ce501ce00e807280ab018402a83f38aca3a3a02ac06100aa0fcc22984f7077a38b49ad84731c5a3ffc1338ee1276209dc03883c127b605ac0a98e8289ef114c1f9805500c213ec6e683bd188610ac9ad84f71dc60d5c2bb900f0b063ac227dc56500c113de1218249050609da229c3f300aa01841de801d1f7e3d341fcd34f1ef10866123821887e754b4030439784ce21ca02ac06100b201541b5813501e20c54a388485084e100c5ac93590942335a02ac05900c201541b5c5651d610d1621580a3116d01560308135062a015416ec463090a109c5ac900f009210842da86e901c20a5c24985bb042e178426287bf0eae0c82063c42b1481027e66b935880c33f64030809f1f0a031c1a28f1f231e0b721a2c0c71f0a0a8c0638f851e3e016470b8ecb1fb20d147ed82672596227418393b1279a09da1a2d35b1f0a031c02c8fd91f52) (q (ReplayFast.packedGroup 6 0x3e0c001873700e6031c7c380ad20fe041c0aa80cb010210bc021809b239a396c184813d275a15f45634183815a0c6c0c191bf03ee3f420c1c0ad237e0c6c001873507861e243b1818300e61a649ad80ad020e055406593c50c0217f400b803f22ea49e406890c706322e4c53984d7173d0c6e056831b1faa3f9c12391bf1066000a18dc18300e602b4047810702aa4f1400b8041007e034c0e1c6a5222e072a0dbc58308b9060e05691bf000609140c18fd11f9e160c0148207162a47ac7ac833308ba0d641a58445002220fc16d901b020e0484a818e6c830702b48df80730d2e188c063808f20fe041c0aa80cb08921134217804302fe06dc3bb95090a76072c0c1841707b64e6c22c41b78006091400188332971031e34e80450d3501ce92480728143405424f8e9c80e755fc0e180a117fe01cc0db918f083211cc2ab840c80e7070c0db80730143463c05691bf0f1210d40504073a31e02b403980c7237e00743c487630772293c3998f4a836f02b48df81b71e46070c8c78f1d0e620ca20dbc31b015a41fc2268107231e070c8df81551fa21e24001876307861cd45648b9b027a06dc7394329815a1e2405041b7aa0606dc51e431b815a46fc05681c3231e1e241b6800283ef000c3998249298d070eabf81c303ee0c6c056918f0652010c83f918102aa45c4234842b07de3e5c73189ff027a46fc6b843ef8aae01cc7fc43b9ab56293a194c01d0aae3eea191c01d1c1107de056922b0636070c8c78fd51fce02b48c081551cee46fc00187632b5604f450041c3aafe02b48df831b015a41fc083918102aa4f640658449089a113c89881cb03861dec1ed8183060220ec8c68fcb03e607dc21784250a72541494290970f6a1a9c32942e58e6e0fb427282e50fc6213443783be813b1cdc272809c859f11e4167431ba4920082188c01d1f71061601e80a9085651c40c242e188e6541a0a2cddb02ea394a010c021005e05142a68f228137010c0839503017e45c48e6831b2b86026a0a2c055005e00842a681448443137478141458aa23a2a02ac021005e1b9c2a68054825710ac065c0ad02aa041c88840558256343c02a8253028a35540528ddb005a04ac0e2846318ca0b0c12585451e3a05741108f1105c203c42138403201e147c2c4874101950b866aa8f210446029c2be90530f9a17045a390dd08020c8a110c3032b3e394a0afc025020104ae0a28d551e0601646ed815f0a8a3c748398f03028a355401385451e3a119c02c8ddb02aa08846aa8f0300b2376c01685451e3a13c482b82af107e04ac80f924b1ca5088678883b906063c740278e5282bf00b4aa1901f24962ad20a2d18f0a8a3c7204dc42b0441025e37a8422805f026c9d8802f0136025c0a28f89206a3e9400e8f7d20e60294700918f1af614041f782af06523e8a0a2c2e1004200bc04b814505c2057a0dccdf712ae3dfa0afc09b0372025c01780211f1a44ec6fc8d7502be396c901838c82bf119c279815f000609246ba8df9005a08143f48f8b055e0c42220d471195106e6170802f012e008425e81458aa23ab204bc2e1012d04ae2798f71235606e40da923f0e060512048c1150121025e01080970256008402c80971c36026c8c78d93088239cc1c687db21c2386c9be8d928883016404b809b0042386c8c78d93004e11f4102949f0201025e04d844105460084017809b0882025c02c85511b910d361818366812f058c04b84fb00b20d3427f8195294a11f45458505078204e49ed82670b0639d42818aee8a0b11f403b83eb0096160c27495b915de3b44281d35b0b3113fe2a884f689f701640a9430d8c1e0c3227bcf3106cd110625e84410fa2365a220c4bd00b2110404d84bd0042057423387d108fa01dc1f582471e6236041578d950c1e4ce424e830c89e310e41118599014e160c59744bda31e026a22ac0ad22e1026e04d802108aa15347e8440d803a3edc45584f71fe50ee624f9227219d026e010854d01350a1e2b28eb68393120c64940a18ec6293a04dc287081a00bc2788d751f0600841dc84bd22e6396c03c80a51f1a32ac65680a11f1607247ba84851762230c024809b04fa060491a91170e0648fa050c0a522e646fc0504287881a00bc2788021077237e46ba8247040a1fa47c58623004a13ec8b0825f050d13ee6ba8df9005a0c461888f748773088c2cc83b889e3115420687d11b1911063e88d20881b00bc010840d088112f67c1854b1d5911062a28f82881b00bc01084bd08aa016470a847d09f63b240b982470b061104278935b1fa6103486f942688833b2400183c11c2a4f6c1338fd326b616645778441172913ee0568043298601ca25ec0590042115470a8f311f4d11562a28020882b160c51f440da5963f4a1dcc3751f0d0d562ab8fb6865300b41028071022d073e12481ce8647511c8c1851c85c31534010402f8042153401742dd97ba0b846cf4291848e1fa2141c57d1c4508be689952c830f081c2be95b4829315f4a0c905280c3575c191402f805e0084030812b8aa23b3a030d57f005e3f9c0108d93040a00940308fad282a214c3ea92411a26386a030cd9300aa090c2318cf119e601840ae915b1c3604ac7ef84270806403c2828b58825721741578fe480c315147e8405582aa150a017c02f00c2029c11180550652118c0c3822f22b6) (ReplayFast.packedGroup 6 0x50dc78242419e1a0d4c9a2886102c64adc86e846718461cb48d6423d824a155c0db8f05047a3254785423d9e1a3764012847108ce15949a287c31d0e218442f80f902ba4cc486e901f0486452c61181690e5a1d9c8d686c0836f09040db8329047a44ec18a423da762011419982c30037085ca3880492276122c231907302c612a48ca959f003608a41bb83d3050a1fec361833f0dc608f2199c217008a51c416184ed075a468430f944725822ef2194c125036e155c12080bb0533159474641b78482049414c81b685c31a5c01087891622139c1f284be8533007414c8f1918c203342248f16853344ec161848528e20b8414c8203ab22187412b8333040642fc60f821485c344ec22482618aca3a520dbc241024a155c79782611e56344c0db80fb1d19098600e8f1308c60b0c213858f201e2d64ab586e91a2616242ef80e11d1a09842b4802084c30074789848504d1027e213848508be101c20285910942027a120c12508ba090417086232af20982170c2410caa00741708c5f18b60372170c24105860f3c32a940b06510906170824105c211246f242e1803a0b8478c8449277a3c5a170c4912396088c17093bd0d2e3cec01086fb04161e245888b4a85c31124170409f884e15d4201809e89230b0c24084bd074a4ef411182c318fe1a5c79d820b1426124405a44bd890213b4090910b09190f8643090dd07c11246248827a843b1204199821c88bb04942ab8ddd003a3c4c231940b1e5611740398f6a88bb00747898427201e16245ac8c6d058608821e7c45f0ce6109c37b84052342114a174c483079d049617481250aae55846bb4445803a35ca20bc5651a790c6e00e8d8685d3155c0928825101609d62b28d42824b155c092845d08c64c7c18a41258aae0c6c0929561271e105c6fd41258586202c022806108c6120c12782752436188c09282a726aa074c115872903aa4cbc19c879f0b2e0ba43718b2c863709cc2ab831b088a1176ab081bc888b55842224449a32a4cc42bb82432a691116a2c8323003a3ee4231801d268a217c98f901f002a4b5c969814b1ccd0c6e2ab831b2ac237ec7ca8473268a217c80f914b049e05a42218eaf0aaa4b5c7c7932d1cb9110e05891c48637558418d8463263e54b218dc2c30636375c405856507de372a18dc427201e1624240857516b2118c18d44358dc6165a20bd4bd2b911036a058ff2810f536c04343efa8163b5a1edc5651db10ee68978490874b12042138575084e117c24084910809025e37b809686f31534286436d822a50221a5d405046a068a11ec623047a09bc03d94ce867b09a48d44333a52a095c30e82b9217e4132071c4610c3a0954a988c891bda038a194cc7918ea037218dc269265d0b866408c8501b9087612b821c824311cc090419b849e066c9aa42798abe352a126c61d2a190886252833a843b187485f8463090249ac13484f5042a00640e9817f0d85084e2528d2e83fb118c14b8815211a511a030c1fd0906109c2ba806083fb1a2424384270ce616dc2ba84c10976575c33a906d0efa084c8d4860680c31a24213827900c1072e10592088387109c807858916b2118c339845305a20382092c24f26aa4b4c09282a6836f3bd49a24147828e487a0c2d40b1f3d060e23482550c3a0c743288753018d05f696590df25ed059e2c1859902ce2a2403d8a0482cf16642c18ad682570f943b18abc824700f41d2816700d9034e6438267113a0c1c0e340cb8e6e02b62c18c972976211c222947e81531e2404ec6870041026e103857d290901d612f85a108b101ce2408268808312a49c6403faafe005e0208045007e01cc00b808f030a02a45d8884302fa07cc945919e8083005c01f8073011e06148e3403f80ea01cc020803f085602b40ad939d010617ac224926c808301d4095803f807e034c110403fa49202b48df8075013601cc34c918f015a023c083815501964f143008041007e070c8ba409b81a601cc03a8687088602b491580ad237e034c0e28f23231e093478e407581a601d4781918f0aae3c1203ad24906f2463c03a80d3038a026c9fa907710c61234239821d049a377204dc1c51e7609347954075815a48ac0698f21015a0de40e2918f1e3a3c8c2bd907f00ea026c729813d013904862388de4821b11bc1704105840e0cf2069d18f01a64a0c09081051f1e15340c14105815a48ac039812101a64a0c01e80ad0306023c8838697278a151c0868105266a32d44254121a822034e056922b0242034c88281828243005c02180ad2986005c0c180d3008602b48df85571c460b2c6f78247040e4fd40919491036e531c41f8011039a11141ac834b2036068c0908dbc81a7060c00b8473091a219488180ad0086041c0aa91cd010207f4121829f0776072a00bc07500e602b40838155278a005c06980d1015a055408391bf23aa0c640e541bd803a3dda03ac0ad020e055421793710196486403a804103790c2600e8f7882fb02a44618181007a12140be808f030a2ec4a389283020e210c0f995a906124e8421243098c3a2c8c2e286a90d6e1af455681f502ae19148c541f79c4e4c5c7114183815a48ac039818303ee02b48df8155020e02b49e2801701a6418c943946f1f123e0c00180cb0a8a422439b85fd1f0a460472d813d1586297426b8aca83ef060c05691bf1f12))))) (q (q (q (ReplayFast.packedGroup 6 0x36c0df80c901ba036c00e82ad266e347a156c2a30192037406d82ad271e348c06480dd0546036c156938f03ae157c68b42ada66e349a064c0c91df603249a7818d01920a3415688cb20e60a3402c84188597119c15342ad81924d3c0c680c9051a01641fb855705960c14716815d08de123443190e110c21fe40139361093a0ab2182c18d07ee032414682a30aae0b2c02c8e3719e20f62151c31d269e0634182831d051a0164692832b060a06341518d3716ae0c9a151c305031a0c7414680591a4a099c1518da527824a22151c327031a0c7414682a3064e0c140c6831d051a0164692827b06571274194c47126d600049b04327831a0c1466c431d96e60c7406d81bf01b90c760c6830503ae1c8a182c0c9051a063418288cb269e4d14430828d27860fdc9cf907305950c16013847126c24d1443190e110c24f0c9a787f9051a0fdc9cf82cb02ba127401382ad855a4cc217ac09518450bbe67f8326831b32540c6425da8e209742348481062601140c182b914ca13d485d82bda4760e820c6d58d031a0aee2ab8274856f15946a5418d992a0634064958d1ac2007402282b7064e3ee215bd34510ca440c00a8327003a0bd47a542b18c3a1fc2156c2430549063664a818c851f1214a3884650c3a095c14742a5840a3f141f9805a851f115c32894d109610636147818d0192090c1468178851f3584064818d0aae33fc12282558aca3a7a0c6c18d019207a614682ee831b06340228cff0aae0ba20c6c18d019211c45808577051a18a40ce81838c3a0954242947108d2060c15c831d0ca253441c4871f092e0e0a0c6c0c9268a21948818671090a43c412b82b9025207a208dc25f20b5002e9a2886321c2219488188610ff21f9c2388049040a4ee47e2829f20b60034005825f03c20634878834f0686046c02541ff8aae4aaa06dc0dd2ac2036a0f6c4730559077686e81ec83a714643a682bc81b7075c06e80c9024a036c0e9801d1b060a3c9c781ff1ace01140ee8d9c851f367c1398d67145a1c5c6ce41d381b6075c06e81d304e607fa0e9c0c901ba075c0e98209834e0ada0ffc0bf02964b4c226932b1ee22d9a0e9c1250192075c06d855f1a9656845b98d4881b703240eb80db01bf0c146a185551b31036e06481d701ba049406d872301be069c2ab8b731b3d036e06e81d70192049416180db01bf0adc6a185691b41036e00e8469049e0fdc3489525049a037c36d81d30b36155c5f080db1b0507b612581ec83bb069c6d081218e6604820ebd1f901b9048612594c681bb03748398121024a232c64a80dc8243037483980c9014a04941778d5d28da032400e8d5301ba119c5e482c309da09ec24084a309560af206ed17d019304941fb80c903fe03740ee82090dce075c2a98f3481bb032409281ff02420a8c06e412181ba0b0c1ec80dd019204940ff8059004e04849b0849d04f5082606e80c9024a07fc02c83bd0f12032409281ff00b2037401383f70586057414781dd00424d842468b01093a217c2bb8b5726ae147480f874d054a41bc10480a90be1082610494d10d2d0a965fa8c73071a304a147c15d08ce0b0c13d8a21235a06dc3a6820909da119c240912f09460af2120c487097616dc8094209803a3c5c5b98f1883ff325406e40cf82964eec040844d019d037606485570532155c0648c6b18ce0494ac680591e5a37745b980dc83ef1ddc343867483bb11cc23780ec83b70fdc2cc8439082903261279331019106de233815d235a09ec2768487225e0aec1208830819309cc2ab80c9024a06dc8fc8dcb070247e46e58569034e38a20dbc045036e0f6c0db8473004e2f140ed84730b06415c5d9883f203e539a0edc015297a3b5a0dbc473003a0114058931f02aa076c82b8fb7178e3fcc894825f036d076e23980271082465a064c5570191036e24081de8193032409280db1c4e38840ed85551b95076e0588b7325ca389206dc0c9024a47e406d83ef178e0caa06dc125019247e40ed823d16e6036a0edcedb0aaa3fba064c12523f203240ed82a503ee00740ee8bc71f690776240825b08d20fdc5e38ed70c3a0ae47a38e7b02d615a43778ff51ac203e4a92828f0429076e11e81d78b062c02064d1f9065208f40eb8dcb1c4a1a3c2468b0110c6438412d80fb00b607740ed8a1d16ba032453541df88d20c4c18e82b10571075e11e80db805a01dc01383eb26c21234580890b03be217c2bb820903fe075c80f87c1091e036c1d38d0106623b62194d1f916e60ba62b28eda854b1034712423d88e611c471341e788724a7a0dbc02d004e20bc04984db0b4e1f62092c125036e138c092823d036e35440f38d5f008a155c6ab82c30c464ec41d6801a847b04940db823d1aba138c0db81250aae355c6a881e705862f242428202847b04940db823c83cf06dc09285571aae354400e8d531a3211cc16182a5008a0f3c6ae8d5b078a15f4246886110be43743fc901f0c6e188c9d8943d2af207146968d592496229c006800106b2079a152c125036e35442ab8d57054a4ef46ae42a5824a06dc6af823d8aae355c2248d50836f06dc09284dd047a155c78282e906a50906233827f0c3e120c0ae827b235a0aac15d84bb054908f60db812509ba04940db85571e0a0904785823d036e04942ab8f0506523c1c89d85551d0d0ca609281b70aae) (ReplayFast.packedGroup 6 0x1e2458886be8237037c00580090192049401d8629051a1a5c06d9595016904360648125001208149da8e3281bf043401d862900120324092828d0d2e037a086c00b0076112401d862900120fe40648125051a1a5c06d82050446002c8ad8185048e0dd457f840100f604340108789073d043623384ed25860eb2005c00b00120324092803b0aae08549a2886110be437480f91f105064b8a005c03b0c5200240648125051a1a5c00580df8872021e14681d88017344ca96803b0c5200240648125040a0a341118d130d2e155c174860f268a218486e8247004a002c80b8aff04a63d8a007c6730b560f3a004c00f0012037c2a680c9024a081401292151bf9003e00480df001e0b7c043848d0cfa0324092803b004a0814123886110c61fe487080ff84a20792043c08701be05e2043c009001e00ec1108449001e00240c1400f884e2d6406f8453084e002406f854d201e15dc08680c9024a00ec246886110c6437487092e326fa38ba004c0df001e002489d80c90aca083a004c0df02f20022007c009042e079a004c0df019200740da8181010e44ec01d81b50192037c884811b0c1e021c2808125091a2184432885f10c643743fc910321c2091c01282051f8a54d43198565053e016c0068009001e160475880ff03c206ec2a98351028506d6043801d013e06ce8ad81be810f06cc06f80c9003a021c0c0c54d1ef1021e064801d0366110406f91090076046c0da80a511862ec4043818104fa12642d584c521ee124c0dcc1552a8906d606f952c82370324092803b04060294123820502362ec20d9c22f01bf06d40d980df09da06e4240846703ea1834311812702ba46b439680c9024a00ec1238025040a18cc90a889b29b2380a0dac1b916d206cc06f84ed0902119c0da82a7040506d60da800127620324092803b16d211b406481250016159474c41b588e2032409291ff091906ce0dc91cb01bd027e653809e81bf037c0dc80c9024a06cc0478025040a48540649104811f16dc0648125051a070c21382d905a60b9c17986ad011e04d410f93d902aa034430481b50fe61c220d9c0df03660324092803b0426091c10287e92209084e06491008367037c0dc8463084e101c10985770076155c0d98215819204949d48e26842706e42138463080e1624240840501be0324092828d016a04d403981e981c210742ef8a4081bf07a406f81b88407032414341e983722da409a94710902118c213840704260cf20dcc20303d20324092801d0076085412381b8842b085410181e900761124110c0c9024a00749d48e10842b080c0f4818383060324092801d0aae28ec7044183803a060a101c01d040644ec0df42038192007410185571eed080e689831483d30f2c0f485570192049400e93a91c1107a6a558314837f15941b3417981920494146803b0c52038e87e809d21fd00ee01d80e306360074071803b019235cc5ea8179019a360a0bcc0c9024a0a3412b817900760bba071c0c9024a007401d80e31efa07a400e81bf1f8e188cabc854d1f7d06fe00e8a3b0aca06fc70741e9803a00ec071835483cf02ec18a40e3992a038a0dfd15b0029038e00e803b008a038c0c1c5571f71038e01d80c9024a06fc102922b014a1f2400a40ab814a4c8201dc183015600ec0f380c9024a038c0c180ab1af6067414683a51b56088c103820283cf02ac0c18cd8837f03240f48124831b11cc69340e38156038c0648d7b031a456c2b28d48831b02ac0718cd8830b159477440ab830a118c0c681bf03060324092819d051a081411181e72762080c9bf80ab051a01c49be87d322060a7c1e18379005e1a5c104c2af018d080e23180c9024a0a3424084ed054e1a5c50980b5077209ea0f3c0c9024a060c0df8205276a10620c2c1bf030603247008185031b06348e5818d08c6109c80781bf03060324092819d03ce070c0648125051a104c909824312ae4dfa0f3c5910b12109c202819d090201cc2ba80e1070a20d420e41bf890a060c0648125033a0a340df818d1a26118c0f393b11bae006c17041e7819204940c181bf031a118c1468d1304461d5c102807106f201240ce828d00e6079c57f869729020a143fd833f06c5079e03980ab00921214a38824303ae0d2434b80c70c46520488382850ff60a9ca82952300f63d4495d853309ea2a64361870109a62a7a0ebc48509f906fe0c1818d1a26109c8078463009251c40ce84050d6208840398378831b03249e8818381920494146825702f2038e12b8045019204940ce828d28e2121453282b901c60a3c101903b0579038e67f819d01920494146818d030654b42429471008a038c10e4183831a0324092828d037e075c24282b926ca0cdc0c141d784ae0dcc24282b904ae01140f38214837f11a412b861d008a0324092828d074201cc7a3825d1646462a0c6c18d19fe54b20c6c58f01bf03245b4912281bb1a5c06dc28d040a508a064c0db01ba0ab4064818d16b636aa06dd34f01b5037606d934f01920a8c0c68daf01b60a3406e8da50152154c6d840dd819206341518daf17d60f6406f40db81b603740df80df8192037c0eb827481bf0c149a780c903ae037c13c80dd03ae0324104427983ae0324151827883ef121c0fb41d7860a4d3c0eb4305831a032466c42ad855a0634064828d00b24d3c69242ad81ba)) (q (ReplayFast.packedGroup 6 0xec0de409f810e155c04f40ab86ca002204fc03b0b3200240578b1b049e286412594391e7d0256083815503120702043c4ed010e121c1654087812a01d40438261269e00ec1434087a7622dcc0048087062a12041a2842b24da168404f8565015502ee1338397114a0c1c3f0829d034a4bda055c03b1b8a099ca6e409f8076159474340878012021c132846d0aca00ec1d48c2706ae3712043c03b038a54dc78440759e7a002202dc009007e0a6201dc5650012016c01f801500760024241911d0b7a4d6c214804508c6059201dc03b00ea021c0044095a31e002201dc03b0012117c967408f88be504a03ac009259200ee01d800900ea09cc043c03f062901d601d8087062200ec043832300ea021c047803b002a00747a5945900b63c4c1e08095012f0f04133824527b605ac12b83731ccd025600e8f4b00b63c4c1338fb704924c1a047c08700760c8c1888d610076021c00e8fb7011e3c4c231801d198e00241238095254e15dc5c187ea811f00240579538810f00ec2af801500eb55fc004405ba5a2002201dc05b2a5a002401d805b801210a40218454807704d4005c4290086120420f84bb223a025c231900f16b215b437082690d8500260648009001611140648009001600ec03a846700b6021c6bc8553055e35fa02dc0c900b6049414683bd00e9021e03a84670e8a00ea02dc03b00b6032400580091a7a021c047403b81920024005803b0895023e2aa8d788077032400580091afa01d4043808f0192049401d846702ba46b43968247019200240058d1d024a2f3417a803a811f03240058009082d021e064800900162da420b40758192002400585571aed016e05290f48017002c004801d17a62f5402d85571b06159400a82630a9a361202dc009003a362401d85570892360a005c00b00b6118c0648125051a00ec3148087001e01d42b182090041021e02d80c9024a0a3401d86290ac600848e586968037030c0a0400b8016021c2318481079a021c004808f013e11cc2ab8d9b0036123204fc0090aae348a043c4630902002401d8087013e13b40ae91ad03ea150c396860d048618cc44d8865268a0634246409f801200ec0648125051a027c2ab8d231b3e08f48458267048e416a04fc009007603240928427201e15dc2ab82dd1a45021e0648125051a02d4839803b0c520324092828d010e173434b80b50a0d021e0648125051a02d48fb906908c61204004803b0c5201cc12980870d2e17d40fe8a4e810f04d4213900f16b216240f4400b8016016c8ad8075801215342b28d4480b700240ff400b8016118c02d83e9009202ac043401b90c2437443291030f8a173401d80c9024a0a34123857d040e006c2ec829b0c1a01d2043c0090575016e02480ab0076016c1d683e100124d1415b405b807600242ab8d9f0c1e4d1443090dd00370324092811b0075002e02480090016109c53a8009015615946a3400b807618a4005821707f1002e0059147013e08ba005c6e9090a01242319529201e2d64358826901c1002600580c9024a007400d803b051a00242198f7b041a3dec31482230875002e02d80bb0012006c00580c9024a007402d915b2752383202dc01b0629002e043805b001602ee00d80c9024a00ec31480db01864e2a005c01b003a0d9c02d801b001600240648125003a00ec14686290abe036c2aa848d1f6602341298e090c460a1422c81f9098d016e00d8009003a383400581e70037021c00d805b019200246ff8125041a00ec14686290446166418b932880b7016c043c0c92752049202dc01b00b603240928009040a0a341118463001600ec3148087024e188c157827f1622031c35f8020810f016c004801b2762118c005803b0c5230042b28dcf036e38ac2a982af1c69016e043940b0176021c0648125041a006c004803b0aae0a0c6f7824901b6123421f9017112e438442c95a700b502ee06180c9024a0a3400d8140810f006c00480c9024a08140129215088d006e00d808701920494106800900760a3411186290b3215f4994401b817600ec314800b021a0124a948dd7003504369d880bb801602ec2b2808701920494005800900760a342ab824701b615342468623050a3b5421f8459202e168444b88590395036e43190e110c21fe41068247004a0522043c049001652b40648087001215947594087809254a423194710016120c00480c9024a00ec14686291a26088c102824701b60a1488382a70ff64ec41b48129010e0f4c1b1834920de01ec34e84a701bf1d3428e40db8012344c2b2837c810f00242b28ea28017002c04380090192049400e803b0442183c0a1820505223832043c00b007618a400480c9024a0a3434b80db0866021a06dc00b003a06cc01d80df0c1e002c3148009019204941468697003a036c0528367021a050e9a2886121ba046e1239016821b0024005801d22cd037e0648125001600740048fb9007618a4146869701b602942af8366801700ec314800901920494146869701be002c086800900760324092828d0c52088c1028599168e4f0c18b410d8016037c00480c90995002e00580df08ce00ec31480090192049414686970446081406d894d129602d40ae8543048604349a2948310c2138486e8c230e5a147a086c0c9024a0024102828d0446002c06f803b0c521a5c086811b0042) (q (ReplayFast.packedGroup 6 0x2430842ef80123d4a174c00917ad0b860048fe485bf00247f042dd801233b216ac00917b50b4e0048c1a8597002467942c98012339a001c00900050b160048cc2857b002476842bb801233d215bc00918650ab60048c368547002467d4299801233da148c00918710a3e0048bfc850f00247ef42838012364a13ec0091f5909ee0048fd884f300247f3427780123b3a13ac0091e4509c60048f0284d30024792426580123c72130c00918c909760048fd084ab0024672425180123f3a11fc0091fa908f60048fcc847300247ee422f80123b2a110c0091b1d087e0048d74843700247ba421980123e0a10ac0091f09084e0048f8c841f00247c3420980123ab2101c0091bf107fe0048caa83fb002465641f980123e2a0f6c0091fb507a60048d9483cf00247e941e180123fa20efc0091e3d076e0048e8a83b3002473841cb80123b4a0e2c0091d9107060048e5a837f00246dd41bd801239ca0ddc0091ce906d60048c188367002473741a5801239b20cec0091a6106660048e64831b0024729418980123c820c2c0091b21060e0048fd683030024766417980123f8a0b2c00919dd05660048fae829300246c0414380123eaa0a0c0091f4d04d60048f10825f0024662412b80123ec2094c0091b1904960048d96823700246a0411980123552086c0091c3904260048dc8820f002470b40ed80123862070c0091c2903260048bfa8177002470340b38012348204fc0091c35021e0048e1e806300246ed401d801200747e78e151d92021c6c68155013e3c7442e820d048600c42a180271f05027e004841101623f440ed8d0f1f05021e004801d1d9201561b2803e803b002400e8dc91d9a41cc99892db00124cc4121816308ce0f54745904106ce4b2475680090052522494a8ece803b0024998824308ce4c7c8c781590caa088c053801d252a4ec434b80871c36000c1a484392b2a385c02a923d0ed613aa00ec009231e119c98f809f001211fc8c78467263e029c998824302b202cc42e8025020205a48d581451e3e4a54aca801c8167002423f8d5504ce0a6c8718805001a000494a87f9030e364a055c117053600340648804813f3c8451d8d90810f195434b8b328077120427681f4803b00247908f0329123c8a00bc57f040e223c1fe4015801200fc74540098aca00ec00b8009007e007416b80150231008e11f92290045011e3968046802b159400a80872a5a00ee64a801c802f0024973801c802b0074314819d00120054021848102fe02ac2158af1084212ec2da8017013e00ec23483130d8611cc00e8629033a11a418990bb00124b9c12b929503be0ac40f185eb0eb20e2c014855728763a3474f824515f100ee00e8629033a00ec757846904ae078c2ae8eb8802f12040048043085610842dd817f003a18a40ce803b002e02cc10d868f05e20f4413882c8815711cc043809f081e027c043803b2245027e00a94370039005600a8087803a002401d92e7002d00762b2801c80eb4f2c119947a80b71cd4095401d803a002402d8bff00ea0a3401f8dd1002a2d6c773935b1dda01d4004805b17fe0074146803f1ba2099c2ab8329268a3b6424e885f08ce058c5ab901f00964a249848ee080eb15940048087015e155c03a4087803a002401f8e9280eb00748398ed9003a00242b18ff907ba041c69a405b807600745b1404788ce46c200ec04700ea016c043801d013e4d3c004803f0176002400a834505a9027e00e804700ea49f200ec087008e01d4004805b013e007405580bb17fe1554a8a40ab808e016c03a8087013e02ac9c080bb803a155401d80091bfa0d147bc40ab808e016c03a8087013e00ec2aa80ec813f002401f803b002a4d6c1a28dc11b8a37346e983eb061a183c965849d1126238c5ab804a810f1534023807500b6002404380bb01c24d6c04f81090156157c7f740ab801200fc2af80aa82134ec404340e1808e016c03a8087017600746668f1504323f0405493b11f8615747d940bb801200fc01d8eb12762157c7c740ab861e33f410c4087808e01d402d8f6d010d027e004803f1d1e310c10c8ee2810f09dc239808b001200fc01d8f071d620b8c2af83c1003a3e3c7bc804326b610ac7ce826701764f6c2d08169068e108c2798151093204ba03ac009015e016c11c804700ea0c54004918f003a155c00480af0472086c04f407596e6153400480af0472021a02dc04700b6466403a8009007e2ffc01d80ab1e663b7c6848e2b003a091c10c8fbd1ffa03842af8fea81c3188c7158edf276250f413b81951d023a5c09c81668157160c03a8bff021203842af80aa821301d40558109276200ec0cc80ec8157002401f934f1d1d01d605580752a5903860f68e20810f00ec184405b808e021c02d40c98ff2061a043c54d00120a3401f803b06d5016e023800900b6021c01f830e810f016c8fc952c80b700ec03a8352808f011c06480870aae4d3c02d40c9808e021c06440db95f601a45b540c98aae002401f803b2241011e00480af008e08e4218409f858a3ee204ac68b2945011e01d8599013e021c04a8557001202bc023824f0102058412a40478b060024057824f008d025600480c90902010c0bf80af051a14bc04a40c9813e00ec2cc8583001202bc2178a3e813f027c0648009015e08e422840c9801202bc04f8239010e) (ReplayFast.packedGroup 6 0x140298270800b022c00282118a0200ea002c0fb00a603ec02880130116037405a847f04ca001423193bb031903a68d581bc811f159c2ad823e808f49649cc40138422004c02380e904b64cc41b9855b01f6086404781a481d3084402380130aa21184456861d1052156c07d823d04a200945259519028205ac7a381a4808f0844045801d01ba011c1048ef7108a416424f801308d2096c2808d6106e6012c17884e50a1e2f1c39681810d1e0932023c01304b60dcc0ea8211004a0374148828d14b611fc45681810416292c0808367022a087411740138026084406e808b01d209dc9e880b9008d03a6074855b042203a4009802d011600ec055821881d3183c009821101ba11fc03b808b003a08241f58ef7107e407c3f184e109ca012c976932a8027037400982770ab6022c023c03b04b9004e009855b042203ec231808b00760094969814b008e0692009c0e90422022c00e81d500061cdc06e82910c1e118c016847f00ee092c97e804b054a13941b3801303020ab604982ab8a8a08ba152c0030a02012c17882e485272b048f78a7883431cdc0d0421184220374149811b053b156c045803b02510a4e06e92e7015e50e483980030526156c38b827685271c5c12e421184220374149855b02350a4e06e92d10ab60822108c08b00760864968812883bb00fc10f41a18b06325c12594a081bb01540d08a3b0116067c00e80dd038f151411041a1a3f2022c0cf801d01ba15140ef40ddab1a022c0cf801d01ba127c02a81a12b5e0c3414141a1834247e413a41a18116067c00e80dd07d611fc03b860f03423bdc41f87e309ca071c8c0817b0319071e045819f003a037423f807707d6183c0d08ef7107e1f8c27280030e6e46040c68443048611d20d0c055023202c40d081b1a872000a0d0c08b033e007424f80552302067409e80ca822f321c39b889881bb045c02a80dd043e25649e840dd81ba030c00140dd9476022c0cf801d00aa0a0c64388932302067427280dc822f06c423f80550116067c00e81a1005a045c03b91f904e209d4307846304ea098400187192302063409e82e5012604d208bc117036305ec0618270822f000c045819f003a01540d88055022d06c600185010caa088c053827503121a5c2be873707662d1a08bc0b123ea093c9e88599022e083a0d0c21f101604620ccc0250549048e1bd8122802f00a400b409b848e026a099c6af0265002eaaa800a812311f404840cb8496032a0b8c045015100be146802e82df116c259412788d20ac207ec4890525037623f84ae819b42cc3bf87250a31024e2138405080e01cc6b640138c1e009423f80770afa082c31a8013193501d651d81da8077007401d8074811f009c0234053804a00b4102805280eb067c093403b803e3d3479e847f2762000c01d93310486095c13a8267078201d40de91ab02d24f6a03ac2750782099c23f838680773cf401d860f0c524ec40018075078a0bcc0d840758c1e099c0e381dd100900ee9d8800308fe119c13882e304ce0f041b793db043605a40b9816b042a070403a803a806f05cc0d940358782099c23f860f04920dbc14e93db100a200c403817302d605c40b790dd105a407c42a88570c6e024c80286eb0cbe1ccc3978211006e23444698823073a21a416685ad0d3e1a8425c803501fa137c18581a106b5011e0b59518803f5584023801f0062080c9c08c95013d007e0cf801f0caa00c405980b5277a037200fc0ed0062032400f8207011e027c05d857d0b4617644458891276243743fc8307039e000a023d561033e0334023817d8446029c21c80b5141d011e64a95610caa1a5c066859903320624143820f008e099c2c1817d00862df40b4816b069607620ccc6550d2e16640cc8001040e4f442bf8a45175601a45a3419984ea09c41e28a4c819b03340cf83bc819b0aac0cc816501990666a6992c92b22000c23f82ad04ce081c122904123ce05ac0cc42ad826a063415f93988557023c023c6550d2e011c0c4828702860dbc0a2d3b10005011e23f81450b4641049cc8275109a2144307857d078a437443c80470c6e197437c86fb0e5a1da43da86e6828b04d4000827c822f092c21c837081e700b4a7691f0815703cca244001840e091c0558001022d02ae1038267048e02aa023c5d7267a4e6200ec01d038a03848fc8265007e28ec094401d803a011c0a29561077a5584156810903b6099c7a6933104120aac117815300964a243ec884104ae415c13b42ab82c630d41488467090200ec578926d097616d415542ad88560ef20a2c3670612558464a81db04ee183c0848267007211dc2d48145202a4a8c3ec87df0fb64374881884f072612dc18282b7055a403c2bb82470c6e2bac9e7876f0736475a184d561077a32540ed82770c1e10b4182d4910411011e00e918f02ba4a54233931f008e02cc018809f0612458caca9195020e17cc2a78020808f0c3c51d802d2662090c233931f04ea183c188827107d60c4c0ef880d031a011c182431388ce4c7c998824302ba46b439683048623565465091cb03be06341818134861f119c98f81190506183c1879491043d0c3eaca91cb044205140a443098fa2080a182c27504e2183c23a4145a9824052004c0090289029e00480a6823f002408f42f58012515a159c00905650bce00483b685e3)))) (q (q (ReplayFast.packedGroup 6 0xa34045805f037605ac09c855103da13b40b18a85235a146c13687410e9a4a14251877880bf119c005807700060f04000800505760a64146808b09e6054416391ab1ee2054c9988b5720e602fc11982310316068c25180b514f6017c031918d21ce2e1a03bd3b1000a00a2021c737027e127c056402f898603aca8e400580160a34045802f000a01dc05a8043000654ac83482f10486156c1e082550252069403d80fb02d6070c0d782510fee08348654077800a00bc00580770086000c17880350ab601ee1e081a5028205ac1fa958080ef00140178463054200aa021c7570009005e1038142800b00bc0058005002e010c00182f10782156c10c81a5025205ac07d8a770fea06ba021c00b051a022c05a8656806f086412e87d10251005e00b800b051a022c00280b5005e052c06793bb010213e422780771479005e005828d011605f4002c02f002e0014005828d0116010c01b8017005e025c041800305e20f04124855b043209440d2816b00f6023c03e80d5039a40c2047caa316562a0a03dc00b002e00bc021808305e2025c001855b04a208642bd83c1051a022c03d808f0b322cac55b4083812e002c0b0808304a6025409d85990142083c2c18247154d028609d8247255902560e081d90af601ca041c21904a215ec12980738b32091c10380da8087005c0178043000b17342ad81a502d6086412e80730009010e0218161026e005c017800b051a022c0418b2b0ab6023e0018097049208640d2816b02cd020e00183c10ab6086412e82510af61664519407f93f228c42688a2e808700dc2438017005e002c0458083089a010c2a08777011d010e07b828d00060bc459583c113f9005e017800b011600dc0a5812d0086005c047932d031613e40a58f71147a121c05f87770d0e0a8422786750cf62afc0fd8fcb02161c0c11a92870c16018c0d14017829604b400b842f09f2052c7b880bf051a0a8403f936524ca000c1e0809507be2d945598249027e097204ac003085e0bac0859545250e03442cc8b9121120c6493d8b5f14fa044c09f82508087052c096801709f228f424380830102113c0218077811e1a1c1168bf88087052c041844f01023dc451e842f26ca470c1169111034608ac9574017a65a062c27c814b1ee228f424380bf00864d6c0bf81a30542113c9b281d1046a000c18083c10216551494380d1093a51bc18c8b5f03de04fc10c825d04a2005c090823e802f121c3bb867f0b42005a01bc02b005f002c146808b077a00bc22f83c91e9a4654254916302c641cc05e806706ee036418f81ea805f119c03b83c902c6002c0458153006e0654017856704722e2c095402f851a1e240b8802f085e2a1c0d580950352297a04ac0eb15ce2bb426693df0f662b8a03bc46709060f349ad800b051a01dc0638567005d01de0058789005e058c03b951d2aaa010c23380950932131417693b124f10256241817f084a0f4c331880120de12ac06f40778086120c23390730206019c93691270cc61314277880080e72224415403b8036000a005c001001609a401d8053001755840054061844a148a01dc3cb001700ec00580010ab6079c030808b02ee06940b58a1704ba09442bd80af2872000c1fb81770b32092c127921b26aa2b5c0e683b1067e064c823906305b644aa030c55b04ba04a401680aa8017002c01d40538aa2077a01ac46326b6504a005c00b0ab64b4410c4011889e188430f932f0811002e04b80290016156c10c400b806a002c01580110282118c15081a52b021f6c047884f0129004607d800b0056004421b846305a22d640ea800305420bc484487370525004601584630d1207540cd400b8056002c00880358ab604a2008c55b04a2118c01681d500060a8417781a5004a092c105857d20a605ac08090290f9a10f40089568805715442ad823c80530004009c55b03cd002e2358060800b09449ad814080030004045801d01ba0004002811b01a6004c32a808b005611a46b0861d04ae56840018245001608242a28029045e02841b38073006a073402990310301014e2408047857213d42348257052230d40f185590395002e002800101ba046c133847f251a0604103804723ce0d9c08a800b045d00ae06e8001000a046c06982770056014c104402b84ee0a4461a82670a0211fc03b87570006191c64387371126407c42a8d6f0b4200ac02582f109ca3a8443b842906cd00ae3ab814b017e47cc932903f265e00ac536928e81a7000400980dd03b50006009855b0002095c998826504ce034c6b0847f034a000c0b583c1048a4f6a069d5a10003022c1088001012f156c12e40759b721cec068400180ea4e040004053893e0c3201dc55b04c9000600080750116014c2ad803a80a7099c6b080030782034c23f928d00a6156c1289041048a025c9ed800b02d605ccad081b281a7001414e40358476462c1d7828b03450006045800127a200d401dc03b043100d603a80d3000605840698003048e4d9412981c1027605ac272890f029d00062318075000a014c2ad812904ba0004128842d17062d642bb849d006a02e63ab8002806f05ac01b40758ab6004c045803b04c9001603a80b9000a022cad7801c8173037403a801303b501d604580dd0026014400280f3017202d4839826480a7022c10840058026037403a801301f6) (q (ReplayFast.packedGroup 6 0x9d48c7828327a2009c13d847d040a04040b4817501d1003e3eb800480130014004848700520144016803508c60b440078003006e0a341ff959502aa188c15384f500c61cdc03a813d040a006c042862501160b6417386ad03e21d94550408b88c60b4419d86f503ee1564151408582ca0b7403bc28d00a208141118aa1210a423419c4075836a0b4c00d808303b1018e04282550592020a01bc00f0006002401a846305a200a40288487000a1c640db918102aa4c7c1308265031a04f415384f50106000c13287370446029c0c480751541003e0078035805201440048005230200d4045800300ee0a3403180370fa20704311813d09ca1cdc0168fc50f9a1f2c438902b0a1e15642668213072607dc2db821a80ef022c0018005001200a401a8155230201dc04887370082487c0c6408b800a05540048029006a01440bd808b006e023c03182530112188c04a85590425025688d82c10435023e04587d1005100d60aa8467235a00d499883d90e5a1834121847503fd022e002817b001200a40288719079609c4130808b004e127c04783fb107e40ac2ac86e70eee0f5c34391db29461d3c09a82410b6e47b2048d21f04e1023e0bd80638872018a045c15b00ef487c132404189ca04f48e740298012121c0028029051a00fc16a82e90082118c13182d10252003c001918102aa06742a1813d054e13d403b80838c4a0cea03bc12900061cdc11180a7030a2d8403ac57d211a2a6a020c00500520a3401f82e9001207741238041036e000c0948737093e02b409e9181033901060028029051a077401f8583048e0ba4004815b07b204a424f8c97108e20fc31182531136022491081250eee0b3c0a4911b0b32088c0538afa806b119c13f4029800a47e401a4009800a00a4016807500ee0024020823d03be030c001801b01c6060a020c00900ee038c04180290082000c01680090a8a021612890530f9a1f4c86e87f92206073a041c00900ee1514132404180ea003e0618004801301dc03a846300520144002815d22c64654254800903be08140618041001e17dc2fd802f16710026002802900a201d403b91950aee458cacf815d144e090c23180090186000c02085f30042081439983c3290901068ca9163086e3c6c157913f0081002623e8051000a022c1888009014e057a03dc17502bd01de03a880b000901d603a807702e243fc03d8075005201dc0168083042a09c40e092010719020e03d8075005201dc998824301064c340ef40838fa20634444838c80f701d403b817100f643fa03ec7330e6e08fa03dc0050c4650f40274077800a1a24058807700f6093c9aa808517b20e6203dc17b000901de0a3800480eb00a4028843900c601be8fc800480c7166411180a7165e01862c1857d041d00a6002806100ea01bc1108063000a01bc174802880df01bc01f407580c201d4110806308fa118c002908102ba289c01a82432b3e06740ba8223014e479c12f80770606052203bc623055e031c1978ad080eb55fc00240698ab20492030c06100d201ce02a800480d30884031c54502510186002918f04420184002918f043e46140b881252662090c9d894cb00050186002918f043e0184798814880c300148c7818508ce461401a82af0b32088c063837480bf565400240398036000a01ac03f023100a600282d5232a16442c4906f102d004e1258002800b000400280130579006e2be8fc506ba52ba009c013000a022c61a804504ee0714014803503860d9c23c803900be076c030811b003602d400191f71f8a1cdc09b87cd0f9621c481583bf2a5606b2030c0450c4a118c1488c35085a2e0c5ac8591070a08bc2a4809d0395017e0028029006a118c00981c50d121d5c0cd82aa806b188c01480050026071402282770412127c01a81db0b06325c1238847107e226c8159221039605c40fb85a10b6e148c1b34035800a004c0e2849f0052011413b94bd06ce325c798883f045e40ac24380608053001400981c5008a09dc045818100be076c0318029023602d400d820d0446000c2be8a110e6e423450a40298c46018c002804504ee060402f81db0026071401a836708f200e412382070afa438c12f8757000652bc449902b219e00a41174063800a011413b818100be076c00981c504120cd42bd8755108e046c44d94af0006094c03989da80bf00140c0804504ee486c0e6857d00be4b4408d820b2052092c05c405f800a004c104805f015e2f1c08d405f838a082424f824f008a09dc0408137019606c2014d1e908b1004e0008005057a119c1e4808b20e6058c00980510221004e0228013000a022c0a9804b000a046c11780350699004e64a801300a2119c002820920e6058c96988ca8027004c002808b023608bc0c0935b06ce00e486788530fc2054c0484013802600140458045041209dc117905d107e407c0a9836c8027001408d8045041209dc11784f70412011413b8f3d002a188c2bd822f0b9a022ca1e8195022a16645748207159e01a4839400b89e607d2002c00b00523254002400b808a001600280010026017c002800b051a000404593b107ca0c8423381632662018c595855103da13b48d6851b0f4a455c29f8481218d018e27980bf1ee201d202fc001000a004c000800500be159c0f0405f88ce002c03b80030782000400282bb0532) (ReplayFast.packedGroup 6 0x122c14483a30cfe116c2b785190e9a0fc2021c45f281a10142168513002a0bdc850801f007a09cc063804305120e8c33b404388be10142168b11003e09cc063940d007a005400b84c9007e033444680672b8e12fc04281ca802f12240c88280802b117c202842d003e09cc01f807b002a1e241f2811f018e2c445c7801f04e600fc3c483e5023e01f200ac01f04e600fc0408015002e05340cb401788be101421680170a250056040845f080a10b4289801f002a005e24484ed0ae64d6428c856f0e9a165a00ac07b08be1014a0684c9002a023c001845f281a007c1398135007e0d9c1e08405085a144c2c98017008e02640218db900d62cf42cf4043803e09cc01e806d03e64a2c03f401588be5034264807b080a10b42898577003e09cc01f8043002a000c00f82730782014a021c45f080a10b42898577003e09cc01f8043002b00540c0822f0116011408282bc8087117c202842d281a010c289408f885a007c139808ba48a0082021c01f04e600fc04585510306010c36a870b05d642845c685a3248a07b2021c88d00ce010a045cdb907be0c9444640858aa208e2040c01f04e6117c202842d1622031c01f807b023e0f945c7807d89b22e6203dc01f08be04c2023c0a3003d010e5178a39099e28c200fc001008600fc084801f0aa2041a00fc001008e0384021803f021200c40b19295013e0f2c086801f27023d3410140478002010c01f804680870004973809f072a000c12580af00f641cc07092d10086080a03dc00106ca042203ac50100bd01ce1398270804700040114069800202cc034821f00be2ffa034c129038e0004011800100d2011414180b30252344c08d8285034e1d5c1c7811900061a1c39b83c101360612037c0d9299e0394806406980d204a202fc001008a008a02ec001004d016e000828d004d013600080e08077067c00e40218d2e0082011c03b004e008c07082590886011a01dc023021a009c01d846301c24c7c023403b81c2080c24f8003007602cc973809f0c1e068201dc03b013e1cdc2a28041020e06fc8c080468077104402340278046009c0708047007646042a28106807700fc0598155006204340df958d013e00ec2728543048604f46438117112e127487090190331009e01180e1021a009c023c55b0211009e018803f0166080c0708ef7108e226c0aa92952596027a011c27300b6008c01380a3038a09940f382d700b208640268463272e23048348b1d02821a5c12881230006168c2a883c1047a2e5c2448494804f04a4013805904321d5c094802700b2086412e8265000609240e283c108c604a407d82c904aa0094102829f100e43847a791390aa209440a080930479009e13281c51ac2000c1e080fb048a081402e402380b6011c013805904e21d5c011404780b6011c01180a30cad011e01187570046009c023805927a2087c07d8161043e094c9b2808901020704896813b048e081452a80651519011e02c87570411009e6b08023804e008c2ad80468097000c9e8821f08da07e41028038808f016400182bd04ee0824323873708c6011c0518f65277602341b3804b07da4aca023c00300be224c81582bd04ee183c08d804704ee02341b38033282a08bc8e4804b00f20a92023c00300b2082413b8737008e118c61a82910559011e08d820504ee060434b822307660dd2011c023004f156c0ed40238ab60af416b958f0236008c26a822f0912011c1b38a4b0301008e08d80030092008c1048c35052208741554023804e3bdc423883f0ffa406c2a2822f2392012c27280410e5a049c30e82570aee008c102824523c1017e15e8c8704ed016e02f805a80c7344c0fc405f82ae029407b405b99fe000c6898059043207e413893d122e6321c0e0889300f21394750821b0a8a2da410a404f840a0094870901901fd00e664383c128f900de124829e806b01149e8402d87821cdc04d40298ac21b9a004c27504ee000c1e0825d00b609e2002c0030ec60f9403e8abc80030004ac680048003002400082e1009e00a42318009000a000401b802d006a079c01c815908f24c7c8c082690376139406180030e6e04f47e287cd0f9621c481583be8073002400082bb0532013c01484630126002400080050052118c98f8269006a079c01b802d05be030c01c4035806a013e0278009000207b42a281e6809f0024002800103da017c0ac8303009e06ea02fc001001200a400281ed08fa420401b80512396567c0dd80a700f500de0008005001200a4abf81e8806b017c014c009000207e4004800105c201bc014803f000900a6004800104d21f440f44009808a0022007d41d20c2511a004c009000a0b2c678800f0052118c01a848705a20a9c27a80830186000c12e8463054206f409e82d10c464c7c13a957f050608140aa8cf10596088c03b8a950e5a10dc54b932f0802477a01ac005005200240618463263e09d4abf8283040a00940168155001e09ec23e8035252606f201ac27b000609d414182050a86090c67882cb017e47cc932932f21121894143822320a61f4c3e591032056505414f827d077616f415a8401251d00a600493d100e60a0c0028009001e097477b88490faa009c8fc90e904e9003e0048cf1059600148c78283001e098c840827b04ea11f465081bd02ea4812007c46707920024002800f0162))) (q (ReplayFast.packedGroup 6 0x21f4000406da2760002035c01b04e901a600d826480b3006c130405380361a5a026c01b03b5012600d818c808f0a14000404580360f92021c01b026900fe00d8222807302940004031890a0002017c049000100ae28e92b90a35007e17a823d09d2069200ec2010001006e1398000801f00ac15581c4801b0f8c000c001001a01ba000c01d001a013402c800f0062011c102800d009a0574000806b00da006c04091cb232a458c029802f0bf617cc25a8b428037011c0078031008a1f44021400f801a46140264001807e011400d8047006208342e680c70086007c01c80690102003c0008b4a80d317341fb8598807300340269195168e15ec040401f8b9a007c111401b803601ac006804d0072016602c803f801a55840264039801a0134233826b008a010c006804d08ce000c01c889b22061ff498f81cf006100e60238025001a0134233804500861f4c423905d01024204018835f055e014a00dc04500da02a40228043003652f4029401b801a01340239415109a210482b80812102154403d400d801a006c0ad921f003601040068069007e00e40228043008e00c4054806b041a030c129808120ba15ec83e88470b421f142ee86f900d600c4021801f04461664123951e801b156c03d8155001a006e2ad807a801b00e4022804300061cdc034803f008e0104012824b243e00c4054806b0afa18dc44b9019030e003400d40698ac201ec020854900d9007601c801d00f9019e1e08577290901961068f4f236600da00cc04700ca029400c4065a0e601a200cc0190235011e00f804680830154032804700e6140401180450086023c018809100ca01cc2ac803f012601540478031230201fc2808023008a188c243804700ce02140018041027a020423182d103ea05540418076812701cc28080230eee019402280430e5a1cdc00183d704a6056c8ed83910f721a1c18f409181861f44040408389ea020a047c0b100ca01cc0478559007d023e03980650a02008c022804300aa011c811807f0cae000c39b80411a1e0202039c06500df013400e83cb00f90196a55913b0045017610281da8077011401181632535007600e8043009a20a4026803b00b3007c1de401d803a00c432a95610045007632a801d00731404011401d803a0a3400f819f016a00e4839804c8073007c023828d033e02d410282470072195c0014057804a00cc1e091b700ad009e01380188097088c0538a66803301a400c8144806b51c409740198032009c0344019803200b68d7801e8033012c0cf8047005a006402c800b02320f04839803505b6567c254919522c6058c0ce80d900de04e4087806515262ae42f980a68097067c023802d00320164005811907820b54174834101f2567c254919502c6067406c951d02722d7c1b086e319ae0c641d6822903dd00d60cf8047005a006402c800b02320f041a0959f095246540b1819d027200d48dd8c99155500d606c841b14b100b602382a90aa2088200cc273008d002e04082730016006412993310045006600582090096087c012805d01020a1401a827104a64d949d884c706c6070410c81cd00320cb43fd816923ca15843f682130ffa00b40c3820e80bb4d949d881c102760862025d35f010100b63e78170801702040398003009608240408245005a08648d784a30956087c0128205010246bc10f80fb08ce0f040fe81ff19ae0eb410a92b5053e086c404848522ba002ca4c81c0805b140402f8003011e07042728209027e012c24e93d100ba045c01681f8811f02048e4805d86fe082202dc24504e1012e02582150412016c2a5821880b70824025805b011e0514138821500ba0704013821f04920f042a5821902c6457c09c816d09d2201440487e722ba047405b9498811f4f44045c2572662017a02ecb5706fe0862025c081009601ca02dc2730101012e04091c900b6058402d82090382023c013802d0116012c0b1821880b708240e0808f00b60174016c003006a0924022820907820a3404083cb050a086400287cf005a083a02ec209004e4a5402580910431016e10481c1011e0244049821300ba4f441468027043e0814123805b04a62aa4546868704450176146805c812702442b082188123119c984408f827604e40a2821880bb011402e408b810201d41548218810f01cc040400180020aca042c001051d0206000820280ff00040df407d8002043203dc001021101b6000810680d70004076406780020322029c0010175011e00080b28087000404f403f8002021a018c001006100f6103829e804f007c8d7802180424d7c00f40218002007c1398026802f1ddc054401588be144ca068405085a005400b82ed003e09cc01f82f907ce2c4406382fd21420bfc2bb954f004200f424484ed01fa4d6411b818f01ea4c4a01ec01f04e6031c3c284bf025605e43738239020a0782010c01f08be553c92282ff05fa0bb495d816f07c5005e22f940d080a10b4289801505fa428417f82f905da007caa7803d002e122c883828507c6188c03380fd078e19fc33c87a71119005e3c4801505fe117c202842d0a26007caa78273002e008424484ed018a074a00bc45f00a5005622f8405085a5034289801f2a9e09cc01e801505f6005c26480430f12011c01080538ea22de2023c45f281a1014216851305ee428417d954f007a) (q (ReplayFast.packedGroup 5 0x14000808508c6008c0069447095a004424e84a51eba138400980090302071413b8647041a003c402888b038a008c0178031000a00042ac81cb006e0a6c1dd825f00ee0da421283d30b424cbc2ed82970ee61be43dc400f80061cdc23188710a1e003c7a382f08013025c1e08008802701342ad8068801b000c042800d009a01a40358737027e004a006c5770006001c0428019001a06040e28277041a1cdca57889710b217642d08081080247cc1788012801b025c1e080190013156c12880fb00c9001e00c807b000a050c021814104fa086c10682490e6e0214231836700ce4692002c40b002e001c0138051000a022c03d800b08c60024001800d234a0074034813f011601ac03480030e6e004e8468013007e025414a401d802e001c0138051011601ec005840b21f200360048003000a005c045807b0016001c0068093008a00748ca91632b3e058c2f983b5009100760148068801b022c00e800d004500760028017011601ec005846300b20b0c8ca84a902c616240154009802e022c03d87570015001600280550045001600b8007006a118c20580050eae024400183c1004e014404a803f086e2c7c05080fb0095001601a803b00aa008c02380050f9e028a002c0350076005c00380550eae01c400183c1001204dc0024009802e001c01a875700060f0402a8023003a189403e84630076009c02880890012090c353813305e20012004c0092a9a0ce4997833b16b208a406085f30bc605bc24d4009aa9a118c168932f0676031406092a0800b00140044055a662090c01a8017000e009c102875700ae000a01ac017001601ec64a803380be01ea00bc06d00aa102c0428017086600fc04a8033041e563421d80148067563403d40178082008c04d90fe802b01ec9e8400d802e1a1c0374007800e008400c8033006a002c01d82770eae000c00381c50e6e102c026808d08c6008c006862309c23f143e687cb10e240ac2a283bf045e089c1774007809a00d4005803b0eae000c323827708c60a4461a919502c612a400a857700320174019804f1f8a225c40387cd0f961fe48158007039e0b6c0c080d70b22030466b9027014a08ba01ac07b00ea095c99881c48037006c02d4001806a0002025c01b0095017600d805c814b0eac00040178036005a031c063000100a600d80288147006c05440a1803646ea004c01b0011001600d8004813f43d4000409d83ae000204dc01b02e102661378000812b006c05340938036047a048d4650001023e10b8000810b344c0004083a24a0002040d56b000101fe653800080fb30f4000407b97fe000203bd0f1000101ce8b9800080df) (ReplayFast.packedGroup 4 0x7000a0004ac6808500f6086a000c007000a0d9c000855b028100060038005011601ec00582c50006000407891950b1241bc6a740078012001c005807b192a002400380330015002603680030012010401781c9093216ac04780050002055404180ef246606e2004c06d0045001e001808f2396008a001c005000e00b4036816326620064121800900f6002c8ca84a92b3e15dc001804d06ce060413b820d006200bc0278897100e18dc14d872d04be2ef403b84ed06d2039c21280d90ada10d2001c007005a0014998806d001201ec005919508ce003404a8577048600640128003001e010a001c007005a4cc4036800900f6002c8ca80950aee090c00c804f100e4ec499882431742000a007c7710f9a1fe40f281cd0eae027404c400d800e01b4004807b001600b401f959f02c6014c00681d9012a2a7409c80b8801b0024029800700da01ec0059331005a465401f85770032119c1058243000a1d5c001800d008602741a4400d809e0f04403803c80133254003c05f0042001c3ab8021000e01ec0058039237d001e001807b0032001c004800b010e083c00a801b008200e4039820d003e08540e08079013e018c029803f00c211ec4a695b88013000c003807f0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37215 : (runProg 6 (evenMask 217) (s37215,get4 s37215 0) p37215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h74 h82 h85 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s37215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z7847,(R u1 Z3 1)⟩,⟨Z995,(R Z4766 u8 8),Z995,Z995⟩,⟨Z1752,Z6154,Z1752,Z1752⟩,⟨Z2692,Z7134,Z2692,Z2692⟩⟩,⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z3784,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u85 Z1188 85),(R Z5043 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1995 101),Z6485,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2886,Z7388,Z2886,Z2886⟩⟩,⟨⟨(R u74 Z592 74),Z4092,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1393 91),Z5324,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z6663,Z2329,Z2329⟩,⟨Z3091,Z7643,Z3091,Z3091⟩⟩,⟨⟨Z755,Z4424,Z755,Z755⟩,⟨Z1543,Z5650,Z1543,Z1543⟩,⟨(R u18 Z2559 18),(R Z6848 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3259,Z7740,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1037 u82 82),(R Z4827 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1814,Z6302,Z1814,Z1814⟩,⟨(R u101 Z2740 101),Z7158,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3823,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1229,Z5086,Z1229,Z1229⟩,⟨Z2148,Z6522,Z2148,Z2148⟩,⟨(R u57 Z2927 57),Z7439,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z643,Z4180,Z643,Z643⟩,⟨(R u91 Z1425 91),Z5364,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,(R Z6740 u104 104),Z2380,Z2380⟩,⟨(R u121 Z3138 121),(R Z7663 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u48 Z781 48),Z4512,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u27 Z1566 27),(R Z5762 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6873,Z2594,Z2594⟩,⟨Z3291,Z7764,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z6328,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2792,Z7298,Z2792,Z2792⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3873,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1247,(R Z5155 u36 36),Z1247,Z1247⟩,⟨Z2214,Z6564,Z2214,Z2214⟩,⟨(R u121 Z2944 121),Z7457,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4276 u36 36),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1500,Z5391,Z1500,Z1500⟩,⟨(R Z2432 u112 112),(R Z6785 u104 104),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3187,Z7693,Z3187,Z3187⟩⟩,⟨⟨Z824,(R Z4584 u36 36),Z824,Z824⟩,⟨Z1620,Z5970,Z1620,Z1620⟩,⟨Z2639,Z7070,Z2639,Z2639⟩,⟨Z3317,Z7789,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3690,Z173,Z173⟩,⟨Z1154,Z4935,Z1154,Z1154⟩,⟨(R u101 Z1937 101),Z6460,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2830 u56 56),Z7358,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4004 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1355 u82 82),Z5244,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2276,Z6599,Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z7480,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4320,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1525,Z5443,Z1525,Z1525⟩,⟨(R u48 Z2451 48),Z6828,(R u48 Z2451 48),(R u48 Z2451 48)⟩,⟨Z3207,Z7718,Z3207,Z3207⟩⟩,⟨⟨(R u18 Z904 18),Z4688,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1654,Z6008,Z1654,Z1654⟩,⟨Z2675,Z7114,Z2675,Z2675⟩,⟨Z3390,(R Z7813 u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3548,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z1003 18),(R Z4786 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z1763 u66 66),Z6166,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2698,Z7139,Z2698,Z2698⟩⟩,⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3792,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1194,Z5067,Z1194,Z1194⟩,⟨(R u101 Z1999 101),Z6490,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2892,Z7425,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z603 74),Z4116,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1397 27),Z5346,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u48 Z2342 48),Z6673,(R u48 Z2342 48),(R u48 Z2342 48)⟩,⟨(R Z3101 u108 108),Z7648,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z760,Z4448,Z760,Z760⟩,⟨Z1547,(R Z5711 u36 36),Z1547,Z1547⟩,⟨Z2570,Z6854,Z2570,Z2570⟩,⟨Z3264,(R Z7745 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3596,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1041 u82 82),(R (R Z4845 u8 8) u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1848,Z6310,Z1848,Z1848⟩,⟨Z2753,Z7162,Z2753,Z2753⟩⟩,⟨⟨Z384,Z3833,Z384,Z384⟩,⟨Z1235,(R Z5098 u56 56),Z1235,Z1235⟩,⟨(R u74 Z2161 74),Z6536,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2932 121),Z7443,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z660,Z4224,Z660,Z660⟩,⟨(R u91 Z1429 91),Z5371,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u48 Z2389 48),Z6747,(R u48 Z2389 48),(R u48 Z2389 48)⟩,⟨(R u121 Z3150 121),Z7673,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u48 Z790 48),Z4532,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u91 Z1584 91),(R Z5774 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,Z6877,Z2613,Z2613⟩,⟨Z3297,(R Z7771 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R (R Z4894 u8 8) u56 56),Z1110,Z1110⟩,⟨(R u101 Z1889 101),Z6337,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,Z7303,Z2800,Z2800⟩⟩,⟨⟨(R u74 Z497 74),Z3877,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1252,(R Z5188 u56 56),Z1252,Z1252⟩,⟨(R Z2221 u108 108),Z6578,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7462 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z701,Z4296,Z701,Z701⟩,⟨Z1506,Z5405,Z1506,Z1506⟩,⟨(R u48 Z2438 48),Z6790,(R u48 Z2438 48),(R u48 Z2438 48)⟩,⟨Z3194,(R Z7697 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z828 u112 112),(R Z4608 u56 56),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1628,Z5984,Z1628,Z1628⟩,⟨Z2645,(R Z7074 u104 104),Z2645,Z2645⟩,⟨Z3341,Z7795,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z186,Z3719,Z186,Z186⟩,⟨Z1167,(R Z4948 u56 56),Z1167,Z1167⟩,⟨(R u101 (R u70 Z1941 70) 101),Z6470,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2839,Z7365,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z546 91),(R Z4016 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),(R Z5271 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),(R Z6610 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7484,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4352,Z724,Z724⟩,⟨Z1529,Z5462,Z1529,Z1529⟩,⟨(R u48 Z2455 48),Z6834,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3211,Z7722,Z3211,Z3211⟩⟩,⟨⟨(R u18 Z909 18),Z4704,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1658,Z6016,Z1658,Z1658⟩,⟨Z2679,Z7118,Z2679,Z2679⟩,⟨Z3445,(R Z7817 u104 104),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1021,(R Z4793 u8 8),Z1021,Z1021⟩,⟨(R Z1788 u36 36),Z6236,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2706 37),Z7143,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3800,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1203,Z5076,Z1203,Z1203⟩,⟨(R u57 Z2076 57),Z6498,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2900,Z7430,Z2900,Z2900⟩⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,⟨(R u27 Z1401 27),Z5351,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2361,Z6704,Z2361,Z2361⟩,⟨(R u57 Z3106 57),(R Z7652 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,Z4464,Z770,Z770⟩,⟨Z1552,Z5727,Z1552,Z1552⟩,⟨Z2581,(R Z6859 u104 104),Z2581,Z2581⟩,⟨(R u48 Z3270 48),Z7755,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1073 85),(R Z4851 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6316,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7167,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z393 70),Z3858,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1239,Z5135,Z1239,Z1239⟩,⟨Z2170,Z6548,Z2170,Z2170⟩,⟨(R u121 Z2936 121),Z7448,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4256,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1470,(R Z5377 u36 36),Z1470,Z1470⟩,⟨Z2420,(R Z6771 u104 104),Z2420,Z2420⟩,⟨Z3172,Z7677,Z3172,Z3172⟩⟩,⟨⟨Z804,Z4548,Z804,Z804⟩,⟨(R u91 Z1591 91),(R Z5780 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2620,Z6882,Z2620,Z2620⟩,⟨Z3305,(R Z7775 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨(R u85 Z1125 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1894 101),Z6342,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,Z7333,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3882,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5204 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2227 44),Z6584,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),(R Z7466 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u70 Z706 70),Z4301,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1513,Z5415,Z1513,Z1513⟩,⟨(R u48 (R u44 Z2442 44) 48),Z6819,(R u48 (R u44 Z2442 44) 48),(R u48 (R u44 Z2442 44) 48)⟩,⟨Z3198,Z7703,Z3198,Z3198⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4636 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1640,Z5992,Z1640,Z1640⟩,⟨Z2651,Z7079,Z2651,Z2651⟩,⟨Z3355,(R Z7805 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3743,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 Z1176 85),Z5000,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1961 37),Z6475,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,(R Z7373 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4036 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z5300,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),(R Z6618 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7488,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z732,Z4360,Z732,Z732⟩,⟨Z1535,(R Z5495 u56 56),Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z6838,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3236,Z7730,Z3236,Z3236⟩⟩,⟨⟨(R u91 Z964 91),(R Z4720 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6112,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2684,Z7123,Z2684,Z2684⟩,⟨Z3463,Z7836,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1033,(R Z4807 u8 8),Z1033,Z1033⟩,⟨Z1800,(R Z6262 u104 104),Z1800,Z1800⟩,⟨(R u101 Z2732 101),(R Z7148 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z347 u69 69),Z3814,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1223 u56 56),Z5080,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2106 121),(R Z6503 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2909 u104 104),Z7434,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z631,Z4156,Z631,Z631⟩,⟨(R u91 Z1421 91),Z5360,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u112 112),Z6736,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u57 Z3118 57),Z7658,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z774,Z4496,Z774,Z774⟩,⟨(R u27 Z1559 27),(R Z5747 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u82 82),Z6869,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3277,Z7759,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4856 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6320 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2781,Z7171,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z417 1),Z3862,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1243,(R Z5144 u56 56),Z1243,Z1243⟩,⟨Z2196,Z6556,Z2196,Z2196⟩,⟨(R u121 Z2940 121),Z7452,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z674,Z4268,Z674,Z674⟩,⟨(R u85 Z1482 85),Z5382,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2427,Z6781,Z2427,Z2427⟩,⟨Z3180,Z7681,Z3180,Z3180⟩⟩,⟨⟨Z811,(R Z4568 u36 36),Z811,Z811⟩,⟨(R u91 Z1598 91),(R Z5858 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,Z7059,Z2627,Z2627⟩,⟨(R Z3313 u112 112),Z7785,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3665,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u70 Z1135 70),Z4910,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z1899 101),Z6456,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2819,Z7347,Z2819,Z2819⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3888,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5218 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u48 (R u44 Z2235 44) 48),Z6592,(R u48 (R u44 Z2235 44) 48),(R u48 (R u44 Z2235 44) 48)⟩,⟨(R u121 Z2976 121),Z7476,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4307,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1519,Z5432,Z1519,Z1519⟩,⟨(R u48 (R u44 Z2447 44) 48),Z6824,(R u48 (R u44 Z2447 44) 48),(R u48 (R u44 Z2447 44) 48)⟩,⟨Z3202,(R Z7708 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u18 Z894 18),Z4676,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1649,(R Z5999 u104 104),Z1649,Z1649⟩,⟨(R (R Z2670 u36 36) u56 56),Z7108,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3384,(R Z7809 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3756,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1183,(R Z5019 u36 36),Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z6479,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2855,Z7383,Z2855,Z2855⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨(R u91 Z1388 91),(R Z5317 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),(R Z6626 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,Z7637,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4404,Z749,Z749⟩,⟨Z1539,(R Z5543 u36 36),Z1539,Z1539⟩,⟨(R u18 Z2548 18),Z6843,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3246,Z7736,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z977 91),(R Z4740 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6136,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2688,(R Z7129 u104 104),Z2688,Z2688⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7848,(R u1 Z4 1)⟩,⟨(R u18 Z1000 18),(R (R Z4774 u8 8) u36 36),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1759,Z6156,Z1759,Z1759⟩,⟨Z2693,Z7135,Z2693,Z2693⟩⟩,⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z3786,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u85 Z1189 85),Z5058,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1996 101),Z6486,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2887,Z7389,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z593 74),Z4104,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1394,Z5325,Z1394,Z1394⟩,⟨(R u48 Z2332 48),Z6664,(R u48 Z2332 48),(R u48 Z2332 48)⟩,⟨Z3096,(R Z7644 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z757,Z4428,Z757,Z757⟩,⟨Z1544,(R (R Z5668 u36 36) u56 56),Z1544,Z1544⟩,⟨(R u18 Z2560 18),Z6850,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3260,(R Z7742 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3591,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1038 u82 82),(R (R Z4834 u8 8) u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1815,Z6304,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7159,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u70 Z380 70),Z3824,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1232,Z5091,Z1232,Z1232⟩,⟨(R u74 Z2150 74),Z6524,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2929 57),Z7440,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z644,Z4184,Z644,Z644⟩,⟨(R u91 Z1426 91),Z5365,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u112 112),Z6742,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨(R u121 Z3142 121),(R Z7664 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u48 Z784 48),(R Z4516 u36 36),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u27 Z1570 27),(R (R Z5764 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,Z6874,Z2600,Z2600⟩,⟨Z3292,Z7766,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z4879 u8 8) u56 56),Z1095,Z1095⟩,⟨(R u37 Z1883 37),Z6329,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2794,(R Z7299 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1249,Z5170,Z1249,Z1249⟩,⟨(R Z2217 u108 108),(R Z6570 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2945 121),Z7458,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4280,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1501,(R Z5393 u56 56),Z1501,Z1501⟩,⟨(R Z2433 u112 112),Z6787,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3188,Z7694,Z3188,Z3188⟩⟩,⟨⟨(R Z825 u112 112),(R Z4588 u36 36),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1621,Z5972,Z1621,Z1621⟩,⟨Z2641,Z7071,Z2641,Z2641⟩,⟨Z3319,Z7790,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z174,Z3691,Z174,Z174⟩,⟨Z1156,Z4939,Z1156,Z1156⟩,⟨(R u101 (R u70 Z1938 70) 101),(R Z6462 u104 104),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2833,Z7361,Z2833,Z2833⟩⟩,⟨⟨(R u27 Z531 27),(R Z4005 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z5259,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),Z6600,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z7481,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4328,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1526,Z5452,Z1526,Z1526⟩,⟨(R u48 (R u44 Z2452 44) 48),Z6829,(R u48 (R u44 Z2452 44) 48),(R u48 (R u44 Z2452 44) 48)⟩,⟨Z3208,Z7719,Z3208,Z3208⟩⟩,⟨⟨(R u18 Z905 18),Z4692,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1655,Z6010,Z1655,Z1655⟩,⟨Z2676,Z7115,Z2676,Z2676⟩,⟨Z3403,(R Z7814 u104 104),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1005 18),(R Z4787 u8 8),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1765,Z6233,Z1765,Z1765⟩,⟨Z2699,Z7140,Z2699,Z2699⟩⟩,⟨⟨Z300,Z3794,Z300,Z300⟩,⟨Z1199,(R Z5069 u56 56),Z1199,Z1199⟩,⟨(R u101 Z2000 101),Z6492,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2894,(R Z7426 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z605 74),Z4127,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1398 27),(R Z5348 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 Z2345 48),Z6692,(R u48 Z2345 48),(R u48 Z2345 48)⟩,⟨(R Z3102 u108 108),Z7649,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z763,Z4452,Z763,Z763⟩,⟨Z1549,(R Z5714 u36 36),Z1549,Z1549⟩,⟨Z2573,Z6855,Z2573,Z2573⟩,⟨Z3265,(R Z7746 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨(R u85 Z1069 85),(R Z4847 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1854,Z6312,Z1854,Z1854⟩,⟨Z2758,Z7163,Z2758,Z2758⟩⟩,⟨⟨Z387,Z3835,Z387,Z387⟩,⟨Z1236,Z5116,Z1236,Z1236⟩,⟨(R u74 Z2162 74),(R Z6538 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2933 121),Z7444,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z663,Z4232,Z663,Z663⟩,⟨(R u91 Z1430 91),Z5372,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u48 Z2392 48),Z6764,(R u48 Z2392 48),(R u48 Z2392 48)⟩,⟨Z3155,Z7674,Z3155,Z3155⟩⟩,⟨⟨(R u48 Z793 48),Z4536,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u91 Z1585 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,Z6878,Z2616,Z2616⟩,⟨Z3299,(R Z7772 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1113 18),(R Z4896 u8 8),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1890 101),Z6338,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,Z7304,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z498 74),Z3879,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5190,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R Z7463 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z4297 u56 56),(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1507,(R Z5412 u56 56),Z1507,Z1507⟩,⟨(R u48 Z2439 48),Z6791,(R u48 Z2439 48),(R u48 Z2439 48)⟩,⟨Z3195,Z7699,Z3195,Z3195⟩⟩,⟨⟨(R Z829 u112 112),Z4612,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1629,Z5986,Z1629,Z1629⟩,⟨Z2646,Z7076,Z2646,Z2646⟩,⟨Z3351,Z7796,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z187,Z3727,Z187,Z187⟩,⟨Z1168,(R Z4962 u56 56),Z1168,Z1168⟩,⟨Z1958,Z6471,Z1958,Z1958⟩,⟨Z2840,Z7367,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z548 91),(R Z4020 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2299,(R Z6612 u104 104),Z2299,Z2299⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7485,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z726,(R Z4353 u56 56),Z726,Z726⟩,⟨Z1530,(R Z5467 u36 36),Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z6835,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,Z7725,Z3219,Z3219⟩⟩,⟨⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6018,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2680,Z7119,Z2680,Z2680⟩,⟨Z3446,Z7833,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1022,(R (R Z4795 u8 8) u56 56),Z1022,Z1022⟩,⟨(R Z1789 u36 36),Z6248,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2708 37),Z7144,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3810,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1206,Z5077,Z1206,Z1206⟩,⟨(R u121 Z2093 121),Z6500,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2903,Z7431,Z2903,Z2903⟩⟩,⟨⟨Z619,Z4144,Z619,Z619⟩,⟨(R u27 Z1402 27),Z5352,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2362,Z6706,Z2362,Z2362⟩,⟨(R u57 Z3111 57),Z7654,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z771,Z4468,Z771,Z771⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2584,(R Z6860 u104 104),Z2584,Z2584⟩,⟨Z3271,Z7756,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1077 85),(R Z4853 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1867 u104 104),(R Z6317 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7168,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z396,Z3859,Z396,Z396⟩,⟨Z1240,(R Z5138 u36 36),Z1240,Z1240⟩,⟨(R u44 Z2172 44),Z6550,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2937 121),Z7449,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4261,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1473 u21 21),(R (R Z5378 u36 36) u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2421,Z6773,Z2421,Z2421⟩,⟨Z3173,Z7678,Z3173,Z3173⟩⟩,⟨⟨Z806,Z4552,Z806,Z806⟩,⟨(R u91 Z1592 91),Z5793,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,Z6883,Z2621,Z2621⟩,⟨Z3308,Z7782,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3651,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R u70 Z1129 70) 85),(R Z4903 u8 8),(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u101 Z1895 101),Z6343,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,(R Z7335 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3883,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5206,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u48 (R u44 Z2229 44) 48),Z6586,(R u48 (R u44 Z2229 44) 48),(R u48 (R u44 Z2229 44) 48)⟩,⟨(R u121 Z2973 121),(R Z7467 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z707,Z4303,Z707,Z707⟩,⟨Z1515,Z5416,Z1515,Z1515⟩,⟨(R u48 Z2443 48),Z6820,(R u48 Z2443 48),(R u48 Z2443 48)⟩,⟨Z3199,Z7704,Z3199,Z3199⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4640,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,Z5994,Z1642,Z1642⟩,⟨Z2656,Z7080,Z2656,Z2656⟩,⟨Z3357,(R Z7806 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3745,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 Z1177 85),Z5010,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1962 37),Z6476,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,(R Z7374 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z557 91),(R Z4040 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),Z5310,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),(R Z6620 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7633,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z733,Z4364,Z733,Z733⟩,⟨Z1536,Z5496,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z6839,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3239,Z7731,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6122,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2685,Z7125,Z2685,Z2685⟩,⟨Z3470,Z7837,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,(R (R Z4809 u8 8) u56 56),Z1034,Z1034⟩,⟨Z1801,(R Z6264 u104 104),Z1801,Z1801⟩,⟨(R u101 Z2734 101),(R Z7149 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3816,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5082,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2112,(R Z6504 u104 104),Z2112,Z2112⟩,⟨(R Z2910 u104 104),Z7435,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z639,Z4168,Z639,Z639⟩,⟨(R u91 Z1422 91),Z5361,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u112 112),Z6737,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R u121 Z3132 121),Z7659,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z775,(R Z4500 u56 56),Z775,Z775⟩,⟨(R u27 Z1560 27),(R Z5748 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u82 82),Z6870,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R u48 Z3280 48),Z7760,(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4857 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1878 37),Z6325,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2784,Z7295,Z2784,Z2784⟩⟩,⟨⟨(R Z429 u10 10),Z3864,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1244,Z5145,Z1244,Z1244⟩,⟨Z2207,Z6558,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z7453 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,Z4269,Z675,Z675⟩,⟨(R u85 Z1487 85),(R Z5386 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2429 u112 112),Z6782,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3181,Z7682,Z3181,Z3181⟩⟩,⟨⟨Z815,(R Z4572 u36 36),Z815,Z815⟩,⟨Z1606,(R Z5870 u56 56),Z1606,Z1606⟩,⟨Z2630,(R Z7060 u104 104),Z2630,Z2630⟩,⟨(R Z3314 u112 112),Z7786,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3668,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u70 Z1137 70),Z4913,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u101 Z1901 101),Z6457,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z7354 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z515 27),(R Z3976 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨(R u48 (R u44 Z2236 44) 48),Z6594,(R u48 (R u44 Z2236 44) 48),(R u48 (R u44 Z2236 44) 48)⟩,⟨(R u121 Z2977 121),Z7477,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u70 Z711 70),Z4308,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1521,(R Z5433 u36 36),Z1521,Z1521⟩,⟨(R u48 (R u44 Z2448 44) 48),Z6825,(R u48 (R u44 Z2448 44) 48),(R u48 (R u44 Z2448 44) 48)⟩,⟨Z3203,(R Z7709 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u18 Z896 18),(R Z4677 u56 56),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1651,(R Z6000 u104 104),Z1651,Z1651⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7110 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3385,(R Z7810 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3763,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1184,Z5021,Z1184,Z1184⟩,⟨(R u37 Z1972 37),Z6480,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2856,Z7384,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z583 44),Z4080,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1389 91),Z5321,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),(R Z6628 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),Z7638,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z751,(R Z4408 u56 56),Z751,Z751⟩,⟨Z1540,(R Z5548 u36 36),Z1540,Z1540⟩,⟨Z2553,Z6845,Z2553,Z2553⟩,⟨Z3247,Z7737,Z3247,Z3247⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4747 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6138 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2689,Z7131,Z2689,Z2689⟩,⟨Z3491,Z7843,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1001 18),(R Z4778 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1760 u66 66),Z6158,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2695,Z7136,Z2695,Z2695⟩⟩,⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3787,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u85 Z1190 85),Z5062,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1997 101),Z6487,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2889,Z7423,Z2889,Z2889⟩⟩,⟨⟨Z596,(R Z4108 u56 56),Z596,Z596⟩,⟨(R u27 Z1395 27),Z5340,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u48 Z2333 48),Z6666,(R u48 Z2333 48),(R u48 Z2333 48)⟩,⟨(R Z3099 u108 108),Z7646,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z758,(R Z4432 u36 36),Z758,Z758⟩,⟨Z1545,Z5705,Z1545,Z1545⟩,⟨Z2562,Z6851,Z2562,Z2562⟩,⟨Z3262,(R Z7743 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3593,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1039 u82 82),(R Z4836 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1817,Z6305,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7160,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u70 Z381 70),Z3825,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1233,(R Z5092 u36 36),Z1233,Z1233⟩,⟨(R u74 Z2152 74),Z6526,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2930 121),Z7441,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z654,Z4212,Z654,Z654⟩,⟨(R u91 Z1427 91),(R Z5369 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z6745,Z2382,Z2382⟩,⟨(R u121 Z3143 121),(R Z7665 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u48 Z787 48),Z4520,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R u27 Z1572 27),(R Z5765 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2604,Z6875,Z2604,Z2604⟩,⟨Z3294,Z7767,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 Z1106 18),(R (R Z4890 u8 8) u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1885 37),Z6333,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2795,Z7301,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1250,Z5180,Z1250,Z1250⟩,⟨(R Z2219 u108 108),(R Z6572 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z7459,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4284,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1503,Z5394,Z1503,Z1503⟩,⟨(R u48 (R u44 Z2436 44) 48),Z6788,(R u48 (R u44 Z2436 44) 48),(R u48 (R u44 Z2436 44) 48)⟩,⟨Z3192,Z7695,Z3192,Z3192⟩⟩,⟨⟨(R Z826 u112 112),Z4592,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1622,Z5981,Z1622,Z1622⟩,⟨Z2642,Z7072,Z2642,Z2642⟩,⟨Z3326,Z7791,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3694,Z184,Z184⟩,⟨Z1157,Z4940,Z1157,Z1157⟩,⟨(R u101 Z1939 101),(R Z6464 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2834,(R Z7362 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z541 91),(R Z4008 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),(R Z5264 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),(R Z6606 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),Z7482,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4332 u36 36),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1527,(R Z5454 u36 36),Z1527,Z1527⟩,⟨(R u48 (R u44 Z2453 44) 48),(R Z6831 u104 104),(R u48 (R u44 Z2453 44) 48),(R u48 (R u44 Z2453 44) 48)⟩,⟨Z3209,Z7720,Z3209,Z3209⟩⟩,⟨⟨(R u18 Z906 18),(R Z4696 u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1656,Z6012,Z1656,Z1656⟩,⟨Z2677,Z7116,Z2677,Z2677⟩,⟨Z3441,(R Z7815 u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3551,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1008,(R Z4788 u8 8),Z1008,Z1008⟩,⟨(R Z1786 u36 36),Z6234,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z7141,Z2700,Z2700⟩⟩,⟨⟨Z320,Z3795,Z320,Z320⟩,⟨Z1201,Z5073,Z1201,Z1201⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6493,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2896,Z7428,Z2896,Z2896⟩⟩,⟨⟨Z608,Z4128,Z608,Z608⟩,⟨(R u27 Z1399 27),Z5349,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z6694,Z2348,Z2348⟩,⟨(R Z3103 u108 108),Z7650,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z765,(R Z4456 u56 56),Z765,Z765⟩,⟨Z1550,Z5720,Z1550,Z1550⟩,⟨Z2578,(R Z6857 u104 104),Z2578,Z2578⟩,⟨(R u48 Z3267 48),(R Z7747 u104 104),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1070 85),(R (R Z4849 u8 8) u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1860,Z6313,Z1860,Z1860⟩,⟨Z2771,Z7164,Z2771,Z2771⟩⟩,⟨⟨(R u70 Z390 70),Z3841,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1237,Z5124,Z1237,Z1237⟩,⟨(R u74 Z2163 74),(R Z6540 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2934 121),(R Z7445 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4244,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,(R Z5374 u36 36),Z1447,Z1447⟩,⟨Z2395,Z6767,Z2395,Z2395⟩,⟨Z3158,Z7675,Z3158,Z3158⟩⟩,⟨⟨(R u48 Z796 48),(R Z4540 u56 56),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R u91 Z1586 91),(R Z5776 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2618,Z6880,Z2618,Z2618⟩,⟨Z3301,(R Z7773 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1123 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1891 101),Z6340,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,Z7305,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z501 74),Z3880,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5193,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u48 (R u44 Z2224 44) 48),Z6581,(R u48 (R u44 Z2224 44) 48),(R u48 (R u44 Z2224 44) 48)⟩,⟨(R u57 Z2952 57),(R Z7464 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4299 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1510,(R Z5413 u56 56),Z1510,Z1510⟩,⟨(R u48 (R u44 Z2440 44) 48),Z6792,(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩,⟨Z3196,Z7700,Z3196,Z3196⟩⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨Z1631,Z5989,Z1631,Z1631⟩,⟨Z2647,Z7077,Z2647,Z2647⟩,⟨Z3352,(R Z7803 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3741,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1170 u21 21),Z4979,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1959 37),Z6472,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2841,(R Z7371 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),(R Z4028 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R Z5274 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R Z6614 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7486,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z728,(R Z4355 u56 56),Z728,Z728⟩,⟨Z1532,(R Z5468 u36 36),Z1532,Z1532⟩,⟨(R u121 Z2516 121),Z6836,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3233,Z7726,Z3233,Z3233⟩⟩,⟨⟨(R u27 Z945 27),(R Z4712 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6022,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2681,(R Z7120 u104 104),Z2681,Z2681⟩,⟨Z3447,Z7834,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z4797 u8 8),Z1025,Z1025⟩,⟨Z1791,Z6250,Z1791,Z1791⟩,⟨(R u37 Z2714 37),(R Z7146 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3811,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1212,(R Z5078 u36 36),Z1212,Z1212⟩,⟨(R u121 Z2096 121),(R Z6501 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2906 u104 104),Z7432,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,⟨(R u27 Z1403 27),Z5357,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,Z6710,Z2365,Z2365⟩,⟨(R u57 Z3112 57),Z7655,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z772,Z4472,Z772,Z772⟩,⟨(R u27 Z1554 27),(R Z5739 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2588,(R Z6861 u104 104),Z2588,Z2588⟩,⟨(R u48 Z3274 48),Z7757,(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1079 85),(R Z4854 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1868 u108 108),(R Z6318 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2778 u38 38),Z7169,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z404 u104 104),Z3860,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1241,Z5140,Z1241,Z1241⟩,⟨(R u44 Z2175 44),Z6552,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2938 121),Z7450,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4263,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1475 85),(R Z5379 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2424,Z6774,Z2424,Z2424⟩,⟨Z3174,Z7679,Z3174,Z3174⟩⟩,⟨⟨Z808,(R Z4556 u36 36),Z808,Z808⟩,⟨(R u91 Z1596 91),(R Z5853 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,Z7053,Z2623,Z2623⟩,⟨(R Z3311 u112 112),Z7783,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3661,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1130 85),Z4906,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1896 101),Z6450,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,Z7339,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3884,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5211,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u48 (R u44 Z2230 44) 48),Z6588,(R u48 (R u44 Z2230 44) 48),(R u48 (R u44 Z2230 44) 48)⟩,⟨(R u121 Z2974 121),Z7474,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z4304,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1516,Z5417,Z1516,Z1516⟩,⟨(R u48 Z2444 48),(R Z6821 u104 104),(R u48 Z2444 48),(R u48 Z2444 48)⟩,⟨Z3200,(R Z7706 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u18 Z884 18),Z4644,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1646,Z5996,Z1646,Z1646⟩,⟨Z2662,Z7081,Z2662,Z2662⟩,⟨Z3359,(R Z7807 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3746,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1178 85),(R Z5013 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1969 37),Z6477,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2853,(R Z7375 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),(R Z4044 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),Z5314,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z6622 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7634,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z739,Z4368,Z739,Z739⟩,⟨Z1537,(R Z5504 u56 56),Z1537,Z1537⟩,⟨Z2537,(R Z6840 u104 104),Z2537,Z2537⟩,⟨Z3240,(R Z7733 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z970 91),Z4728,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6124,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2686,Z7127,Z2686,Z2686⟩,⟨Z3472,Z7839,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,(R Z4811 u8 8),Z1035,Z1035⟩,⟨Z1812,Z6272,Z1812,Z1812⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7150 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z349 u69 69),Z3817,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5084 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2117,Z6510,Z2117,Z2117⟩,⟨(R Z2911 u104 104),(R Z7436 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z640,Z4172,Z640,Z640⟩,⟨(R u91 Z1423 91),Z5362,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2378 u112 112),Z6738,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R u121 Z3136 121),(R Z7661 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z776,Z4504,Z776,Z776⟩,⟨(R u27 Z1564 27),(R Z5749 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2592 u82 82),Z6871,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R u48 Z3283 48),Z7761,(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4858 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6326,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,Z7296,Z2788,Z2788⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3866,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1245,Z5146,Z1245,Z1245⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,⟨(R u121 Z2942 121),Z7455,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z681,Z4271,Z681,Z681⟩,⟨(R u85 Z1493 85),Z5387,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2430 u112 112),Z6783,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3183,(R Z7689 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z817,(R (R Z4576 u36 36) u56 56),Z817,Z817⟩,⟨Z1608,Z5942,Z1608,Z1608⟩,⟨Z2632,Z7062,Z2632,Z2632⟩,⟨(R Z3315 u112 112),Z7787,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3670,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u70 Z1141 70),Z4919,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6458,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2827 u56 56),Z7356,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3988 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1330 u10 10),(R Z5225 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 (R u44 Z2242 44) 48),Z6596,(R u48 (R u44 Z2242 44) 48),(R u48 (R u44 Z2242 44) 48)⟩,⟨(R u121 Z2978 121),Z7478,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u70 Z712 70),Z4312,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1522,(R Z5439 u56 56),Z1522,Z1522⟩,⟨(R u48 Z2449 48),Z6826,(R u48 Z2449 48),(R u48 Z2449 48)⟩,⟨Z3205,(R Z7710 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u18 Z898 18),(R Z4680 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1652,Z6005,Z1652,Z1652⟩,⟨(R (R Z2673 u36 36) u56 56),Z7112,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3386,(R Z7811 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3780,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u85 Z1186 85),Z5026,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1973 37),Z6482,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2857,Z7385,Z2857,Z2857⟩⟩,⟨⟨(R u44 Z584 44),(R Z4084 u36 36),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1390 91),Z5322,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z6653,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,Z7640,Z3074,Z3074⟩⟩,⟨⟨Z752,Z4412,Z752,Z752⟩,⟨Z1541,(R Z5573 u56 56),Z1541,Z1541⟩,⟨(R u18 Z2554 18),Z6846,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3251,Z7738,Z3251,Z3251⟩⟩,⟨⟨Z989,(R Z4757 u8 8),Z989,Z989⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6140 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2690,Z7132,Z2690,Z2690⟩,⟨Z3495,Z7844,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u18 Z1002 18),(R (R Z4780 u8 8) u56 56),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R Z1761 u66 66),Z6162,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2696,(R Z7137 u104 104),Z2696,Z2696⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z3789,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨Z1193,(R Z5063 u36 36),Z1193,Z1193⟩,⟨(R u101 Z1998 101),Z6488,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2890,Z7424,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z602 74),Z4112,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1396 27),Z5341,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u48 Z2341 48),Z6670,(R u48 Z2341 48),(R u48 Z2341 48)⟩,⟨Z3100,Z7647,Z3100,Z3100⟩⟩,⟨⟨Z759,Z4440,Z759,Z759⟩,⟨Z1546,(R Z5709 u36 36),Z1546,Z1546⟩,⟨Z2568,Z6853,Z2568,Z2568⟩,⟨Z3263,(R Z7744 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1040,(R Z4838 u8 8),Z1040,Z1040⟩,⟨Z1847,Z6309,Z1847,Z1847⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7161,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u70 Z382 70),Z3830,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1234,Z5096,Z1234,Z1234⟩,⟨Z2160,Z6534,Z2160,Z2160⟩,⟨(R u121 Z2931 121),Z7442,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z656,(R Z4216 u36 36),Z656,Z656⟩,⟨(R u91 Z1428 91),Z5370,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u48 Z2388 48),Z6746,(R u48 Z2388 48),(R u48 Z2388 48)⟩,⟨(R u121 Z3144 121),(R Z7666 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4524,Z789,Z789⟩,⟨(R u91 Z1580 91),(R Z5766 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z6876,Z2606,Z2606⟩,⟨Z3295,(R Z7770 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u18 Z1108 18),(R Z4892 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6335,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2797,Z7302,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z489 74),Z3876,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1251,Z5181,Z1251,Z1251⟩,⟨(R Z2220 u108 108),Z6577,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),Z7460,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u70 Z699 70),Z4292,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1504,(R Z5404 u56 56),Z1504,Z1504⟩,⟨(R u48 Z2437 48),Z6789,(R u48 Z2437 48),(R u48 Z2437 48)⟩,⟨Z3193,Z7696,Z3193,Z3193⟩⟩,⟨⟨(R Z827 u112 112),Z4600,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1626,Z5982,Z1626,Z1626⟩,⟨Z2644,Z7073,Z2644,Z2644⟩,⟨Z3339,Z7794,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z185,Z3696,Z185,Z185⟩,⟨Z1158,(R Z4942 u36 36),Z1158,Z1158⟩,⟨(R u101 (R u70 Z1940 70) 101),Z6469,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2837,Z7364,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4012 u8 8) u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),(R Z5269 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2290 37),(R Z6608 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2999,Z7483,Z2999,Z2999⟩⟩,⟨⟨(R u70 Z717 70),Z4348,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1528,(R Z5460 u56 56),Z1528,Z1528⟩,⟨(R u48 (R u44 Z2454 44) 48),Z6833,(R u48 (R u44 Z2454 44) 48),(R u48 (R u44 Z2454 44) 48)⟩,⟨Z3210,Z7721,Z3210,Z3210⟩⟩,⟨⟨(R u18 Z908 18),Z4700,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1657,Z6014,Z1657,Z1657⟩,⟨Z2678,Z7117,Z2678,Z2678⟩,⟨Z3443,(R Z7816 u104 104),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1009,(R (R Z4789 u8 8) u36 36),Z1009,Z1009⟩,⟨(R Z1787 u36 36),Z6235,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),Z7142,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3799,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,Z5075,Z1202,Z1202⟩,⟨(R u57 Z2074 57),Z6494,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2898,Z7429,Z2898,Z2898⟩⟩,⟨⟨(R Z616 u108 108),Z4131,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1400 27),Z5350,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),Z6702,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,Z7651,Z3105,Z3105⟩⟩,⟨⟨Z768,Z4460,Z768,Z768⟩,⟨Z1551,(R Z5721 u56 56),Z1551,Z1551⟩,⟨Z2579,(R Z6858 u104 104),Z2579,Z2579⟩,⟨Z3268,Z7754,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1072 85),(R Z4850 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6315,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7165,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u70 Z391 70),Z3854,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1238,(R Z5134 u56 56),Z1238,Z1238⟩,⟨(R Z2164 u108 108),Z6547,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2935 121),Z7447,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4252,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1469 u21 21),(R Z5376 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2398,Z6770,Z2398,Z2398⟩,⟨Z3167,Z7676,Z3167,Z3167⟩⟩,⟨⟨(R Z798 u8 8),Z4544,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R Z5777 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2619,Z6881,Z2619,Z2619⟩,⟨Z3303,(R Z7774 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨(R u85 (R u70 Z1124 70) 85),(R (R Z4899 u8 8) u56 56),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u101 Z1892 101),Z6341,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,Z7306,Z2803,Z2803⟩⟩,⟨⟨(R u74 Z504 74),Z3881,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5202,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),Z6582,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2953 57),(R Z7465 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4300 u56 56),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1512,(R Z5414 u56 56),Z1512,Z1512⟩,⟨(R u48 (R u44 Z2441 44) 48),Z6818,(R u48 (R u44 Z2441 44) 48),(R u48 (R u44 Z2441 44) 48)⟩,⟨Z3197,Z7702,Z3197,Z3197⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4628,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1635,Z5990,Z1635,Z1635⟩,⟨Z2649,Z7078,Z2649,Z2649⟩,⟨Z3353,(R Z7804 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3742,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1174 u21 21),Z4989,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1960 37),Z6473,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2843,(R Z7372 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z554 91),(R Z4032 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),(R Z5299 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R Z6616 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7487,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z729,(R Z4356 u56 56),Z729,Z729⟩,⟨Z1533,Z5494,Z1533,Z1533⟩,⟨(R u121 Z2519 121),Z6837,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3234,Z7727,Z3234,Z3234⟩⟩,⟨⟨(R u27 Z954 27),(R Z4716 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6110,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2683,Z7122,Z2683,Z2683⟩,⟨Z3456,Z7835,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z4802 u8 8),Z1032,Z1032⟩,⟨Z1799,Z6254,Z1799,Z1799⟩,⟨(R u101 Z2729 101),(R Z7147 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z335,Z3813,Z335,Z335⟩,⟨(R Z1222 u8 8),Z5079,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2102 121),(R Z6502 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2908 u104 104),Z7433,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z628,(R Z4152 u36 36),Z628,Z628⟩,⟨(R u27 Z1404 27),(R Z5359 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z6733,Z2374,Z2374⟩,⟨(R u57 Z3117 57),Z7657,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z773,Z4492,Z773,Z773⟩,⟨(R u27 Z1558 27),(R Z5743 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2589 u82 82),(R Z6862 u104 104),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R u48 Z3276 48),Z7758,(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1081 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6319 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7170,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨Z1242,Z5142,Z1242,Z1242⟩,⟨(R u44 Z2179 44),Z6554,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2939 121),Z7451,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z671,Z4264,Z671,Z671⟩,⟨(R u85 Z1481 85),(R Z5380 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2425,Z6776,Z2425,Z2425⟩,⟨Z3178,Z7680,Z3178,Z3178⟩⟩,⟨⟨Z809,(R Z4560 u36 36),Z809,Z809⟩,⟨(R u91 Z1597 91),(R Z5857 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,Z7058,Z2626,Z2626⟩,⟨Z3312,Z7784,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3663,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z4909,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u101 Z1898 101),Z6454,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2817,(R Z7345 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3886,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5216,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),Z6590,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),Z7475,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4305,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1518,Z5431,Z1518,Z1518⟩,⟨(R u48 (R u44 Z2446 44) 48),Z6823,(R u48 (R u44 Z2446 44) 48),(R u48 (R u44 Z2446 44) 48)⟩,⟨Z3201,(R Z7707 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u18 Z887 18),Z4648,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1648,(R Z5998 u104 104),Z1648,Z1648⟩,⟨(R (R Z2668 u36 36) u56 56),Z7107,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3382,(R Z7808 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3747,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,(R Z5018 u36 36),Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z6478,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2854,(R Z7376 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z560,Z4056,Z560,Z560⟩,⟨(R u91 Z1387 91),Z5316,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R Z6624 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7635 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,Z4380,Z747,Z747⟩,⟨Z1538,(R Z5542 u36 36),Z1538,Z1538⟩,⟨Z2541,Z6842,Z2541,Z2541⟩,⟨Z3245,Z7735,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z971 91),Z4732,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨Z2687,Z7128,Z2687,Z2687⟩,⟨Z3473,Z7840,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u82 82),(R (R Z4822 u8 8) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1813,Z6274,Z1813,Z1813⟩,⟨(R u101 Z2738 101),(R Z7151 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z350 u69 69),Z3818,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5085,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2128 44),Z6512,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2926 57),Z7438,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z642,(R Z4176 u56 56),Z642,Z642⟩,⟨(R u91 Z1424 91),(R Z5363 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u112 112),Z6739,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R u121 Z3137 121),(R Z7662 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z777,Z4508,Z777,Z777⟩,⟨(R u27 Z1565 27),Z5750,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u82 82),Z6872,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R Z3286 u56 56),Z7763,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4862 u8 8) u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6327,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,Z7297,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3868,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1246,(R (R Z5153 u36 36) u56 56),Z1246,Z1246⟩,⟨Z2211,Z6562,Z2211,Z2211⟩,⟨(R u121 Z2943 121),Z7456,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z687,Z4272,Z687,Z687⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨(R Z2431 u112 112),Z6784,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3186,Z7691,Z3186,Z3186⟩⟩,⟨⟨Z820,(R Z4580 u36 36),Z820,Z820⟩,⟨Z1617,Z5958,Z1617,Z1617⟩,⟨Z2633,Z7067,Z2633,Z2633⟩,⟨(R Z3316 u112 112),Z7788,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z172,Z3689,Z172,Z172⟩,⟨Z1148,(R Z4927 u36 36),Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z6459,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2829 u56 56),Z7357,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4000 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1345 74),Z5241,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6598,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7479,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,Z4316,Z713,Z713⟩,⟨Z1524,Z5441,Z1524,Z1524⟩,⟨(R u48 Z2450 48),Z6827,(R u48 Z2450 48),(R u48 Z2450 48)⟩,⟨Z3206,(R Z7711 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u18 Z901 18),Z4684,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1653,Z6006,Z1653,Z1653⟩,⟨Z2674,Z7113,Z2674,Z2674⟩,⟨Z3388,(R Z7812 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3783,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u85 Z1187 85),Z5033,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1974 37),Z6484,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2858,Z7386,Z2858,Z2858⟩⟩,⟨⟨(R u44 Z585 44),Z4088,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1392 91),(R Z5323 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,Z6662,Z2325,Z2325⟩,⟨Z3089,Z7642,Z3089,Z3089⟩⟩,⟨⟨Z754,Z4416,Z754,Z754⟩,⟨Z1542,Z5595,Z1542,Z1542⟩,⟨(R u18 Z2557 18),Z6847,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3258,Z7739,Z3258,Z3258⟩⟩,⟨⟨(R u18 Z992 18),(R (R Z4764 u8 8) u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z1737 u38 38),Z6150,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2691,Z7133,Z2691,Z2691⟩,⟨Z3539,Z7846,Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37215 ok37215)
