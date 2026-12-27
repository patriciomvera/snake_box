import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s40189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002361) (lf 7231970450385677025328) (lf 57349)) (node (lf 11745419399) (lf 109964250529850) (lf 11745419399) (lf 11745419399)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208364209916567371846) (lf 7305703363693911605260) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 7379454317793767399558) (lf 3391797) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458762415) (lf 83572547747864) (lf 131404458762415) (lf 131404458762415)) (node (lf 22549364814) (lf 1080987067951611956) (lf 22549364814) (lf 22549364814)) (node (lf 1925347) (lf 130852622024736) (lf 1925347) (lf 1925347))) (node (node (lf 120409073901723) (lf 3309933) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 125357748519012) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 1117024664016584800) (lf 14698569883) (lf 14698569883)) (node (lf 1666398940121808978) (lf 90170691190816) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 88521357631633) (lf 878288799225069596) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523358271) (lf 1144000075715149852) (lf 8523358271) (lf 8523358271)) (node (lf 8657838175) (lf 8560136001704948105224) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658419804) (lf 6936696432321592819738) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597575) (lf 141303956250817) (lf 8781650074967428808752) (lf 1597575)) (node (lf 97318121824421) (lf 1144021520621748288) (lf 97318121824421) (lf 97318121824421)) (node (lf 7896134315035445444742) (lf 9372080988917983051816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 8117459182130410602508) (lf 1908841) (lf 1908841))) (node (node (lf 97317584773261) (lf 3408193) (lf 97317584773261) (lf 97317584773261)) (node (lf 132504104607919) (lf 1116978479159509020) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241820741) (lf 1008916280579457088) (lf 6241820741) (lf 6241820741)) (node (lf 132507057823949) (lf 127555160834096) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 51131384569869) (lf 3187075) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 1117015862554853472) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 7231754255613330292744) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852564533) (lf 127554355527716) (lf 7852564533) (lf 7852564533))) (node (node (lf 123705863905425) (lf 109964250300446) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325151) (lf 9298023790048298139676) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564941984) (lf 90169349013516) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653501) (lf 8560280126788628873242) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 8560181070686570725444) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 1117009268907638868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 139651399532588) (lf 876635) (lf 876635)) (node (lf 132506789404841) (lf 1310752) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 102264245534764) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1008922878186094676) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735783) (lf 122059079008326) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 990895282651873420) (lf 107212988088350) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860061) (lf 9150395792063801491480) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 140746616209416) (lf 1826911) (lf 1826911)) (node (lf 13872528070710125199416) (lf 122058407919676) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 29140078370853) (lf 1144021519011135528) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 9150620974244193681436) (lf 141300197744817) (lf 141300197744817)) (node (lf 64328477483077) (lf 107761535320076) (lf 64328477483077) (lf 64328477483077)) (node (lf 70927023595583) (lf 8560181050895361425440) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1188972293469052934) (lf 3326241) (lf 8781641079862801956934) (lf 1188972293469052934)) (node (lf 59927477755949) (lf 1144037463741677664) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906611405) (lf 1008916279371497518) (lf 15906611405) (lf 15906611405)) (node (lf 8855486620552901755048) (lf 108861986488346) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 101715631349897) (lf 3309923) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 1135006071808557108) (lf 1515577) (lf 1515577)) (node (lf 1549304248956272724) (lf 136355549610104) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303419363565) (lf 140753058660456) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8191210140627843104918) (lf 16107724944) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 9150593950447406153752) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579599) (lf 8117288043145546956808) (lf 140202699579599) (lf 140202699579599)) (node (lf 16980598971) (lf 130855172161606) (lf 16980598971) (lf 16980598971))) (node (node (lf 810740302977712260) (lf 1008913530592428078) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 9445602264933327044768) (lf 8265006123018195828766) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134705812644005) (lf 6051252709085342334988) (lf 134705812644005) (lf 134705812644005)) (node (lf 1153061708313116862) (lf 8117414159328276348964) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 548869) (lf 141304358969585) (lf 8191237171017337569328) (lf 548869)) (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 1144024267790204968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777123) (lf 7231970430594467725324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 756690508969213980) (lf 1450033) (lf 1450033)) (node (lf 2752608) (lf 8265006138411358617658) (lf 2752608) (lf 2752608)) (node (lf 59930565189677) (lf 107763145932836) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 981886983818403986) (lf 3482023) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 138551888052348) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057755) (lf 9372063005305799114848) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056419) (lf 108862389141536) (lf 2056419) (lf 2056419))) (node (node (lf 106113677910169) (lf 878307490923020316) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 7084360458003596869660) (lf 4228243487) (lf 4228243487)) (node (lf 8657838173) (lf 8117459179931387346952) (lf 8657838173) (lf 8657838173)) (node (lf 114852565098911132447113276) (lf 8117306067439661121562) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 873787397950718084) (lf 9482770506747171700928) (lf 8117450201319434911804) (lf 873787397950718084)) (node (lf 128104984289447) (lf 125357748936804) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 131953475354668) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738601) (lf 8191345237617185357836) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96767761850508) (lf 3547567) (lf 96767761850508) (lf 96767761850508)) (node (lf 132503030800529) (lf 1008893187614048286) (lf 132503030800529) (lf 132503030800529)) (node (lf 1098999269653364932) (lf 1144024269400817728) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135039063399416036) (lf 108864268189756) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 103914654638235) (lf 3416479) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845856923) (lf 1117018061578109028) (lf 16845856923) (lf 16845856923)) (node (lf 123709890928845) (lf 1114120) (lf 123709890928845) (lf 123709890928845)) (node (lf 16712114389) (lf 103365904662576) (lf 16712114389) (lf 16712114389))) (node (node (lf 8264866511433774596240) (lf 1116999920575774750) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 70922862567473) (lf 1144024266984898588) (lf 70922862567473) (lf 70922862567473)) (node (lf 106993846205060452603936802) (lf 108861046964236) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 139104664395965) (lf 6936714450018637217824) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 8707854102468317904964) (lf 2617319431)) (node (lf 8560118009301034123400) (lf 1026938375871692886) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794253) (lf 1144031961552699436) (lf 1794253) (lf 1794253)) (node (lf 136905372803301) (lf 1605700) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10671546515) (lf 3293521) (lf 10671546515) (lf 10671546515)) (node (lf 134153036562613) (lf 123154966773804) (lf 134153036562613) (lf 134153036562613)) (node (lf 122060220711062) (lf 1008923977697722454) (lf 122060220711062) (lf 122060220711062)) (node (lf 132507191861423) (lf 140750776959046) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 34636831121435) (lf 107214867136570) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738221912093) (lf 1008916277895102488) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 96766150443016) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410180968632) (lf 140750105870396) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88253503491431971867082756) (lf 107215269134380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728441) (lf 9298275991627431346204) (lf 141300197728441) (lf 141300197728441)) (node (lf 107598678076773038304280612) (lf 127552744914956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14093889002892771967038) (lf 9445723845626832846880) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 92919001325703) (lf 3375401) (lf 9445732873716808532038) (lf 92919001325703)) (node (lf 59926403915789) (lf 1135032463510175844) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1144046258425413678) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 129752707727386) (lf 1925227) (lf 1925227))) (node (node (lf 101165338640520) (lf 3359079) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639541) (lf 1008908580776837178) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 1144052857240010876) (lf 6376104027) (lf 6376104027)) (node (lf 141303419363505) (lf 87971265249306) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1318945) (lf 878287699444989976) (lf 1318945) (lf 1318945)) (node (lf 139101174472861) (lf 8264898035527627112476) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 7305649318299359805448) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16846250171) (lf 129757136912476) (lf 16846250171) (lf 16846250171))) (node (node (lf 1026919682161262724) (lf 1135014320159031342) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 8412724190796216795166) (lf 680003) (lf 680003)) (node (lf 130307497435301) (lf 8560009903114404757516) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023841377) (lf 8117450188125295378468) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 548871) (lf 141304358772929) (lf 8191246178216592326704) (lf 548871)) (node (lf 57727649128485) (lf 954870336271843392) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 9298167911833444024360) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 8707709956493916209164) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887652997285959254020) (lf 3473719) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 837755302262030364) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 131954818629690) (lf 14295916691) (lf 14295916691)) (node (lf 1639370194860933164) (lf 127554355527716) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 33537319477275) (lf 3539315) (lf 33537319477275) (lf 33537319477275)) (node (lf 1414197357364871227) (lf 1026937272937513044) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 68725987057693) (lf 1117024664419237990) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007157) (lf 130852622024736) (lf 2007157) (lf 2007157))) (node (node (lf 123708011454623) (lf 1008913529384468508) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 9297969746852769595420) (lf 12953575599) (lf 12953575599)) (node (lf 794657) (lf 8560280116893024223240) (lf 794657) (lf 794657)) (node (lf 141304224768189) (lf 8560081968405024210970) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630585349) (lf 9482761497348356702400) (lf 9445615774628938547260) (lf 4630585349)) (node (lf 128104984289445) (lf 16107765955) (lf 128104984289445) (lf 128104984289445)) (node (lf 127556839325892) (lf 1135009369000722476) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621361843598311464) (lf 9445723834631716569100) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 10403111059) (lf 3260741) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026295952) (lf 109962438246440) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1098999269653364932) (lf 9298167925027583557696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135039063399366860) (lf 108864805060676) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 121508719730843) (lf 3383707) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 1135043455203901560) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218653) (lf 103363220307976) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549813) (lf 122057602613296) (lf 16980549813) (lf 16980549813))) (node (node (lf 8265006124671490523280) (lf 878307491728326696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96716463925156082222497824) (lf 1080987066340999196) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772475619) (lf 129751768203276) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345000124) (lf 9445471644047699640352) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 8781650085962545086532) (lf 11208302727)) (node (lf 15704899746) (lf 1144031966183538774) (lf 15704899746) (lf 15704899746)) (node (lf 1925327) (lf 1144037459110920236) (lf 1925327) (lf 1925327)) (node (lf 136904835899561) (lf 1900648) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642887) (lf 3244381) (lf 14429642887) (lf 14429642887)) (node (lf 1396149973103722518) (lf 109962840899630) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 5839167513) (lf 131956429357152) (lf 5839167513) (lf 5839167513)) (node (lf 140203773255855) (lf 130856648556636) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 105014166282395) (lf 13423370384) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 1144024266716463128) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 120955406614536) (lf 123710025195679) (lf 123710025195679)) (node (lf 2056315) (lf 127556503011396) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044227608580) (lf 123158389325868) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115288670369) (lf 8264898036627138740254) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425509) (lf 5903651734897633214476) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358887615) (lf 7231916400593078714404) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92919001391241) (lf 3440941) (lf 8781650099156684619868) (lf 92919001391241)) (node (lf 61026184060967) (lf 1135033563021803622) (lf 61026184060967) (lf 61026184060967)) (node (lf 6375989319) (lf 1080966177230372916) (lf 6375989319) (lf 6375989319)) (node (lf 13355992209000642732130) (lf 96767761055776) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 32437673631771) (lf 3211625) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 1008911879311720512) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 1080987070099095636) (lf 6376087579) (lf 6376087579)) (node (lf 141303419314353) (lf 107762474844186) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 53330676293663) (lf 954870333587488792) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 9150341751067296202780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 8117360100739585015816) (lf 1843297) (lf 1843297)) (node (lf 70926889607277) (lf 130856782774366) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6912548903) (lf 954870335466537012) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 1008898681950535720) (lf 1728707) (lf 1728707)) (node (lf 8707908163813707907236) (lf 7231862344203410636812) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023611969) (lf 8117459195324550135844) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1335429) (lf 141304224686305) (lf 8560280138883256778800) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 1035935129564659776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127008023060679) (lf 1117024660258488360) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071984270166999206) (lf 8560172032700990390284) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112160656195725) (lf 3522875) (lf 112160656195725) (lf 112160656195725)) (node (lf 106114751783081) (lf 963856091828633628) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 1080987068354265146) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057873125) (lf 107763951239216) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 51131384569883) (lf 3424633) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 1008923973939626070) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861148) (lf 76974940848136) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131061) (lf 107763145932836) (lf 8121131061) (lf 8121131061))) (node (node (lf 106113677893777) (lf 1135014318951071772) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 1080966175619760156) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 8781695088973470040072) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224719085) (lf 8117450182627737239578) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8560280145480326545468) (lf 9463472261)) (node (lf 101716705222793) (lf 963886881576763476) (lf 101716705222793) (lf 101716705222793)) (node (lf 127556839309448) (lf 1135012667535654956) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108608659657) (lf 8707908114877520871436) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1116985076229275688) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 1144046259633373248) (lf 5839052823) (lf 5839052823)) (node (lf 13503584176538450182222) (lf 129755526299716) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 121508719730829) (lf 3277185) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504349) (lf 900805697581842456) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344028) (lf 122054918258696) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298276040562678857908) (lf 140749300564016) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15235063971) (lf 1026927928699289640) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 8486529180390187106332) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731139264581) (lf 87970325725196) (lf 57731139264581) (lf 57731139264581)) (node (lf 2089087) (lf 8781442900588476366880) (lf 2089087) (lf 2089087)))) (node (node (node (lf 891803995751907463) (lf 3490077) (lf 8781713136357328388164) (lf 891803995751907463)) (node (lf 33538393350181) (lf 131956428505155) (lf 33538393350181) (lf 33538393350181)) (node (lf 1053962173398220994) (lf 139654083887148) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132506789159081) (lf 90170288537626) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2214797321) (lf 3162463) (lf 2214797321) (lf 2214797321)) (node (lf 1564839) (lf 864790094165835828) (lf 1564839) (lf 1564839)) (node (lf 8120967253) (lf 131956697792612) (lf 8120967253) (lf 8120967253)) (node (lf 9372026984762365821102) (lf 130856782774366) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606218076311) (lf 125357412974692) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187765) (lf 9150539907251877609496) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025097375) (lf 130851011411976) (lf 123710025097375) (lf 123710025097375)) (node (lf 8523833403) (lf 120959567364166) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517145063557) (lf 136352529055788) (lf 99517145063557) (lf 99517145063557)) (node (lf 7121298999747529801888) (lf 131951998894110) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134706081112293) (lf 8117261023746805940236) (lf 134706081112293) (lf 134706081112293)) (node (lf 140203773386943) (lf 8707655926492527198244) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 6198790635083801870468) (lf 3522863) (lf 9445777922907221852254) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 1135043458626453624) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 9298023803242437673012) (lf 16040714439) (lf 16040714439)) (node (lf 1941739) (lf 120957017227296) (lf 1941739) (lf 1941739))) (node (node (lf 85232590957988797898440714) (lf 3178861) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622761) (lf 1144019868133081152) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 1080987070233313366) (lf 14832853147) (lf 14832853147)) (node (lf 1153054011731804336) (lf 127553684439066) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10625756950164884652056) (lf 131954482806808) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 864776894657429532) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 8781442887394336833544) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492541) (lf 140753058660456) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11342766215) (lf 1116999922052169780) (lf 11342766215) (lf 11342766215)) (node (lf 1459212463387459588) (lf 1080966176425066536) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 8707854084876131860516) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 90117) (lf 141304359002353) (lf 8707709976285125509168) (lf 90117)) (node (lf 15503581351) (lf 954870335869190202) (lf 15503581351) (lf 15503581351)) (node (lf 125908377247941) (lf 954873083440300072) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208364209916567371814) (lf 8117360102938608271372) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 7379454317793767399556) (lf 3424565) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040452263) (lf 109961364504600) (lf 16040452263) (lf 16040452263)) (node (lf 2752590) (lf 9298167918430513791028) (lf 2752590) (lf 2752590)) (node (lf 2056427) (lf 140748226822176) (lf 2056427) (lf 2056427))) (node (node (lf 837756402579759250) (lf 3162479) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 126457260146790) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 1135039062526099552) (lf 16846119067) (lf 16846119067)) (node (lf 2056437) (lf 96767761055776) (lf 2056437) (lf 2056437))) (node (node (lf 106113677910173) (lf 878294296783290396) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 900815593455075356) (lf 4228341807) (lf 4228341807)) (node (lf 6510338081) (lf 8781496930589865377800) (lf 6510338081) (lf 6510338081)) (node (lf 114852675792889672658419772) (lf 8117288053041151606810) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335443) (lf 141303956119745) (lf 8707908134668730171440) (lf 1335443)) (node (lf 92919941079177) (lf 116561655914580) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 837768490630152236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 8560181039900245147660) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 97317584773257) (lf 3440961) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030849681) (lf 1134992877669023772) (lf 132503030849681) (lf 132503030849681)) (node (lf 7852499029) (lf 131954818678848) (lf 7852499029) (lf 7852499029)) (node (lf 139104396091597) (lf 129754184122416) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478164998020239958042) (lf 3219847) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325083) (lf 1135030261064368224) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766869) (lf 8559919828922833928200) (lf 139103053766869) (lf 139103053766869)) (node (lf 7852433461) (lf 129753378816036) (lf 7852433461) (lf 7852433461))) (node (node (lf 123708011454617) (lf 954870333990141982) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 131954818383900) (lf 1581121) (lf 1581121)) (node (lf 140752589668512) (lf 96766418878476) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224522429) (lf 9445723842328297963546) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 9445624786226239815748) (lf 13221798021)) (node (lf 8560118009301034123428) (lf 1135023667417153620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12175328519692063621130) (lf 131955623100460) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136904835915977) (lf 1343524) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460773) (lf 105562780467244) (lf 134702859460773) (lf 134702859460773)) (node (lf 122060220809414) (lf 131955624050772) (lf 122060220809414) (lf 122060220809414)) (node (lf 132507192058031) (lf 127556637229126) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 990895282853224588) (lf 107213659177000) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221977645) (lf 900822190256504856) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 84671522357256) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956283625) (lf 127555966140476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 55528357437477) (lf 107214463729708) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 1117024659453181980) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139018789) (lf 108861046964236) (lf 57731139018789) (lf 57731139018789)) (node (lf 14093889002893577404478) (lf 9445624766435030515744) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1188972293469052932) (lf 3195173) (lf 9445723866517553774662) (lf 1188972293469052932)) (node (lf 59926672416781) (lf 1035953271707844708) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 1117002670428586030) (lf 14832738445) (lf 14832738445)) (node (lf 9150634525732254580904) (lf 120956614574106) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 828750302635278472) (lf 3375461) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 864793392700719162) (lf 4362543157) (lf 4362543157)) (node (lf 1549291054145634328) (lf 138554572865660) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 132507192107185) (lf 130857722298476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 999903581619609754) (lf 136352529252472) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139100906021021) (lf 1144046256949018648) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 9445453616455050592264) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816747) (lf 140750776959046) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026919682362613922) (lf 1026927929101942830) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9445602263833815416992) (lf 131954818400286) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474179749) (lf 6936696424625011425292) (lf 128108474179749) (lf 128108474179749)) (node (lf 1148555359906676926) (lf 8707709969688055742500) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 90119) (lf 141304358969537) (lf 8707746005082144538672) (lf 90119)) (node (lf 26940786663433) (lf 1135014320964337722) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 8412724196293774934056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608643271) (lf 7305757406889440149516) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1206980094170578948) (lf 3359031) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 85771571003420) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 1080969476167958586) (lf 5839167571) (lf 5839167571)) (node (lf 68726792478765) (lf 108862657576996) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 981886983952621714) (lf 3359091) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9150449853405299277976) (lf 139651399680126) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 51133398294557) (lf 9372081019704308629600) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056403) (lf 120957017227296) (lf 2056403) (lf 2056403))) (node (node (lf 123705863954585) (lf 109964250284060) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341871) (lf 900818891990007836) (lf 8523341871) (lf 8523341871)) (node (lf 6510321697) (lf 8560181037701221892104) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792886373586534460) (lf 8191093043734633545754) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1089541) (lf 9482770506747171569856) (lf 8560172059089269456956) (lf 1089541)) (node (lf 128104447402121) (lf 126457260564582) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 1135006070465789996) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598311524) (lf 8560280119092047478796) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 96767761850504) (lf 3178821) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607889) (lf 1116979578671136798) (lf 132504104607889) (lf 132504104607889)) (node (lf 120960574963908) (lf 8412724209487914467392) (lf 120960574963908) (lf 120960574963908)) (node (lf 1080994218402152652) (lf 120958896275516) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 121506840682651) (lf 3441021) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261210) (lf 136355549151352) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218709) (lf 87970057289736) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114357) (lf 107763951239216) (lf 16712114357) (lf 16712114357))) (node (node (lf 8265006124671624773784) (lf 1144021518340046878) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 8265096193911231774748) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023779) (lf 120955675049996) (lf 15504023779) (lf 15504023779)) (node (lf 139104127525053) (lf 8117306070738196004896) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764803079) (lf 3260685) (lf 8781641078763290329156) (lf 4764803079)) (node (lf 8560118009301034107016) (lf 131955758227542) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925325) (lf 1026943867054456876) (lf 1925325) (lf 1925325)) (node (lf 132506789388489) (lf 1622086) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14429642899) (lf 3342673) (lf 14429642899) (lf 14429642899)) (node (lf 134152768102564) (lf 16107307052) (lf 134152768102564) (lf 134152768102564)) (node (lf 999917328870719638) (lf 131955758268502) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140203773485231) (lf 122060555403356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52229017165851) (lf 107215269789760) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311917) (lf 131954818351128) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664186958) (lf 103363220307976) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140754200461496) (lf 108864805060676) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88255274414894044227608610) (lf 13423370284) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557105825) (lf 9372062967922403770396) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678058756990325784612) (lf 129751768203276) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304358985967) (lf 8707863089876363362336) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 110511187370119) (lf 3408169) (lf 8781695123058330501190) (lf 110511187370119)) (node (lf 59927477723149) (lf 1144039662764933220) (lf 59927477723149) (lf 59927477723149)) (node (lf 647239) (lf 7084387492795500675124) (lf 647239) (lf 647239)) (node (lf 7449976939) (lf 130852219371546) (lf 7449976939) (lf 7449976939))) (node (node (lf 828750302635278472) (lf 3408231) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 1116994971833925690) (lf 4362543145) (lf 4362543145)) (node (lf 6241869907) (lf 8265105231896812109908) (lf 6241869907) (lf 6241869907)) (node (lf 141303419347177) (lf 90170288537626) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 18144022470681) (lf 107212584615960) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971869) (lf 8412471988117571960860) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 8117306057544056471560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846119099) (lf 130856648556636) (lf 16846119099) (lf 16846119099))) (node (node (lf 1026919682362613892) (lf 878304193998700596) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 811075) (lf 1080987066475216926) (lf 811075) (lf 811075)) (node (lf 134705543946405) (lf 9445453618654073847820) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023841345) (lf 8191237164420267802660) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 548883) (lf 141304224751857) (lf 8560181059691454447664) (lf 548883)) (node (lf 57727112224777) (lf 963877535526600768) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504854511682) (lf 9371954888128416448552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407143526599) (lf 8781496932788888633356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 85771571798148) (lf 3359035) (lf 85771571798148) (lf 85771571798148)) (node (lf 1369121227842879528) (lf 864776900026302492) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698602707) (lf 1144024268998164538) (lf 14698602707) (lf 14698602707)) (node (lf 1639378441399517228) (lf 129753378816036) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 51129505521691) (lf 3252619) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751533025091610) (lf 131955623592020) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 68725718556701) (lf 1135043461646352504) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389599349) (lf 140748226822176) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223381137) (lf 1026927927893983260) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575583) (lf 7084387479601361141788) (lf 12953575583) (lf 12953575583)) (node (lf 8657838113) (lf 9445723832432693313544) (lf 8657838113) (lf 8657838113)) (node (lf 139105067180253) (lf 8707655920994969059354) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8117459208518689669180) (lf 2483134469)) (node (lf 101716168319113) (lf 136352865214584) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514207752328) (lf 1008911876090232876) (lf 110514207752328) (lf 110514207752328)) (node (lf 1621361843598295080) (lf 8560289126291302236172) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 14161207443) (lf 3293509) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880016) (lf 954855489643642920) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 134155184283844) (lf 9371954901322555981888) (lf 134155184283844) (lf 134155184283844)) (node (lf 1957999) (lf 120959433146436) (lf 1957999) (lf 1957999))) (node (node (lf 103914654638221) (lf 3408255) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 1144050654458658936) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 107761266884616) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547861) (lf 127555160834096) (lf 16443547861) (lf 16443547861))) (node (node (lf 1335331) (lf 109964250382376) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 9150593952646429409308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007331) (lf 130851279847436) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513899808129212) (lf 7305703374689027883040) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 9445732872617296904260) (lf 13355786375)) (node (lf 15704998062) (lf 1026943873429831776) (lf 15704998062) (lf 15704998062)) (node (lf 1794243) (lf 131956696973356) (lf 1794243) (lf 1794243)) (node (lf 128108474212521) (lf 1933420) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7895918115861830975622) (lf 3277149) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 1008901983707070510) (lf 1564857) (lf 1564857)) (node (lf 8120967255) (lf 1117015866312949856) (lf 8120967255) (lf 8120967255)) (node (lf 9372026984762366017742) (lf 140752253354076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122606352326811) (lf 116561319952468) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 7896161310237346398232) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 122054918258696) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523849851) (lf 129755526299716) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517145063587) (lf 125357412614188) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197695665) (lf 1080956280149180446) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497681093) (lf 6051225687487578062860) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358756543) (lf 7305703376888051138596) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 9445732885811436437596) (lf 110511187435657)) (node (lf 61027123601455) (lf 136355549569144) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449731143) (lf 9297996781644673400884) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 103364830920736) (lf 16040960235) (lf 16040960235))) (node (node (lf 85231410240267290920763402) (lf 3228009) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639529) (lf 131954281414720) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 9150593983432754987092) (lf 14967087323) (lf 14967087323)) (node (lf 1153054011731837160) (lf 108861986488346) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 35736342732825) (lf 963877532842246168) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135012671898730652) (lf 783712100156801052) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6510338141) (lf 8191147077034557440008) (lf 6510338141) (lf 6510338141)) (node (lf 68727732019293) (lf 140752387571806) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6912598055) (lf 1008913530995081268) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 131952669982760) (lf 1859779) (lf 1859779)) (node (lf 9003056068993060733092) (lf 7305649320498383061004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70926889590881) (lf 8707755005684329529380) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 8707854091473201627184) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 131954483134528) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127008023109831) (lf 1135039058768003112) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044962122311188646) (lf 8707745985290935238668) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112160656171140) (lf 3195197) (lf 112160656171140) (lf 112160656171140)) (node (lf 97318524493969) (lf 1008892088102420508) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 9298167921729048674362) (lf 1744981) (lf 1744981)) (node (lf 139104396091627) (lf 108863462883376) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 33537319477261) (lf 3449251) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001528627387) (lf 1117010364996714582) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492372788973043740) (lf 76974940848136) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389566565) (lf 108862657576996) (lf 8389566565) (lf 8389566565))) (node (node (lf 123705863938193) (lf 1144021518205829148) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325179) (lf 9297996768450533867548) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474209) (lf 1146892) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719069) (lf 8560172040397571784730) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 8781641074365243818044) (lf 11074084997)) (node (lf 128105521225897) (lf 1008922877850550356) (lf 128105521225897) (lf 128105521225897)) (node (lf 745551) (lf 1144019866924613676) (lf 745551) (lf 745551)) (node (lf 128108608659625) (lf 8781695091172493295628) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2080579607) (lf 3227975) (lf 2080579607) (lf 2080579607)) (node (lf 11363716799950966136868) (lf 1134999474738790440) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609976631495) (lf 9298276011418640646208) (lf 122609976631495) (lf 122609976631495)) (node (lf 13503516619794991923246) (lf 130855037943876) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 990879889489084556) (lf 3309953) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860085) (lf 8264898033328603856920) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811278492) (lf 127552476479496) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2039929) (lf 107764756545596) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 131954482937896) (lf 1368227) (lf 1368227)) (node (lf 96718788228420168508112928) (lf 9150611967044938924060) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 59930162520101) (lf 90169349013516) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023824991) (lf 7305757417884556427296) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 1122313) (lf 3359007) (lf 8191345269503022563398) (lf 1122313)) (node (lf 26941055082509) (lf 131956429316192) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738501) (lf 1135043453861691436) (lf 14832738501) (lf 14832738501)) (node (lf 136904835670185) (lf 96767358402586) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3825410057) (lf 3277151) (lf 3825410057) (lf 3825410057)) (node (lf 1564823) (lf 109963243552820) (lf 1564823) (lf 1564823)) (node (lf 6510256153) (lf 1144039663100477540) (lf 6510256153) (lf 6510256153)) (node (lf 9372026984762097385646) (lf 140752387571806) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122608365592731) (lf 126456924602470) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 8265105198911463276568) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 140746616209416) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114833147) (lf 122059079008326) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229469349) (lf 139651063988268) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545776) (lf 1144001175226777630) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307766132933) (lf 8191048000041778364428) (lf 130307766132933) (lf 130307766132933)) (node (lf 1153061709118554334) (lf 8781442902787499622436) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 7379382255801213173892) (lf 3211569) (lf 8781713150650979549278) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 1144050657881211000) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1008916279774150708) (lf 16040845519) (lf 16040845519)) (node (lf 16040943843) (lf 122056528871456) (lf 16040943843) (lf 16040943843))) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 116561655496788) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 9150593984532266614870) (lf 14967070931) (lf 14967070931)) (node (lf 1153054011597586608) (lf 129752707727386) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10625756967207516225564) (lf 1116999920173121560) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 109961632120860) (lf 4362592315) (lf 4362592315)) (node (lf 794719) (lf 7231970428395444469768) (lf 794719) (lf 794719)) (node (lf 70926889361469) (lf 130857722298476) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15503532199) (lf 1135014320561684532) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259480481796) (lf 900825489865179176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273482311) (lf 8707601870102859120652) (lf 57731273482311) (lf 57731273482311)) (node (lf 14167680482238421467232) (lf 8781641061171104284708) (lf 14167680482238421467232) (lf 14167680482238421467232)))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 7305793455477668479024) (lf 155653)) (node (lf 15503515783) (lf 1008913531397734458) (lf 15503515783) (lf 15503515783)) (node (lf 125908377182341) (lf 1008916278968844328) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208337187768711561254) (lf 8560081960708442816524) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 106507) (lf 3473717) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1008889889079164952) (lf 16040583343) (lf 16040583343)) (node (lf 22549364814) (lf 1135039059573309492) (lf 22549364814) (lf 22549364814)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613))) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 16107765904) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 1144046261780856928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007267) (lf 103364830920736) (lf 2007267) (lf 2007267))) (node (node (lf 123705863954589) (lf 878300893853155356) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 8264925057125391384604) (lf 4228341791) (lf 4228341791)) (node (lf 794717) (lf 8117450172732132589576) (lf 794717) (lf 794717)) (node (lf 114852675792889672658288700) (lf 8560009910810986151962) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597587) (lf 141303419248833) (lf 8781695110963702595632) (lf 1597587)) (node (lf 128104447402149) (lf 117661167542358) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 864790088797028396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 8781541968785162420236) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 87970662154376) (lf 3473729) (lf 87970662154376) (lf 87970662154376)) (node (lf 106114751733905) (lf 1144000076923781148) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330785989) (lf 1117002671636545600) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104127590605) (lf 130853695766576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020239958028) (lf 3375485) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16845889723) (lf 1144037460319125600) (lf 16845889723) (lf 16845889723)) (node (lf 121510733455517) (lf 8781280757807751200776) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980582645) (lf 130852890460196) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454609) (lf 1008913529518686238) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862583857) (lf 1117002669220626460) (lf 70922862583857) (lf 70922862583857)) (node (lf 140752589652128) (lf 103363488743436) (lf 140752589652128) (lf 140752589652128)) (node (lf 139104664527069) (lf 9445732849527552720922) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3178765) (lf 8191345268403510935620) (lf 1105927)) (node (lf 8560081976655523119240) (lf 1144030866671910996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695949) (lf 1008923970718318636) (lf 1695949) (lf 1695949)) (node (lf 136904835915945) (lf 1441840) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893319) (lf 3244369) (lf 10268893319) (lf 10268893319)) (node (lf 103366442524836) (lf 13422952492) (lf 103366442524836) (lf 103366442524836)) (node (lf 122060220809366) (lf 1117009269243183188) (lf 122060220809366) (lf 122060220809366)) (node (lf 140203907735759) (lf 129755660517446) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302559) (lf 13087408172) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 8264979098121896673304) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 87970057289736) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 129754989428796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528894308389) (lf 107214866432044) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 1135039057962696732) (lf 106115557171377) (lf 106115557171377)) (node (lf 64328745918501) (lf 120955675049996) (lf 64328745918501) (lf 64328745918501)) (node (lf 14093889002893577273406) (lf 8191345248612301635616) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 84122371432583) (lf 3227941) (lf 8560289158177139441734) (lf 84122371432583)) (node (lf 33538124849165) (lf 131956697751652) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480269) (lf 1144024268192858158) (lf 15906480269) (lf 15906480269)) (node (lf 9150666052579047833768) (lf 122056126218266) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87971199107208) (lf 3391845) (lf 87971199107208) (lf 87971199107208)) (node (lf 3825639465) (lf 109963646206010) (lf 3825639465) (lf 3825639465)) (node (lf 1549304248956256280) (lf 139654084493438) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 141303419363561) (lf 140753327095916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999903581619609750) (lf 138551552508028) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557138589) (lf 756690502258327580) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 6493992579054663139336) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816731) (lf 122060555403356) (lf 17114816731) (lf 17114816731))) (node (node (lf 1026913085091496068) (lf 131954482987054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 1144024267119116318) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 8117288045344570212364) (lf 134706081079493) (lf 134706081079493)) (node (lf 2105473) (lf 8781496945983028166692) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 141304358904033) (lf 8781532981377116962864) (lf 155655)) (node (lf 57727112241161) (lf 1144021520219095098) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 1080987067146305576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407277777095) (lf 8117414146134136815628) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1206988890263601156) (lf 3408183) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 783712106733486108) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 9298023806540972556346) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429613) (lf 120957285662756) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 963886878154211412) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 1080990369707769956) (lf 68725987057749) (lf 68725987057749)) (node (lf 1859795) (lf 127554087092256) (lf 1859795) (lf 1859795))) (node (node (lf 106113677910161) (lf 954870333855924252) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341855) (lf 8412526031313100505116) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313249) (lf 9445624753240890982408) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224768237) (lf 7231916395095520575514) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 872488965) (lf 9482770506746634698944) (lf 8707746011679214305340) (lf 872488965)) (node (lf 101716705222821) (lf 16107765771) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 864793387331960876) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760168) (lf 8707854071681992327180) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 792721505079361672) (lf 3195205) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 864788446912512144) (lf 1134993977180651550) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 134155184283858) (lf 1080987068756918336) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135039063399416012) (lf 127555966140476) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 103914386186381) (lf 3539325) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 138554572406908) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 90169080578056) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549861) (lf 108863462883376) (lf 16980549861) (lf 16980549861))) (node (node (lf 8265006124671624773776) (lf 107213658357800) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862534705) (lf 8265105201110486532124) (lf 70922862534705) (lf 70922862534705)) (node (lf 15772459235) (lf 122055186694156) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513900345131228) (lf 8191093047033168429088) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 9445723865418042146884) (lf 4764917767)) (node (lf 12550791331) (lf 1117010368419266646) (lf 12550791331) (lf 12550791331)) (node (lf 1695939) (lf 131956428505132) (lf 1695939) (lf 1695939)) (node (lf 132506789388457) (lf 1802332) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671546503) (lf 3227993) (lf 10671546503) (lf 10671546503)) (node (lf 134153036538020) (lf 136349106503724) (lf 134153036538020) (lf 134153036538020)) (node (lf 6510272597) (lf 1117010368754810966) (lf 6510272597) (lf 6510272597)) (node (lf 140203773452495) (lf 127558113624156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86441664369572614550798358) (lf 13422952459) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 1117002668952191000) (lf 68723839311901) (lf 68723839311901)) (node (lf 105784551419033653416149022) (lf 107761266884616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 136905574121656) (lf 120959433146436) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88255274378863047984037892) (lf 116561319460908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728433) (lf 9372080982320913285148) (lf 141300197728433) (lf 141300197728433)) (node (lf 130307766132963) (lf 130851279847436) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358985951) (lf 9445732852826087604256) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 92919001325701) (lf 3457321) (lf 9445777909713082318918) (lf 92919001325701)) (node (lf 11068532865974057410596) (lf 131956831969382) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 778319) (lf 8264979113515059462196) (lf 778319) (lf 778319)) (node (lf 8255283307) (lf 140747824168986) (lf 8255283307) (lf 8255283307))) (node (node (lf 101165808427144) (lf 3457383) (lf 101165808427144) (lf 101165808427144)) (node (lf 4362543129) (lf 1135009370343440442) (lf 4362543129) (lf 4362543129)) (node (lf 8255152219) (lf 8412679184486756958292) (lf 8255152219) (lf 8255152219)) (node (lf 132507057856689) (lf 96767358402586) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 35736342749213) (lf 878307490654584856) (lf 35736342749213) (lf 35736342749213)) (node (lf 864795044787683484) (lf 8486258964412544385052) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9371954918370892693662) (lf 8781388844198808289288) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9372081034554964132026) (lf 140752253354076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9298185920734395400222) (lf 1614019) (lf 1614019)) (node (lf 9003074085041039229124) (lf 6493992581253686394892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023808609) (lf 8781532974780047196196) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1106053) (lf 141304224751841) (lf 8781541988576371720240) (lf 1106053)) (node (lf 57727649128457) (lf 1008913531800387648) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027664488512300269574) (lf 1080989266169593896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 8117450174931155845132) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918820095555379332) (lf 3440955) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1369129474381430828) (lf 109961632940060) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134419) (lf 8412670162993851039802) (lf 14430134419) (lf 14430134419)) (node (lf 13429788191944845590572) (lf 130852890460196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 33537051025421) (lf 3375481) (lf 33537051025421) (lf 33537051025421)) (node (lf 1414197357230645274) (lf 1117009265485086804) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 12839492374438441861204) (lf 1144050660901109880) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121131109) (lf 96768029491236) (lf 8121131109) (lf 8121131109))) (node (node (lf 106113677893785) (lf 131954482839580) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 900822190524940316) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490653) (lf 8560289124092278980616) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180221) (lf 7231970438291049119770) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8560181066288524214332) (lf 4630618117)) (node (lf 128105521160357) (lf 138551888470140) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044945627757707400) (lf 131954280759340) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404901) (lf 8781650055176219508748) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161240211) (lf 3342661) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497287824) (lf 1008898685172187176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 1117024661869101120) (lf 1761367) (lf 1761367)) (node (lf 69826438324327) (lf 122058944790596) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 121506840682637) (lf 3473791) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 1144052853481914492) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344076) (lf 108860778528776) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547829) (lf 129754184122416) (lf 16443547829) (lf 16443547829))) (node (node (lf 11208532131) (lf 954870334661230632) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241696) (lf 9298167905236374257692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8634112179769926238370) (lf 140746884644876) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9335178535360133824700) (lf 8117360113933724549152) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3162395) (lf 8781695121958818873412) (lf 13355901063)) (node (lf 15704998050) (lf 1035951072684589152) (lf 15704998050) (lf 15704998050)) (node (lf 1925315) (lf 131956831207468) (lf 1925315) (lf 1925315)) (node (lf 136905372803273) (lf 1949806) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1253401) (lf 3293533) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 131953073455150) (lf 1515687) (lf 1515687)) (node (lf 6510272537) (lf 1135030264822464608) (lf 6510272537) (lf 6510272537)) (node (lf 9372026984762366017710) (lf 127558247841886) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606352326807) (lf 117660831580246) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570745373) (lf 8265096191712208519192) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 127552476479496) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615723) (lf 130855037943876) (lf 8389615723) (lf 8389615723))) (node (node (lf 125905424130211) (lf 126456924258348) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695649) (lf 963857187447603230) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497681061) (lf 6936669403027247153164) (lf 130307497681061) (lf 130307497681061)) (node (lf 140204578824415) (lf 8117360116132747804708) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110512261177481) (lf 3440943) (lf 8707908158857985982556) (lf 110512261177481)) (node (lf 11142328850567662002214) (lf 138554572824700) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 8265006135112823734324) (lf 7449862223) (lf 7449862223)) (node (lf 15906726115) (lf 107762877497376) (lf 15906726115) (lf 15906726115))) (node (node (lf 85232590831888008332066826) (lf 3309929) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 1116998270368809024) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 1080989269122383956) (lf 14832853203) (lf 14832853203)) (node (lf 1085498367919587504) (lf 120956614574106) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 53330676293661) (lf 1008913529116033048) (lf 53330676293661) (lf 53330676293661)) (node (lf 1135011022429913244) (lf 810733698323677212) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6510338141) (lf 8560081958509419560968) (lf 6510338141) (lf 6510338141)) (node (lf 68727732019261) (lf 129757942218856) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11342766243) (lf 1026927929504596020) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 1080962877890134056) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 8117306059743079727116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889590849) (lf 8781541981979301953572) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204359) (lf 141304224555201) (lf 8560289146082511536176) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 1116999922857476160) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127008023044231) (lf 1144046258022760488) (lf 127008023044231) (lf 127008023044231)) (node (lf 1071984270166769830) (lf 8781532961585907662860) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 88520417976457) (lf 3350935) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030849705) (lf 1026906486611935260) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241820755) (lf 9298185936127558189114) (lf 6241820755) (lf 6241820755)) (node (lf 139104127639781) (lf 120958090969136) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 51129505521677) (lf 3473785) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 1026943870007279712) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441811996) (lf 6051162634893771505672) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389566549) (lf 120957285662756) (lf 8389566549) (lf 8389566549))) (node (node (lf 123708011454621) (lf 878300893987373086) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 900825489059872796) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 84671790792716) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719037) (lf 9445615755937240875034) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 8781695117560772362300) (lf 13221568645)) (node (lf 128104984289417) (lf 1026937276360065108) (lf 128104984289417) (lf 128104984289417)) (node (lf 876623) (lf 123158724870188) (lf 876623) (lf 876623)) (node (lf 136905372803303) (lf 9445777877827245113356) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5838675991) (lf 3162443) (lf 5838675991) (lf 5838675991)) (node (lf 1387172460931514421) (lf 1144006673993547816) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609976631447) (lf 9372062987713613070400) (lf 122609976631447) (lf 122609976631447)) (node (lf 13503584176538449985582) (lf 140750642741316) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 990895282853224602) (lf 107212585435160) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064438813) (lf 1008889885857513496) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298154428528259072156) (lf 129751499767816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8121131113) (lf 108864268189756) (lf 8121131113) (lf 8121131113))) (node (node (lf 1859747) (lf 1116999921246863400) (lf 1859747) (lf 1859747)) (node (lf 106115691421857) (lf 9298185919634883772444) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971973) (lf 96766418878476) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023726687) (lf 8117414157129253093408) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1188963496369373188) (lf 3490079) (lf 8560280150977884684358) (lf 1188963496369373188)) (node (lf 59926672416805) (lf 1117015865977405536) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480325) (lf 1144050653250650156) (lf 15906480325) (lf 15906480325)) (node (lf 9150666052579048063176) (lf 103364428267546) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10330428900450345598984) (lf 3318163) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1368215) (lf 1008905282241953844) (lf 1368215) (lf 1368215)) (node (lf 8120868889) (lf 131956832010342) (lf 8120868889) (lf 8120868889)) (node (lf 9372022478413690945710) (lf 129757942218856) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 855771900802187414) (lf 16107307019) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472891) (lf 9150548914451132366872) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612375) (lf 8191047997842755108872) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980599019) (lf 127556637229126) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905424130181) (lf 878307492130979886) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545760) (lf 8412526032412612132894) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307766132901) (lf 8559982881516640485388) (lf 130307766132901) (lf 130307766132901)) (node (lf 1153061709118554302) (lf 7231970443788607258660) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 7379454313395251101828) (lf 3309873) (lf 9445804944504986124382) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 1144052856904466556) (lf 16040468655) (lf 16040468655)) (node (lf 130856783569094) (lf 131954818580532) (lf 130856783569094) (lf 130856783569094)) (node (lf 16846282987) (lf 127554087092256) (lf 16846282987) (lf 16846282987))) (node (node (lf 102814874558611) (lf 3244397) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 117661167124566) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 1080989269927690336) (lf 16846151899) (lf 16846151899)) (node (lf 1007733) (lf 130852219371546) (lf 1007733) (lf 1007733))) (node (node (lf 10625756967207516209176) (lf 1135014318682636312) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592303) (lf 131951864676380) (lf 4362592303) (lf 4362592303)) (node (lf 8657838175) (lf 7305757404690416893960) (lf 8657838175) (lf 8657838175)) (node (lf 68727329366109) (lf 140753327095916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745419427) (lf 1144021519816441908) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 8265006128515753967656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029942616135) (lf 8781388846397831544844) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680482238421270592) (lf 8781650068370359042084) (lf 14167680482238421270592) (lf 14167680482238421270592)))))) (node (node (node (node (node (lf 286725) (lf 141304359002305) (lf 8117450194722365145136) (lf 286725)) (node (lf 8486285992611741450374) (lf 131954483085370) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 131954818482216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208364209916567142438) (lf 8707655913298387664908) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 221195) (lf 3506485) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 131951597060120) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549364814) (lf 1144046258828066868) (lf 22549364814) (lf 22549364814)) (node (lf 68726792478821) (lf 103365099356196) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 981886983952629915) (lf 3309935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 136352864796792) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 2007251) (lf 107762877497376) (lf 2007251) (lf 2007251))) (node (node (lf 88521357598865) (lf 878304192388087836) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341883) (lf 6862999529118679597084) (lf 8523341883) (lf 8523341883)) (node (lf 6510321697) (lf 8191237149027105013768) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672121417788) (lf 6493992588950267789338) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597603) (lf 9482770506747171700960) (lf 7305793462074738245692) (lf 1597603)) (node (lf 97318121824393) (lf 123158725681248) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489704943750) (lf 1008905279020367916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 9445624755439914237964) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96766755176584) (lf 3522881) (lf 96766755176584) (lf 96766755176584)) (node (lf 132504104607913) (lf 954849992085504030) (lf 132504104607913) (lf 132504104607913)) (node (lf 134705007206597) (lf 1135017070146060352) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298240007368016167116) (lf 107764756545596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88521223397517) (lf 3391869) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001528610971) (lf 131956697333860) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053766813) (lf 9445363544462503018504) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114405) (lf 140748495257636) (lf 16712114405) (lf 16712114405))) (node (node (lf 7084274890716363292816) (lf 131954482855966) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221944865) (lf 1135017067730141212) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913040483) (lf 107761535320076) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527037) (lf 6493992592248802672672) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 8560280149878373056580) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 1008923977362178134) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679555) (lf 131955757334572) (lf 1679555) (lf 1679555)) (node (lf 128108608430249) (lf 1540156) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429659287) (lf 3260753) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675520925860) (lf 116557896908844) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211594469526) (lf 1144030867007455316) (lf 118211594469526) (lf 118211594469526)) (node (lf 140203907735727) (lf 130855172161606) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18144022454295) (lf 107214061830190) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311925) (lf 963880281621315608) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 90169080578056) (lf 69825498701855) (lf 69825498701855)) (node (lf 140754200461544) (lf 130854501072956) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 55528894341157) (lf 105557613084716) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171361) (lf 1144046257217454108) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162274341) (lf 122055186694156) (lf 59930162274341) (lf 59930162274341)) (node (lf 115457138711704186097745982) (lf 8560280130087163756576) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92918464454791) (lf 3309861) (lf 8781650087062056714310) (lf 92918464454791)) (node (lf 59927477723173) (lf 1117018065000661092) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970472097415308) (lf 1080987067548958766) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9150666052578913616040) (lf 127553684439066) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 101165808427158) (lf 3457381) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825639449) (lf 954865385248292922) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1144050658216755320) (lf 1794139) (lf 1794139)) (node (lf 132507192074417) (lf 140753461313646) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 999903581552459926) (lf 139651064135806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472885) (lf 900812294920142876) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 6936714436824497684488) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816699) (lf 127558113624156) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526037914533249156) (lf 1116999921649516590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 9150539910550412492830) (lf 581699) (lf 581699)) (node (lf 134706081079461) (lf 8191075021639542636556) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023841401) (lf 7305793448880598712356) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286727) (lf 141304358904001) (lf 8117459201921619902512) (lf 286727)) (node (lf 26940786647049) (lf 109964250579008) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 9150593959243499175976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777063) (lf 8560136003903971360780) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1206988891270258698) (lf 3424567) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 810733704497758236) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 1008916280176803898) (lf 14698586323) (lf 14698586323)) (node (lf 1639378441399517284) (lf 122056797306916) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 18143888236557) (lf 3424627) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 1008922874427998292) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555767837) (lf 1117024664285020260) (lf 53332555767837) (lf 53332555767837)) (node (lf 137455329886418) (lf 129753110380576) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 123705863954577) (lf 963877533110681628) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575611) (lf 1080962877084827676) (lf 12953575611) (lf 12953575611)) (node (lf 1056865) (lf 8191345235418162102280) (lf 1056865) (lf 1056865)) (node (lf 141304224768221) (lf 8191147086930162090010) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 2483101701) (lf 9482770504547611443392) (lf 8781532987974186729532) (lf 2483101701)) (node (lf 97318121808009) (lf 16107765827) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 131953878057004) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004648) (lf 8781641047976964751372) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880040) (lf 864783497096069160) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 134154714497220) (lf 9150593972437638709312) (lf 134154714497220) (lf 134154714497220)) (node (lf 1135037413930598604) (lf 130854501072956) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 121506572230797) (lf 3359103) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 139654084034686) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218701) (lf 96766150443016) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549845) (lf 120958090969136) (lf 16980549845) (lf 16980549845))) (node (node (lf 8265006124671624741008) (lf 878300894658461736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862469153) (lf 8412724189696705167388) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369789603) (lf 127552744914956) (lf 15369789603) (lf 15369789603)) (node (lf 9445872513900345131196) (lf 8781388857392947822624) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 8560289157077627813956) (lf 10134560903)) (node (lf 12483674274) (lf 1135024766928781398) (lf 12483674274) (lf 12483674274)) (node (lf 1794255) (lf 1135030259721961516) (lf 1794255) (lf 1794255)) (node (lf 136904835899593) (lf 1818718) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429708439) (lf 3195229) (lf 14429708439) (lf 14429708439)) (node (lf 516153) (lf 138548129792044) (lf 516153) (lf 516153)) (node (lf 8120885333) (lf 1144031966519083094) (lf 8120885333) (lf 8120885333)) (node (lf 140203773452463) (lf 129757136912476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357615255) (lf 13422952515) (lf 88521357615255) (lf 88521357615255)) (node (lf 33538661785629) (lf 1135017067461705752) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862875) (lf 108860778528776) (lf 140202833862875) (lf 140202833862875)) (node (lf 140754200363192) (lf 122058944790596) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 88255274414891845003001860) (lf 117660831105068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728417) (lf 7822176178857304195102) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108474425541) (lf 140746884644876) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358887647) (lf 6936768495413189017636) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 110511187370117) (lf 3522857) (lf 8560289170271767347292) (lf 110511187370117)) (node (lf 1433647) (lf 1117019164512288870) (lf 1433647) (lf 1433647)) (node (lf 909391) (lf 8412553066105004310580) (lf 909391) (lf 909391)) (node (lf 8255299691) (lf 90170691190816) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 109964048859200) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 9150548947436481200212) (lf 6241869851) (lf 6241869851)) (node (lf 141303419347121) (lf 103364428267546) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 35736342749209) (lf 109964250251288) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671898730676) (lf 1080956280014962716) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9371950412022486253726) (lf 7231916385199915925512) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2072701) (lf 127558247841886) (lf 2072701) (lf 2072701))) (node (node (lf 3154452519) (lf 109964250480692) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 109962437427240) (lf 1630403) (lf 1630403)) (node (lf 9003074085041039229092) (lf 6936714439023520940044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023808577) (lf 9445615761434799013924) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 8191345257408394657840) (lf 1204357)) (node (lf 57728185999369) (lf 1026927930309902400) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736546106338197510) (lf 1080990365681238056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071984270166999238) (lf 8191237151226128269324) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112159850864772) (lf 3506491) (lf 112159850864772) (lf 112159850864772)) (node (lf 1369129474381414440) (lf 954848892573876252) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698569875) (lf 9150539925943575281722) (lf 14698569875) (lf 14698569875)) (node (lf 1639378441399468076) (lf 140748495257636) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 51129237069837) (lf 3408249) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819341499) (lf 1135023663994601556) (lf 12819341499) (lf 12819341499)) (node (lf 12839366271999406669852) (lf 1144052859924365436) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121131093) (lf 103365099356196) (lf 8121131093) (lf 8121131093))) (node (node (lf 123705863938201) (lf 1116999920441557020) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 8412553052910864777244) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 9445732839631948070920) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105067049149) (lf 8117414153830718210074) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 8781541995173441486908) (lf 4630814725)) (node (lf 128104447385737) (lf 139651400097918) (lf 128104447385737) (lf 128104447385737)) (node (lf 127556839325832) (lf 1116998268757737516) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835916005) (lf 9445732841830971326476) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 115459056910483) (lf 3162439) (lf 115459056910483) (lf 115459056910483)) (node (lf 1080969475564830864) (lf 131952670801960) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6376054855) (lf 1135039060378615872) (lf 6376054855) (lf 6376054855)) (node (lf 69826438291503) (lf 127556503011396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 121508719763613) (lf 3539327) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 702645107706527768) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265136760400524181660) (lf 120955406614536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443416757) (lf 130853695766576) (lf 16443416757) (lf 16443416757))) (node (node (lf 1351843) (lf 1008913530189774888) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288176160) (lf 9371954881531346681884) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 84671790792716) (lf 1876069) (lf 1876069)) (node (lf 9445872510601273245884) (lf 8191147090228696973344) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13356032135) (lf 3195163) (lf 9445777908613570691140) (lf 13356032135)) (node (lf 128655344124066) (lf 131956428505099) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925339) (lf 136355548954668) (lf 1925339) (lf 1925339)) (node (lf 136905372803241) (lf 2097280) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1677910025) (lf 3342685) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 837768496401563700) (lf 1515671) (lf 1515671)) (node (lf 8120885273) (lf 1144037464077221984) (lf 8120885273) (lf 8120885273)) (node (lf 8855513644349823500462) (lf 129757271130206) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122608365609119) (lf 123158389719136) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899919687708) (lf 8412670144302153367576) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202833862863) (lf 129751499767816) (lf 140202833862863) (lf 140202833862863)) (node (lf 8389615675) (lf 140750642741316) (lf 8389615675) (lf 8389615675))) (node (node (lf 125906229436579) (lf 16107724844) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197630113) (lf 1008893184392396830) (lf 141300197630113) (lf 141300197630113)) (node (lf 125909316706469) (lf 7231817308207136849932) (lf 125909316706469) (lf 125909316706469)) (node (lf 140204578824383) (lf 8191147092427720228900) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110512261243017) (lf 3457327) (lf 8781713149551467921500) (lf 110512261243017)) (node (lf 1360147564766552102) (lf 139654084452478) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14966972615) (lf 1080969475765305396) (lf 14966972615) (lf 14966972615)) (node (lf 16846266603) (lf 108862389141536) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590957989897477251082) (lf 3441003) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 1135012668878323776) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 1144046260975550548) (lf 16846135515) (lf 16846135515)) (node (lf 1153054011731837104) (lf 122056126218266) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 53330676293657) (lf 1026927927625547800) (lf 53330676293657) (lf 53330676293657)) (node (lf 1135012671898681500) (lf 837755296490553372) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 70925010329693) (lf 8707655911099364409352) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 130857453863016) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745435815) (lf 131954483036212) (lf 11745435815) (lf 11745435815)) (node (lf 1459221260487139394) (lf 7822257249148155150376) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9003074085041038983332) (lf 8191093036038052151308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926889394241) (lf 8191345250811324891172) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335431) (lf 141303956250849) (lf 8707863098672456384560) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 1135014321366990912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486466157489772093634) (lf 9298275998224501112872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1071983720075411622) (lf 9445615748240659480588) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 97316510998665) (lf 3375425) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783057) (lf 131951865495580) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132995625029) (lf 1135039059975962682) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104396091621) (lf 122057602613296) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51131384602653) (lf 3539321) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 131956428898400) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218715) (lf 6493884492663606050824) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566517) (lf 122056797306916) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677861009) (lf 878307491057238046) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325167) (lf 1080969474154692636) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095008) (lf 87970325725196) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224653533) (lf 8191345245313766752282) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 8191246189211708604484) (lf 11074117765)) (node (lf 128105521160329) (lf 131955624009812) (lf 128105521160329) (lf 128105521160329)) (node (lf 647179) (lf 16107765804) (lf 647179) (lf 647179)) (node (lf 132506789404873) (lf 1261594) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5838725143) (lf 3195211) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460663054372) (lf 98965710602284) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 118211661586583) (lf 9372081002112122585152) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735787) (lf 120959567364166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8117414157133615939724) (lf 107212853870620) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 900818891721572376) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976408625308) (lf 130851011411976) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8658034793) (lf 120958896275516) (lf 8658034793) (lf 8658034793))) (node (node (lf 1351717) (lf 1135014319756378152) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 1080990364875931676) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971941) (lf 103363488743436) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023726655) (lf 8781496943784004911136) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1188972292462395396) (lf 3211553) (lf 8707854103567829532742) (lf 1188972292462395396)) (node (lf 33538393350157) (lf 1135030264486920288) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758931085) (lf 1144052852273938476) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063144) (lf 107762474844186) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465954029718) (lf 131953476108340) (lf 104465954029718) (lf 104465954029718)) (node (lf 8120967193) (lf 1144040762612105318) (lf 8120967193) (lf 8120967193)) (node (lf 132507192107241) (lf 130857453863016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999887088878043286) (lf 16107307075) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 103916399665309) (lf 1080987066072563736) (lf 103916399665309) (lf 103916399665309)) (node (lf 122610245099679) (lf 9445426594857286320136) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599003) (lf 129755660517446) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229436549) (lf 109964250431534) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595480224) (lf 8412553054010376405022) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134705812644037) (lf 9445426597056309575692) (lf 134705812644037) (lf 134705812644037)) (node (lf 1153061709118423230) (lf 7305757420083579682852) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 7379454317793297612932) (lf 3375413) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 756688309945958424) (lf 131403519221927) (lf 131403519221927)) (node (lf 22549364814) (lf 1144024268595511348) (lf 22549364814) (lf 22549364814)) (node (lf 1958123) (lf 129753110380576) (lf 1958123) (lf 1958123))) (node (node (lf 120409073885339) (lf 3260781) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 123158725263456) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 1080990369439334496) (lf 14967070875) (lf 14967070875)) (node (lf 1007715) (lf 140747824168986) (lf 1007715) (lf 1007715))) (node (node (lf 88521357631641) (lf 1144021517937393688) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 1134992876326191132) (lf 4362592287) (lf 4362592287)) (node (lf 6510338081) (lf 8117414143935113560072) (lf 6510338081) (lf 6510338081)) (node (lf 68726792364093) (lf 6051252716781923729434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503515811) (lf 878307492936286266) (lf 15503515811) (lf 15503515811)) (node (lf 117111747322053) (lf 9150449844055423057960) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 7231916387398939181068) (lf 57731273252903) (lf 57731273252903)) (node (lf 14167680481138641207360) (lf 9445732855025110859812) (lf 14167680481138641207360) (lf 14167680481138641207360)))))))
set_option maxRecDepth 524288 in
private def p40189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21142df89211d12215407b830d23ef06dc12a51f5836e095a8e8d1d108b6118c6d351d1a3da117c8e851f38f9e15aa8f6c5851b5547868eb91d308de15c42248445011216148f187cf0ad615948f480cf097616448f684671cf23b3476783cf02ae47c420e86130c2a106416f8791105620b418383090f3a1ba469b8e9d014e47823cec03d00fd1e463c8879d0e1d47c68f48ecd0896111436e86d304de1ba474e826321ba34dc8f7c0530856108a8f6c449088a1f3c2b2845b0f4639d41e78137105614e43949118a3d72d4426f8ce6a32346441da51e988961114372860d0da5478e75d845b1da146160db81e4920323e4480892111ba21544269184a3b7478c04651d7a3b6475a8f3c77f04d6048434990a1011d23568de88d4a3cb0f0c1ea82dea3c7428434951e1842a2ac28efc5850b223f128edc45b23b547762c28e28a3b711b42c28ecaa1bb00b410a90dca3b318342148422a3af11b475a51d590621b1c41551d388c211748e8c5851d65473e46e887ca39b1f3c41351cb8b1e15ec2c29072a393005c8e3c465013547161f7909905be108c21281f508ee00a424a84c4a193118486451c380fa01ec18280e6a38307c483f51bf8b1612228dec8dd120146ee22f809aa373010c206456d860a03aa2b4c56d089e15a235fc6c50d7e11628dbc0cb098946d61cd913aa3670bec16451b185ae0b4c0b351af8b2e14ea8d6c8ad118546ae01a91a9811a469e24091a5909e227446551a3872a0f6a8d0c05f233f244c420519d8606454e32a874e925f454c497519b924623ea89ed13d0579466618490b6a32f195c8c65195872a203c1f0519381e20c4a8c8c89f231f24c4497518d860e1d228c5c2db07c146260cc83dea30f45d404651858116001407a48ad924622b28c1d0f307f546068518844a2ff0f948bbc03522ee022a8bec65b16b945ee0679179891a131a8bbc3f922eb213c44e88b4914f229c454892c9107246c44148939262224a8b9c1171de145c6320916f83f6186a8b6c8a1076145ae7838dc1021e3bc28b4c5cd0e1d459e1839134a2cb19443a45163860e1c9432b8748a2c31c2c3d8515f873e1b5a8aec2ff072a0a9c1ed515b8e620b2a444c1211e8520e641c8888a2b31d6c3ed515786ce0bdc8aac7310591454e498891490db2424436515181e23bd248cc91b1231453e39687b0a29b192c37d514b85ee0b22777c10f1ddd4526440891682c70704780415f82be0b6c0b1485f908e248c42f51479dde045c79f51458e621ec28a1c839114d3f1e7d08e2b021e3f1a476c90911d94506393913f05aa1d22485c72b05fa1d2241dc83b12161c0289fc5ab0c3544f645088819252220289dc7670fbd222e41d888b05a123a649888e8a273162478e513784061b0c30e51358e4a1d22899c11d1dd144c63ad870ea25f1cd4165512d913e0ec2429c117021e3c2a41bc83710a544ae3b3870ea2531d5c188512783860862892c8e9126221a2891c75b0fb9448633c911f836e094288ec3052237031c0745119891a12ba3dbc4f902091ece3db87030f65445e0639115891a1312889c72716b1444639687b50e1217ba887c72f0f690ee61dc90ab85a242ac44f4c0183fe16cc30c45f78e061c2c25645f18b1e161476943e38be21c142fb40ed89423932072c0ed05ae03921efc3e305a60f7a5ffcc0117fa1fb45ff510d8f3e20c429a910b860e1ca43a6510985a60b641235107996a344c3f58d14a20b04d4881c0410129440639985eca1ff204487ec3950fbd43ee182824887a70f4c1e082de91eb43642de88b30c5a20d641a88f4a1f3119487bc03f012d43d686b90d921e723f4457c913115d43c617f824921df0b641ed50ed86061d3a849c041212521d643a891b111d108e1f78422a1d7010422f809696bb0c1c3a7493596ba0b6c3f0487785fe0c140d744b38d7e1164249855d0eca131416d87de895712ac38384b284eb0e2c3e48275126a242443b4b61819242625aec4c50e161f6a125c1fb0c39091612282d504952d66183874c96ab2d545ac8b5d099a2d82874c3090e9d2d6e184874c96ab2d4c5ad84cf16a92d4e26984d916a5439e10190e58b561862871c7270e8d4386262870b0fbd437e019825b21bb0234149887b908e248c43d50db84fa1b5a86cc3e50b7a00c41fd4833811a212441988af07f5435e2de8690a1ab0bdc1ee50d39096434648288d2a19f0f942e383faa19b0f942e3803707f5432e017821300bd432633c8458a18f06f438750c59166219e46e8866a18713ec38750c18632054408150bf8cf21ab285ec4ff08b121960198865011b021404650bb841e42e6025805ea16f1c943a550b5847a01f2859c305048542c618083e0a15f24a448648b7924222da856c2d110fe42ae498888aa15308bc03e50a7846e01f2852c0df05bd428e4908854a143240446e884c90cb0734424891310c9427e2df8690a13b143438e8784a13711ec36d509983f60b7a84bc39b0ece0caa84ac1d503ba00a2849c45f0815424618280c7098e4214074847700a601dc211508f86fe05c41dc508d8602067c075508b8d9e4226101861e9a2334443128c18a10f07ec30c4b5789b2137c2698b5699db0b8c0e3834305752d5e5ab8ced210b031c2624229847608a416f508380aa109a840c2e3065e0eca83fc5a70c052d0617182ed1681) (ReplayFast.packedGroup 6 0xff21fbc3e507ed0fee1f283fa81e7021c07940f9810e03e2209c3e70825105e1f38416921b188c67040f5810e03d220ac3e7082924261bd908081170214045408f810a023a048c08501212416235906691bf11e48ec48a988f647f244cc8a9113121be454886e917b246c45e488f9236223a221c9230885218e491886290b3237c42c48e79212239a439c90910e5240e494890c91cb24a449348dd9252239242dc93110b516a646e85a891ef237449d48f3920a24e2470c91311e5233648988cc9177244c45d48919242224246cc921120522fe49088d88e03244438048bd921e1c02338c8f70ce116a647085a8888722fc2214891917a110a168c89105a1223e44782d0911b223416852c9807a102a8cec821233946de24a91b6a2cb0c1c8b251b987da46e28a0c63722814576407915c884f0fbc213441f87de107a841c3ef21052d061778b4089330fc424c440987da1022676c72119d910961f7842488430fbc21045b587e616d2203c3ed080d103e1f6840e881b0fb4206440b87da102a95ec3ed2579458e4099162a2271944889509387da424a963c49b0a6d236e48288daa58b1cfc31952c3915a20fa960c1e10e6a452a95fc23103c94af6021845b094e17ac20752bb88f21162942c4f725094ae639f8b2a88cf00ec23352b78472089c0a8814f05bd241e46e8906a56b173c2ef870ea567116c1f6843708154ac63de86bca55f02842318098a55b0f449504833806a09a42e38832a5571d8412a52a1809e4a82954c3bf05020ad2953c5f90cc14a9605092a388c604d404c489d810a227294ec09d25394a8602882de90f302842318878a53f19ac35e510588b602848825125a24a086294ec463026a4a6e01c8094a533134402e5295806a4a5244ec02d2529210e44e8842a52f116c88252958116213e427889d1196120a949c12b0f6d4a462c08484810708f4040c081002a020a947c67f251b09f4128528b8efe1462944c04b0305161e06c858702f94a1e0259268a15f0b4438090af111907ae11a82de83c707ac00c81e2a50b13d43875283806a20ca11fc23f05bd4a0656384db1501215e4918856a4631a049184fbd8e8620c27cbc4330cc13e067c08de31baa044c7064f819f02043c08e8f969f033ef408b8f80a4ff20fc423c923108d49f606c80e5150d49ee1f88458a4f30ebc7a4527787da010c2055031a0521ddc8184f9f942a28843f68a1c91a7234c48288b09bb73e7c71481191bb53e7e08a81211f3d3e0e3b287de98431dfc349487b805a0854046887b052d307e60f8c110fda30826ecc399065537466e8811b0222047c6ec4dd19f06048408c8dd09f07379408a8f8291ff10f421d877f11fd49d6384867d0c361b72939caf915e21fb457a527188761dec937c58d0a3149b61d38294a4d7211c491883f24d3036402e526788d6392a932c48d0e1d23fe47f8692921b24343805263803e079243ac01f03c1217646f885c84ef0b4443a8276a4c3491c387525f806a16f4419525d8b0e145a92dc0d900c149660a5857f01b205e292bc43b0942122492ac51724a7233c4615251827a025247dc8fb1246230a927c84f113a232c8df5249806a21f4046484188b64922031c91310820186031800100c14936250917ea4970b6c1ec5183a1ae16f48c1524987da492429a523b894e129491d5249894e129491e524787e61a0422c52458d064902921c1bd00514906340870ea35f13cc8d7523f9196218644e8860a47b116491dc67d0cf61c3a82fc77b20bd05ee1d3817aa473479416f8745106148de2368ec0a0cf11bc2369066a46b085402f523389fe041a918c1bd04ad47ce2cc91f2a45f1f642b5522d807603841198082a4571f3c36c5229807e026a913c3f30e1d48962799202a447083c78d5221836e093a44dc9231135487e18083d8a43b15dc28c521b85fe0f6a90cc3a30529485e00b8108a42b115c12b52138936146a908c03f241f06dc0f0520d913a213a905c67f04a5233e49188cea41319fc36c52078b22122247fc8ff240b434428c52038cfe1162900c4f30ad547f627987cf23f947fe27991fd8b2a15aa8fdc67f223d47e62c48488a3e3164c24451e38e5e1eba8f0c11f0a31476e1f6845f0082178c20551d7918624028e9c02d0be1474633f82569203163c244487d909e2274465848890f304d404a4855805a02323e3c489052e1dd68e788c88be310f48ed4467836e00a2187c6a306ed03de187845b01ee17c2187c58f061d10fe09b81b0861f03dc75e4183805a017a09fc31d020d03de07b813f0b0a116c2358ebe827f03dc2358eb081ef475c22484450ae203dc2b287cf030503de2c8846723ae47448f091d308de03dc09f418388de04fe2c291e281ef116c2b88449088a1f3c2b5813f0b0a060c08a80f6830739e40a98e62827f161475540f7887610fc22284490ae21f3c2b58145120203bc22d846d08de10f42c28ecf04d61a4c0478775109a211446e892110fa215407b830f0f9e116c04487e51d9e09ac3498335027e39e43e7845b1d3a47c41eb86e90832328a09fc44b088a0a5414b826f03de1b7413b841910f222a449b87c719522ea40c1813e88cf475c8e891e10112474c237843f087a10ec2b8844b08921114233850723c63ae475387cf23d21644135856b1d6e39d40a281531cbe0454480808f0d22)) (q (ReplayFast.packedGroup 6 0x17402f841705e24492a2bc86d1109513e10c944f0b91515622b86aaa8a704aca28c4f90a6d513e46e886aa89b1654986544b85c642baa1ec6ed0082176ca1e5449a88e4694a145447805a511608e808aa887467c943544190861202a1fc135272d50f604d840f0a661ac2a1dc4f902114c3623d930ca6ff1ac4355875d26fd50e62ed932ea86f1e7c2cd853b08ae1a9aa17c847285e230c24054358a6a50ce33b8675094e50c6252870ea85f012c4228849116e467c20a84d500b950b61eb82b6a857224446054298b161202a13c8c108fd509601790b91272210e42188caa8471e7c29a52b38bd24acaa10c8bb1189507e8d2808aa83b494c28e541ba37a232424154198d2242840465417805a505649c91a50119504e2778442a82311ac754540f87de16bc2d58029084a108c23b91b6a81b165429d540b88ee445a91ec3ef2479502623b8422a3070f948c15407803a01faa02c4ff02c9500e04f92f4a80319cc36c53ff821a48a29fec3fb116622d44338843039a003c02f53fb8852476a9fcc43721254fde3b0832aa7eb119404b53f39086017a9f8c5ab0e1d4f5e27e93d6a7df13f427d93d8a7db00dc2e383fca7d7233c92e538b885e4e2a9f4c4c1238548f623c923ca7cf00e49e953e58eee163428e53e385d21d029f0c53b0a6e1cbc3ae870ea7bf1d9c1cd87dca7bb123425653db8a0614049ecc5d30bca1c3a9ebc68308b14f56020845f27a7027c04b525d894249729e8c5c727514f3e26e8a1ca79b118435553cb819e132211fc22b047d4f2627990c8a78f11d444853c589321c3a8bad17501214f0e24a84c6a78312f424c53bf897612629dec1d700514eee44c8700a773052c27880f4a76f300421353a588ba4e9296ac47325a94ed69c08458a24b07c489291c0a1030f9c84053b3803e079a9d8c4bf09314d8e1f79362a75f00ec03d807f045e02a29d6c05705bd4eae0728a82a75319ac34853a78ce642f29d2c5e9266142e610990b881d70bec07553a3a2ea022a9d0c67f21794e7e128825503ee4e761cb8286a2ff11e48bf45778aee14529cdc039013a02529ccc46524514e5e2329395814202629c9c61108494e4612d808ca71f06f42da538d8e564d9a9c5c45d0bb64b22041c0a301054e2639582c8a70712dc9c1538780fa007c9bb5081894242029a0c7611bb14c7e9a0931ea70b166c29d538388e617f4209537d806a096c9be5175a2ea0fea9c0c67726ff19d4387536d88c24db29bed18726494dee4569322a6f306f42f9537783c207942f382c8a6eb1bbc9b9c79f0d594dc6942870f0cee11629b7c3ed08ba11629b6c6ab0d5e1e7c37c536ba27e1b5a9b0c45d26c14ab633984790dbe4ab29b4c1b90c1616d29b3c2fd0e954d9601181e4a6c719cc95d53618bd249da9a8c25b041e4d44944535f85fa0b229aec4f709f20caa93fc85524fe060a9adc67904a14d660078864a58700b410993252586060a9abc45d0ba6179420092850a7a1a7422c53558a021c3a9a9c8eb11ba172293dc7a50f264a1493d870ea6a349fc42a534f8cf24c5a9a6c4650072027404b4755847a1bb415846718eaa22f4338530f807a4c3a9a5c23900f14d263cc870ea68f11849a2c79f0d4d4d0e22e842b0bd24b229a0c6e308f219cc051805308ba00f4215930f081201f421080e101be445c8e287d905021b6298fc0a300a60fbc22e803d08564c3c964840900fa174c2ed82270c324c7a99fc0430bd2103a99ec831105e1d6c3f1533b87361d9c3f151698bb245a299cc8010f614cde22284510d554cd647682d0a6671dbc28d53318ce61b8c355532f8ce61b7c355532d808617a433c81b7263607a40f2932b85f20b2207cc4ef01f1497e01d86e3014608bc15892a9056e09fc92f90a581c24292994c4c101a54bf627492fca64f483404553258b860fea991c5b707f54c8637685dd0d554c7e5a98424a63b0e5c195531b88ba1794357872f081d18ae31881c30c554c6639787b0907b22dc41e531788ba1bb42ed86aaa62b1abc299840ea6271f3c8f453118d2223f445783faa61f10ac029807aa61b1f3c2b2530b8ed63762984c2df260f03240668028a60b1ddc34b53038c1a107a85ec47b21794c0620492ff8e6617ba97ec5730a2d4bee3bb8692a5f3445c21052f7805e083c02f52f5807e024a979c0a121d54bc69508078a207117c881522f837248ba977c3d7014606ba976c0a3047a0ad2975c03509420fe2974c3d70dd20ad2973c899126d4b9634992e388821462970c5d70bd61c3a48dc4ff12354b7e39386370b5617ba96ec7cf10594b6e06f8238a5b300f4029842b00f9004e85184ef002603d296bd0a309de03e4009c01311214b562fe8416a5a300ec96852d38412017a968c22f00f14b3e016808aa59b192c15b52cb806a0fe2956c60d0dad49c613c82dea4bf4ab403c525784c62152926c479084148be2e886090b6947f60398420840f183c10351f3896e10528ecc59709e611ec2b5517f8c1a108a11cc22704720b7a8bbc45b2591443602983ef08cd4246230910c89671b142595081810a45da833c58524ad2d4e2469090927711ac44e493988d6120a498c085249924a61f2925e924f098c8e94923810a45fa419c3e51065248608f9270923711ec8f9491388f648ba488c737095d243e26f8b5287f30f941fc43fd87ca) (q (ReplayFast.packedGroup 6 0x4862921d2670905486690c80cd29ce5394a74826324862d54293852525021d0ca715281a3aa06649408ac8a433033409b84f909ee0a14195826f021a539ca7294e904c6023c42691cf16aa149c29284570892095400c840f0e4e48648ea54e9a486394a540cac71502137456654e7819a04d46cd446788a6119aa72c45709f2033409b85271c8a0f5c13e86e9105a425c12954e3821a535c75c8f7519e6170c79154d7821a13cc047884d108e46f446194d71ca1537e0db911f03d2078c141803b0491533e427808ca7c7425ca42882aa7470f5c3748830a4872d5406685270a4a1b8460d8727106206645438b13218b137459550038b7a0fea7f1c6e128dd37666ec9485035d3f661fd90c503a13f3e108820f1aa938462db8cf29bf3213c0474cef8b9a4a125aacb5519dd33ce01a93a2999b032c0144c9d96062ac43138b0698a706dc01d81e696ab13e427b80cd026e149c84b832b290a20b441582d30dca1d3214ac613084d033627c84f3052a46c45aa8c5326160f3c3d18377019a14e40ec8c6f8e6e0b2a629cb5509e613e414a91b108ae112412a825329a600640db81bb037a09f406682430dca4a143cd874328de47540c68acb17bb2f745ef94df17db09ac1348fce97bf2f7c80182651fb12f7e12f825b1fc52f766de8bbda9be38445c6c2591bf52d565aa829509f213cc22b844f019a4c2c12a8253003e06f41428167019e4a143cd8539094e1ca4675908323aa063403c8433168d033627c84f308a60f3c3d1837706e614e439b839902ce0334064924325092d5627984f9052a46c422b8019251e095498583cf0f460ddc0d885390e6e2d545c682ca972f37e42e38e38969b1e6c3998538968f2d1c5cb8b4909a62d325cbc4d709aa334a5a3ccc9168e137c6664b8d8076029a5aac457089248a4165825506ee4c2a18ad37d1cb50a5627b84f909e611240d583a3079e0f5ca428b550a72126c67984a70e661cdc60d83150dca394462982951c8e2e5c5c685bd177a3cd412f94d8972f04545de8b9701e232741a98c6e977b16f42e18dcb24523c8a5cbcbed17be0cec5ee4b8d977a2e3419d8b96852b3bdc46491cf241609bc7a98f2b1d4e098414a4ef79d6a3bc62bd8c9188da121a629c4f909e6314c77b4c55a35a120a629c4f91df63bc42de846d09062f8e8d683f6862b2d5429c8cf30e5206ac27c84f7079e521441383150d9e482a18acb550a7233cc3998c1b0e52129c0d584f909ee0f3ca4283d707aa115c224844f0dae0a0c18a9229253a090432f843919222f8a18ac45716aa14e4679873318361cdc39484a7035613e427b83cf290a0f5c1e183d523ee0c525f1c4f917c639a218ac457089e1b5c29c849b035613e427b9485035213d42798255003e533c2618423014e524403a831518a6315218ac53909360c54629cc5327c50c560d584f909ee52142838f75062a08447494c55a0463cd47918f5326fa372a629d4e318ae31543118c52a9c7537c7958dbd29c320cc78a54df84c609741308deea7c73dd47998dc91ea2098ca6c4c1b88ae112437086a697eb1c649f14bd3907224b25dfc627177d0c5660d8bd316de2fd45fc87570e3e0d040788789062a53764498924a9b713d427b93d8a9b300d48c383f8a9af120c21e846d0d2216fc74754d58af63b5aa69c4570892026c00c8254a9a306f494254c780aa108a679ccf3035533ee27a84ae99e713e427b83cf290a33be22b9285037a0952648ccef1ca12f8e6488ba301e22f8a677ce490b7a3362675c6cf0d86209a5aac1ab08ae113c291879b102e201c40d86d3298e243e5aa890f19d613542688cf299d733bc26d8cfa921f137448784d719d5533e2298023003e006406981fca99b4a8403f54cb980e33643148ce0a993005c00a80d2a98f13d427992850c26130a918d23125095316335846f1121530e09494b4a8571a2ca158484a9830954128839705060b7aa5fc4e908da110aa5ec4ef0226497229fc57b090114e629c84490a7d52ee2c28480a97300d4a2253d380724f4a9a5d0a5269552de1fc88d30a2d4d2e051934aa96b112c22494b3863a0424a58c02304a952be0258414a95b16142508481295746b41fc54a9822e529e01a808aa94b0c7408453d388ca4f4aa51c1f10c4a086aa50c1e103ca1924485549f8fc21f6c16986b18e061d2a354c6a908961ac2a4ec2030c31526e16e861aa1ff1d6c2a990fe83fb00a40fe82dea9331d743af8458a92f0e2c3e154958c4641faa49c015003e07a2a48c42d00a645faa47c3ed08b61162a46c463026a14daa45d11322161032a44c82f105a1c945ac5419806616fca0c528387ca4a0aa43c75b100a1eb2a42c38f0655520e38e85130f095206401839f0d8e448aa3fc7310ec20cac169839722420b1aa3ec7eb28f70e041da54798d821f82a3bc37f076951d635f87dca8e70dac8d94dd981f6376287ad0d921ea22bca38c43d118a120aa37c6730d5951b63ad87dea8d718d490ec0150845433e274921c907f212442388af219e20fc1fd546989e6519e23d8458a57f010c0db85e3257d4ace02192b2a8cb00cc134808ca8c711bc241509b8f9e426aa30c04b28bf4b54a108938a8bb06dc22b84f909ee447c12a827b0655516e3de8d04a8b30474a0f9428a24b0e843f148b98b1211fa284c5090d1d20fe025883f1172) (ReplayFast.packedGroup 6 0xb0411981e0ab3700e404e9554a05b40b412f8e1aab3304e49145597825e026aacac25f0242023aab6d56d09c5564e03d865900f14e460199390a94b13e4a525591805a563e04688472b1b230ca31558b8f521c3a09fc4f9026204faac4d0970ad1561e27d8564ab0b0b0411a81e0ab070964a98522587de4892ac0c4550db955fe4629206aafb210c244525ba33e496aabdc02f250d017e025805eaaf30b74120405f80be24e2162c2fb058955de21e8482aaeb014c03e557388de16243bd88b92ae3494c28c556f88aa00a2ab6c8cd118955ae39591b2aad31dec3d98b08aacf1fc46525263802a498aab2c01f1802108a85cc02f2171558e2399524aac300ec8c2555f80a6108aaaec5ab0c2d556e12780230211017e421805e8307120c4218182a51324e44219288887f0f2c21f55598162053c082555785f20b12aaac1330125554e11181b503c1554611780a3056d553e33c9528a88f162c43e9446aa9b179c2ea870e992315d464840f7890603dc244554b879e0f2c37c505188de11b4828545588925152aa4c03d0819551e17482beaa8b0bec074554383e2169c302554188de1212a9fd0f903364e62a9ec31d04a554ee339846128d23e0c22c553998aa400aa9bc5dd08ca4cbaa9ac1e503c606e4161870eaa67119404c5531874e0a5aa97c8fb0d2154b601883f8aa5710bc9645529836e0c7412a552788c2115c34d853caa4b012c20b55238ede1a3aa90c2630119547e2e985e5250a14d2a8ec43d04d21a42963c10d258d546e13185f0aa330fe44698514aa2f039406c8a82aa2b033c26255138bba1aa2a88c63521cd4c9e06391c291af146499388d6aa1f13fc25d80b50931543639784aca9ef164406c94f7091146068c0808aaa171e84354542389e61654a115277885249da7b8c46f1ee14e4e02b9392a75b01549d6550988be1022a28c12f28a115b6038856caa0f030c2b3550580e6064c07244878b1e121a662c73f1989540e0cf807301c9486e152921aaa03010420754ff918e1202a7ec29f04a153ee33f92bb87de4aea857c5a7215d53e608794a6a9ef210c030530388f24c0aa7ac30107b953ce06384c6a9e3108423b85a295332a8454b84cf153153be00a93b2a9db2a8426c8a9aa9d7116c20754e988d6539e2c88480a9cb4ecc03c4ad986622b62a6bc45b281300f4207406380c621229f1c26501214e8e22d8406a5d314ac39787aca463156c1d087e0a3ab47547448e910b7a3a4a8ead1d50b86171c76e51d59d7216fc75b5083855602a41ef85a51f7b118c09c809a9def131ca0484c4911f0bd405d888e9c0f01dc32c843699d713144874c9d836a114c01d8051005130c6021840e985b0d241a7833d18d52ef65de8c2316ea0cbc5bc4c23977a0ccc19c8c24977b2ddc611834518592d56a6b8bbc90072f7c70346098f363ef2233c13706e510162028c3918560cbc6184405880a30b419d8c24880b0cd41a38c22818b03143d1879b09ee13e422b94d11ded0316a748b5508ae03141e791d5080a534412844058a4a033639b8376818b03345aa84f909ee4f8ca73819f089e13cca749117018a482c1418ceb080a4ba48f2908308662c12202c6e516aa13e427b93e32746482c67580cd29ce067c1e180c524160a0c852920b050643ec21c8c9d1ca103165aa80cd08ae182429184a7018a10142338301250a20c441586c1271d119e30480c5080a200c5aa85232746129c2928467019a13dc27c845701d2030c942938f19d648c49f180a7079e06b2062c609094e148c2338b55019a53948ea83d501d2534406254e58c12129c5aa852309e6033488b846709ea13dc27c845708a6113c91894d1250a4f8c06283cf01d202dc418882b05aa00a4360938f0802107c02c48038c12149422488028c131824a7448038082026a062c4530183031406080288c131e6c304879f17ba13d427b84f908ae112422794e5081e4b84401460988ae1822a72c4f709f2115c00c8ef7a9ca0942401c5ef037a16ac77b88030dba539612a82850655119e06684f509f2112422980df007a02dca72840f081201ac2178467005206f4a74879f0f3617baa74cbdd16aa033427b84f90a724f8c0ca94e7a3aa482aa72c4f909ea033406f80b7007a03845aa84f70a46129ca72882b079e521406692e92461539622987d129a2538e9508028a9bf46b4240405d80620172940c03501194866141828505bd2f7609b87a30a712d565aa80cd061213d422b874d17ba04dc3d18539095e182694285cf0c112f765aa80cd06121d3437294d109f2115c2278bdd0c6e3bde3698c1ba12e09525eec457250a1826304938e96ab033418484f509f213cc3cd87290e861cac39385391836043409b8193026a2d5490c84571c8a2f7406f80b72502366c77b94d784c62f7a974c283050a4292940c46700d2314a5eed4df08722f745625219819a1e6c3948539032a064c09b87430612115c227827d0dd25174974882d0dae07ec3e890a5048d3bde729808f108e230c77b808f109222bc6ecc035200639425aac4f709f2115c2248407081e006403780e905b60cac12a40cd96aa1c14227845709f213dc0668137026a149c27a94e50512539ca7482632432482c84b832b1bb24f8c36e82db05b2029c3a1861b016e014c23394d6a433033422b84f909ee04dc142832b23ee)))) (q (q (ReplayFast.packedGroup 6 0x5b5e86688af118a53a22a6c4b70a995b5606182dea4db098493656d3a19a31562358c548223052c0885471a19a00dc2e3825d115e51c498856d18cd64c42b67c8c3115a5b368668dbaaaff46b47785003a00622bcabf417b80460782088c11102f530861308c20ad9713bc0898516ab2f118cacb42078376081aa5ac1b72969089604384ef2852531446041eb844a07aab64d42900262302b63c0b10215534e09784f90a7952d618e824e8a9b052c278854ca42f0c7409694b529a6485c04d56c5825e5b0e27c81069123021c44856c1863a0dcab23d3e108b154be8db910ca26754bc9e348f988c6591a46cc8d911f1214e42991331de94ef60ef93bcad7f078c8ab82b6a6cb005c9b24eef82363bbab5ed0d301215aee27781170a315ae61e58376ad6f112422b86acaa4f118435495270d5d5ad678596b382423c12b58c46f090d357627784e91ab941c6237846d20e15abe2ba85891b2d08ee1e8823b056d5ab63d586a89ac700d4a674d619ac616246b056ab8cf21aaa7e6c5750b123f32b54c43100f94dc62309370ad4f118435384570a6959462229650ad4b59149e356a388da22462788890ad431bb4a89569f845a5a02b4ec46f1ca93dfe7d581171efd41ce2c1859320e54a462369290ad3706dc98e5699846601e2ab1c5fd2ac54d562819354a63b095498e8250ad2f07a4a3f86aead2b11b4a565693908e5a2ab48c3f92d1f46b424454b18cf252c2b46c4492973115c3575067a972047442388c320ce50a2b45c8c319215a262379616ad0f1cfc2725685a34e022ab41c01b004e0782b40c2c103c559fe22284510d5d59f639a82c6acf71c0c38485f2acf3168c29d5677819e0b7ab3ac36f01f60ddab39c7a128d959c62e1963cacdf0ac415982ff048d59b61e982aea6f319e412a965526f159ae23087ab026e46bab34c8d911814ac623a92b0accf1ef45975665806a591449c55f9abf22302b31c3fb2cc346b464855e58186039a96dc0a325b5229e3f588a6a5af021c96b4013810e004a368d1590da1575638d95e4985b1fd4aea4c23985a308ab2fc46b285150de2309436a83309a4a0c565d88de22e28f3c08523cd45261749148ab531664ad44bed84c62fb2062c59b018950f6232943cacb700dc9925659805e4c92994c055265116a61f585a88a530e4c29455538076554aae1c3812b85595e0509554aa871894aa155478e32551a14ac47905292f762cd8bdca8ff0d84a3f491b82a6246a8e0c625238156662319598ab9f0d9cae756558cf247daa84c0412a11540622f9500a71f1a049c74c6f85f631baa39c73128e5594e0639178a45f19ec91751658e4e4592b28c4510d592cd638782c303d12cce3de8af996662be43fa8b34ac9f591424155b188c256c2b26c0a32c970f2c15b56498592078ab23c4f9257559168d683faa333118411e86ed007617740f1933103ca06d40dc86a90f3e591400f9198ac8b10b430f938d0cbd466603f91990ccd590e23b83ef2791590627c812b0a7558fe1c88286ac7b0fecb1dd1ad28c558e623087ab217d58de11b8080ac6b19ac35d54b1863a52c408156338e6a17b2b18c27d2a79457e8af86d2ab9300ecae4562fa54201eab16c5ab0c76421a965c4f30b2e14da8dcc5e323714b1e96592c7294d46ee02091baac5710ac9645629902a466202ec04b00b954962359524a7a309749e850c18252430296dd62900f64b6c03e562980a2013c8528239010158960a99624ac4f0c5c13d824eac4b13fc0948104ac4719e418b8252a15300ec85456218cf244841cb91f6ac3f00ec11b81b70bba0792b0ec3090e95586ea1491a52b3d42d601e842f2169586633c936cac2f00d4a565615804e0942b09c47708b1584601c809f01254a6694c8414ac1f118429b560d8a3e11629e6c67927994f1e23693c6ac1713a428c52e784c624a2913c3f1244d496e92d8848a1b3085497390d8ac1300c4a565607805e083c02f5605950a135c58c56038e521d1ab00c00f039957fe33f86e721b557f601695fb84d2563aafcc3e709d211c444855f78dae1b541d0867d2beb156c3ef55f3a33e2314a5d55f1918a539aaf7c04b23e5574628b846d29ff4344a7f533f88ba4cfaa28c03d085610229f9c46328a14c2e080930aa78f160c24052e7a7e622d23acc48d09851b6e27493c68a530624a7a43ff88ee11ec30b43878a520ffc2554311870e1d6418892e70f851b5636d84510da94526ae8914917e947ce23891f2abdb17cc22e85eeabd7100c2f68461096157a606380e68da31f848da839506e51b2e36586d108b13e0613e91fa914f1d4c453947c8f0b1d5c3c24dd19ba23e02af3c737236557961a5868d0f05578e38a86292bc30bcc3a055df819e059aaeec89310fd576e298836cabb307bc10c55d78e3e0af2aeac2ef0e260cd43ab83b5114f229c3c155d38cae2d72ae8c7190575573e17b8731058d573640b8303216d572e29885a4ab9308bc0f255c78e4a1d1aae2c39f0fc1570e3f595c18ea61f12adfc7a30a7556f6371946eab770be439a81db059556e639582fd0e9956de17e872b058d56d639b914aab671bbc3d086acab631eac35655af87de0fc4a7955ad92ae00a2ad5c72916b556a63e981570ad5569e16d84c4ab4b2c1c8748b5d0101568e0fd8242ab430ea43bd87fcab3f0474047559d8076) (q (ReplayFast.packedGroup 6 0x9ac72380910a12395aabbd3ad0982109a284c0910a125e5cbd385bd006a0fec45991bd115e23141e58685036e3e04b1395770de61dbc3bb9781026e119cb5c831f12161f7488387f52e295e9e2848e50af4b0884bd1c27905595e86335868eaaef55dc347579faf3a4a0a444c8891ecd5e762e385bd1e415e6e2748514af2f00d434283f50a1247541fd88af118a024441989011d2d14264198e430a123e04b4e4509af360f2c11897950a12024401a808507ca3e04bb681370906230c46488ad120e0fec1fc85b70d12126c0f18443271a139cbcb82a31caa0abc32f826f0bf258d2bcdd7952f3309ac7235797836e447c127844b06c214f2bcac0350122023442388c31202395abc9c26b04d23c5abc8c1211ed95e3e2208514af0f12847ac56ef8b8e5bbc8665785a8da1b62bc1cf811ca94c8e235847ea5630fec2db91848a134ac4bb98508994b1f9c65252b18a120244bc186e72eda395c118826b1202230c46488ad120e391c72a81b7079604dc335962726460ab4137827925620b7c72785972f115e0e118826b2c96391abbace572ed3163c92456d1915e2314b5845098a1200d48c383f901da165cbb18e4e8a1302442848e570b1e2c7a304c419121d1426373977481235e0c04886e92ed2028c3048685006a02141fa83e523aa0fec45988ab115e46f4462978504d209ac74a8e870cd61424aa0868f1d1a15c43b7843f026e14e463796b8a30716f4b684091af1e5da4051860907ae1a1401a83f523aa0fec45988af237a20d4462809104d20adc1598e91041209f474a95410ae25e1a048d78f006a1a141fa860923aa0fec45a920d0122043445788c5116646f41f1976901460f5c72891830d2e336421e876f08fe15c40d881ad2f1220b403b80e1074249c415a578faed20f5caa8578d82a604a418e9232af135e240d8578ba3aa4a0abc4c0c303595e1e33586330d1e1cec3b78830af0b24a43048e50aeff0d1c55f57698c121a1401a83f52f0647541fd88af118a5e14bbf82692ed15e1634283f50c125e0c8ea83e30dd210e466c57838c1237667c08dd92c763952284c66b2a821424a625781a8c63b42bbfc929006a5df6ac78edeaef70484698460987ae182405186f1047a0adabb8d58f1e494f162359616a2ff1bc423c860d22fe531c9e282288c135dc430488331a8d45fe378917eaef34d540855777888a159aa55d4ab090555d62169574aee3182437883d72ee15dd601a958f1ca94bc685292f0aee355446944609aee21824bb9c2691c851826bb88609106653642508e8caee33e04304976caedf178439881e2aedb395401a976ba8c6230c45680ed07f148e625094d88c1348e413582690b361bc41eb86092ed63e0474381370f465ae4418874505955dae91c826b2ed559a6a31846f2cd15dae01a8e5528c6230c45683f909362f74723517f88f218348bf8665298e015c3a282df278b0a043e886d4a47320cc91c8e42907f00d441f5239a9b2126c5ee92830b6e166c37883d70c1208c491c86670e8a4a0c2db9648a47308c437883d7055e08c494185b703c64d9437894d909362f742cd83d70c12016c1fa843304f6517413c82c905ae1d1491c865f0f1e182c20c93c4abff11e430695feaed3518c74a52c7908e22b4963526f8eee49ba94cc04b253146b6b2d91ad2a815d9e087941e80c7083c03193908aff0114934454d8afe1532b05c4db29b115e62bc960aaecb4c4c29a576388da15ec8d556c382565b0a8c0c10f2302043c9dc57618e5a17d2b1ac46f2c695d7e2378d62907f11ac41f575d826e14e2badc6cf0ac93fce12d8ff2a34b24e48d29390aeb31a0c128575785ee0b7a83dc46d20f55d562db9282aea759942db81e4a14f00ec8534891807e555223ac47511215d462cb84f312255d3e2cd86f6ae9b1b1c367865e91ab235434b574b88de52b2b9fd0cd0b8e099cb9f5749898e15bab79c5852de6509e2379426ae8f11bcb7051f39de250848f9574591f611faba1c3e3164d5d06130877f0d2d5cfe3bf96eeae7b08fc8528080acd359a494f573b8bfa18b2b7fc4a10b0a0f9477888c3115a5bfc1fc8003297d5ce64628ef0ae6f1cd41645735abce0b243988538ae6715ec58f5731a36e109ab97c03b01c25a62b96c8fb0d2d5cae1c883daa1e70fec8798694ae5320941ef5727896e2892b92c3950fc114fe86688af118a14faaf8d0cd115e57c2943d441250d5c8e30a8426ad2312842c29690ae4309847d4552d88da54e202ec93908d6230c46088c5115a22dc8cf805d2a595c7e21c8422ae3b002c36d571b84c254c2b8cc1b90b695c5e2fc8422ae2b1f9c65c56f3810e5bcaa06c4f328195c4e1d797118f7a1ff2b87c2612e1b1dfcb85c66b0d255c262db9704ae0f0824b82c03f23095c0e334911eae0309843bf92e5823e4b92b7fc441115a233cb7ec3f70d0e14529a9c7d50ed9180e2d393530c055beea388dbaab0b23b448e405da95e134402e5323846a0b04ac281e300564c8ab51c0872d455be621c8b04adef240c47591c0adeb00c4a21c93928862312b79c4ef29895bc626b8a4aaddf22ccb76d1bd0d2d5baea6f90ccadd31f3c2ca882eadcf0d1c8a456e58b8e5b42058c0b100514c4601b85c704ba4c42b71c58b202d5b8601b94acadbf120c3ba8292adbb24e4b6dd1ad2cb55b66119822305bd) (ReplayFast.packedGroup 6 0x1ffe3ff88f391e6231ac08d4bf2d15603e9d491bd2f5d60361ac914aae6b0becb9a580b8086116c20558078dde601ac04c43726c15e9e3b7851ca50f00b4943565d8b2a12aa47dd65d11f65e9aaf7c45d2d5522ee45d95eeb00f1e7c3544247860e091ac02c67926dd60060199800b007176c20352878b224a1ac00c269282949be277811324dd5ffe3bb97a0affb0f3441857fb8efe1472aadc4f90262556abfcc11527c700cc9f15767aece4f1abfbc8c719215fd637796aaae73164c24254e7a9ce02329c1c8bb27054dd6228844526e922ee45d973893a7270c0e289d2afe73704bf8c0331e315fbe47d93a8ace300dcb38563bac764332b72c0372dc95fb62508dc49c6b11bc2368e34afd70b1404057e98d5a1aa433a85f29eff04747bf57e786ee59d409d51618e0e45828a3d147022a048477a558b821e3beaa93c035108e22b404583fb07f20434a9347978f2e562a839c58b20e53c26784810f1de55aceb598e7902363aaabf2cce119ba189c60357c38cf2447c0db97c2afc7440438684aea80b501408456878b1e5a1a960c22f007606dc9608508af135e2407457e19e1e046c7a257dfa3660782beec22d04420b7abdfd4c32f7e1aaabedce911ca15f661fd83f92a4f16dc24d9526afaf0b5407357d5816a0422be9ced929223b02be7c1fd04020b7abe2c11d1e7d3a4674892412f8a5f3abe8c79f0b365a9abe7c0ed29b1384623086a92d6e384429d537b806a4dea748d2411d223934be6c0352d213a4637684611d22391c1328e430bba5aaaaadc31d2ab55f2e06c8f0ea48309d472947a989f204dc18e846702121e5c3d48023016a490412a57bf8cf25efa955d2ab26395abe1a38b8a9b275abc6c785811b25593611e86ed2c995f2635487a726fd5ace08e96b2ad7b00d409096bd219f1dec867542f88d650ba541cb0709ba2a0abe3c4570a795f1601a808d109222bcbd983faa54f16dc9534357acaa19e40db830d0d5a07843b782b906ad5f0e23081e5053a5aaabe0c77b0a3938460868e10af7f0c7435687a726f15ef62db96aaaf7713ec2b757b98b6e5a92bdbc42d0841539e42388c329cd588e13d9622ad1f5a3c1fd537ba6f65aaabdad4550a0245a2bd9c5b70dda4f32bb6c43916015d563d594f588c21aba748c6ed2c7124a63769336907f1eaca9346bd8b6e142213ad76d04ea24a441997551d210f4e1e994f484eb1af4baa826b0d7a20fc13a8f810a1216dc01a83fb115e2314a318f46af630e5436c5755aeaa09d2bd6c11b1c8d1af6bd68275006a1af4419958f1e4a52442c891ab08d63a2ab5fc27f2d7d5eb641f97929ddf0c24af2483f9dde20fabaad7550a115e7e2c891aa907f5db4bcf86bd2eda00d40468847118620cc13a823d23e25eb401a976d2b1e20fabd6c27d1a563a5abc0c3cd056d436e33f90daaee714b4255576daee63bbe13a80351f0214242db8eeead7f0a0416f54a58dce09f4158546ba9223a2a9d5c131294949ae935808aa4131f3c6ecc27d241109d613a8dd92f654dee9bd88c29ddf58f472a4d2b8de234aa42fc85f011539de40a938c9a570f34157483f90663c9235ec83301223c0213ac0911dde20cc35e8089014a0a2401a83f51a5634b4118883f2b1e4a0c0468d3f0b6e211c37388c3056a47c49e38d411a724eac13a483f812220cc69682312d7e0ac4156883f1ced3bbe35e80890122029477742758f9e10cc5588ad1161607bc13a53ab8c1a1b54405865e9ddf024477793ab04620ac415686f11cef06dc127838f28d616dc73b81e2a8d7599472553ab9066024473796f51d153bbe41980911c8608c415882ad107f1bc4118911f036e1144127838f107e39de1ac90d4907f078c0f0864b28d51af669486bd011202440528621051200d473b8eef2b1e023441f827d1d8d3bbe378883304d64eacbc98e8b079a5eb415b4e778d7a18840488289006a3bbcac7808d108e20fc4618e7723e23b22777c6bd0112024405283f508663bbab5fc26b2f620f3469846bd8112024405286bd2f665afc13e8035011a211c46194d92b1e022404880a51d021644bb184a11db25e042ca8ac8ad7f09ac9d5d7b1079a391a35ecd290d7a022404880a5158a1af40448091014a3bbe13e97b301223bbc1508aef1c824eac46194630912163c77353ab908e4b3c0b993aa8d7b5ecc35e80890122029413e80351dde563cbb48ee6acd3211c8eb4eef8462395c01a8eef0b6e0fec45788c512013bbe59396bf0d1a2cb235ec6e7053a0a84325863f0caa5ecc72b936524c609bc0448091014a3bbc04480a51ab200d4335846f0906230c4648847120e022c35e810d24e616942d18477084e15543db8d43021e3512777c0351dde358c5618acd0fea17c2777d36524c609bc048826b2eda09ec13c8e5528c659a44618847259e043493985a308ee109c260855505be1edcb4f8eef1ce549ce3dc92730fde1fc459057b39066390a99ec22f00765aa223ac47511812d6699e948916b21c0c3f157b184621bc415b57af9192518abd6c209251143ce2e390f2af570f2c15657a98fce152a8b6c88122d943863069303298e1b4c8af90e0a2b70dcc8ad836caf4f1ddcb85579784fa0abab76d6ed109946ce39a91b2af2b08c4051803b2ae910960298424a153028c854571586c20952048c0912f29142611795608123))) (q (ReplayFast.packedGroup 6 0x12dc2be84e0b20b524474d590383ee0a1aa0ec58b283a50a2c80c53106d21eca0e8c67904a5072e0e88007039563663b5931c9ad736447ea98d91ad53646c809019041e3642c80c211042635c2c7fcc83065e32c29e5c5552795481638687090a091a56467919b0d2943ce86690f31162110490250f3806e43cac7ec7030e1217d2c7dc55b02c13436a4482b4982f343460a8623182d343631486271a1963e68db8029083a034426458f7838a3c82120c2d905a6090286cc03121b14ed61f693ef276963d69f79454b1e700c4b47522588ee4892c78c10d124563be0aa81572db163b60198269235163ae42388c331d3161424458e78ce611ec9b7588984ca533abf7c10d23755b9e22e9450a9bb00d4bb35427a98a509aa3dc39307b544f60939228a24f14b457f4c73afde5502635c2570046042a628c491091e0422615c5670ad213f4c484c25985630941aa834f18f130966158c3906a63092615c349069a0d146154c49a9ba0c4a3c5c629038a5b9a3c3c1ef0516449a37ec7870dfa1e2a622c63721c90ee617581f107710eee17c82de876f20048ac42cf87760b3c1db4b9b85c644f4a3d4b87970e0cdc1a8834f17352e1e6228b8706aa31ca622c33f067a2e425edc351067e31aa5eacbd5188a2f5c2a48c5097ab31245ea854317b531262a285471891441e198834b068631ca68bd889220e345c65c58e580a610ac01e930f00fa445cb168424b10300f4c4058dfa1f2637c9cc58e38082471cc70d0eb31bf04d405550bb805e42ea986c45d2619637601e842b00a601fa6c0cd8131b7083cc6cc2151e4136066c082111acd62263dc9888b10b1fbcc42538588c24e12103c283040d3f362c58fcc985b0dec616548d8b2e52322dac5d50b69617e181985eb07b0274c1e42bf8e460afac50c46530d15fc601a97f0aea3055cba856318cfe58c29e1c0cf3141032e06593c2a6af0fb49ab51c5a75a4712841c1a521054f8622b93e0b1af1d8c22c58d58d821592ad2c73f2b49634e42388c32975634639984aca16b028c85a548d89e65232c67c5451e8163362bd8f40b197121424d9254b19300d4a0a58c78856014c11b85e30f3a4be6b159549088a4be2c62c46f3187096ca6750a780a6429ac60c42f23b562feb6d8482b17b00dcc13c5c32d1d17362e69826b177010403645b58372184c2da58b98dde1e7cb5b9384b16f118cc5ac135245162ce10794f6a2ff10a48bf58b184de447ac2ac1b730a962be46f801500d962b610a94f68bdf1c342f758ab8da6457c7c158a9821a1472c53c4510d4d544638687050959531e3619510a22b531c88a58a58062628e23594acb143155488a589f8eee1dfc7a44ff384c63fcac4ec73f19c1626e09093e2b13300cc0465897822e3bcac4ac4df0c65624e1ad8254b1231b1c1cf87dca2e745cc7a64bed85ca616a5efcbed17bd623e00f801900f93fe612d82631ff1623626e8b4ab113441c68b9888b1170e741434d178fde345ac44c7e7196d345e3fa8d16b10f1fa465758858fce1fb4658572b85320bfcb95515b85a60ef41cb915a972f2e5c2de85c31bf546c68d88876b10711949cd52eb909222bc9755881ac5610ac029940f25fd4e163cf9384aba315d427495d0afef4344bfb539b824e4e6ac3fc5b72a015106b5b853aa4d31644a209268b0fb19dc228805328a24c34c3dc48d0841584e27f83ef2c2561e623b987780a6108cb16807cb0eb19e4340c6810bdd61ce0a99292b0e300b4c37c847309d482623d9208b0db025c00c931ca5bb166496e53f189f613f422b847b0f9e1b847f186ab0da61e649f8523ba4764ecac35c58b2852230c467919b2e0161a63d08fe2b0cf00e49fa52ffac564bfca285865822e4b3ac31c46f2975508e0969228a5c71184a1145b383fe16cc30d4695a5c61a52c30c09d2205617e41086490e916176181872710461d2ab73c7f52dcd616e15d945704350afe17382beadef192487150018b4e5bda611cc2304be096c7ee4c23a00209947e84bbdaca21b625c9c1151c7d2e265de8c2317262e1c1988b8897270d0c19b8b92b0b309642024af7a3962c6459084cf161d19d63f38af68b6b19d42da585785ba0b54074530da7b258aa8bdc4f3261a45ec45453b387da116ca344f0d9e1a3d9c08e8dc88aaf00ec9d9807e8a9f155c2a78458b0ab17a402181e4b0a700ec0f282f92db24a84058585188c21e7c7f1584f822e022ac26c495019602dac25c7290e9550660198269283210f4a67584982664e62c23c127272d611611885dd03c55d763d5975cb087473cbd75841826654ca86fc20f21bd60fe339846128d160f622f8127253501b622e85db0852102a034c06d00d200a2c1dc4a12d9560e606c8a84b06f11742ed86a694ff036453f5835812e60ce22591f6b063085402f582f815643aac16c347066a31c2c15c02d299d60a623193e6b00711742149802a50f11ac943526b88c24d8a8c0c02d2302043c006926aa6ff11849bf87a50d51609e2ec9370a14309a4a3290a12751609606c982384260182b64c1132d91002e005801129895fee08f97fab04310a4c05545b8b46516ac0fcb4916961bc42d1581d8b621862c0dc59f1059602e2f1980ab03300cca0a581787561ff2c0ac03328b133be2ec8cee9f2f177433a81e5036a187c7cb5523aa4614f2c09c44f0a79) (q (ReplayFast.packedGroup 6 0x1cac5c1cb830e952b3623b843480df01bc5dc908d15ee2b1c0d185a480df55145dd992d159a423457b80eb01c60d9403b806f01262f4480d8e0304d246147ea4bd185f6038c1e580e6979f13645884acda11a038c1b2836703e9080656681bb0402093a5ddc2fb01d2038cc8c83bd00ee01bc5dd99232ead2eee07199192b36068c8468af701d60d941b38ac703ea2dee7fc8b7a9773038c17d8b83879e039a5bdce2d04ba37d2566c1bb2ade0952563cac9159a13645634b7184b65d8a58bc0391f792bdec9680e306ca0d9c29c8c6f06ca0d9c1ac8af7306614ea57bc45723ed2bb61119922820700e48e340eb85f6038c08180eb15d72aac073450f9f8e143c6ee811d1f09143e2878fc6955b00ec931807c95570ef485240eb8206038c07583bd2ead040e071836702061aa41ac82a103a1040e17d81031257067c073450f8226045c6f442c59a3e38141098dec83eb3274c724103aa8a07d40818c6f036a00ec0f2410381c60d9c35482c532420d94a9982fb05b2040c1ac883f12561b8433983e10d5e0624224845d020e143a54bcf6d022e373a287c50f15562ab454b8c9d1ed92ab65568aeb01e22a6c3f98aa295d72bb43f98ae8955b2aa43f98aac95572a8457580f11555143e57b8ef5193a143c54d87f315412bde7d18f9d2f9a377a495c0e306ce0bec16280e72a961aa2492c44708aa1aba162c0e306ca0bec1b386a905b2040c0fa86eb0dbe0f840c482c5324631bc41f9545254201f4216919d05961c1c38194f30fba1e1457b440f88ba103a3c2d67f326a52e42b542c581c60d64b2a80e306ce0bec16c86a90dd60f840c486df06ca040c0fa8c6f059620fc38387030e561f74074806f0cc61844a79856915ed07d607181f703ea0d641274103834620941f040e381c6040c3c281f732720b120fcc44703f11e168ab8784913313644b1478585f64e2444c878505f664ac08182d907b2067c0718aeb05f664ac08182d907b2067c0d180e309b22ba23c2c89905f664ac08182d907b2068c5b883db0fca062458b85130e3a0d043ab87851256249448c889305921cd45ab8b7b09b22f44af18be896f764ac17d810305b20f640c4819f15552d5e1c29192962f0becc95810305b20f640cf81a316462264c9582fb02060b641ec819f326d226617d992b02060b641ec819f2bce2c5c17d992b02060b641ec81950346579c29c819f161e2dc417d992b02060b641ed87e507b2062407195e70a222d5c5f38c97070a03c41a087570626226449682c90e221e125abcb710a220becc95810305b20f6c3f283d90312068c07195e70e262dec5c1862917720d047948211042a3f846bf803b05921c1c39a8b5719ea203c90a4bb9abce0becb9b8c949707067c5c14b958a8e0e34ae04b838fca144438995e1122e2394573878586821e125bdcbcf17ee0e1407883410eae31243c24b71aad664ac08182fb05b20f640cf81950346579c5b6d93d15352d9e5b38b9517062dec1458f289317262c0144b6b96d62dc45dd4b6b97722dac3118b6c9773189c3148bb8ab031134ac04a979536136454b593db27a2a5ac9fcaa3154a1f9c550572985162a22a76c2f303de086a3c3c2f30f0d040e081992b2bce5ca41ef81a3033e065454b938d29d964f626c8aa0b2771fcc3f48bcab273074c1275729a3ca646266cc1a32e512ebe5d98baf0c522da2486c90d19b1649623286a682070becc928102b0271114c0951df8af6477ac98c1b90e1d040e0819918a42b0434b9a9233326a026c5e04103821a5d5c1c9993101c6067cc9c8103020e008c90a5939821a5cd41628bc1306b00fcc1a4c9d821a32742874fa19f421cfc7d1593789b22cc2c9ac445089215aa6edcddb1e8164ce7a485811e8164c61c89756b25f0e441009756b25b0becc924bcd8fda2f32b91cbb3176a1f9c5db505780ae11e4b914e3da0ae5f6c71e592b85f603a417d82c90e6a142416259299b5e649ebed8eb6b24b068c0735923836a079229bc44708a614da8a3c72b2c9256da5e0d147178236fac90c82112156446c88902aaf8f112cbe3591f95162a4419f8aa2b23b6474576833d159d64761aa83411581646e2228422a09310942108479180140c62ee8666977f2efc8188f44977f1dec3bc9048972b2e9c5ca833f16f52dbe5e18bbf16dd50161ca975699bb50140ae490d921a3372846c0732119343e6878a72b2330bec0734bc1a28e36dc08c8dc496e32f043128b70a80b50140814d1188aa009c12b4d0f8c5226ea071c0e30589305e60b8d111a1d645e2898511147543ce08f82670efe43ca64ec5130a222c3a071c2fb071e32741ec81b701c51ed63b091210f6952163b09484b21313344aa58e58a1e2a6c2868a968a1f2a8c58b850f164532761c782fb05921c0ca428735036e3274012985301d140b6816826104c6382264ec189032a0bec164838f2eae1c0ca428105193a03a2071c2fb0592038c39a95c883f307e4c84588b83ee622aabcc3050ada01c4abc56dbadb63bc2c3cd87931c955b6250956d297564568af946cb22719e4b2a81b70d561ab42f385d525561d84913870f0a021162c88d7db1c1d643e3a390e30e4a1a9ac86c019251d642e8da86d4a41709f4905590983ea00a2bf1c64b08025f8ac83c52b095563c63b187da8afb1184279879f25c614ec24d98f089c3) (ReplayFast.packedGroup 6 0x2204aa35951806e52aaca7c64b0861653636982030db1652e22e85e90d55652608f8dbeb28f00cc132808ca4c34f5c93057c18b66186c1f98028987719cc36f86d28b1b1634be04b7586762dd261bcc37187565162c4974526095ea625b97a909c1650e0fb8fd490fb21f49c859419e0e5532c9ecd011a061fd465655bf8b3656faa1bd3850dd650dac9cc73f15f22cc43f58af4b26f469c9c8592d8af6591aa07c45b28a21294253962b00a610ac01e84f7281e1c3ac95c6c11055648e13194cea9d7438cb0194eaac8f469ca9052dd879e4b72a6dc45b007a10bca9584090b9e177c25292850f2e14eaa1bccef286d307e24d8c1e9a171cfc2704cb3a50a591a62fd4db2d192bf657e84d3160d317633c90c932465d5262dcd091a161fd46594c3985ae0b4c0b24c3798b630e43f38c3698b71fbc3f58c5a9877317c61d87f518b9648e27a844f0b99639e9f798e6b24313cc2ca917b0a694cae0db932b2e0947461c7839123a163de018964eb1cb61e4492587f8f1a1e6491358798f2a1e9c913583388821a3a2bbc4e90eee15da9fec03127f9602e09c883eafd304b48dd57df8cf254a4ab551e3a932478aa8ac2d905a609222afc55f2a2921760f986b720fd0c4e1c28313029a217444b575787260592b9ec1ef051e086263dcc3d18f60d0c65054b1825252c2b9bc7e52291510e017944281d708bc075988f2fbe0202954c6e7047a028c954822aae5304145e056ef80a610b403f5375a6ea4322b72c03d30f15b5612e8f28ad2f4a241049184acff124c2ae8504ac1b4aac35655798cf2119422c54e390161f72984c75716ad18560fb861504912cd602192e116693c4ec268420953b098c54e8f0e9e0f1a0c18f91f6953b097c12d8a9d1e0e17a47804f079e0e3c0433c80350b6e0224b1e966507f633cc45788c5090611a42368f1307e239cc7408e7b2a5260fc4294fbb8976109a789d6552a9a3c4c18f83ef1f753c4e2ea85e72caa55349b8831f0652374254ed30904be55e4782867901120a2488f81b72caa553c429813b153a078c0f4803b29c61e841ae960d2902458c7894bcbacfe2f2c3f88bb2acff1fbc3fc8bb69e2702240568aa515262a843f78f12ac1b022414480ad153d538e0fb86a906ee0bfc5dd86eb04912a76044825f04c655e4782954f027655ac7749655063e19e488f839710a60a24160947f06b2249435494e3015a2a745518a930e360a4454481f704921bac36f86570fba2a8455282ef114d538eb2a830d036e00ec78394a7108a428c78580f9015e538a995d32b03d155e633c97551e0915f62ca857caadf123c9b7556b8cf21174b2a81b70bd2010cb4b554b807263e2aa2c73f18311856169828680af015c30a8422a4ab495423f52fd89d24bf41a68514aa675c249d454ed8e5e123c25653738dd64dcaa5cc585235151063bf96eea84303040734841885e602a292c52d0a4a14cc42053f784625c129dac6730dc656c29c4ce8322fe39f29afc7950e1d4c2612d8f00a45719cc2cf85a5242b11ec370922aa3270dfc8568fc68a5f14bcb065187900251b20b6c16d28ed451e1818748a11b0c0c411984a9ff30e547c14fe1873a4c227eac39d2da93f1e38f834705753ede17e91469f6b1ca4b0e4fa186d645127cec3052af201c42b681bf05ba45243108248999b1cac9af40d181a233327c2c0c100d538162468ef69bd30d8c9fb4db7b1e245643564d1fa732118c2f4933f286614cc3574c9d847a55d264bc49b30fd236e09c87ab2881152e09c9532882712dc220843d0af6325c46d854b0d6a3bc4a108412992f231c778422b84560144027973c845701ec03e822b214932562378db298930f5c96e4c1f8b6e0ff25ffc52d09512fde29584a897d32bb454f4bad8462078a5d5c2672dc92e0e274857511ad2db621b8b0496371894c7b4b19a3364ea258acbff183e1fac3fa87f71a112c3638994ed0fce21bc48f95e095cf1fd47a44aab8266440a554c5630742033c3ef870b099519f646f801508524c0c225867d0812102c24692b48a730e2405d888a83eb17949da40e38aba3e0a037cb2116461f9c592406baa8a64b403780e306ca0d9c17d9919033e0ef489795bb03be07d429c806b155114e629c81df2b761cd403e8401095e0fc424893bc83eb01bc17d9919225e077cadd819f01c607d45558be900a201f2553cbab175a133c5d941f581c601bc5c1992d3232067c1e782fb225e075c0ef95bb077a06241b2835906ce07d45548aa716d92aa6950807c954f01ac5548aa71626254c58a8b0f15ce03c4325802909a63e845fb8b0c95532c6c59095ad15d22c7c55484cf0c9603c458c8bf71f412c6e26684d912c62c6c014984d17ef1254919908497d310042554be79f6e15d47da43fd806a461c1fe4a8d951a5ca4545469987e20fb4223853b09611a0634c868097a31db49134bcfafd20f8a113c2d9044e0f825dec391053e0f825ddc39105420f825bdc39510160f82594c67317792bb6429892b1b892bae3b290c280df5514071806f18de0bec5758ac780762bb2495cdb9022636da049c039012501be17d892b325a2e0c56380e306ca0d9c0fa806e95ef2dec7ea40eb845e2ab2037cb8300de038c1b38aff161203ac3468bcf165103ae57b80eb1ed12ee63468f6897071cac07182fb170501be07182fb00de))))) (q (q (q (ReplayFast.packedGroup 6 0x44822acc5610a3e20043cf83b7007600fc2f485dd1ea23724bed80a71ef22bfc58587ed160d106e20d949b0991147e298801b0d3a14bc3d58019002e147c2ac87b72555147e3d580190d3a4aac29585310a3e20043cf80170bba0414566818f0316438c541ca8315f52b3634e851f0a62447c0848397020a14ac5668165019e1262566c7932a9923567a4825f1e7120062ee85e90fc700ec21c46cdb24e3a822b0c79f0bba1a74352869f321d0ede1db81df0076077400d85d50bd2177434e86a50e5a1a7c2db86cd0ac21f8c2278801236a4de2400c7a132251f8e95d84348ac31d6c01f80171002456489287e326761e843cf88072ef223540a08bc117122dbc81585611c1d1b365758acd08b115863cf87a10eb600fc00b912526765de45e08cf2876f1a942b0875b03be07742ea85dd0d3a1cb434f83b72a9915863ad85d50d3a1a9439685610fb21f3c5d445618d3a1a9400d854f0076077401f85d50bba1cb434f88010d9a448c1ca839f15d60abc22c80a70ac22bf457f4801900244d416991228d9b1e7c3d086a5002e17542f4872d0d3e1b348958aeb322615843dac4ab09311b362f485dd0e5a4de21dbc75b007e005c0df86cd076e456489287e326761f943d0879f100e5de446a814117825f945c546cd807600fc00d8c7f0fca1e843cf880710021ed436684590a0205045e08ba28f6b06fcbf287b50d9614040a0909717822e2e5d28b8922922e2a3dad7e5037e1ed415780a715b62b945838ac5066e452263fc75b175243f41cf82af1883029c5824be5802a11e4210849326c52ea6a36801b0fba2baca33461db1ce117420545b18c3618742d887d908f61b6246ac2d90fa2186228dd5092126126c2db88d50a352d4e214930296a3466c46785890eee5e3c97d49e78eb61c9440087ae922f0bfc153919491b31f9c3a994828f0f18a43c346ff83861a3438d86292bc6247448b88e711ca172437f95d4913f067c90f4883836e567242dd6b51b711bf6199834518e11a0604e972e8cc70b4c16a82d7269515b64f487f513cd11ce119803b0102623c17d81e087730ee4be299491c190ee6b5a8de28163013c058437f818e030c2b7437986020e447ea82df018e15ba178c0bb06fe222a10dc2f10436515c15f421f87220a641f041758e3e070415d945711b105b61b2914a829b1bf45e982ba81f7310410f8ce701f631fc0a6891f2286245c4728915112632a466b87f905de0de40b68ce910563d240ba8ba906be324c1bd912882eb05d428882cf0dfa0a443468c092b76336a0b6c37905f651cc5d4817502da0ed41678be506fa0a44632994318110de61a5834919d251cc5d4421fa3d6335a0a6ccd710b632a466b87f909b2331c39b8a3705f631bcaf3832d043e3024af18cdb1882075c0ef82910182134c44f9421199e061c0c9848d222e0534c9a91af0959087e26983b9199d03ee6738cd701f6136466340fb99ce335c65487f901f6134c66784df16a2198c24691172ca611dc1bc821f18120ee688e80711615087e6738bf50c421c6415c82ef146e087c3138cdb19ca337c39985ab298e1c3c63284fd0772228c44182bb037e1a04af6845886f3339c6548cd709be2d443fc80fb09a6333c0638bf50cc61c641778b53110222842398169161615b41bc4b538512188451b82bb037e084460483052b462d4a239cca909be2d4433187f905de51dc5f28b0b030e11cc182837998120a4462040fb99ce32a466b84df16a2198c38c87f905de245c48f888122860aec07d8ba902da2f9458580c3030e15b4aa340fb923e450c67384df16a2198c3fc82ef1f3a423c16783b312122f940b4837901f53e7667382ef0e32198c48b88810576247c8a184df16a21fe4144910f02d22c2c7ce954798120704620510fa8ee0ed45f2837906f605fc07dc0c3192603ec0ae4663868a0d1c5d4866319d13e9e299910e8cc7136466384d30a661cbc331489f89a603a4667807d00a6594a034c305018201a4074485b89be2d42331c4ad091a333a239c4df09a62d44af48cce87730df41d9421f98fe0ee46208ce70c5231fc0e2914919ca1e2c2398cdf05e61c5415d888510da5cf463286c310e61f94148821f04da1a1437b421f843e32a463f81c519ce18a438a82f307720aec442886d19ca5cf463282a316150ee61a18c40843f31fc0e28ce70c520bcc10f8c6503de216c10c421f98fe16dc10481e30722071467386290b6e082479086670cc60a84101889f07723e9c10f8b50913f551c5a883010346429444f55479616069426f8cd6913f446c66b84d3199d087e0e2862905e6036410f885baa8e21aa1dcc301243e0f841969736829b1cbc5d483a30ae205a45f281ab06fe57646678545017e134c6738fb516b61f9416788a3113e220c42d814d01e2324c1b08c4118fe33b466d91130c6e30241dc8cdeabb31cbcb299117091a11dc90084aca53f459435448d985165762302c72730bd11ce17585a703e2071439082bb10fe221447488e710da470430285c904325cf4335847305224a7c46c869290a313cc29d45398a72214406e595fa75a109acaec729228d0c4e0788312b2b70b9caeb5959abba0af2ca9c5131de9264e07899529307260c4c281c51325616e39081c530b5655e17382bcb0970c0cc25453983e614e2caac19f2161654e05d8312aa8f) (q (ReplayFast.packedGroup 6 0x5edccb8834d0fea665c22984470a7a29042898f3f1f3a371457698fd1e3a38647b480911e5e098c4ec58fd9b8a0fbc7ac8e5707464c0c3fa999731fa3da43768f2f04b66322c7ec1bf1cae5edc1d19303332e0fb434280910b8e3cbc533998d051e63f4c48856cb33f0434ccf8cc707da0fbccd484311cae1fdc5138a23146e43a4ad1896f3357134451259a9a71a0434ccf8cc7069a66a42898a3f0caa288acd4c10d333e0e8c1bb8f3eb34f1cdc258599d821a114c22383ed07e26672cd2c0b9017e039c0c589a8b1f70df417181c503de0a3c7e3887f1102222c45080b9017e0ec44d48169074263eacd1c4ab1481663ecc78a1ab3431c94ac0599f88a6111c1f683f1330214f2cc8ca750fee296a7cfd9911f3d65c62298025021265c408257b7af6e1fd43f78a7cb33b244429e599b8342252acccc72f07da0fc4254599787da3922a39c027003651cc0f4599585460942cc9ca5b0ff229cacc8d99114c21fbc52e59918ff21fc453d598f94ee1fc452d598d87da4c0ca33998d14d21fd4533598d8c9a0f8acc5ca2933130fb41f786550861661e26e896cab470fc41f795a2b30b1ca4254598387e60fb439385f48ca30fcc1f685ed0bea1944b4149999cae114c22383ed07e2266429e87f5132e660639484aeb2ff1344525597d94e629dc3f38a74b2f7296c53984d9147d65e639784ae8d33114c3948698a21f009c00d872d221d43561b390d4b2ef115422697b187225ec2cbac027251d65ce0cf807eac2b1154b0a5913888e006cc8959718ab646d2cb7c455004e65b615082508c2f0fcc1f78616b2d7275c532868d14e9343e6878a64977b395c22a802704a209545de86c706ba0c0ccb35969a2e63702cb3d96732d229843f38a5eb2d31fb43f98a7cb2cf29e453d87e914b965961ac8254932726944c88a05132625d2cb1c28704a165861f683ef08651dd63ba8938b29319544a8594394e625e426e8a3eb24f2f044ca59138136066404b58e587e60fbc361908893a7274c0e081c313e96346c688a7d0fe2297ac68c7f70fd62982af6d5ed14f21fe452f585f899e291ac2bc027003617740f357c5a25609525fbc72f17ed5ede53d87eb14f15d2e72b8a1f143a1f9c3f98a2124622852b9bc3db2d8f0d7412a56b580f210cab36c4cf142157b63fa87f714b9579e4bd87f512d95766b2a95d58ec24512addc4cf1425185e3608616a1df0b5487755a38aa6130aacec625137556063ad92269f8f0b8c7e35563ae564574ac0554788aa113448b82ff17761b72a3bd4771451537e1ac9654a98f1b1c89054a187da0fbc03a8434a937308c7048dff04b237c24eeca33146a1f9c51b456d8ada2772a33d467137d520e1f983ed004e006ca5087270be551de3118a32a8e745940f04a6f94de29c2a33c9b10fea26f2537ca6f0fea2862a2bca0f14661fd451a537994ee29cc3f78a1aa69726ec0e289f6a60729d453987f514354bee52d8a750fe629ca8ffca770fd629d27cac1171f29087e17f821ea3d728cc8c5c4d3144944964b784df1465448e1f883ef12c6137c269893d29e6255288ec0270036008401295aca21f1cc40f3508f86c609524e4c35f03c1270e4e189c9066e27b24e1c331065e270a455c455115541be26b8a12a08f111c00d80969f3b111c00d809a9e1b16dcb274e198bba6392707c3ed07de10cc4a84e0d92a233a61f783ed0861339e51295af12dd337e26d84dd181d336e51d8a41199f0fc41f784df09a625c4a798a38998f0fb42554899913256b2649c4cf09ba25ca079c98913fe0d0450f40ef81de0c3484b80f3028a47fa0fac45d03e931fe11c966c81bb02ec0b780dc98f70b5c8c54be580a65eda5d4c03d089213ec96498d108112e96790826904ce383a5c5c4f924d52bf627983ed094e12949304acd82aa45e2455c02704a9222609481532465216e19496548fc700c4b3147b7884211e4872475f816a55322acc2d50592554a20dc14f2d8d080e2ee85e90fc6080a1dbcf6d0b023d92101c69f03ba0edc2ac841b102a080cbf243b990b60ee408d811f1b89106e1db81dd0bba1a74352869f0406643cbf24203840644821ffd94d227e1b4a101c5d50bba5274101875f227d0ede2ac8571083600ac2f485dd0b6e0edc1ff904720de0fec23694de876f106c01f802b002e17a42ee85b7076d15662ac841b007e00ac00b85e90bba16dc3db83b7876e3d9c4448e192e9638ea444cf671ea233cc78681171112589477c47b79ece0ffe7a883fb2cc23dba1dbc3b70d3a1a7c1ff87b68ebf1a743528be525761d7caa648019c96558c72a47b788f61b4a30dc817228d156634f869d0bba1a942ac990f0f4257342f4841b0956077c01d803f005616dc30d83fb116a22bc90688c50f6e3cfc6a88dc518f615ec2c892cf28c63d947858bc112363daa3dbc4a11985186e7a68f3b0b0a31ea2acc5e9083612ac0ee869f2fca17e466185590c350ffe00d85d50bba1a7435283ff08b2526427d954c8c373d342b0c58519a1156601d841b00561a942db83fb115622bc45b88c509423544a3195251de23dac7ac8f6517ca4d8c28fc4fd2a99106e34f81dd100215842ac97e50baa1cb435285dd250a1a7400d845907fe106c34f81dd100215842ac97e50a3e00ec2ea85dd0d3a1a9439692850c364aec3db461b8c36615c5a347b7a93a) (ReplayFast.packedGroup 6 0x9c50e8a7b072a062417b825732ca0f6a12bc0bd143a395c2e4861725f506264fc80bd143a06241a982ba831302f450e89f90c2e095c0c4995b12f50aee4cb819912c5062672b92fb14ba02f450e80d714f6114c2238025031206544d48105132e14ec2888e1922a2282212bce57017a287406b8a7b0c2e4bec22a802710fe224c12b897b031206544d48997261228243b3989104a1095e05e8a1d0c2e2974229844707da258c0cc853b09b6668a06bc0bd1cae1ee406b996732fa0afc3f38a1d04ae0aec30bc1a512c50aee72b87e70b921d4c455838f13f21c7c223802700360f7c1f0832d06b60bfc4ec809b132e26f40f082bb038220e478a8f011b7624b408e82630f110deecac8b5685770b8417f82bb038226f212bc0d7017a395c15f87e7143a1ee4cbe996708aa009c17b837b17760dfc12b45c98556258a1bfc2f7071e0d641ee437b85ee395c3f38455004e05a40c881a3033a26a44bd899701760dec504838f06b265b41ed437b8ea60fc41f78341062615042a484c314990afe72b80d70f72659c05e8a1f14f20afc1bd8a4306fe13744be437f88a611340d1806b06fe168a1bdc0d7017a287c72b87b932fa0dec155896486f71ee472b80d7017a287c15f87370916659c17b837b07c1122e22a8453071e2f421c6c3ed07e224421bdc1a512c90afe06b8e570f7265f415f837b0cb227721bdce5701ae1ee41bd42bf81ae395c3dc82bf06f733a44ee42bf937e035c53c89fb0e320ba405e8a1f1cae1ee4cbe83ed07de188415f8a69038a277431f8a710866169c02d94a310d221ac47488dd10ba47042e489e90d661a1415086f6857f035c72b87b932fa192c4ee421b85b20b541558175834a0f8206bce57004e006c092817506f607bc51f938d043627ec39190ed30ba188406b8a348437395c0ba837b03de28fc38e8125004e006c876985d0c4228c406bd17d0c86079c72b8a750f72113422a86d30ea627dc53289bb14da0b940e285a703e2035cad78a4b091620ec43f88e305761de42e440d793ee0b944bc82bf04363c9443f87bf01ae222a1bdca750fd2296a0bac125233a28d4178998b024a46740ba821983de288a0bace570fd204941f883ef144e43b4310863d0cae28ac4d981f1271a27bc17281c502ea289426395af279602e44b789a1057e0e348564175838a0b940f88e570fd2289c38d8753091605d441c886f09a20aec10c896f065a0a2466c41758b4e1c02092c0bd1436662450740bd9cae02f43dc87eb2f6e47fccc48a34817b0e8c72b80bd14fa05d49818a7906f629a409286210c46185c5374125817a29f472b81752bda0e8c53c82ef06f629a4a2b95a3149e4c0c1f683f107de049436386490ada23bc43784cf0862290c32c891128ce27ec0e2973c824b02f453e8e5702ea57b41d18a7905de0dec53494572b46293c98183ed07e20fbc9ef8a0b099e10cc2188a4300b618fc32c891114de519c09289fa8c934c0c35986c70d8215b453781f320fd0dee72b83a302ea515c0ba8e5707464c0c1f683ef329d05d605e8175146a193c6744175817a05d453a41ef87da0fc4cc04175817a05d432a8a3482eb02f453e817514e2242c51a917d13f629a4013801b137e079c58d41758c7a185a0b7c6552c05049631281f1065e616a05ece570fee331c0b780bd31a26644c488703232e05d205ec16f024a331c4cc81ef0c926624c728a372b46624438187510ece58748cb89b3144628a44b78a25140228ac17581f10e3a02f4245837b215d19260f78e5707e60fbc8ff8a3f14ca568c845871d1462292c536917d091656742d389bb271a27dc0e28fc710fe221441d88e70ee217220f7ce570e4e587417891ff147e25e4ad1997e82df04946638e5702de07bc4cc864913c647fccc48a3693c7115422683ef2b4648c4440875113ca278c8a082f10dad27962268ce93312190cafb49e38d6628c44d98a2314522894360871d091640045154649a2fa28dc4408703232e28c20f7ce570fee19220bac1ef02e905be6638e570fee05bc324d8d13322574c324817582ea0bc452946499cae66440f7c655144d05d62db89b7004e006c485861703ce27cc58d8a5482df331c0b795d3198e05bcafa82f10696662432486210c7a07bc4f189b905d605d49c689f483df1c6c34681ee93330fb41f887292bce266425441ef9366277c515828d05d607bc0e185a7289d19260b795f5198e0bc4cc4890b14520d2c51b89b313be27bc30b82eb02ea189451542f1a2ca1924a41416f998e395c1f983f123fe27944d395a306fa292c05f919314ca459439389bb2c3a44ac17581ef051e25e4503816f066a0bc48965193946245f44dd938d05d607bc4fb81c5232557d666399891395579e1f683f10a5a6612aebc3f307de28ac8b889b2998f395c3fa83a326065edc6638a091c331d9cc489614998f1154013830d04a922061d095f4824b395c1d183ed07de667c0928e190862515a092ce570fea331c092999d13f104960868e572bda5edccb883a326060d343fa83f307da0fc41f782e32bae21fc09295e72ca6293425787030e666244533856d06fa63eca339171060a29bccd281f3111504961a682e32bae2204450888710b2395c663850709365edc1d19303332e0fb41f88173024a12bc38198910ada0df41d8828d29b138660868e572bda))) (q (ReplayFast.packedGroup 6 0x33c2b5488587e20fbc06784ca9103135c26a8a5c90d713442668974907720ec7064869872e595235bc6b7292d21660fb963e9073009c00d8021004a20e241dc65912a120e689195ac817b02f404a8a1e81af025406b8a7c8fbb030cbab4189810a0622245c3950915194639386508f7f136466747898cf252ca3b8c1372b7d1d5e3748c48844f0b54113474b88ca1aba380c053209115361a58bda88e311c42a6421b904a086a358c03507f51a663f48b948c9317449b446438bc649da30dc30316f5185e14d988a8b932074c80456d88ba50e22afc7250c35156e249855e80af11e402b40958ede0252288c01927e90e2623c90e0870b13d4b3c4383889661f21bfc44927e10c4e16b957685a3209484141ed88964f820c4c46b252905ae23098b882c716548bd4161806657ea092c5071efd048e39995ea817f259404ac0bf1cae048c09292fb012a0aac0b040959cae048c09292fb32ce02fc04a8455004e0f7c0b18bbd27be09520b1ce57024604940b0c0270036008401289630fe656b2092c1ed017e02540b08301024a0fbc703802707da10c42198073208e1884ca780d7332e006c0f28967072a465437397db0fba1c0c1658dbb13a6250a0b0c1ed017e025406b8027003605840c4897f06260f7c4ed88ab071e0dfc1ad83e113fa266c17f816b138207840b14189812a02fc0f6812505a20624b0a42d1922e0fb400d802107de0e120b0c12503da02fc04a83ed003600841f7816105a2245c1c1838585565ad21c1d97107be06241ad8d1085a307b409180bf012a035c53d897f13560c4c1c983e1070630e20b0c1ed024602fc04a80d705a229ec4bf89ab07260c4c63d81610707155426b8a5086270aac4b342d1824a07b405f809507da006c01083ef122e0b4470c81891a210b461558079086a2504373923083db04941f683ef086607b44bc812500e625820f6c1ed01ae29dcad196f0857f135c4bc41ed824629ca092ca31024602fc04a8e57024a245c4ee4189a32a0b54363963e824b035c51b81890036008405f8095024a0c0403f80ab12a10626cb780be824702fc04a80d70606048ccc48a37024b46541558950824702fc181809501ae1154013874b0e0629dc1ca8b7b251a538a079c9d3137226bc0e389ac817f049472b80bd012a28743f98a150b4602f472b8a1d0fe6285407989ed05d2035c51085530ab6284c4cf80bf13fe1d5c19d812282df135c4b640bf817e02f450e8e572606035c51083f307e21d9c89593df31221acc360856d14de0e240f982d111da52542678a170e662842091c0bd01ae288472b8a1d0fe628542a98a130ab60fb409197732cd9048e05e899f143a03cc4f682e90e3e0dec4c440f3817a4e3450e80f314260e34b3640f387e20fcc06b80bd144205bc895938d143a395c3f98a15024626241f78553155242144cf80f302d625b20b7c0bd012a4e3450e8e570fe628540918453088e1cdc29e85a4824702f406b8a210172284450e95a32b7502e61f683f10a5a669a04ac0bd017202540918a15143605bc1849153141d05be50d896d02de136c508416f82de283a091c095017a02e40f780d71442568c509999b142213444b640958172114c223812303de06740d2853d012a062406b896683130ef4196819d004a07bc0d181a503220c0c01095a301a60b7c0f682bf12924e340c442bf88aa009ca6093de831300942298105031226744c289f101e2654a0c4c02508a6041415f83130a2625c40c489a286273bd40788940857f26044b48189870a0b9c05d90ad32b502560ce80250036111c0d2809508a60644082857117820aea091c0b901ae114c1f8844d07de048c16d839507260e3c24583bd14c228344d5856b0e56132c4fe8a510676633a091c12301720c0c1ed81890172048cc8982f1124a035c22a8453088e009c12a825706b63864a39853b133629844ed89fd14d614440e38af68313048c05c830307b611542298447004e09541ad853b08aa009ccb28455088e1ab405c947333061a644eb899514ca645c5dc412381ae65bc53b83bf01720c0ccba86b129c502e672b83130172048c0c487f301ae0afc88e41238556069497d40b98626395c0c487f301ae02f41f983ed2606288450a85c912da0bd430b89ff02465d2c0c283a10ab6220435986c70d821b9c371997102ce1c0c2b68a6f0bda02e41c181f3142e0b444769494824702f40c48e570fe628542e4896d0246185e06b80bd144246d42a9906e8b93395c0c487f3017a285406b8a21062605a422a80270316065c079928d27bd0c4e72b81890fe6035c05e8313144228542e491b50aa6284c26b999b12d9172672b81890fe602f41898a150b92063c4a545c9817a0c4c72b81890fe62854091c16901e6066c4a540f3817a267c4ff875707da26240798b5701e2225c42c81230a0e144c2558a108627395c0c487f302d2035c013801b0042009415d810d057e659c97d95ad072a0634caa89d1134a25d41aa8e19140a1d5c1c29309132622542a0888f2e4a51e43638a5503e6278215fce570fe60aec0b48191034a068c4b0894112ce24f415f8e1912910afe05d839512c21d5c1a0838516ae0c4c44a8541111e5c94a3c86c712b607cc4a342bb857606740d2893e8577009c00d8021004a26440cc95ac84af0e3c17b835907b5062606b80bd08aa) (q (ReplayFast.packedGroup 6 0x1cc21946b7851e11541f9802707e21adc2ec97c48d6f1adc3ad84d901e51e0e9a58a648d6f1d6c26c828f30ae1ee43b78455088e0fcc226987f30f249ec72b83ef1e2e3c6c89c8f15075211ac24088c911ee1ff2147c455004e0a3c35b4781817e1bec04f8713a48236ea35bc021017e528405c875b09b2489c88799a11a1e03cc79046998e3e3f1c5e987828caf04b48e34625939e25ac26889cc8c2f114c1f8844d07de5d222fac99b132e1fbc4c4454991ce20bc72b42e585ca616a2a1c35b013505d605f8175017913661f983f1107512a68458250869b0a6c12842f3817e203c1558455004e095c12a42d188aa009c147d48104a105de146916d19d905c60cd95ca81731cb4ac04021946202e4010817102ee2024cd080bc82ef00840bb8a2682e3283c5138a3702e205de5199125144e0fbc26c8a232ca6462a0b8c7f11cae204c51a81710696272a0b8c7f11cae204c51a828f126e450c49988e50ea6427451182d128fa05a40b8817713423bbc4b742d185d60bb44d9896f0cae56aa147d5c30d3215042a189a1110a289210ccbf5123e450c19789091e8a51c48a440b9804202fc05c80cf04320e54403995510de560210cc0b90042289c51b8a311036395c3f695cd1465033e05f829f2c2902e651a80950172203c51840b9946a02540108a27019e47ac4108a30804328c401089b32bae0bcc51980b90fca209440c880d141e28d451b8753051e193416886b70432277a05cc02113660bcc5198e57012a28d405c8a0f0fde28dcac0872f0c490bce40f95d285a302543f2871307e60fb41f8893311ca17d451187330952440428386850f0108661c08753012a1f9405f83f107de570c10c87c2851f0e043a982ef012a1f9439d80bf07e20fbc514947710da2454474918f10ba570c3e189df0433150435984c30c2e28942a489a0817320641f983ef22e202fc15481a507be1694aa387ab0ded008605f801b043228cc01080b905e628d440c8e57051e0b44507428f8fde0a3c51b948113bd0bce10c8a3314520fc41f780950fca209440695e3141e28dc48a828f11d2463c4ef95c331ca150451584c32e4e550a05cc787146a02544128a0f0522272a010c21914660bcc013801b0042009405c8787146a0254412880d141e28dc1a6898b0c4a0fb41f8873317fd0d361c08753012a1f9438983f307da0d341d988a311422464472874111b21e0c3108a230d0a44023c3c0bf088e2064396869f054e395cac08a370fde283c15581a50b9248a405440b9843228cc514878701720a8451a40b985e6009c00d8021004a02543f28825101a578c5078a37123e1e2c1c0914313de0ecc05c834d13151e1e10c8a330c4b288c2fac4cf09ba339a10cc3f107de207c10c8095146a58a485b896f05ae131ccd540bf92c2189405f85f512a102fe3c380be8beb25841f683ef0862006c01084332b2656bc2fa48ef8d3e192c2f6483b8e621c3a41cc343138913563ad872526710716067999909a902fe4b081c51cae02fc40988388beb258c4a984cf12a90a9e1f983ed0d3e17d20e2c1c51076252c153895691cf664c50d483b817e1c9441d895691331efc66d95af09b2617a437c72f0e4a1efa436c7150c461d0241dc1c5129602fc3f8958112cd0a9e3fc8962843b2f044c641c5817e071440d8960838b02fc0e2872f2b02259c153821d12ad1e1e05f82a187da0fc45fb421d817e0fb41f88bf7038b254c013801b004200940e2821d2b5a02fc3ad83f307e21c3c3929122843b02fc0e290ff12aa258431284cf12c507164b38961017e0fcc1f681c50e5a1a7c2f6864b12a1071610e82a712ae18944b181c507da0fbc4ac89510c520a844a3878710ba21b44ad47878542251c3128963038a2564477886f0f0e2512150c21d0c4a258c15083910346137449e4625b3122542153ce57017e1fb44b189613292157a10ec0bf004e006c0108025103a205c44c41c5928607144b080bf054e206c4a886590df107164a180bf08aa0fcc01383ef038a45c440d96c72ac507164a18455089a087447181c50da50876cbb821d05fe02fc22a8027100e5cda10ec45507e611341f782a705321b5c8b781c58c8e254205fc965017e20ec00d80211c1e01e403e805b12c256bc488821d103e208447386552b722d6c388892d321226dc52989f3142a07c431281c5123924b641d801b0042383c03c807d12c2087432a95ab12a524761a38bec843b08744b1491192c220ec00d80211c1e01f44ad83ed07de21b631f8430843b087441d8e0f004e009400d80212b5a01e4ad784d312a9087641d801b0042383c05f807d12c20fb41f78825329e10c4310863f043a24444a582911289087641d894312ca1c4c05f87e51c1e016c17995e1123a21b410e81f11432298c37f89d4924b29cc2678a4a922f468c06b49119076250a0d1c1a3216123b601a917491cf1c9c00d802100fa01e43278b5a91c7115400d8021089a00941f7994d2f821b4a455c9d706a227da401cf4517be2e3440142bf857e292a44bca6712ee135c524483b90762582435c2d705ba09223dfccdb0f7e137426d8a5c8f7f25d43df897a89ab13544b9886b12e1135644b886b09aa28ea44bca4709b628e244ac821101e223e0678881911e220452384df1499223e4ba897b09a625ca067c45307e211341f784c3098e) (ReplayFast.packedGroup 6 0x3ca0e1c1f70dad03ce4be84db14bd006e00d80b900421f0c06b88251046650a00dc021017e1e2c05c8453088e14d400d87be804b0b5c925401b8172035c1f683ef32c2009400d87430861006e05c80d732c2208405f8075038603cc181845508a6122c1ec80a917a2111c00d854281e702e405f8455088e009c00d809f0d5a19440f4996b01e649046fd402581ae02fc2298025013a0f3c0cc818d020a2f0410e82bb09b625a20e1c45508a61cac913876d06b233320b8c3f107de226466d87bf14ba1334a798a4c82df193c01040f1804e006c0f380f3107237ba06ec075054a092205cc3ed004e006c1f780210172037410c80f11cae3e7ccc791630caa0bc40b884351216079c07988390f0261e478b40f1804202e406e816f0432152405f996104821e3c07841718ec209020b7c17108aa009c847802102e2115401381c302de071409392aa8387008406e80bf00e6204c0e1421982e202fc1b4828f0432206c41d428f82e202fc0cc802100ea0a940554219817e05c40cc836904320a241ef881701ba02e401080ab017e01cc447421982e20da405f819901ba02e401080270036033c1ef881730fe02ac10c828f07b20bdc0f08e84851f06fc42e95cf01e5086605f80730a92114c1f8844d07de0b6c1c9856b099622020e2c0bf07da0fbc21a86f1015505c606e83ed07e205c4cbc8536838702e44474171804202fc1f683ef0f0e037405c81c482df02fc1f683ef086a1bc405340f180e6071206ec0dd1cee008405c80dd02e205bc07880250f86006c1509157088e026c22993791cae070c26c87610f1e042410e8bc112d213744cb41c381ba05c40109157017205bc07893791012395a078c0250036455c223809b0e6202fc22983f3004e0fc440c9989051e395c2fa82a704320794166836102121e5c576818f0c2e070c3f78a0913b203c453341c3941a276c53580f181e2070c77542a7854e02fa0b7c0dd00421f0c15091570e6225b4508816f26ce4f3a153c65929410a3e1f983ed11dd05be3e191570e620fcc1f883ef102a28740b78a13098e1e4416b82c8843327044de87ef1361037606e81718a6202fc0cd99990b4a20640768a3e81bb00843e183ed07de05c410c828f0ec2641c4c68985131225a4391880f05c6655c443883732c2016c06e84d113024f2c4c7428f8666008410c87610ea21c0c0b880b9069a391405f82a906da5a0c153828e869b0fb4c83834c86670fb4010990704321d843a8817101720d341f68021320e08643b0875102e202e405f88193312395c32d83330c2e063c25483af1c810cce1998a1d13da27fc4b6871706722d5caee995686670ccc5a086b70fde13744bf46b793f22824391837a8c2f26a44cf87ef13550d3605f8027003629dc50389f714361bf44bc8a3f0e460b8c15e8173173621fc3f29379112645f4674864f16ae1e0c0f389a7031e3c0210cc02107da0fbc219824104320d3405c81711cae00849bc83ed07de653c1b686168cb7291452087ef1421185e01080bf00ea0a3a254d98714390a3e013801b03ce20e40798f16843309041a6817101720fcc1f887e510320a3c471922730fe1e44310872f0f3603b410c428f869a00841f983ed07e20fbc25482dd05b2489c3c8879b0866206414780b9004a196c66e86170b3d196e05f809d324d12a61f983ef0c3e0904254872d244d12a640c865b00410d361478455004e0d3472b84a904a1196e05f83ed07de10c421980750cbd12a61f983f1072e1e44195434d848205c405c80bf08aa009c9bc9995017209040b89379051e58541cb832b30f2111c00d809b0fca008405f8027229a029c0f4807501e6390a147c453004a04243b08241017e04140c78455088e0fcc013801b07e20fbc04d828f10320d3491387910e5a1e6c0f48251251e0ee414d908916d6260c32f8f20869b111c00d809b015202fa147c1710172395c229802502121d841209379017e04140c784470036026c05f8455004e094415180a884831c949134171817e11542298027004a069440e817102120d74128829f07bd05c605f81a5103a05c412087ab0b49090622a8027255505c605f81a5088e006c04d80a9054a5a0c42e80f3017e1c4c05440b9817e111c013801b0eb6136414786210d6e09040b881a50b92026c05c80a903d20a9407982d1afb636820b8c0210482668440286b70eb60a3c26c80bf08aa0fb401383ef05a20d34396817106da4f7c128843300ea5d320b8c241100a05c21a6c75b09b20fcc1f8912b2bb6521a168c241100a1adc3ad92e92b460b4451f89e7124905c60b880be84830b4435b828f0eb6008405f8447003612a403a865b10da090414480a701363e9ccbd424190da006c3ad84d9004e0a3c01084a90ca607a405f8075088e0d3479480a70156090404d8127322637a441c434d817e1154013834c9073270c4ff883913d521b6010828f0952196c05f807505a20fcc1f8886d054a239c3c88e5690db02fc223801b014e02ac099809a895366843ad84d90d6e5a0c42e82d1051e11541f9802707de12a432f485d87e60fb4bb0483b85564622199c80f130a0ccc4f5480f868a0cbc4c3421993e229045018219142120261f983f10f211bf637e8a1a8d6f0a3c22386b70dda02e4b5546b7804202fc1f683ef0d6e01d421947c3817e1e2e1f683ef0f0f)))) (q (q (ReplayFast.packedGroup 6 0x16369c58f7687df39041f784e59e42510c6aa43ef9c8211aca1488c3119e162c272858d28860fbc6b7458d9c8211aca1488c3119e247a272cf151c8211aca1488e50082176c207849b1a8e11aca1488c3119e162cb6588c5119a467c46088b701b2549403084e50bf2082439d865f0dd616348e3812d1dd5163678b8f27023e163248fc58b11ca0fbe2ed867907dd247648e8eb327163b3248ec5911e3a1224462919f2af6354248cc4652d55245e3288e4c922b5b846dd46518ca2390a488caff0b4a1bac5824909874e49e2477c47b21861162474c76f2839239e3b790be91cb3c64462919f21763532338c8cf022613bc47186710a31238e043941291b311ec3c3489f8dc6227a455c269213d228601e822f1141228e279828e9143116c99f85e9094a50cc3578793054d227e3ca946e913311aca5c4897814a2c1244ac57b2351224e18f8254911f428478048878b0a63b2442c5892d09220622d80b182c6102200dc01b016121be00d8c5c90db006c930485d803632ca034c01b00d120e600d91e28a5f006c297483780364c1a411c01b1fc1208600d97ce903b006c7c240d18036034240dc01b2841205600d95789027006caa540c180360302408c01b31f1203e00d93a68a9f006c2a7480b8036614a2e6c01b0b99202600d93bc8fbf006c9b846cb80361b2a3ebc01b27911f3600d953a8f87006c90147bf80364e823cdc01b29311e3e00d94688f17006ca3a41fd803607f23c3c01b27ad1e0e00d90bc8f03006c86446bf80361afa259c01b09651db600d909488b3006c22c4029803600a23b3c7d70ed91d463e7859e8e870ea456147418f561c8a394cfcd1f911c8ea9388c312711c4e059954c8dfb023c42388c308d652ea35bc2651e511a66aab97ea8cb7006cc1f46558b8609944764651806e628a325d4ad1cf118fe049822f306a0d7c908463b89d24952312c6e92411185e25385df2a0117d62db93f68a9324e42df972c8a8715641434537806e593a28dc2610efe146a26fd8d904a9136e24d95d089b301047de42ef8b7e084417744d389d215d428c44d189d215d4bfb8518899f12842c294b6899b1bac9a344c7892e5532261c6792c1912bec8a8c3a895309a41338de28917084c9444455886e5422229c5af251d113673d85811d05111e3e783fe87e700fc23286ed264208c4a9b8f9687e313cca2642bf8bc64caa02fc2bf00bd0fbea80849b08ca46ec357810d2f4d0fb6af990ba871b210c648434d82424a2a199c7770b12474c24242f38efe1a4c47f974485e35ef4b2742ef8d2e072c1a3829685cb1c1c28242cb953a533a15fc2092e12593a15dc66931610a9e0f281e303721cdc38742a18e6e0be416541fb83f618ec89f428f80364dd2120c79f1c21087698092c884371ccc932421989365522102cf2f03ff128479541ef8fd61fbc59841c5a83e47c20bac4f92c1d05c61a9834f159d05be19d8339154503ce17c81db2cf903c600d81ff040a00a206bd7e521ce532a067c01b1f06635c3ef40bfa99644fcbf240bdb1d64e4205ccd99042235b204ac4f31751009ec958830804b0d1c34c402184ce5b5200dd997004e008401280b9003602f405f874307da0fc40674021804203c405c801b017a035c2238455012a009c35383f107de128407984c30b2a3b3a079c027149503c601080250172006c05e80bf0e86009c1f883ef105a489c3e684c31495008601380210f8613444bc40d7812a009c05c996a819f12bc51f40bf804e02e400d80bd019e20a2013c025004e1954010402787da0fbc010843100420a9c04a80b9003602f43f283f107de009c05f87c30986189406b889701e2290c5088a410dfe26d2078cc9309a2293206bc97112f6133c4b940bf804e05c42a080270172006c05e8621101a165472684a1012a02e400d80bd0fca290c5088a3d1482291438d82ef0e8224bcae1402787da12ac01080bf0172006c05e86f1004e20ac2cd852d1f3a02a2013c3ed017e126c05c801b017a1bc4153845508a6111c01383f1101a14ec0868923095e1c0c39b80d7015204e4097931c81af025400d8137025604d484b80f0812b009404a864b00410256012809502de033e05c801b017a00844188a730f86568c15f4095804a02e400d80bd02de20a2012c3ed07de10c4010401b8036035c04a8021019e1f0c44a401b8172033c00d8453088e0fb4012853b0955009622a80b90036033c06b809501e6209c1ca80bf004e53f401380bf03321154c4980bf07de227c0129179110103ce0f7801a81af02e40798a7914ea02e400d872909160c0c05f82ab1042489c06b83e1122e1d9c0cc82f306e903ce05c80cf14be0fc41f78175149e53cc0794175819e02e42698a5e81e7137c4be40cf80360e3405c802107da0fbc05f84310866016c03a80cf13ee02e400d908d00420fb41f780bf086210cc02d8075019e03cc4558a73012a1f941f683ef017e10c4310843300ea0fc48a484af0e661e0a079c3ed07de1f0c84683f114f225f426b8a4f2b46130cb2e80d6819f188405f81a50556209410d863f0c9631ec1ef809501ae29c45349405065a26fc0f882e513f5006e05c801b072a03cc06781751022068cad18095149e29e426b897c82eb03cc3df80212a0602fa079c01b017202fc22a802729fa202c04a8a4306060e5405f817532aa) (q (ReplayFast.packedGroup 6 0x194423583e71272230c46788ad12f92626a388e428ca319447264987813a43e2328d8a50ca126160db84c28ca3194472990f9013a34a2328ce4d314a194248ec4351561222e9e98e528ca334a404e80390ca24fd47b4487f915a24723bac6790a2258321f6c77508d634cc74c83ed1d111dd623596091a5117fe7c08ed0897317fc15e84b88bff34f485c8e9289733c5c85c8d30882b08443ba9582857b162c4a242938b7e01320e5ce85284a34ba026c46b042254c431681cb0c660a5c14985ff0e320ba415e837d10fe222c02684b908291156b65849b08a9260e8e79582930309f490590970da925d62de8974888f11ec223497b888225ea4bfc449088a1f640ab856e92fb238c4bdc58509425bf2332d5f91921187e3bf978f1841174627e8458857f00fcacc85d1257a0afa2e8c97b08c600fcacb90f7046256640db9185242217842e88ccd05920b5c16a82d300b2187c01480b70e160cac91082a3086619924bdc03f08c625e6055809687e71ba484d41ff92b607fc6cd8f8107e525de00f804f325e07821f9c3f3305e25c6c608e5087e7393472083f312e239224b9c67f2a5125c6722846b30d625c449f8e3e92e311aca1488c3119e52f202fc03100bd0fce72895371ca507fe4ad83f303fe366a4a3d5291b491af635e84e483ff07fc728494589ca325cbfd41ff9c8225cc23583e71c9a162c72a82252a82230c46781ff128e39242c58e3f01262514723494788d60f9c1128e45128e38fa0ffc46b0b16550446188cf07ce08940ff8e490462162caa088c3115a00fc6948031256107fe2c5846b015625c4c3581ff2ff525c671f812d9c8e04b497a43f392b6366c72083f312e225cc7ba846b273217a499f810d093650743b786790e9525cec6092bf305d25c61f98ecd1ed2630487c934f01550fce4b889731ca239041f98d571ea608dcb2f88c3115a5c142db897589420fda4b9cecd1d9e0fceb0f83f292e3390402d96f51ea63d441f9d0f907e602aa4b7c0312d4913963bf983309c925b6b8394f692d734649c58db0882f13e420b495b87de366a4aacaff160a1bac2d145278b26160c71b44718cf25d5220bc1310f110fbe1f7852712aa11c472484171ca239042c8842f2a121d6472784b71992168c3728cca88e3390423896d71c8511c67208e4312aa394401b84632dea256c238812f09f2393c9e388c3115a0fe424d93f30a7a168c3cf8e5292b700dc4ad8e5288e300dc0af8e4f0b064f1cb5288c3118216dc45688bf08e219cc36f8949268e168c48483df17c2052c71f447188e239a24b4c6732689259e04f929a92cb160c242923f0221258e231896189e61f0a4adc4630cb64f4c99797b91a71255623189518cfe1e3a293c3ef0a4e395472089551c86392420b85912a82230c8cd895092b33ef4010495188c6256472889511c892566231825d275216dca958e5092ab25544abd63b1c852556b6b8f248a4f149c1f74951885e027c4a895088a4f149c7294951a24e4a6a293c4630cf2390c29393731ca1149e33c85271c92254472845278cf2118c72089552dea149c3eb859112ae16dc3578d29020614c44ac89291ca1256672383df1212391412c8c3292a3118c4a84957806e5914a74490992123ce41d58f288b1b163475d495598aa25224a9c5913071254602085db262a46ea293c5270b26160c76d4527806e19e423193231186232445688f712920fec2db89190d5e1dbc2938d5912a2254c3768d3a92a73ce46b98f290f7a605a4a8cd532e26356a293c10308fa149c40a494baafa4bda4a4c7ab1f7a04e401597d8922b164c2c18ffe8d2b099c3bf811f0d291726137953c87df0fbc6cd85c91ca6393420b8e511c8211ac2178915128e542424d845f08d64f9c90b8f290efe047ca0e4947b0d624fe90b8e46922b10bca84849b08d6162c24288c3119e5b2c71f45c99ca6393472085c91e42245475b45c99ca6390472685c9082d24be133877f0b1650a446188cf23364b922e4c93f1c86251c497858b1d3208f42e44093813e024a2e4c09f12860cb4133877f2c222b3c56487b30b92206415b4947925e11ac1f38e991cbe027c11e8225294a3aea497c5c7125d251625097fa9287485c753493f927e2506a388e48927f162c235848508d661ac49f840f1cb124fe46188cf022613bc92e8e88812704b4049493dadc23ae2496c47b0f0e23ba48ad79d125d105e72084171a5123a6133970c89cb1dfc8f04417a886390a207d2171e2d0fbe1f7892d081e105c9e98dae882f105c27248e5802e501a272d38b27a6369a20bd3d308d62452207ce41125a0fbc20788e507de24b42078e41082e13949a78d2089cb510c9a78df0882f0fbc376892d081e11ac72083f52cbe10cc20b96e11a39103e72084e508d63904376893d127e01042ed91bb081e1aa4086849b11d124fe6a694431e3124f6376846508d639041fa965f0866105c6a397bd125d105e462919f009600c49698416925f597c01b9644925b0fbc49693d31b89105e46188c1115a22dc1fd92a7082d24b61f78f671c8224b4497934f1b0924bea21934f1fd124b672096f51aa1249623d879b11dd247e33c95b2923b0fec48bc5b71231239679094431a450fbe48b8e41123a0fbc472891f2716372248fce41122e24741f78dc091cb36eca218d1a87df0fbc724938b1ca1) (ReplayFast.packedGroup 6 0x2d4410cc5b704310afe1318df8857b346c026c04d057a00fc1d342bd8ca2104404482bf0972256c15e804d08c6259c4d14651809a118c15e82bf0a9117863d595bc8a93643404d42bf809a04bc15f44b9857a4abc02643a7ab2e0afa1abc1b7007208dc0f292110bc20b242ac82d3050e5d641959220857b391402682bf025e0af494e835708c648a44d44357809a0afc09791ba857b013415f812f08c648a44cc41ff815602620e5c1b72242595407e832300520144143404d809a393202fc0a10a91013602f805b06ae25f402f83570396500c15e808908d610440268093024e39040ff858b2852230c467919b074e16f42728e46874f11aca1488c32336233c2c586bd1d4d0d5e25c805f039600fc235804d0ca23904a1488c31136394c72286571c8e0e9c9cc810d08ca00fc0db91212caa006c1cb80fd01fe5b64014881506ae0144364828689730af4044846b0822194472081ff1272013446188cf233612e2328c1cb00be02740268549824e4bd225cc93f0b1661ac27285bd1e55017e15e81cb08d634a402f8e48857b0af422f81cb009a508c9968e52857b117c0e584b91c8224e402688c32846233c8cd82bd1c8d12e60e5845f227a01321f6cd770bb635d2149c2611acd072e72682bf08d6072c1498e43097218841f68e410b1650a446188c5115a467cb2d90b91a664f4c04991d51d721a5475343ed9c860a4c0e583ec8973390c14981cb011210440ff83ed857e049c9cb8e532da63922149c1cb134e072c15f808908d610440ff8e430526620c49e846b12825b8474c429387da072e32881cb1c860a4c445846b057e12e47209429118a467c85c8d288973049c05091028527390c0e586510526394c72282bf0082195c235845f27363904a1488c9239e0844ac18e468527390c0e58651057e11ac1498e412852232446291cf233e42e46ab8d490082195c10895831a950a4e15f81272375072e328845f057e1a1449c88c3118a233c8cd919f039639044b882930a925fa49f384b892e3194415f81cb1c8224e4461919b0b16233c4a2840f057d072e49c88c5233e049cc1e9103014226540e54651811210440ff82bf307a34a472182bf024e440c05096071c89152690b8548882b25ec61043ef8b66260215fc651082a266c4b883ef00b605a42088f811caa518415f8e5087df05a4044841113420fba4cdc971082a1944231899b21ee027c694499b88c64f9c0b4841101120fbc49c88c1116e266a4d5c0c50ee110567208651026a105423193951c89268e69494611ca9265e2e196a492e3391420ace3f135611ac20a84831192473c461919b1346390432889710526390cacc89ad1c8e3904235971b12ca09841048e4f2e0a265c2db93a91ca90a4e2358483118222dc4648835239e230c431825d052525c6208808912b625c44d649af842a5c6a4d5c65113565664723841508d6120c46491cf13463904936826f2e36082413089ab1186466c8fd95331ca926ae4d189a8882b268c20a805b135626b6144982e935719444d584151346118c01f805b051225e24d5c4151346016c144841101120fbc10a8621048a10d40558ab0882b19444d584151a3e394a20ac9ab1346104404483ef0ca201047de8e411c86105472349ab93460a243288463135256640db8e531a5259544c286792242137c22c931d072e1b2438185429353022420883ef134f390c4d2d6dd1c91268e328813508c648a494e8998933f19e4ad884c2932f06dc22f899708a9267635787a10df119460268e4c88ab11ec3e1867f09bd01360448411009a19444cf8e4103fe4f5422a8d43133a5184bc14455809a19444cf846b08223904a1488c3119e02240ff86210b164f5422a499b882234a44cd8f8113435094721499f8ca24bcc026499d9a86510c775499b900234a2328c6511c91265e4418f0708be48a40db803f0cfe47ec90c91f70506208c02780c101a2034c1af80b325c207a238ec0b32db1152679480210a9119c62c58e408bf704cc8dd451b8266471a026c51b009a194471f8e491272230c46783e708d618b4720858b2d96126ca8484ef11c619a42fd919b1ca60af422f803f1c8e46ec87b91f7036e01d44e4462d813a43aa28dce451c7e146c02686511c9224e446183e708d6238c334845f10ae48a48fb810d061a03e46948005306117ee9cc933f0bd2043424d93330e95146e0268e3f0ca20f9c28d85fb2de6394a2fdc651011210440ff8e4908d60f9c24188c311c619a422f8e511caa178c8fd922923ee30c414281330bee0caa28dd56b1c91013628d8e451c7e022420881ff08d63904a1488c3119e162c32896cb09363924a8085b71c8611aca1488c1116e232441a91cf1186218c026825d08d650a446188cf0b165b2c08984ef0a321c74464883507ce0844b9d862d0bf61274338451b8ca2146c4cb809d21d639224cbc9990395146e32889971c8a4d347298e3f013a13bc7249861155604347288e47085e146a4cbc9971c89266669496071c8526564ca8d28932f11ac69494bb118a467c4cad0bb1c8515263bf854893274d6c12980190a22471c0cd81332b112646795898fa7163cca328c6511c99263633988d908f61abc22c836b0f4e13ecc9881e89317027c31f8e4692fb222c69446518ca2390423594291186233c2c5983b1c7d19467268e3f09de))) (q (ReplayFast.packedGroup 6 0x18ac2fe8eaf0f5659ac1e586d12d7256e4c9c80a31a7d0f9e7a4966b1db64e0c7734385928224fc025895b07ce11ac41e865b0ce611740198939299e230c132884730a23ca404585a30f565d5408683850bca174c29d844f10b90f9e235883d006624e4a6788c504ca233479481372cd61eacc288f391d3e1cfc22e84e109360f9a4adc93f12821174025846b107a00cc3108939299e230c13288471e52022c3d5810d12ce1be4a06895b1c82043c79b9383082e3e3a4b3c4710bca61d4ad8495b821a1eac62f93849283012ca0c8e52902b104444380a3102922561328894927f2694025493d8242574245fc0a30d2122ee370950a914709f490589253215225633998512b623d221cdc6e308ba09f4b55935b241656f4c7385b30ede34e436a8b83073659ccbbd48879d9e1a46371827d251e482c15985b3077e0f5c86d86d508f644ea2f0d6311cc50f9e62f853c816309f43aa404b809a02c4bed804a8163390c72880b1009639241f388870d221782443d41704d24d3c76743e78bc20f9c348c46b110d0f9e0198d37271610bc767826902c223a476884751c8102c6728804b0162099413483e70bc34d3c72943e79d721bb4b1c8ea6816302c445f8e40816300cc058869107ce606413285e09067317c3c045e18096178445d883e8bc31784419883e8bc311842f08eac907f3ab4b358ed4906711ac2bd84811186211c045810d1a7605ac2a080a3007a16347568ee129d60f2c3d586d116650f9e3488461016200cc025941504ca40ac2f0966b082e415482783e71f351a46058981904d23dd223ac03d255102c60258475016112de1a38ada88eb4d3c23a8d33282e22ec1328eb52cd63a9a23ac03308d65934753826523521a442c78eb511463af21f3c46b07ce15ec2098475090102c6019846b299e09a4729404b816212dc0588f15106602c4025883f278a3cba440d4ad1d3920fe23587230f561e7c7948f3904ca163c8d54833809602c44198f34900752b471446bda95a36aa058c0b1009b01346cd46958dd65f42058c46b009600d4a67825b0162012c23594ad1e3902c623580353246533c12d8e932956126cb3285b70312043412f883f1d0d012e026804b016236f21f6c269297102c602580b11e6e012c78a869507da012c01988030d7a3902401c46b0b2212044618847288a4a1c6b846bd9e5e11ac44a803328c6533c4618265108e3ca4c2786b79e625e34776469580963c541f68695009611ac01998010d6e390435e938b28b2406235ec46b28b2406a35bc04b07da60040198695131e0134235901b112a161480f91a90902200c461978d12790fb60258f150d7a1a5402583ed1c821adc9438d748d6f058435b85db110222fe01988e88d6f4a1c6bb43ed80961af40b083ed0d2a11ac79a88bf203a35d4b3586b7282d22fe01985db299e220613284711e510fb635e804b07da22ec6b243ed8d7a1a5402580330d2209a41328f29110211c445d83ec910322ec6bb46bd8d2a012c4408f15006622fc72088e904d21af44c8902291d311aca7348bf8066116c45f826904ca3ca4474901d2cd6408a474c1372716407c2cb94da917f023442691bd1d424e2ca9585b727523a8a440c695009602c478a80330d2209a41328f2911023904bb386bd2046105c7c8488188b61af481187ab0cf2317c35687710df11af69c58ea28d2b012c058804d1bfe3f44806803302c2402c34a8d6f250e22eca0b942f1c824024a4d808b2f1a59ac7c68117200d1a5602580b1201a01346ff8fd102c21a521d3c78d1051012e02591a51c850af66a3938b1e45012e025804d1b4d012e44086bd01620e9c15e804b009a3722025c04d12d60134025894b0b1e36c46da85db0cf2133215ec45b009a0974b0394631186466c9d485b7057a54ac6d74881809a369c35e841112b602c4440804d1b552206026846b0b0a1204462919f217622044b58dae912b104c44a4881809a36bc12e846b0b0a1204462919f2176230c8cd804d07ce0e9c47d96f318e623a4b8585b70ede220244ac46b0b0a120446083e72e3a47ca440cd191b6a36746d2842f2a920c7409483cf18a20dc439b84ac874f01346d940b181620e9c23584111d323a147508033112a505c34891a91a5e3a7c2c78585007a10bc79c88811d392256134856d1d4502c61d3846b01623a2441ec033318502c61d3846b082220f422d88951c8600cc9c8825b108e230c3488487324602c476a8ee11dba1e7cc9040b1807a116c9c5842f1dca02c476b4895a34a3c84696889b0ada3a4a41ec46b1c8600cc9a8939104b6211c4618815107a52e4766483d88d64e2cc9191a90b0a3b3a40ac46b297634da348c46b11290e9e0268da7074e12de0268dbc874f01346d7841112b6013423584111b420e9c6d5845b096e36d42c7848911862304462919b117e467c46690bb1a324e2c01e842f22ee36c420485b704ba126c40a86970d2236b422097a8896f01341d38dab08b63684372859b096e25446d644b7809a12dc2bd883d1a3210bc668483d88d642ec41e94ae874f01346d0846b0b0a1204462919f217634649c5842f1b6209741d38db50dca30fa49ed86f1f25226e235888b805a648a40ac47b09e612942cb92b50faa476456685648d7b01346dd46959322402a328c121219d12e63399214874f162424288c3328a) (q (ReplayFast.packedGroup 6 0x2546b3d893a928330dc1488cbb310e32f249dd2050a0a1c1c2f9405d80ba084468e4923a36a5952402c75b100a1ec245bc5e52ade12b244dc80528d9183e01e85e92ad606dcb2a83230c1d0b963cd82e50f61221e9ed845890033604794467780ea078a24bc79b0f61104624b80b6858b233c2bc405db1b60b12026c2d9227e457a025c05d009624ec026867708d6104424188c1116e2004728404d809a19dc443889b00963e0472248878096017449188871277178c026867700865a5a491c05d00964e947294887809a19dc016805d00964a2410498551eea60c479a47419a9604846a846fd8bd25ab233bc8871a5106262ee93cc80bb392402e8189128117fe2db97c283130134443846b0312490401a896b1a7906262ff86fd009a221c3a08923006a11ac20881892956043424d8d31023604547208d4309f205d42cb86769247013423093310b6e599237ec5ff110e34bc0268741110e632412f8d308bff392437e804d1246012c4b397db28c217fa491c96712e11bf6443804d08d6248c4a886fd200e40a46c2825f30551bf64a8804d124625a449d86fc92f72bac2b446fd92a2248c443804d1ade36146bd825f0df9254602e892312a125aec918d2e92a30134443846b2c2e35c44b58d7e9247221c026892312a2353444d8f2a92a3248c026846b006a648c44049239246254402691730096553c7a949519246254402e8971910e35424a8c04b009a221c08b98a512a1259e9e2804c92a3355caa78d429247248c4a0893b92760132491c04d294e21248cf8845116e221c491803508d64a648408d5092833534443c04b110e254495f894092a33944026888712a2012c1c2846b2f32533c000945f2f052546025888712a20134117803b12ce390405183cb036e589c44197a525e1259e01d810f1c7e06dcb138883296a006c93849519ca2221c02589672f0525060268385110e09d472448879c8a2504443804b1273178c11b9560910f25044438939009a0e1413188c31182211c45b808d000247cc4b88e4d08b6394472792d512a239524b8c04d070a098c423808d0002012c08b812112e2394496a8e5492e319fc72395291c7d25067248385009a11ac01a99231c89221e235804d070a0afc7224385870a394a391c1211e5119de23e8780870b104402583852c3e19dc39188871c911c8e025822f12e10e160258723271617a433b83850d665862391c04b2c3e19dc1c28e490d66013401a87230f3e1be4b1e85b7279919de726804b009a250433b81212fbe391a33bc04b0cee587c728467792820e14726804b009a048433b91732a9e3cea33bc46b0ced25061c289412716259c7284941870a25044b3804b2c3e3d424b3c04d28be518c000941e928306240264385870a259c7bd89410709259e0258967274a39524b3c97b12ce25047aa804b233208bc01d804d08221d0439187a512fa390405196a9003e498c0f0869f229655424bec11b1e8d25ee4b38941009608bc01d804d082225ec72080a31eaa587cb54801f009608bc01d9753009925ee08e8f6a92cf250402681891d750e164b38e53009625ec2f4933f2716117472a849b0ce624fcbaa8e45009a24e446288cd070a391c5c9880f1ca2393c6858e56870b013423583851c8d25ee722804d08d625f44bd898f1bf23b440908eae931f097c757497d809617a422e897b12fa4cfc39786730bee1ec4370994a92fb19cc357497bafbe012a4b8c03b009a06dcba9496982423cea4b3ce4912ce25a4729496b84be63224b4ce45009a1d042358d6304be391a4b3ce551ca63924026804b1272599446185b7108e3934a5481b722420a1401d81e9101638fa4adc4f52a991d1633986e10da5183e40581e887e75d441eb83f111525ba40aa87452d7e59dc30783f292833e04025493f88c21b844b4491f8b7a12845f148ef88ba203cab548e98aea5e6a45fc0a716d92286143990305aa592244cc58f1b6922562c78e30910f2284959485da2425954563939c902b1d84b2a4677a8be0004a5645d18cee174232cd361008617740db867903ca1964ca544a38e9e4ae224ec4a3093a240a2fec0f12f81122e703917d2c0a2c821f3d6a51b59012e025804c8737118433986e304fa5aac9ad95bd30a21cb42d981bd1145012e0258e42870b097c6fc404b8096122c1f3841108d6012c019838528b23904a0c8621295a394c72485fd117e0e6a2fec03308d6161424088c9106a226413294ad1c92117472a86790bfa18ac39f8e472b66395a1f3c46b107a39121c2c04b127e25041c283e710ba5064019862108d6104440a8265110e39042c884811186211c04585e1821e178475548879a6e028c44348158066506431088e9011a390442388c31029217622e803308d63b442fe9463299e232413288350c561cfc769891f1d550f9e1c2846b107a3cba1c2c93f1282117402580330c420e141f386730dc6217472088e90b222254c2895bd26621cfcc87872d0f26174c68088ef0b4521761f386730dc656c401986210822505413288bf1a610f9e1f38e41006611ac47482650b22120446188c9108e20d4045810f10ba3abc20b8e6a90bb17f4315873f0da23d2420b8e6c8da31bbc3cf96b7051d138622e879f0b365adca1a86ac87cf11ac0198939299e230c1328847011604340b58939119220d431083e70e7e) (ReplayFast.packedGroup 6 0x3ab476a82590b06052c8e3852117ad187630e86551d1e3964743846d12c9195601b85c3264a0844b5288b313063d022f0ce6f1cfa5b6c73d43c1862a1a4433980bd08ca4aec27394910162178432a8f211d9a00dc1e08e670226133a1e0d4911e4200dc33984652576139c1e08ead023e133a32ac0b10d2202f418a85e10ce6119495d84e70caa1644c5e84891d1a3964461811327d51956232880f0caa3a3c765858b3179195623698bf1c85187674289971d3d17867378e7907cf00dcb4843158d2202f472480390c3a19cc23292bb27a6524402994510856123c4ee924c817b1a44a4880b1017a2e2c2f083e7116a19549da810f1cce53e442388c3278e196c76a410f821e0c5472c4655a9222e2c45a84790caa399ca7c884711864f1c3eb8ed48cab043c72c86551cb9043e08794f919e6614442385c3118647c474b48b5806a39bc73e8ee9264a22d490693912ff239c49da8e7287cf178434880bd292211e405887d71b4236bc2e1803707ce367a2f0c69108f202f43eb89e30d2202f45c580b10bc227a473a8e891cbe3ad401997668bc3278c0588e410bc23a2475a8ea7006611b42c188b693c702f434889e31b4d27e654e97628bc31a444f180bd8d22524405e89f91b36419c7468ecd0b864df46798e9d023617824fcc0bd0162367cbe68e7893c339bc73c8e7d1cf6248601b883e91475acc9f18e72817b1a4445180bd13c23aca05ec9f913f6228c49089e91d1202f401986e3288a211c46191f113f924864fc89fb023a1a4445189e11d1202f4753803327c61b8c425945921a224844fed2091d7927ee34888a313c2369a4fcc691114602c44f08e74914702c44518da71cea3a247598eb5006627de23694589147228c3484655823619524cbc037132d27a6348949100a602c422e94512c5610ac2e9924d00ae086c44f80a9261e42cc96c461d885618724f0c45d31ce58aa45bc2652351228e23c867308ba514445b962a907f598499246918096392a32bc25b23510f0601c865681634d34058949100a6228c34883c1065a59ac9da89e1134a27a47908ea11d6e2dc441f49e993d23a2474c8eb508da20f24d2cdaf1b42369c6d68db511db00dc2e1964525210f0605886911716524423c88a313ee0f044d289f311da3adcbb48ee091db27cc4fc88ed26fa5da474b48ed93e63ca474288ed1cb527e67448ea71cbe3af4b3497f893ef1a44058949108f2228c6d78da11b4e170cb2d88b3106a0f044d28da31b6a27d610892c493c31eac09b966b171624fc370859b079e2d3441688310be62d6c3e882952bbe06aa4d2c0c50f010f0605886910cb62e2ca488479078227924d0c15526510f06371893f0b361e7c1eb83c110620b5c393874c8783028c371893f0b361e7c1eb83c11062059c3938b5b25dd1a4605888a31b3626943489491017a2784a4880bd13ea3c844d08ea093eb02f44f4ce4526fa390a05eceb31d1202f474c49cfa0ae0b7a4d2c0b11b3627a4a4889a5139e278674e8e8d26fa3b324e7c9cf13c23c824e7c9cf13e7275c72149a5afb639343718479139e26947218035264a09944598f4921b620d439f85f90c55273e72189cf1c8d27c6090968493df170cb2749e9914639224f2c6e3241646d46ec49a581462692348c0a307961a424d2c3d70d231b8c13e82b281631a444f2804b0162228c6e189e90dbe19ccad8804b13d626944f6d7691d9127ae4eb8fd304be3f7a4d2c59b134927a66e18fe7200a4e4442388c30cb63bc481f49a58ce61b843cf80c51349279e9928ec293cb012c745804b114602c46d48eb100963afc02589a11d3527864eb92388d23012c05888a31b523ac4745804b1d864df479640b181461a4405180b09147228c4f089e3a81e49aa4f0c8a3009627846e189e32cd63c6c91b89d38066274ca6749e39b863c6c32d803313ae48dca6749d784ca275a4f0c8a327160e6a4efd13f0da9228e22e88a30856014ca28962b249a17949ee49dd80ae276e88b89d9b1ba090c16b84c49147012c75f804b11463a2c6e180bd1d35275e12d8f2893ab012c6e149d384b63cb24e8c42b261e4b6402b90b29147028c01e938b263e228a4bbc22f007625dc99e48a38dc61174339827d251e4c6cade82b30b6606f445188070da90f0614087d107823432474c8c3119e23a238dc71b114d23b608a88ec80bb017469149cf824223b24e6c34719c50dfe339847b06fe11622d8c47b050216c24e5c83705bd16c62d8915e93934a840598028938b117416687370bca50224e1cb931c8d23b62e188ec93830f3c2ce49bf8dc21e8496e49bd8f3645124ddc7950a0926e63f78bc6936f140cbda499ba986266a3bac4650eea049c04c477588ca1dd2041d0a501052606371827d1302482c84b8dd9165224a4a4281fb055d1f7e01f8fbd2b2e1194339911f036e261498e86c90e161c0c38487de936b06dc95586a8936711944d8c8d922d24cba4d4c461059a1cdc3d2853c934f19cc89086c90d55269623086a7183e14d2264c0d10991268e0ab891293434bac9c8499b93324cbc280850322d126660948788932b45a448c499182664e5a24bc45d0ce64c6c35586af0dc2125a4c7c45d0ce617a499f97df2caa1aac35787610dc24c624bec57325f925c628d80ab27e925ae09389848a1b144c2868b6503362fc24b3c90b241d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c2828493084e221c417873b099e11949b1867309be11e400f96b70f3614142498427110e1b6412685f910ce453c3f281b30b6e00bc35988b50c5e23c443181cd1c8a09645fc8311183922d6c5d8e50910f1b3c84b81d090fb02ac9284867aa0253b4c9247cd8202018c232936308f21f3437086df05ca2544b4647cd8202018c23293630f9a1cb400f84c28f9b0404031846526c6254448c472d88f2183461d84270eca59fa32bc6ab229e5ada080c0b1039e018c08084d3a1d646ec09380aa899f636c1098f328203040436f86e100c611949b18e4909fe114c7668ed311da3b2a229c02f08a6170c7284453ad1e15d414ac5891db50406031867308ca134c080872d0d590406031846526c6140c23c86730a02134c8b481cf099e114c08684ff005e02c49aa85ab22be1b4c0678657100e20148e38099002a02ac14a82cd210a06ac0808b891e823a9c756883f1d55195e232946e89a7246403144cf88f219cc23288871231114e23c867300c611949b185010a0613fc0e786ab2d6e16dc8b4876f0cae134c2298eab04b23a72229d3fd04264ff4c6d8ea0839f018c05881cf08a604342329363099e34cc23c88b6899f139c01b84cf1a6d073e0318453021a073a229c4650a91073e03184790ce61b8c23293632d6e1e6c355872d0f620dfc3b784e708a6195c28284930f9a62bc3068427008a073c75947cd80c611949b184790ce61b8cb5b879b0d561cb43d8837f0ede114c32b88b712a1073e2c2851911a243448cf88c7219632440e746578ce6221c75984d11d69114e23c86730dc611949b196b70f361aac39687b106fe0fd422995ff1275114e23286730dc61aac9b196b70e5a114c9aa44d3805e0fec45890d10ede134c72743158fca1672123d35526c5043e55f8ac1065e2b0a031c04b048e3c6c1238dbb08f2018c3398657048e02c46a3824700c62e2c23c80b10ce60c54122810f014e219c37087cd10fa11b424188c3108e4b3c08688b51d0e5d5474298db15624d5c74448b584be04547c347cd90aa211c8eb8e96821f02c40318247062a09147908b8b014e219c37087cd13e61eaca93810f1d2e230c45a92912cd63a3a43ec65b1d1d219e74298db156d1f3642a88471186614474b865b25223a3a123c0b10096091c69a80b10f9a091c68d4833875216043e347cd88f2018c339865700c6091c05888670f9a20cc32d8d38906700cc23c846d10fa1eaca67825b106635ba43ec46d0066275ca674867862a018a3e6c65b1aa611b4019883d13de35d2123c2471b350e6e942926a848f018c025824707361f3433986210dbe219c2b68eb090cf11b401797db2b62275c8d485710b020904764439b848e018c02587cd08da0e6c4e947cd848e018c025865b1eb5091e0318315048e11b423c84610ce621f4498883d13ae11643d58c5f1d31091e03184790ce6091c32bc6df0c1a30ec8af867308c211643e68cef127d091e031831508f2118433989650cae116432d84f709ea219c1098855048e211c2db88c3127e265e4808eda8caf11e4230867308b2196c27b84f50cad259632d8f6f26fa3a7a498c02f299d21f6236802f0ce65d8c4eb8f0d2ea9219e12d89d720124f64baa4657a03a413c9c893d9108e24fc461890120f10c5632d8314848f4d6493f41cf9d6a62bc76a40639c8602c40e78d371b36018c236883d039e3a746cd8063048e195c2368541039e00cc34884790dc63acc22e857b23520994a378eab2c4659cc6ec4657aafe5962123c1cf0d22091c0318d9b039e5f6c5b88e9c80c7366c0e786910162195c03186210426091474e80a710fa2adc37086b78b1e3b4a031c691039e091c3488d9b039e195c35b8e9d04b6582c03146b78cae21f474e46578cae1adc7658eb308ba2196c7393308d6f596445788c512021b8c76592091da5195ebed82479d6662bc76641cf839e02c469441cf9b36073c12342b9b0d21672123c58510fa39120e7c6571b3600cc34884790ce6073c41f8c911186211cc278e4908ba21920e7c6571b361a440e78585057211e433986e3042600cc058824708ba1adcc278865a662221c71f46b788ba19cc10988491096211c8cf90d11186432c8fc800f0d6e0994ade93310ede221cb5d8e651cda26fc72e46b790ca16dc99842478c423ad421c805712ca3af439f8c07048e338215cce41042600cc92d9444839f195c10986211b3600ccb2c85c3258622cc4578cf3001e219c462810d023a04840e791f905721adc72396b90f42395a35bc6e313c2482474146579b3600cc34886b708da15d432b89f72bfe00cc24091a91186096c4eb88471ce2613c4cd8e5a8caf1adc2ba846d1b3624c401986571d4124c62ba846d00663bc48d488c304ca211cc278ead2c62399a35bc585132e366c34889d113ba4ab4c57826f0d6e437c74c46b7a47224c412d89d7022e1ada4eec87d1d4127464cb8d9b0d222744c5797cd1cea03640318e9893a339f46cd899701b2018c75049978d2257fc72845638ac6109a4c1c0ad0b422ad24b2c7cf0b320f5ca448c04916f117433986e31bb2482cb558887212d195621b859d180918760258d34871b0e3486545e180665a121e0d69327210c5623c985113c902f6a4889d081631a44a4880b10ce602f423293d300724aec18a83c117163ef432d815f0bc218747908ea11cce) (q (ReplayFast.packedGroup 6 0x95c27e870e93032a445508aa3185a2a4a4b2cb69176a2ecc5db8baf161a2e124a8cc65051a32a249fc479097613ec21386c10add23c648c88f092775c8cc9d8bcd179124c67a4858f123113f627e935281c711e436080e3084d2496994859c8ac711e4360856292432c1c3f38b0a8b9b2a8cc9d8a9a82df3d242e6816e9233316cc428d070fd632ba478c5171e9123b612481f7224123a62d080ad13062bc41488ac891a349cc57c48c795e22b4c1468ac8874f0e9c9a48828916f0ea46564347868e0cdc56c434795ae0d0c5714335866a63fc64d4335866a0d1c19d8c88866b31b419a8c74916b10e45414887b05a32141978c9e90fb20c43e5934890cf06dc0f4486585be10e402b41c390d6070c124416f951e05bc548483f88f20e843ec841887430e841ce86d8901f17347a441c3a132070a2e6c80f0b9a38c2407c121022a3e8a3e6c72f2261114e23c84528e77029415b472da6aa0412394cb8716fe2dd45bb46b78336334232bcd051a021fbc656461d9f4a365cc328e368b9b04646ef441988f21b4c20c856e88a7018c2298497045e02922a6c4390841144ebc88dce880b144c202854d18f20cdc646456d8ada33cc7ab45799c7a2dbcbc8856d9c6e387c71887e31a4d145e28b855d19060d0c6584295852a16042ba904d19e638c214ac2951c5233cc822455d86a20d2c63a4517984e313c1a38c32892f1b8c14084968a270e8c8838404892f50041ca82ae88a71b8c1409401072a0aca0fad677039f4eb492640b19f02018a04cd0730e51018e0258e4b00c6026432d846508f24d8c27a80b103ea173449f40b18162018c04c867308f2073c7de95b1002a0064020935b0d865c7a0e7c67300c602640e780b108ca4d8c47c84f708ca137cc368019015604d48e341cf88ca4d8c23c865b0ce61b8cade985124f6184cc5540999c86026434841b38f4e1c3a04cc1cf016235440588063013206cc24b8453039e144cc508971005635546a685c32d1e16246a04513892e1194339847b08b2139cc5086e3132256f43b787a7124a184c369855d084e00548e3810d1a6e34ec289851911a222bcb2d8d328a27162c6b041cf813206cc2298063039e125e232867308f6116427d89b088a7018c058804112e2119443241cf80c60264c5081cf1ece3acc01785c30d6e5a3a1bfc439083d073e724802f2d2106ce058804b039e353c05881cf1aa202c40318099314211949b181f5036609140e78d930ce60dfc02091bb2636146c08685a101ca1d1c6a995d11aaa35241088cdf16750dfec50846526c607d46c9837f1aaa24846a6437f9b2a62f46c341cf80960dfc7ac837f00c6119402581cf0ada4cbc2db8ec10fc63d2a0e7c37f00c60264058804b08a601044b880410a3639048dd810d08ca56f43b79237039d114e1bf80630132628402584531d610dfe031809931421194058867326c606cc0fa824506fe010498d851b0b42472c3a384971b22303c2818f67315a3c2a281cf390e7e406224bc0410a366284232936303ea139c3398497041e3f348dd810d00824c6c8758c052a0a1d1c59d84891186233c66f8516892f010428d98a108ca4d8c0fa81b309ce19cc79c8fcd23760434020931b1e66084c8fc88c3118a233c8cf87470a2e337cc11437f80c60264c50846526c607d41bf8eb31d965b6c766437f80c60264c50846526c607d42298e4883eb11e433986df0c1a62aa0d9c4793142279204cc099036607d2126c49b07dd07d6058861c8367018c0d984650ce611ec22c84fb1366018c025809908ca06cc46c81f5049a0104339847b08b213ec9ec8496849b3aa47588e9b1d86170c107825927f907d6232867308f6116446c86e3049906ce04c80630162012c75481f503663afc2b6837e87df23a4648437f8dbe012c0318eb11d82245c3f141b39d7e091423281b300820dfc87591bb10fa066c76085751d36083c12c8bf086ff091426981b3805e10d40d9820f04b22fba0fac04b01323afc04c81f513021b8c1f7928e83eb018c23295bd0ede012c04c8ea903ea611c72041f5a46e047c0e7c58b1eb653fc2bc41b3a01e404c802883f20210266031846526c606cc27d8479013201040fa8496813302c40e7806308ca06cc4078503048a026469884391a5e355412c821117dd06ce03181cf06fe140c0d98041013211949b18479016219cc9fa91c709be4c6c055819b0332060400f82cd1a6234bc12c8513092614143cd876b30b1144e23c8427110e2f546a9450388ca4d8c23c86730c1a1cb461d801f18350dfe0e7806301620dfc26981b38132073c0588d31016210e412281b304b23f3c5f741b3836635c2267c0ab0b3e477c57f437f88ca4d8c28085030dbe26520d9cd6f1aea24846b941018a262aca04cc1cf00c611949b18479016219cc08081b311b213ec4d9845530da02641228019037a471c0cd819903020dfc38786572636133c39d855d095610e46048c0317de30145fd87f1040a09647a4473b9856264a317c58f1e710266055813d01310b960ab87d90ad109361bf86568367018c23293630202073c23c80b10f9a0104c5d824503661b84172887d099e4fd48e384970332066c8e596f718222fc45fe8c0f06962b9a0d9c0b1039e018c3e698bb048a01042329363020211e4339886710fa4fd48e396b709be06640cd879b229e) (ReplayFast.packedGroup 6 0xc9c418819b1169068e41487668247018c05880690d5211e4339845d0b6a05ec0d189252f62265409183c90f96553421c861a85170a2c56a49b397ce160cb71461ba75a015c0fa82df01ca106a091c61b0b420f8463d90fd06021c2c0918cea932b249423280b10346018c03489950b3e0f2435485e70e9a209a4cac0ad0b42154404c8b1e924b11940d1806300d219cc1bb8327aa5204ea0d1c06300d205ec058867308ba0c9c1de83c7079e248c23c994d05be26540c881a31249265621c89308aa3154458f498196562cbc3f38b2c9263472c668432788ba10e4034806306ee1aa42f3832d08f21a1419389312242483c367921c926305a4416882903361d341708b0916162bbc56d871f114d0c9e034846508ba0c9a3b3cd170ad90c9e2ce8377021a1aa42db83268e53341468187eb195919d623c82812d7e4eb406884208aa32cbc3f48b2c88ab04ec1ad9778864f472c871993d0ad9059e36389e280d3018c339806908ca4d8c9cc8167024e26548fb416780c6059c2f38069273211942da82470279059e034846500c600fc23c86730e961aac3cd86e10287451443340e39e523d242c789e3187901a603180b101c6179c0b3803b064e1d9c03480630bce014c0a1972f059216d4350824702821b8423c893103aa115403b89b288ab264422a859c8287018c2da85e70d42091c0a0869f0dc211e41ef8143236624c403b955f0d8219d20a1c3df00a600ec03c81db0b4a05c42a8406988f2038c03185e702ce00ec193876700a602c4339806922965ec4394814310b7554c852414380c6014c01d85e900f20754b6c801b02822f0425580d1153101a60718167064e01a40a1476796b6014c889807880d31d9c06f80630076014c4c081d500ee4934034849510b602da4c0c0630bce014cb9782c90f051d9e03180532e5e00ec23c85e70b6a19cc03c822303aa26040a0824700364d543b686a505be1d7c07e8766930300ec0d383a1106e5b620a1c3270285131e029803b0052131c9b1432782ce038c4c083268823202420893629303018c02985e705920b5c0eb867310122604031885b90b61d7a4c0c0b70e164c72289c0b50ebe1f2c1d3432782ce018c01d83270a2611e44e84513a41e018a193c16700c600ec1938071241d0c9e0b3851300a6018c01d80e30bce16d419381410302066c1238449241e01d43b6924d0ea2244c8db432780c611e40298673126208cc03a876d2abe49343a8849513ee46dcc26954d09fe0c9c083493180c61e0e01d920e8ea3014c01d807f249a075406896d88e5300ec1ec921f2d31154625989308a2702c405443af8bce16d4339892c868f20c43a8882882cf018c07185e7016216d433983470dc21a8434f824702822f040b3860521e2452c0539363132a1ca47948f49151a2a8c55086c70f05059e07183470d3e1a8437080630bce02c41d78ccd059246cc16b82d3014e144c0d881a726c615440b343af9782038c1a3869f0d421b8405880630ce61a144c99363132a10147948f4915262a2c1d782911302459454449b1b23a647a4cac76b2d35144e6e88a0115462a4c5738aa0883712fc069435185f6483a0b8c35102e22b841aa8abe86a32a3c5458351154505ee00b817a868f264c03180e30bd25be217dd51505fe070a0ecc7e71a09042e085841b02a25b62071c0e300a6018c01d8347136202c428981d905f605044ca81d3005203f4b2a499580c6558407142fb80a60bec16487030ce655840e9931d03a6014c17d91552d1a333440594c70cea095c1c981068f071f9c552467583de280a259c05308f21b0425984268a27038c02980631362076417d91550d510bee01d823305f601e20ecc99501c7018c0ec89ff0d464d8c07189d30281038e4ff80b10cea54544d881d90d464d8c1a3806308f21e6c8a2949301c62d7487885130f062f045498aa10fde2a923c1c9b1068e02c433a90f103b227fc23c86a30f364514289951526c6018ca4980e30f621c1c5ae86730f06281c50481a721f6421482b4a09877216845e58a92940f4c2cb2a45139e92144c5498a8f06862a2a502c34315bd07e65798b2b0fde2cba0ecc6a901620d1c33a8b5d21e226c40318673140a05044f280ff298e03f495d81ef140e0be40ec81f90491281e7a48a0711aa36d2503cac32efe2b3a502c6a901620d1c33a8b5d21e226c40318a03298e07ba501cf490a2628065498aa306962a2a4f2d65500c526f65968b2b0fea2bca33ac06308f20d1c4f28673137a1abc931845d087219d421149fd8a263d224f2c6a9068e018caec81e2868f28041a380630076280c18289e513f9280e031956114010d1e4d8806313fa280401d805313d201e2087c347021d22d625588b494031b844ffc9b100c6263cb7c41438772050c54f49fd8dc21aa24fdc887191631dc19d8cb693ef0e845b049ef8ce61b84915859f10461f3c20c41f580ae07d24e9c0ff2ca926c64d889d300c6264c01d89e9846627968aa8866937b1a8c4de81e293c732841468c6093c3613401449dd84ae59524e9c6a908f2264c03189b113a301d44d9c6752abd25464d98ca7194a25424d9c28d12a21fbc63149b19326266eab08062932b018c01d8866932702c40534603974e5abc5ce41f383e6180a33ac6c3224107be57c81ef0cea2bd24c8c1a928f606c24c1c1a7127e))) (q (ReplayFast.packedGroup 6 0xe1a187c06906a222ec0ad85a500c601a416083a10d460dbc1878351292602c416a968121f6117445d85cd02b600042da84790336061421c84ab127e108c39c912b0d8607bc79c8a8115de0a3456843a186a2018c03482c12926117400085b508f21aa43d387950e1e12ec2a643518ce6018c000835100c617a40ad800108f219cc35086a507425ec420e84990a3d1076034815b078e0f242d243a188f219cc35080630d4a11242f4815b0002107424c83a10a3f4eb42a643a187421f642b7449988f219cc03185e90aa612ec38d86d92a9a0e5c27e441d80c601a4339952900c601a416086a5083a0ddc232813a883b01a4352806305820ddc1b786a10892179c2f4815b000216d423c8673137e04a40cb818521c610e418584ab083a15bc926912b003a126220ec4790aa66134369841d0ed9056e000806300d216d4339815b0a3e158e35787a70f2a1c3c27d92ba8a3f056c00083af875e018a1a8d2bb05cb13ec28f415b81620004034806308920d4445d82e502b60dfc1f0839312250dfe17f968082b70b941a8806300d21194000845d08920dfc35185650ac6244c0ad839902760dca2b2c47905ae0b4c16094932e3e1b04c9a8505acea05721bfc46501620b94056806300d20d4400084490b6a11e433986a90f4e1e5438784bb20ae159c1d0850505be05641bf4505800211e4031806906a21aa43d385b50f2a1c3c25d845d0a090b96031806901620d4445d85cd08ca000422e844905ca1a8c05389a30ac60f1c30d456388f24eb438d85670ac6159238dc4c110c9186e0b48063065a1a141709681058221dca498563087203ec5848b010e362bba2e6c90b16ba078a172c06300d20d44000845d089216d423c86a90f4e1e5438784bb20ae159c172815505be141616094930a990dfe576813b153d077e16081d703be272a1a8c06900c6000415c87d52a9a12ec23c845d22421b3c1bf42b9889211e42b284bb3281073e4bf8439039d01561ae9654800301a400098690b3a0ae403180690c360152091c4891186215c09183512d1e00140188d431aa64ee46a243519a9a08547a841239a9263cc7954055857201540318069000261a423c867302461abc3ca836721fa227c0f1412380c601a415c805508f219cc09182030d3e0d9c1a8412380c601a4000986900aa179c8a382b90a0a029c091876726c63fe41888aed0b99227e17f80f88b9b173404c431195da2a6a037cb2515d201bc18841238572029c0318069000261a402a85e7228e17a42db850508f20ef43b380cf060a1734091806e8ecf0154034806306b70d6cb2a42b980aa018c034800130d216d423c86730dc6227c99895bd079643f42f38369048e1b649cc829f17d1015602a806900020ae2247ce9919e636f202ac0010162141403180690ce60154058806300d2123c30dc03f12e1123e03180690002141424798690bd2164e2db83048a0b018c03486732a51123e058806300d20004339859300ab1abc3ca93630a0a124c247933f0872493400a949300aa498c16095152389164e0588069000261a423c86730b261a7c9b198ab0d3e018c10189710c3619d64859165241d186e05381f928da1b3ca8a828b0c362c7a2c9c06300d217a405880630b26612405384390c3b2c2457f87f715dd164e05590f902762bb45518a9b0fee2a4a0d8c5931f9a16047e2400180c601a400087a11246000403487a10b3a06c21c3c44926ca498c24c838708410ede485918d03c50c9e32b81c3176106c603480010d461e840d891cb163d06c60d88465014d06c633980010d4611e436c994d00d21a943ca87a708ba018c2da969f05024eb416f870f097e1532091c1c30b120eda000c06300d20004a6f812300c6531c09186e10b3a048c03180690ce611e43718001058203e4370890b08ca187479c867500c601a409186e30dc20004485867308f20b0407c845d08ca0c9c05381b08dff312c65582911815187661b8919162a186c4a08291310a1fcc65f41b1af1206c2193c10d014e23442b6861d1186211c0d18d93259e38c42ba8e3683472ad45788ac916461bfc590400182461a84371806303c6000417f88ec8003018c09186a100d2078c370837706de0c348da81a3000216820d1c67308f2048c37180630d4201a40f186e106de46d407c837708ca068c19340f9aa2a21ac124909903ee1b72000c0690252043409186e116ba08242328571033607bc24488c3108e215c3b38001000a03e47b641a380d2048c37186a108ca018c1bb81e30252068a30ec48308da3dca07cc61d01f211b46af81831bbd1d9e423808b1b9d186e2c4861a8347029c8d8412380c601a409194df0345186e2c090168347018c03486a90246077c0eb81db058216dc339845d08ca112430d81a30ece22d63e587d12a9a4eb401480b3092a273a3b3c67300d2018c224846508ba1aa42db81230582076c30d81a3236a242c1b9810d0b3a1d9a145cab705162b2a3b3c5b70ada472cc9e41a388f2653436c81a33036242c68b8f390ceb026447441a3834656e441441a39216345c0d1810d152e0dcc1cb82df2ab265a477a8d5f0fc63e9230dc06300d21aa409181df03ae076c160845d055e10e433a43058ada070e54b8efe8247018c03486a90b6e11e4339845d08ca02c409182fb2a2a070c1bb836f060e0c1408681a3236a) (q (ReplayFast.packedGroup 6 0x49a1813b0956064209dc479092e0b6c33984c50926077c95d40c381fa018c034806f117601ec04c85a1000211e402993430b6a030c11796d9034654bc210842700ee04ec3d387950e1e02cc20d87b50a02057a09dc6a902761b0c4638f388347018c02996d9045e19cc03a924d097e02a423294230e9626ec9b140c381fa018c034806f117601ec04c85a1000200ec563847900a616d4b4081e326ca0b7c16181a730ce01e406180c7084e068c1b5872d0621068e354813b0dc63ce40d186fe834f018c034800100de2b1c23c80532d020b7c0d380c723f9069e0318001268601bc03484ab158e5a0416f80fd117601ec2d0890f00de018c034807b000200ec2da8673097e1074a9a86e30f2a041e3a580a880f7018c000803b00d201bc56388bb08f2014c9a185b50ce6497c03d84ab0b9a03840a881a7214a0b7c083815509824ca4210802326ca02cc06e81e9083a455c1b28982834f11e43ec815703161c3c25d97ba831719cc3ca831b09f9041e01d8ac708f2014c2da8673214a0b7c0aa84c1265210840119365016607a403a870f034e1e5424c407b80c601a4000806f158e22ec23c807b020e0ef485296d90b3a062c029803b03a60d940688837084201d40d4424796422a1426e8b0e820f01a403788bb0b3a041a0a8c2c30f4e1ce2083c0630b6a01a4000806f00f6091c09483010586074c9aa880b063205440834301825200ec0f4837706da008c3d383190e5a053cb6c424781fa01ec0318001007611e402993430316074c014984d084201dc255890e8317018c000803b00de219a09dc6a90d82246207ec00100c600ec034806f117603a6485886680f7018c000803b230a01be03d83af01d2018c00085e700f601a4c34832d08f219cc35985a101fa451c04c813b045e08cc0ea821f07c20e3c1ca97b10dba1a7c03782230466014c87c881301ba1082037c0a900dd02660d8809882973ad473a814b1cbd03f6034807b000204ec03181d501fa062c031413b80d2000403d80e930d2438c09d41918b42039c48741858166443209dc0630b6a179c01d8247110661a42d080532686483c0eb841101a212ac40d890e81d301ec1d780e881fb1e5426340e980c601a403d98690bce0004074874901fa1674031819130d204ec259806330d2472c0ea81db03221a7c19686b3030a0dd40cc806e832319cc02a86ac8277018ca6f878281fb01a403d98690b3a03f4031806900f6000434f813b0317076c0ea836f030b4d8c3b584c68277018c034807b30d200042f380e90e9200ec02985b50bce091c9a1920f0956202420891b701be243a082c05300ae429403f40fd80c601a403d80010ce61ab43ca80fd03aa131a07ec06900f619cc03186ad0f2a61a400091cb0bce03a43a4925f2b3616dc9a181cf0cae131c8da81d706da04340ad848e81d3438c070407b80c6179c23c8001007601a433984490d421a9407e80e900f648ac2d287cf329a04143a683472f620de43a881b713dd041607e800101d2018c03484490d421a9403d85a50f9e19cc16b82d305820f241a383090ea2141420c407b8bce11e4029803b0b6a19cc4df90e301c20414bd8806b034a064403d807908321db4b6c87d50e250416029803b020a076c3b6836f06ee065c0c2819b00f6106441f871d22550416029803b020a01f403c883f0316429420c855320ad0416029803b033606840c7837706e601fc20c8809225620fc2a980b3139d038611982c1078e038418540e9800203f435286a100c6179c03484790ce60414074874d02765ec405891cd07c104ee03186a50d42119422485e7268616d40d781df0602076c09d430188f2014c01d807901ce0ae6260950683bf119405441af88f2018c11782af08a65afc260975b062504ee1bb836f09565f9c09d99352a1e44aa082c44908f226fc4d182b921c61f54aa684bb20ae159c85281df02aa5b6416f83c7061503f603480fd020a27042cf410580c6179c18080010e9a19cc23c86a101fa5ec401d86a508924d0c187810507c2209c45a87cb035d0416031806900020c0407e83cd23960c3c2f3874d0076119422493430b6a12ac1a887dd1036039c01180c708aa04145768aa686a3018c0009343060212ac07e822f0bce1d3433984790d4200ec02992d100fe0a7c30486d6861f018c2f3830100d200043a6867308f21a8407e97b126860f3c8e58249849201ae06f806b10b50c0607e806300024d0c034830307920f1c180830e83b334040ec8d02861f472c2d086a1049312ac6808cf109ba2d7a07ec063000200ec35286a10892179c9a180e90e9a03f42ce8829116a1f2c3e881af8956008c0da954d27620b7a07ec06300d2000402986a508ca06bc12481db0eda0dbc1bb80fd0275092603185e701d21d3435086a51062472cc9e80b1039f056c79c41af80c6179c07480010e9a1a843528831239664f402984790ce6497c79c815b0eda46dc210842700ea01dc4fb81ae82b732b46268291181903a603480631106000603180690b6a19cc00083510ac6018c03483511176056c0e7837f01d1073e03483511176056c18780e98b4a018c2da806906a202c4232800102b60e1c20e86a308ba22ec3398439014e015c12481cf03c6498c2608555058603a44c1870f09330d7c27e441d8d520e863d3935e870f11e425d90570492) (ReplayFast.packedGroup 6 0x652cc28804b06321e0c666883108620c6e01d807d017e068416a94cc8583018c02786e10d523f8c33996510002013406787cb2a9a0c2c18982c08633388c82e906501864102189c03b046607544e496d88623018c18580b1009e1b8433996510d5200047f1804d08ca0c3e054807d807601f423992a08583018c185803b009e1b8433996510d5200047f180cf0f965534026920f03ae0b04950802901660b7c141912080df01bc6d4430b809e02c403180010dc219ccca584351fc6119462042f7886a225a037ccf31e95013e031804f08c201bcacc82f928dd06ce08a8ef280df013c230804b000202c4764806f05ee19cc357946f0c0a018c2f48001086206ca17bc06308c219cc357946f0152069417b82f988c219ccb2a9121050a1b249ae845885ef018c2f385d508c204dc942853a80df19cc00080b1009e118403186af0bd201bc17b8431124619cc025800108c2018c3578e9b1d92179c2ea946f186e2544364928508b10bde339846100c60bdc357404f80de02c400080630096013c87c9399013a3b2417c835b07bd0be6027806f00c643e404e80990ce61d2c2f481df00020bdc2188cd519421fd466942f7807619d20f7ce010e46403a0d4ccb7173e0d04645404f809e01bc05880630352248c0f741f38c4607ca0f7c063007607bc4ee886683df012c000806300763d8c17b81ee8353018c491804b00c60004058806f009e02a47b1803b05f206948c2807510ce242c0d442f980de018c01d804f05ee0be2180c70300765b640db886700360b0c98e42f98b3a472c48c42f781d2018a027c0631246012c000804f00c617a48718ec9086204ea15cd6550076091e12b920e809f018c491804e835f00eca66807f05ee21d20d1ce01201e40148338fb2809f000403185e90862013a071d0631c4e410c8338fc2809f02c405480630002438c2f485b70096013c0ed80e3034a472c0d78f6281c7091c07380e3184a068c0cd8602848f0ddc0cd81a31ec5013e025800100c602c4054806f21c6179c2ea803b048e0ae40cc818d034a067c17b825711ca01fca669779009e64bc1de8b6701c6376c2c081ae81c7389c46a80e285730004871804b1ec616740d14107892a041a123c03b03c2007c03f819f03260ddc09140cf8ce6111435083fe80df19cc03780b1048e033ca7a4247b1be018a067c0630bce1754000806f256610d423080b1037e012c34280cf250a1afc62040cf814e087c4859147004901be000806f00c6263c21a406f80de46d44f2406f819e01bc000804b043f04ec76441a9a39606ba0c2c2f901f1038e8318e2720d2038c7a441238b3a472c478406f80c601bc2e6402596122b6c5858aef0ea61fac01240e3824211b46fc40cf816219cc037874b014d01be058806300de43e49cc80cf033202aa067c06300de077c232946f2732043401f804b000202c42db85e9034e061421a85e70baa068c36286c7236a1afc06793552a2a06a48e580e30caa146c09141dfaa7e16820d1c0fb035e6214ab3406f809600042db80630bd2069c0c2843503461a844c9806f036704ec7fc86be82772484584406f9326061400080630bd210d40588685036646d40378169027506ce4c9804b000216dc03185e9034e06140f741af99ae33543f38cd28353472c66a8c8f067e30f20d3d0631b1a410c3f19068834700040588063032317a40c5c43518810616031890b22ca484405880630bce1d241709147121600042f484350b6e012c34280a7030a2c245778adb02760cb41b7871f02d246d44538b0a830b029c5848aef096e039a0afc063274a000414f89768277168404c8afe8213451c8b282b6820f034426540fd9c465f6c82040e79c1640cc7a09027018700d4b31400180c6000406184790c1a30ec3ad86df0ce6457c2ee85b501ce0c4c3e781eb0cbe4e3439294ef1f761c3a073c6df08f219cc306915f1876177495685b528da226c8c388072e9a21f411a81eb097e657a061c0010dbe544c031407b8332069429d4069ae5e00ec9bb400180d20002037c0a715ca2bbc5848c2d160d000603180010ce611842da847924f61aba034c0630002179c2da839a8003018c2da84790ce601a400093430076014c03788bb00f6030c2d280e706fe03f411783e1072a0e4cbd8818b0f0a24fc0d940fd8ce6078c9b2915706b212acb4684fd277e54d2073c0631176169423c85b501ce1f640c580fd0e1e12ecac340fd85861e9c1b783990f09039e03188bb0b4a039c1198ac708f216d416f84c1062603f43d38795030a1c3a07ed68d31aa1aa2073c063007611e402985b52d02078c16180fd020e02a403c80e72bca13044bd82b8820f11944c6939881fb1b8c9e99455035d030e03d806300d201bc45d800100b6168404c80c301fa087c89040fd86fe22ec0f180fd22ae2eec35440fd86fe22ec0df867303c64d94485915706b20d943a5968d0d520424371919515da2592061c06900de22ec03d80990b42000407e80c305b604ec0838b2102be01dcb0284c5091a091a0afc06900de22ec03d80990b42000409d8aff020f018c117805300ea01c4926815f0926041c0c886a326c5064602980630ce61aac23293ae82bf018c2da83a1020f19cc083413b81860b4c16d807b0002014c031803b0276039c03c413b80c601a4061806f05a60b6c07e88bb00f6)))) (q (q (ReplayFast.packedGroup 6 0x623467040e383c6242ca6540d380c6038c027867301c2013406980fb8f560be2069c063009e038c2329331009a069c03180e3130e026487c80d300ea012c000804d0ede4e640868673009e03840d18465266205440ef916701f6059c61e41a7807e25c40f941a3a0d2134483140e380020134069804f00c6038c02181a325661eac4f441a380c6038c06980010ce6652c9b0933f301201d43ac859d2396122a071c04f00c6038c230804d0f5619cc17c86aa81f701d407d40e381c6012c000804d01a6013c03181a30076069c0f9d6552baa219a0d3c04d034e19cc03180d303a65c520d3c04b0002013403180d301c6068c01d804f10cd03ee6698ca10fde03ea0d1d167086a5454053946d160e2bbc58587ef1d91038e00080d300c608bc21a86e30b3a24c2069c04f00c6038c031804f2e0a034a0a8d01109a2403a069c063009e012c00080d32ac203a621a80a7068e2ac2071c0432309038623286aa81a7013c000804d00c619cc37193a526620abc99b81e326ca498c2328281121651b406986d30e7600ec2fe404f809a018c33985d50bce1a94496804e81a70004031804b055e497c13f843505c5013e0258001009a1a7c03182030bd216dc05880e901c2459c0ea804f01c6054487c939900ce01d4038876d01a6041c2988b46827714c42d040e3809e038402680e90d3e02c43d585a10132034c03a986702ed013e00080e103f6018c02680e90d3e013c09d8793030a59548da83970da901be07d80e30cad013e0258001009a018c074898701c217a42db87ab0f2a061403790c1009d01be2db85e90ebe013e027806e830b0c4caa640e18002012c026869f0162018c10185e712ce03840c281a30fbe061434f85e90b6e054649180a903f2410c7a48f3902a2389a0d1c7b10b4202643ad8657039d061634f87ab0b4202640ad8f2c82ef02a458f40e180c600042f4843101c104ee2f388150f6101be0378dc332d200d4b4740e181c2018c000804b009a080c34f80b112ce03a42f3813b20da404c81a83a91945054612f92828277156405f40e180c60004025804d04061a7c4b380e105b2068a070c04b0002013434f80e92b36018c101896701c21e543d585e90b6e51b418c80bf2fca2c1418d94cd01e2064c027875f064d03a6000804b009a1a7c35280b100c6080c2f485b70ce603a48b3951510d607540fd946d0daa07dc02c96550eda1d843af931d133e25c40d380a703f103a603185e9000210d4026869f016203a40558b0481d3018c000804b009a080c05889670bd21a7c2db8923086a310487c93992a7e04d407d81a70d6e038e3f88ca281a7168404c8cd0819f362c832904112de3f02027cf630b12160482d404d800219cc027847b02ee19cc02686af030a013622e80010862018c000804f009a07cc01d80cf0d52087c074804b08ca118422e80d307be02a4071837f07c246541c7839310ce0d94c9f923315d9034e06781f300c60004027804d00761aa4563844901d2012c230845d05ca08cc0698ec902761f64852962e81a719cc0c681a50f0a268c36087d522ba034cb8c81510e1d0b9601d926332e62ab2067c45d00c607cc026804f0002033c3ec87d52a9a0c4c3c183130076075c40e8431035d07ce33981f305ca1aba10fc6e30d5107ce1728465000210dc02690ed00c6013c23d81bf00961a1435983011882029c5838b01043e1c5436386c115a207cc5814301a6c21b8c07e830129950b960318f8100c6000402785d50bd2179c21a833f05ca3102180c67305f60a64110936b0d510136027847b000219cc02681778dc21f3c1ff86a8809b19cc02686af02ee000422e843082ef19cc02686af00c64d84188804b000219cc026874b06161b8c0bb804f08c20c04054830f01c50c061198673007644844339137050a5c6418082c91e0e034c387415189560542074c03b01d10c46031804d2ac205da187c5a50c390c2e354804d80c600042f48431067e01320c2c063009e11ec3398310809b018c2f385d502ee013c23d80010ce60ffc02687d52a9a0b94189818485cb19cc232892c830b0614027847b000219cc026806302ee0c3c03180010bd2012c157827f21c60b8e05f80fc830b018c027847b0ce600041ff87d52a9a01340bb818501a708cc11196d931de4a8485284bd0166034a0c2c04b000205dc031804f08f619cc1ff87d52a9a0b94026878300fa242c0c282d5034702fc7ae418580764a84a6688090342061c24a856682ef00040318177086a4acc4c741778ce60d0418586e3067e1d2c0538b01158a013c03180010cb62c2457786e326c211ec0df804b0ce61a140c2802502ee1b1c0b48ad1051a068a0c2c90b030a2c1c36387f515a20a3479c417796122bbc1a58adb004a0b8c3638ad106fa05da19fc04f08f6018c339833e8683018c9b08001009619cc1a0874b0d521b8c053891d068f2bbc58081e3158a242c1488b070c52404a1a0c063009e11ec339830b067f1a84188c2e508b10c2ea37846500c63e0462042c185b20e541c889de809f013c370800100c619cc3548fe32ca2013418582c10622033c3e5954d0626179c8a587828623018c02786e10d523f8c33996510002013406787cb2a9a0c2c189994b067e10c4188433f8582018c02786e10d523f8c33996510002013406787cb2a9a0c2c18984650b6e) (q (ReplayFast.packedGroup 6 0x19e44da41a788c2267a06bc62101ad02e6c6d80b8820f005c08341a3a1c617320c5c7e503610616c20877482cf11144d3415f885e11d20acc46126e5055622b84de829b027c31f414389f64efa087c46b246d03ee341889281f30a6442c40eb88b62bf2074c71f0299039e01b8fd881c700ec07540e188de089206ec04d26d9033e3f28bbe817f00fc99540b388025b92037c7332fc5013e21583828003018c026865900c60134b0f804d0dbe19cc037847b009e018c91785dd000202cc25c87cf086602fc3338829074e08d427d81b7255648640ac84bd0add02ce02686df00de11ec02780632a6e02c4053804b000217740678ec901ba02cc071912081bb1b7c61d864503f1033e0278063009a177406780b32e9a4482067c063009a54dc05880a70096000436f80bf019d01be031804d0bba01bc230932e80df034c03780bf009e018c02695370162029c06e8001009a018c11a91210dbe19cc2ee9219036e4aac07080e38d9e10cc32e40e1809a1b7c03185dd266e515461d882f0c8e167c2559559032e2a0a06ec0bf00c601342ee86df000210cc333406f80960004031804d2a6e02c405f80a70dbe01ba069c063009a1b7ca8940bf809e02ce031804d0bba1b7ca89932f266e118426a8c3b0c8a3edc0f1404f80c60134a9b80b1014e48bc2ee86df0ce6544cbaa88bb28aa107402780bf009a000421980630dbe40c402584ab016607ac3ec80cf83f23d8a059c0b3278102fe9c690b7046a078a027c04d0dbe018c2ee804b000222eca9b80b1014e013c037cec9124607e2033d8971b85013e02686df00c6544c2ee88bb266e019c322804e80cf1b7c33984ae809f013436f80630bba544c0f183612ca901360318067009e01343cf898e80cf018c000804f0dc201343d080b10862019c33980e1019e3102033c04b000210c4027804d00ce157c058878d0f421e7c370876f00c619cc1018447058202fc0c2806f2082417483284a107dd033e067899a817f1a9406e80d280cf018c026804f0f42019c05f80cf807619cc0db912125560a1400d96d880cf018c0339561017f000402786730dc2019c07080b1117d019e058804d009e1e843cf86e100c61a9405f90f92732033c07180dd130e019c3b685d50dc2144c09e40dda732037487c40e3a226033e0318001009e1b8402682030bd21e8406780e3086201ba071c063017e012c000804d009e1b843cf8673088e4e64086876f20ca134482e40dd92d602aa05fc001017e07ec03181db0ce6013c3708447009601342f485b701621e343d0879f01ce444c06981850fa220bc36a8397021e2e240cd80a881a717a405380e2817f000403185e90862012c000804d0ede013c3cf80630bd219cc37084470b6e1e8407380bf040601bc067c04d009e018c3d08203199a483a05fd0652082388c82e84e9006a15d409088d6809f012c000804d00c6013c2af80d308ca43e49cc83690332462441d93a527a64cc415284350b6e0b040aa83dd019e0b5405f40d380c6034c2f48043009a013c8ab886680ef43bc1ef82ff01ba01dc4c840d381a6196c06980e900c603ec02640e981a611840b386730d5501be05f82d500dd034e0278001009a018c069847b02be03a401d815501f2088c0c581a32e56457493a814281f30554ab040e9809600040af80d308f60134027855f00c619cc21a80a7160e055458080e915620bfc878886b2a2a0bec07c87a70f2a4264351878b2e322baa0afc0d308f6013c000804d00c619cc37197b1034e00ec117925f02be435436b85b303c1069e37180d300960004026804f0abe018c21a80fd02aa532c1528b0482ab19cc2ea85e70d4a24b2069c04b00020134031804f01a6055401d816703e6012c031800101a60134027815502ce00ec0d1c36710cd062e17f867310ce4cdc1b397b107b5059e02580630002013402780d302aa1a7c160816705fe06143ca83da82cf012c000804d0d3e013c16080d300c60554218807d80fa65540d741558abe10d40538b0701c62c04074891d00aa43c2074c6291d85038e21a869f1609034e027804d00c619cc37180d3045e497c071933703c65ec486a40e380c608bc01d86e3009e000402682c128da43540f085b302be1b52069c0630dc6013c0258001009a19cc21a80fd01a64cdc07197b105325e12069c6e3009e000402682c128da034c0fd82990da9034e00086e3009601340278063040603f421a855f05ee02fc1e583d100df06d49bb404f81a601bc232847b009a174432d8063007e013c9cc8fa110cd01be037806311de034a037c0d30cb6013402780d301d201bc031803b03e61a8c339847b08b213ec031803b0f2a1e9c38781b92e2a07a20a8c7050e121ec2037c0010862013c031806f01d2054401d8867009a034c582806303a61cc4339945508f6000401d80a900ce63bc01480cb0ace15bcb8a880482a3018c027956101d301bc069804f0096000402680630ce610d40538aef1d92062c35180e902a2459c58341518ff21fbc57f854f161501be027804b0002018c371806f045e57240f185b31216305c07e406f8002012c7b1800100c6013c3718435009603f4071804d22ce24348b787050e1a12c40698673044216c4bee945500de2c14052819b17465564cb49787198901be486822d08f601bc36782b3014a05542b3911b1986) (ReplayFast.packedGroup 6 0x211c46781cf134a0756ca38ea6839f3f747f58fe90ca237c20c4c0010fca05b40e195c70fca0622061c001018645641e581cf00ed074ebed89a4839f030c3d38746838716042c48eca835332b46268d05190230341c083b103822294439826c818705ec06141a788ba00044de8d17014e1f84c7887db05b20b4c353870b0eca4394121936f08fa10acc6e9085084906262ce872882f7117485f40c3800205ec06189bd2e4a26020bdc0250002030c354967b0fb6345c0d291cb03b1030e01280c300021aa439385f30e9216bc2d682d505a6658a061c00107961aa4b3d87db21c6345a012c02508ca4e64c24896a80fb4cfcca5875d26310096012800100fa030c01d965522420e5cc818287241e461416a873506c20b220b8d4330a4611f49b7416f82de2df46148339185d05be0b7834f067a31c20b7cb99066e2e3a0b3d15903f1042e62b87ef1869042629780f881fb2ec464c8339190103e632b80f90ff21fc468a40f98cae32e43f68cb4818701f4000802522b2029c0db965522421d841cb9903050e0b7416a80f901fa07e406193cd034e080c3af8820818759543b080c3229e45540f140c3acaa553c1b180c281fb595439291350bba4f3406981e281f30d7487740d782525f5203ec07d031201f411880252ede6114b2a80d38ec20d843d840b191ae10ec442407d80fa4f34012807d01e602c43d584610002080c890827904f651744c280d30256556406b83d105bd035e095945d2ab209ecaa88e3d2fba10e406b40f38bd24cfc252937e8163009403e87ab000245640db9121279a080c06980b107a203e49bb40b1aaa210e405840d3a2ce259a058cca319c21fbc672407d80fa17a4af7407d804a01f40588f492caa44843b09145229e078cb95829b1596281457940b180fa00941e59551036e595433c91212a9e5c541b180b103c60a6c061c1c3153d02c6aa7859280fb000401291592caa44843b0807d079603e48a2914f03c501f6b2a8761224201f48a287b1229e1c940f1829b03f101f68908679036e5c5403e81f90536483c10181e280fb06dc33c97150f4e459c1db8203241d01de8e5859d0cad01a62c485812089019e5e189b9173d0096a89802508c242fa031c46108ae13dc27a954d0d4d013644381a8804b009402690f903324e62026c067004a013487780012c7e4482026c001004a5c9403186a90bd2179caae914700d21aa42f485b7009a012c8318e272086030c834404d8b3a0132034c2a5014610d4bf28076804b01a401240799946273463e406b90d2640a012c06300ce00940b380010d52179cb2a9121072e150a012c6a90bd206fc00086852aa210d403582b7056603ccae2802480d71aa42f49551086a01ac000955d00ee5f9414d912080ef012c07e406b8d52179c2f485b72d6e242c8b2807700d6042203bc0010d52179c3a482d305aa034a035c17b2aa210d4058806b0336063cb948ba280d7334465187f719c5018e031806988ca42fa031c0630076014c000806700fa43b4b2886a92d6e17542f381cf30ee5cbc2ce8069045e58b403b83db084e0e3c8db810b028101a635485e70baa00ec000972500ce01a403c802303ae0654294806b0e5a0e3c0b8816e839f014cb9280a3031a06940cc90ef21ca557c2138075236e1cb40b8880f16de3de20b8c93b1bb616040ec40638d521754b28807d00ce00040b890f1077e018a0b8c00100ce01f4b9281cf21de029cb1f828b1e723ca40e989b104ae05c20e7c6a90baa17a4b28800100fa0f441df93ad0872108ca4e82b1053e44820b6c7e10fb60b4c3818748829f580c99f4123888a629a058c9fd0ad901f603380012ca21aa42ea85e7016201f4029814f210e46340798427126a048a0a7c74723961674c9e81ce80fb1aa405880a70bce01f43a389bc80fb1aa403380b1014e17a42db807d140502c635485e70baa59440338001016207548c680f300c6053c68b933b080a64cc2ce993c829f3d24202839726b502c600086a90baa0abca4e95c52aa2179c2f485b700ce1d1c68b8f490af201f6086856c80cf02c4c2486a90bce17a4000814f08c256c409b97c71b6e4e04b01843100ce0ef41e58167062601f2033c6a90bd210c4000955d06ee345c0ed8066829f00040b6814f01f244820e9c199033a15420a7c16d309202c40a782b902cd0646123965482db5884c2480b1029e059c00086850fc205b468b83851ec505b6c24814f02ce1aa42f388830e91059e0c886a8829f1aa4000955d3092179c2f485b70796554421a96230fc2053c8c681db1a2e0ddc0948304829f1f841e5814f1a2e5f9471e414f8796592c3a482fd06ee04340cd829519a102c6c2480b081a70a1c89040b1ad6e59443c086a90bce17a4058814f228e0ef48e5859d0492034a0a7c0b10d52179c2ea85e92ca200043a391cb0b3a64f479c80d300a6056c84397310ed9034e053843915fd02c635485e70baa17a4b28800107965544b1187e100c60abc3a38439293a345c033d7e51ef1018e0ea822d210e5f740ee80d132bd01560338f58809b2c7c59587ed165d000602680632a6e02c4000922f0dbe17740698055036e59540d781672242587c8e8876128aa029c0d888070f32205c3a2870f03a608d484c864707b2053caac816d032a07a4a64848d1505074e8a581e28363095cb9581e2835f))) (q (ReplayFast.packedGroup 6 0x6a63d2852b0e8e33dc26e8d1481a71cc4069417b8002076c061845d0fca06a40b68db702f505b60b69603321e2cbc0cd97c68353000418a81da82f72cbc0d28d1682171f9408541678e7e1632033c0670c4207e2085c72901e705b4c9e406781864bcc0e7858108ba1f940008db703f205ec0d487a501e6059c298874725720694085806703f6384c1a4873f196907ee0d2810b1d5e0994792416788ba1f946db817b0f4a31346828b1f03f60efcae78199243632045d88c0d069e07040b341fb8fca1d1c32b41a98002030c2c081cf08ba1f946db817b02d2167414487e50d0a313458f96ab229e1d8464c81d1053e0a6c6568657181a0cc4175890b035107e606181cf08da16049a7804b01864bcc3f28001207a38ec835931f1b3200b48d48265004a3c820e7c5810fca00040e781f90f7a168c0ed41f9839e030c22e87e5000236dc2c081fb0b4607e20fdc04b039e030c22e87e5000236dc2c085a114ae29640fd93170cd26044830842919a107ee2c08b1f189a1f940a783c5053e06240ec835d03a106268a391350bca1aa20a7c5811a0a1f9465687290cae1fac3d3814f22ce242c3a48c0d19020c240e08b5f1f5e3fec0b9c17309a1042e3f2810b0311073e0e7934f0185073e0618001039e11743f28db70b0205ec2ce87a7079605a419682890fca1a1432b916712161d2417081a8838b046c01a81c483f31eacb5b84610fca14d40ec984b0e51030e0618e4e83ef11bcb044103825e118408181fe83b71f940ed8d0507464564ae2993d253e0aba0eec1dd03a507cec7887db0eca11620f5c0011e21077e45b8fbe8187030c230858100d21f940008db728b639520eec46111b5030e03487e50002168406141d387be242465640c38b021f9472a87bd0185070e08c84ef2ae506266db8c5882670d541a487fc8187076c68283a322b2527cc9e407782421342034c0770fca000401280690266062494e96391e823b6406183a91d1e34e412c820f30860a5a061c46f2012030c7eb418982661f9401280011db23b2c75a97471d1d04ce03487e5004a160423681890f7a04cc09a929d2c72070c0e981dd0752121446188c9115a23dc3fe876f03be00dcbec41df9a5a00c4bec41dd81863a1a0e9ce891d4e34cc12c820f1065070e3f2802500d201dc74c8e85006e4a4443f88c2831f063c949413383121ef42c080690fca009403b8001038604cc3de846d0b0211940e98485119223dc0ee83a911ce1ff20eec46d1d0e5b8475541d38b023acc0e98ea682671194c2081331b6e341462c81a5051a32e20e9cc9111e65682099c465308204cc6db8d0518b231a40d2915b1972640c1488c1c838701dc722418988da01a43f2802500023aec74a80c3806e245cb27406980d236b403b87e5004a01a40008ed91d3e11bc747858f326d01a603487e5004a01dc000858108da030c3de8189038664dc0e98da683b73414b928cac83a700dcc9b8461090a232447b86792c7236941d487fd0ede3c3435341c380ee36f40c4807700d211b42c084851186211cca396391e51062603b87e5004a01a46dd846d0b02121446188471d124a0433c95b113e5030e236858103123a52034c7e5004a01dc000806903863b6423780c31d3e36b47658589326d030e2378df71fee00d42c4968503ba045c7a080c31f15070e2c0846d00ee01a40e181d3326e0756b708daa83a700dc2c08da31d3a074c794846d2d0a045c0618e5a83871f94012806908da16046d08e8d006a5a140ee81171d0e030c72c41899d4a64dc6d940698fca009403b800100d2414424288c3108e06248048e1727223faa0c4c00120a201dc03487e5004a3aec24288c911ee230c42387bd1d120624a4d98991c2a3824ad08dfe831301a400087e5004a4144bf980c332d25a146d340c38cf2070cbdf407780ee02840c240778186000403b84611c6a06246e0803705e1062606187e5004a36ea061c0c30c425f6c75a800100ee073c3f280250b0241440c440c380021f9401280770186073c0ea8f411d1e0994baf8ed883ab11849bd92908187030c75a41cf8fca1eacad8813707965ae4c78938d1a2d030e2368581018606260c48e88818711843f287ab2b625ab41e598f1179e1c9c68b407780ee1f940128001018638d40ea81cf1c2e37dc01b8802839f028cb338db2818701dc05187e5004a000406181d5039e3d0476c846f03b600d40ee8ff704ca2b2a0eec58913e1076e03490451fd625a42f041cf8146599c0e781d720763fec132976283af00d4b4a41d581461f94b9287db22b257149768703137a463415a41cfa0963fb4817994721a61942061c0770fca593406141c3825226dc3c4407780ee18843f280250002392416881c32fb6073a0e9c2652d79073e01b846f0fca0004b2785b70d52456440187e50b021ef42ce8d0483875f6c6d94189890a230c42381d480ef1f9401280c300ee0e8c3f280010386073c0e987e50912230c4648847115a23dc4d294a70d6216dc354876f0ffa059c0908ff70f7a3fea0b3cf410f7a3f9203bc7e50002062403b8167137901de0c487e5004a070c00080c300ee1f8499d87db22b20b6416991090e061c24b3d993d0c320b1c0cd8c17009a644203bc1890fca01da0e9c03703ae38d424288c3115a4c940e941d7806e609cbed41cf8fca070c82884851186) (q (ReplayFast.packedGroup 6 0x15c410f80a7045a257c113422d959609846df422789d211b42b88485118a467c46183cf014e25745658af308861a243458291164e0fbc0308ab72226431210fc46d090a230c423826310aa354423684851186211c131808f2a42002442a8085022e52fc6a186692a52087a112ce4f044e08946e2422788da120c461884704c621546a882258aea08860538b1e80bb636c02e421f84c621543a0808e8407014c248848d0e0200a2100c44528a1041e22f81b70f86134c0aa40598bf6117c0219229036e07fc8758c4d024e06045ec85450a8e311c62c810701a2425c1008059005107fe22f9229033643aa0fcc0b701e310ac029803d3102111421091ef236e03c40ff848d03f255220ffd08513b107eeadc910b18a507e638385ee83e7185cacc80be83e313a42b9877f0a29079e04c8b1e83c710bc0ef98dd03c6445c5f28425088a18dca9541e3807a5144206844525be47ba0efc053085e444c322991b2a5501fe63782a100fd041e011810683bb011c024837d04ed02de2158053007a44348db924d084a10842228451081610242d585eb21ce4394248870f23ea0b7419480b683b7014c88b984d0eda637209dd79d2e85031621580a9018a116c09d917683a700f4029842b261e4c9c92641cfa22e55220e0c09d037310b485341a98852183423c911516a5067e018969082f710a46204177809640420b8c59f23be33420b6c0ab0b3e477c58f416784ba31ca0a8c25b2f3d053ea959491027702cca284123885a2c12084d24f2b3d03ce1319590818b167c8ef817681731e8c95e804308b60f3c3b88bdd0b3613dc27a928510624b840dc95b92216079a03ed565102101de23c80c50f85019e22e951f2d4d01363f280c3009a01dc05c85a30002456402580670f7a2cbc0cd81a5178e32e418a87ab0f4a14ac99f9803059a321c1a28f3c80cf012c3f280c3009a01dc07980b900ce11b42c0800100fa14ac99f9803021101f63f2859d00ef00043f2804d22b2160468287bd018602e42ed938b0ede019c0258b1f00ee02b4c5d95011c82126c0ee83ef20c101de2c08b1f00021f940269159018602e42ed806700ee01f4c5d81712a0101f69c580a680ef012c2c08d050f7a176c3b7800100ee62eca80824d20c101de00085811a0a1ef479b8b1f00961eec3b787e500fa45840858e25206e01dc830410baa1a600a03ec7e500fa573485b830702b504267fa8e25326e405205dc45d2c5602ccb7340b9809a030c3f280bb017203ce87591bb033604ea05cc0bb0fca168c05d80010fca01348ac80b90f7a2cbc0d08b630352167205cc0bb009600043f2804d018603cc05c83150f4a14ac3a396e7257241aa05cc0f3017600043f2804d00ce030c18a87a50a561d1c99f92b9048a409405c8ab681e702ec00087e5009a456406181a501e6042c3d2852b0e8e535cb73869d08fa0422085c7e50b3a02ea079c067014d02ee00087e5009a45640338581018603cc58f87bd0176042c09180410b021eac8e38c4d06d2053a085c001013a00941228c0d017240946bc82131fb502ee000858101e61ef458f87e5009a456403380c3017602b4085812383a60f7c0ef8fb882171f943d587a70e8e03e41b4836717623204626810b0246070460682ff044e090a091cfaf1ff604746fe410b8bd219dc9b040bb8002160407987bd0f821eec58f804b0fca01348ac806701860fd408580bb0f4a048c3a381671a01048e3f295c70246340407c85d321e233f460686291eed02ee000858100ce01343f2915900962c7c07987bb0f7a042c0b487c102a2048c02d95c71a0203e40c6819f21de58fc5f58b5f0c32319c05d82f50a7233fa091c7e52b8e340407c818d033e43bc8788beb16be186460680bb05ea33fc31381f1266a181a085c7e50f4e1d1c03ec32d1a0203e41b4836706ba06340cf8bb1190232645f58b5f05ce1c641bd404d818601f40008581009a1ef407987e50b46030c22e87e50002042c0b6859c821711743f28db7031101362c087e5000205cc2d1800101861604033810b02e611743f28123008254fc18a9297026a4a74a7581a5048a06243f0933b31e21f6c0f982d90d4e1c0cc0982cd21ca100402697e52079048e00080c30b02019c0b9845d0fca0c54091818931e25c9435385e9034d042e2c080c30fca00040e781db0b461f9468180f302161f9c0bd8d0083b7030c37e858108ba1f940008173026e048c0c487e1267663c4b9282d30d4e44bc1b841cf8b021f94000859d02e5062668b81a5130105ce3f28d0301e6042c3f390ed1a0101f633c983680cf030c9a780670b021f94000807d0f7a168c079407d80ce073c06187e5000206248ac85a30b022c7c03e81731a0203e41528c4d181a076cae78c8103821cfc79041db8bd24cfcada81e282e71e943f2874680fb160458f876f0fca05cc07c82a5189a01f460695cf190207047f28ffb069e13420b9c15122c21dbc4858725226a157c3878c81061232b43b08b5f19320cbc7df81732075062600080c300ce16043f285a30fca03cc08587b903b20c0c0c4417bb2ba451c2f296a680cf030c9a780670f7a16040bd4123818611743f280012c06438cc87874f0e8e53aca6b8123080e0b5c16a8707002a10dc262981d084d03ce3f28d052e4a4564079417b8fca00040ed817b22b22cbc0d08b63062a) (ReplayFast.packedGroup 6 0x940eb800102ee01e479c859b0f3e019c2539433268e174c942878108fa0a6405d40798d0a117401e938b000206ac21594512686014c05d807f053253ac76d850708da15ecc9b8cd118fa33840d2852b05d201e40748ce28357012c00089051eb6012c150417783ae00949c58001054a0a540bb808503563cb49c18f368357409480c81ab20250a9602582a5052a3d6a152c04b08da0a54150c57b326e0a7e3078f1a8533503c22e938b0b361e7c9c2807b03264244c6e429588ba00f49c5842b28a258ac2f2820309590a4e16e89da8357104c3324025804a366a031c04b1ec500960eb81ab004a3ce41208f2a804b06ac0eb8001052a0094828806320a650dc09b961f2fe2308ca67406383ae06ac031802583ae000401a82930482009483e98c51ffd0a560eb81ab08c20a5403190530f3e42fa031c00120a215ec77899371186211c14c8063021a04dc047829b84be3cea14cc0251fdd018e3cf938500c63a2214ac1d7052609040009079004a41f4b388ffe8483166c120429383ae11b42bd97630902230ca9387ab0f3e23520d5c1d700020a4c0d5902120125a2480b429383ae00041498f4f006a3b6423794ad1ec90a4e724803508da075c0009763295a3dac12d963d1e3a16dc42e428d851a40a408a8f98851b04847ca42819922230c467857509d25fbc28c4207823a160c236961b2d0a1344345800283af016472240b9a61e014c215803d2922053c22280b9084106ae79581d71e5d05c6222844f0ee105b60258f2c80e35b64082405980b205b47244065835a06ac5ad8065214a01c4103416d9ca605c40b6846305022624145c03f316e25e2140c16d02e2393c4c48281278e232c43085832b3200e472381112b2e38fa140d29d1c8109fea388f1a84ef51c4790416d9c9e05b46cd41f3846e5bba0b8c1711ca5039e25080370b860844073951906a652da0b8c1f302e1095e8ea8c14849b3ac4124d4911d7507ce0f98e4c84171ecc59641f189424fb446981f083ff012c7a541f3adfe393a0b8c0591c9105b62368035325903160258f5e80bb116ca2884a508564b24399940f24790166729869100b20174020845f1c9e43acb15809d0b6e03140b68841292215ec7de817103e631cc12e82611d0d07ce0208fbd08da121446588611d5e010408895971df905c67888c7304ba5c820b6c45f28a258ac399842b00a603c4acc910d236e15643db8424818b017402c90eb013a10ac0b8405980ba393c062805902da090c0258d4f1c82012c0f985e303fd07ce720804b03e607fe91194f682db01049fc85b7048639049e3804b118623248cd8863239e05b46c58fbd1afa098493682ef226609bcb818d6882db05b4c6d94f682db4f1c46491cf009656647ae89af1e790166062805d1c9e05b402c824d1c82012c0ff8d8931663fc20ffce410096160c274824903fe082c6b4859f04ba3132105c04b0c42542432786530c72167c52c8a571a02303467f8cf1284e1c5caf0820b2b0a181a124d5010936167c124424d9c9e0174062857b048e11b424288c32336233c056804b0bf63aa2124ca5914ae092467e40598bc6540424d804b0af601642cf8a5914ae33f41248d8912da3902124c3ef0d0e604202cc04b0bf60924819826100b1092622f93ff2ba105b6727805d018a05b4122804b049209346c58d6904ba08445f942498096393c02e80c502da17ec12385751922230c467919b10c602b47ef88011afa40d412e838d005e16fcb00424780963afa0b6c16d305d000e0018009302107eec65950082db17ec236804b00b2098487591bb206604340cd857509d2134452c8a572855031602e8e4f02da091c06284292a1202ac881852d2e650316123816d018a01740208e4f04ae3ef40fd825d052507ee0208fbd0af611b424288c31192466c43191cf03f609141244257818a091c126c24531b609260558ab6848f01740b68243826a46ea0fdc8011a760bbc696416d82da031402e8e4f03f610a484995090b6e06a42bd82351d1a09746398ed0846b54240ffc49b2fde57420fdc2450af607fc6b581fa84673a342df8ecc83ff09142fd8c911186233c8cd80ad100207ee6068ab7033646ea062c05d305e01742fd845f0c86393c2bd922903fe06dc87584d3033231340aa8cad02b6098414695151e92319c5ac86cb291102b6ba08c970c3d01ce16a828680bb02b44ea805d00e602a40e980c4815b098c03980a9159501ce727805d015a01cc4ea41cf84ba368205cd877039d02b605680f100e615ec05c842b19a206ce6da859b1b5502e6a4884e908da1214460842b145e28b4a628db280e711b4025823300e615ecc9b8f1a80e724e4236857b090a230c1318847011e08d422d804b007a3d8c05c81b70b363cf42648b1f19a233e40d9807328a62d7c20084d703f6340211ac46d0af6121446196470012098c423808f108e012c0428f5900aa52fcaca86692a523cf2119c46d015a15ecc9b8e42815b631c05b405d80ba08cc68d8db9015a49f2119c05d015a08b61318aca844b16fcb0090ca843f15ecc9b417b8cfa0e2202ec05d1b9e393c02e846d1116356a02ece4f043e08940258dc302f6091402e80a7156d089623682250af6089ec9b8d46844b11b4445422189ae332a10fce4f043e166c2bd8220843f393c1128571043e37142b8821f1a36))))) (q (q (q (ReplayFast.packedGroup 6 0x53ac22d814f01fb012c754407580c6013c22d807501fa0636a07962b28a253ec05940fd80ea01e60128063009e00f43f280cf108253ac116804b16561cfc7114075804a018c02780cf00f201d442082e680eb012c01e87e5108253ac03a85970b1e340439f8f5c80eb012c01e87e5108253ac087858f090a230c03a8e230e7e0a4203ad19b007a098c34b85b722ee01d48c24079804a018c027803d0fca033c42094eb257a116c03c842b281e58aca2885d7094a0b443d7852b0ec21d6c07c90ef031a48f43cd96c30c3211dc0ed842480f30094031804f007a1f94067884129d64af493380790f5e1d840d0858f108200f43f294eb00f2012c24288c3233603f20d0c04b1c16388c1d4818481fb116c3f282630d2e16dca04852b1e7a0ea407e40798096344c0d083a90b1e01e20d0c73f2069053e09b91af029e06840d28189236a119a0d0c7e50a7664f47fc81d8829f1dbc3f285710fe61fdc3f4853b196a3fe468a40fd995a455c8c480fc80f301e4681404f819e018c01e80250fca053c16b804f041606843bb85031655068601287e500c6033c0278b2d0f66068417292d8834300943f28063007a033c16b804f0416053c0258b2b0e7e404a027c14f004a1f943178063019e0b5c025804f0eee140c807842b058d013e025814f004a1f943178063019e0b5c02782e700961f9431782d2809f018c01287e50f66340c02781a103de014c21598dd02460ba20a7c0cf00c600943f282d7029e1ddc3bc82e3048e10ac17387e52b4a40e2171c7770fca0b5c0258ebf05ce0b8a10cd0e904310ba63f2859d031211dc2a9842085cf10ac02980b7221a5e3423b8f1285c710ac3bc87772072163c39f82c799a233840d08219824663720a7c0cf029e0b1c10c8024829f0b1c01287e500c6033c0a782e285cb10ac02982e528a2552422285eb0eda10843d691b7309a1d8444442e58e5e17dc3d6414f829e0b42171c04b058e00943f28063019e163c16942d7885e073a148c29118ad0b4e0a78d03009e1674bc68054858f00943f287b3165a00943f287b300c60b1c168c42b19c50b1e02587e50f66163c68181a5196e0ea479e421980c61f940a78b2c841743a49c68b5d21c653920e7c2370bc646e4333938d1f6a155a0a7c1b71e0e1eb43838705166904ee17988ff088255c423f40cf80c618b40678da300c6053c22d8025019e04ec78a962b0b6e51944268847237a230c163414f819e368c06780250fca18bc78a8e9d0eee00cc13494650be2469a09dc16d019f018c012820b019e08640e78053085600f422d945100fe1294b1585b7281e6204a48814f192a163c2428c731186466c95a86970ede1de403d8e13026e04ea067c20b1b42082c0128063043209746d5842b019e475a10cc20b13a9033e8cd80cf16a1082e01281c11c8507a60258f1a838359a49c8415388da36b209dc31f06e1048e01e8152819f08649824063819e018c79a40cf804a07a40678063004a07a404e812311223d141d4929d0fca027444887b31e8a2cb4579813b0ef6070483a90ed257104ee3f287b31e8a012c82f8b2c8247018c01281e9253a3a4c7678037094252b41fc846b08de22cc7628ee3106a524476e91d513e9018e0f4802502464a743f2809d11221ecc59682d100c61de402981c120721a04251412383d2009409180cfa53a027401c95550fca033c1054123a53a027401c813b02465554168c04b0fca1ecc0318b2d0ef240ca164c26104ba566c74341e983d23912163d51d090d0ae623596ea8523068c6708d0105222caa0f4c1e91ca50ad612d9768854b48648fd429f88da1604c9b429180ea069460c8291196908ae7448ebb0b1e11bcc9b41e983d23922102ceb728323a220f4cd9b004a06ae1319768830b163c39f87ff120101e60d28cb6809f2f140cd8d02804b013c316804f004a02740c2929d013a00e4aaa8f6d0f663df4031d89f16590096027809d030a00942cc804f013a00e40318e490356014c23b842d2aea01e421141ab809e4a742558025009e166494e82b5048d018e027929d004a166404e80631c9212ac15a8ecf1d9a16f40768cf507c622447558261188501e6152822a80c7013c94e820509560274589404f804a07a403c806308ba012c76484772c564fbc027936e80c7373c000806308ee1f5c75e8ee72d123b4a03cc1e900020ae403c816d03d2000415c8079004a07a415c804b08ba00f49c58599053e0b1c2c28e212cd613cc971879f270a50cc70581ab05421a9c1e183d5032a01ec200962e858f4e2c7118b1f19a201d4606860f042237ca14fc1e90002012c15c82c728c6230c4239391053d0b1e0258f608573366c01281e90002392401a857d2ed63aec01a857d2d223b420f4ce451cae009415c8691058e11dc0f48e4c858f10ac2cc85608583499cc91423f8c2208fc85298dc8573394c6cd8e4925ce00d434899231ca25244b4e42b581da161467842b3a5ce3b0a158c4212aca2782152c7d30786191441742a1905a20c484b95b913f50a6616c90e483d3116c075945082a7077ca4540cb8b32054cc39812b0356032c0d688070ad106ae279815330e65904065977682ef0d7c0f4402583ae0094074c09d0309019e7988f371e664e0c796402583ae0004012806701d202ec14a82991b9d03a603389d480f302ec14c829480cf) (q (ReplayFast.packedGroup 6 0x17634880b7009e10ac029802508b6503c8bb805d01a651440918069094a02cc9a193850ba6064c3ce908723de10947028477052502de0278691016e0a54091c04f085600f401286f50dee033cc6e80df01d218d411f962b081a11142248be52b52445a074c42b00a647bc2128e05040102de0278691004a0004a48847900d247bc36086c301d202dc23c91ef0c261f94029842b249a015ca4886b30c5a05a405e80f116aa4bfc2a0859912361304c9a8bc1028247940c38b8116e62de459b838b0f920bb48c840e9a922025605b847923de184c029842b249a015ca48862d007a03c497f8599123602542609935028256a48f281050776048c5c49341004d039e23b878680f7013c2158053004a116ca07917728a2129c252805d0166034c03486f50b364d0c3cf93850ba6271403d8193080a1e7489581231055034e22d9451094a10ac8bb8053019e18d4c6e842501be3bda02ec05d009d033e320864d23de1114b1540b7816e01c62158053249a11e426080952b5201c2066c77f0b0a04ea027c04f1c8901d62378ea4809f39240278075019d01960db803b23f6220c3638064818b11b47b840af88c21e7c3b884f709ea5534b464075809601d401d804f004a02bc07382372c3e1bdc062918517ba03342db849b01a63b12062c0250076039cb0f86f70b3608dc01a80f5011a211c46180e9037203140f940e98096518c76340c583265cd490740af80ea06dc025803b009e009400080af23f6220c363806500d2524476281ab1d9102be000804b006a02bca4882c11d8902be00080f50096009403480c5221a02bc07440f584be098c7a240e9806a0234a678845087611b485180e91e8a3b5c48d88a91cd2051408a80f481d34b9c728406585060a1409b859b0f460f3c41583770e56208c0324071807601c2073c1b700d21bd42308679224203749cf8869050e179c2ea82d5250a1dc49bb40cd8b3610b409b817117ba0f3c3d18be52abe123423383770c7a182c39b912b105501d6027929d019a369c03a80cd004a03a407386eb04563af2074c075019a3d4c74481611d75039e012804f253a01d406681ff0dea590c6d390511d12087c75a40cd809e0334067d29d1b3503360278025019a039c06780e9004a033406786eb009e039cb21803500ea049c01a825b2b1e3b6414f8ee6819f013c0668075004a01a40678035029e096c9c88849115e4c94bbe414f806a049e74a89f32b1d039e066867900ea013c09380e7004a1bac02589eb13d9049e0258035024e27ac06e966b0b6e043cb274127809600d40468849115e279c74540cd80ea013c01286f50dee049c029842d029e04dc0b88bdd079e1e8c21080cd2231053e0278075006a4a745aa9771006a51c4ac78ee2824f012c01a8ff324ce533a074c42d0f5604dc23885d90c6a1094aaf91193025039eb35847d10dd033e230859b026e11c43b88bdd169a33ea03ac0750096033ca488eb0819f013c94e80751b4e000403a82051ea501d6012804f253a000403a949100d2033c5ee849b01ce36c4bc5825b1d25039ebce96fb01a7098c1fe40cf80022d54067978b1b61033eb7d92e704ed01d6025800101a5013e067809d00724fd472480cf01d2027401c8025009e10b4aba86412abe111404b404f804a1bd4067809d0072555403a8e4d009e3b747a28e9304b200dc2c294ad0876039a027c2c9024e51040278f2111fa22bc4ba41279d0e00dc988843d295903a60ff80cf013a00e49fa8247019e0274074889124ce012c24188c3119e466c4568f5f082a3cf2074c04b01a709fc7af40cf9c923934be68d9a818b0acc76240bf84be563a03ad83523f64bd4142812706561c0c38485ed017d01a637d80010df1013ebce9740804b00943f2804f0d220314034803d27161174b73842b2c561794067940f29d6129403a804d313a4072067c18900d31a44027802500d211dc3eb804f01d2013c012800101a6013c0628001019e37fc7018ded192a5b82067c0c51e560314be68e9c818b1a44027818d2c8600943f280c50d22013c9c5818d019e5b9c252940f2686000405d862d029e1e4c986418d818a06263488295009d053e22e87e500f6069a062c691009e009403484770fae013c0748025009e000406280d380761f948909655036e587c03593df03c2068c0c880d31a2d0316062846f029e369c0b7c1d51b41053e11597cd056a3a32062cebb1b665f3476840639b523b1c745846f1079013e02780631e6901d623b886c80c7009403180750c5a013c21587e5018a073c067989d1db9033e2158218818b163c06794911b96031474940cf8856033c6fd8e39042262740918c06819f070474940c5b26e01e62378ee280eb0314027c0630c5a033c031803d004a1f94027845b10824af4a75807500f2503cb1594510bae12940b7814f026e1e5c29d807b031244ac233414f9e521de40a7416f88b65144b15842b00a64c3c96c80b30446493488b97512149053e22d9451094a58ac2eb803d0fca2104a7592bd05a21ebc29585330f9a1d8407c915702dd01e60b6807580c6013c22d8075031a01e403ac0750ede018c027803d004a1f94067884129d64af422d814f0856503cb15945100f6175c2528d17247a1c3c3b1948f08ee1f8449a82d90c3210920a7c02500ea1de43b78063009e00f43f280cf1082) (ReplayFast.packedGroup 6 0x230c4238dc5328e3c72006cf2104ca3722002c005001a49a20c9d2e12a69064622e8679300a63d49f7899c80cb01947224181a1d646ec0cd81810bee12b410d84fb0acd063602191210bd206dc30a81e480cb019469441799a4a651c6b64145803a109a05bc31d0cf22664a588255089e156c00f93b680130214237942700125a12032ce49016e1a440328179028a5fa48dd810d031a39042379429118238fc27780e100160024934418d9c82162c2378e533176062471f85e909de07ea0bcc69100ca05e4979846f1c82162ca1488c3119e466c4a28e468313036472181271ca105e6979804108be141c04d813d02f205ee04e8e5282f34bcc22f8e53317619e4b09804108be026c0868e410a0e16142cf8e4f09b6010422f809b021a43ac23786b32a0205e4a14876f058a230a0bcc5e50cf21ab416686ef05560a8c3a381d1267623c208bd54124a65fea06bc0410cf24c6c22f847726de1e1c27d90c702a901960328d9a813b19e402185e92242035cca5406580ca11bc04e8e4681af0a748c240659b360194237802d28b23902032c065022e366c237848311862304423986501ae393cbc68e3e81af19ac23784e90016060c10481790086483c7839185058638fc2eb92e1063a4d5406b4179810a05ea08bc0650d22366c28381172bfa390a032c69102f201946d88daf08ba1614c3197df0cf223246d095b3106a23dc1098db50e7e18cc31885b70bf24e3c357876f0f2a1e9c3fd870f0f7a36b423b84fb26dd01962378e531ca2120c461884730ca5f7c1e585071c8638fc09380652f1a52c44cc80d50f421e9cae3859d0a02156c256890e82f760447288011071a390a0bcc6911ca61bb4214845d300601b42ed8015125261ecbe4414581422aaa09dcf811e41045e321844b0c92178c1188429237211145d692630bee108439b926481ff05e4373847b08522d4c30684c1097619f4369915f0faa08a495a8660816f392405b80ff031239546cd813b022e3e040258585005a0514745810f07d90516016814510aa46a4423846d11863b54480917f1db50516134814482f31b9c214917f02f5045e0168f810b0a05e427781170162235c3b787571cad05e62c2802d0096390ca3282691096211c8d490d1118610ec1a689011c8e394472588df003a45fcb128e6c827750642c284891186211cc3292cf10aa04847c081911cb102c62c48777016104a6a0c80d39f023a2a05bc0ff016e053c72a8001288e36c205bce5501fe02dc277804b01a636a47208671005a045c8c088d71d821ddc3128ec881a703fc05b80d330ca213442391bd11863e04094833303424e24c32884711860ccc424919f005a46040a3857f11bd04a6134819281a702946cf8f812bfe09f494781bb237e59bc46186e9119e49bc6da40b79caa012c0698da91c8239840168f811d1609a409480b7289104a6025817881a7034c6ce94471dd1034e2838f8102520cb409d802d2d664b3c135884701a504ee3bf8d9f1b42162c08f8267027504a62838129031a58c4b5941299f020644052818d259e213442391bd118604a40d0d82b087a0682094c5070b0a3944214812915fd06864558193a37e39ba0c8c18d04d258c4743418dac6236920bcd6311d5104a68bf85a481ff4bcc0c480ff1caa39040258e4b02e204a472841479daa189477041298226162c8df81291186231446588cf233e218493780d90b0e01840bc8217041a05240a390ab076503fe07f81899caa061e0008e52829f07ac73f40ff9c7e012c725845f01fe053a0b8c4292126173ca84845f16a606a446c821a81ff04a4bf48f4708be03fa0a7ce8101ff19fc905854901fe4aea0a2cf212bfe3a52094c58b237e230c467919b1289048e33584ef08de5504a1388c311820fac1f488cf25ae1464894877d0245049ea3188433045048e3b993ba820b39d44978ea681e30994c1540d3918602dca5d40d1a8ca211c461884d237a16fca8e9428816f1dfc2f8409d8242634c9674071a8c6230cc388e5e80cf01a42d081e680c71f9402ec6e503ad006e0db965500760ca400d875f2db2461202ad3990076072c09e40278d2e1a4c2db844124261032012c02501a61a42012c04f00ba0094034802708b61e8c3b88c5f004e0094034804f00ba02dc37a402780aa013c02e809d13aa0a54012804f00ba027402a806300d2275437a8071004d018e0278063052a07e2031c04f00ba02744ea805580ba0094034804f00aa1bd403180d12cd6048c03340d1804a013c03180550dea0a540b64063804a01a402e80550dea1e84027845d00c6317c3b84063804a015437a804f052a009402a86f5009e0174bef804b013a018a032c1292d810156027805d01e20b9c012805d00d203c4032816d01e2013c02e82e7004a013c02e8069000203c404e803d0cfe447c4b986c700aa166406840558096015408782bf1ebd03c6027805d004a01a40008691004f11e48f786130d8210ac029924d079e00f407892ff0b3212ec22499350f22268c0fa8027060e0412091c45b281e1dc2068c67f223e220c0db828310460a940688568816f116c4d5409d813a2aaa04ac5750c7501ee0258e2080bb017479480b701a601ec04a40d3809e4e2ca488122812b013c05b8025012a0a5437a4095804a01a402780b700ba3ca4000847923de1b0404a40b782da))) (q (ReplayFast.packedGroup 6 0x23148fc91bf0c4a3a0a09dce4d001a07dc72a412f9ca259c472141299ca254e472940ff9c8658ec729408588de3b4203dc00d010a0004920808500020034097807b1b9603fc0a980312a7238ccb318f812f3903fe025812880f7054c0428001001a00c403d80ff1c5904be042800d1b5604bc00080311f0218945cb83fb115e23148fc8db4825f012c0428129abfe36a207fd5392bfe38aa042ce5508de03fc006803107ca04a404297db28c659c4b1e85b90b82230c6b194ab108e529c7268121093e142c221866f04da22f44384129801a07dc6e240ff801a09d464a96091b5503be231878f0cf611e409a948d0b2e46bc0f6883909760fc206cc1b72caa1e04437815506464d72069c45f31c248a2064c45b11be10a400a8409247606a2006c00d1c890196359862108522d4c30686430bc648bc25d8b031602169c30088eb11ba172c38887150e421c3c5838adb0faa47a49c6400d801a34a2008c57b1b1d00363488065001a00447248e4d00823ef4882845f08f24a3c33f85490f86482c9d9852509ea5344290935d01ca540439382db19d50046348800d00ca392402080d31c9a21e407280c902f6010443c8e4101b2164472180111ca103260208fbd10f2117ca1e842923b6185c7a297cb2126542416684a508522cfc07780c9169214ac2968b4f06a62ce2077c42908ee13cc22c92b50f361da45a7833b1685034e0698e4d01de03fc72a804108be06249149597021a518c46588611c9e496471f40ef808221e421491db01ca03bc02088790b220364c0f40efa12616dc02088791e2201047de887928c63c1478088c304ce2c62069c04101a6393443c80e501fe04a472a804108ee565c22f9229021a03fc7de800588de518c46588611186215c2c880d9000a05f471f8e470756395c2ca80ef167a0cc45a241298312395207fc04110f23902069c0170852034c0b490930bbe11dca8480e5095a12ec9c9841f188a18d467082211695034e00b80d2803b542422f812f2d8a2144a06943b27860074a7840d3a5e63c2a006c0d300963ac40068d9b01a6000475c95ff1f020812069cd9b00960034000806501fe04a4720824708b63b1409d826901a504ee2c8802d235211a44b0810e825301940068d9b01fe012c000813b1d8604a4762413b80ca00346cd80ff048e012c0008ec50276230c423946501a504ee02586e712023bc476483f31d8103fe0008e5301fe051409f813b28323e04721413b81fe04ec07f9465108e230c7788ed4828b00047678f811d9a050ea0c8f1c827f116c91240eb8f3e1bbc85f409da30a58cc907400d801a3922021c46f20f50046abe9822801b1a4400680651b36010c00896431ca50046767845d1da211bc016808508ee02749a798051d1a3b3427393ef2d1a533c24182132fea1dbc46188c903063b4c41a88f70022163c39f84430ff61ad431540439b3639340a28e5501d6029495e9821008613cc22d8477248e04fc0a140eba8c6230c42392cf021a116c23b80eb259505160a28e952832005c76f414582c2390a0a1c4f308b611dc075886d097605140a1413f836e421ca4e81e1055a603412740178852116c23b80eb0f0e10249d1801702864ad208ad6431b6100363488065001a366c7268e4f022a029472a8115027e518c4618847259e04340b0868501ca390cc10857b005a390406c9767150e2a1471f86f3104a2064b60413f805a518cac788c304d6211c73997ad259d045672a94631186466c4608161022a03147218043026e0f2c335845b0f523c1c71f84f10016060c1049185032616dc25284f52a45045601697992b1d02de1348f2481330f5c2cd882d10624cecadb8334801b003405b80991ca503262bd85911f950266062845d0cf256cc6cd802d019202643d5813f0ae20454086889c822b117408a413fad0a043422e85a3022b317c29d409981322bb4b4240c9ac46117433c95b30fc24d3c04e83cb01921eac09b8467063e11c42e985e50f56117462f94310a7903268e5859d1d1a3b447658ecd1da6084c39f87bd1a12335c8be8c12816f045401680b702d63b3c09f93ab2ab60e74064816482d70f2c3d48f68816f0c74062845d082e4d3c33c95b304aa00640de931b016e0264b42810d26aa1e2208acdcb082e36aa006c00d022a05ac06289c3113905ae6d8809d269e36ac0d086d102d5068624488c5233e36bc6d098251b3d045600680c51b3600b40d08f4529aa5a1408a8efa8343031404e81a50342069cc99884f03464b3a0d3c6ef09c10686062884f03424b3a0d2c09d005a0314b4284851186211c72381a3822a651c77541a19d560454ca38f8881e315ec6e3400d818a00340528d9b034203c4bf0889c81e302748ef84f9051e64cc07889151f6216047d641a1805a0314b4297e1018a1214461884710aa00b4b42809d034213e4147845d021a168c58f853b0d3e26a458e8add069e071c78b41a19d56046cca38faa82d7149c6f385811bd5003600694d5319a19e49a7809d08ba15c40d181a1025613e4a47816b2c8211a43b781a73056120c4618847259e0d2413281a4834f00b4c448f20834341c40d084828347068c095816b1131068e2bd91dc801b391c729809d269e19e40d1812b09f2523c0b584691b3600b424296851186211c42a9947001a0d241aa81a5830a3c9a0d1c4890343) (q (ReplayFast.packedGroup 6 0x10c6d880a5805a03d4a6740a180f2028432c8005001a366c0369803093600ac052958f1d5e3b4449e8ed8814b0a244f940a1800a00346e0802d05364144a674079814201e40508005001a36c407a80a481ff40b482c95911c35029601691a92b1e161483b40a1ad3a19e423b8005014213fc9b78e488143001405085dd0cb206bc37584831186211c052828d259d0286002800d0512028437580ff085205045e080a7152903fe144949b0906230c4238855014b38747048e151bae070c70f40a1800a003414480a12936120c461884710aa369a050c67908ee6014c01983709f6543204dd59908f2118c33f87c3036e23e40aa407b88f60292031c58500af247c2444005800a34a2018c58b0b063b2a002c0050512040c01880ff1caa01ec02b80630141015e002828900ae02ac03d85a301ca254c720407b87ea00141448057015604b409f807b009603fc099809b087204ec2ca8aff0b2239f486c821511ea0114b8b409b827e13cc07f8005009604cc02b812d1caa05140b285910136366a0b2c0311b3e648c2798d9f153a249c924976929b21dbc2b88e8309365d920a7c5910137098c924405781fe0014081812d28e204fc02b809b1caa366c144803124ae648c973884708da3b544618063132d015e09f804b01fe04cc72a896300ae392a0a2c4630f85015e09f80ff000a0a240968e552ea215040b483f5014e051421c813b00ae1f9445483f10f9e59dc58582e107aa2bbc1c087c9126e450c1da826121ea39420a2cd9b01fe0014096813f1caa165c27980313246098ca8d94d90ede126c29a93132ee904fe0cf8e4c825b040c72940ff9a5204fc00282890206053c0558e53025a118c87b810301fd04b6a3894631186466c0a28e4d2e1e04b4721414588de63dca3885b7028a3a3401f92f5306a06dc0bb813c829f394ca3881650137118c09a809b007e390a0a2c3e52de638fa09fc103027e053c0a28d1a829f366c018846f3246394a0a2c46f006a040cc918d56827336ac6d896f31b39040e0818d28825300d405f4103829e051409c800502f605d40948289006211bca5598f7093616dcc0580ab0205051609c817b13a904a64ea804b028a00c4237946331ee52ac46185b7093622b4c058128829f04e4025814580023d8209cc005051200040ba8461028a053c2a5813912921eac05588af235e23140628482829f05140c18175000a0a240188189031e02ac0a783fb0b6e040e23086790a22064c08192aa832719e4357414f80021a1445788c5029e4f1c76c418f80020624062814502ea00c424194ab1186126c4568129826a118433c91c7254604a4bec4189ac8605d20a2c18302890616b2a91210f020e5c9ae418382ea11bcc7b85b708e205d40028289030a637c002846f31ee16dc0ba817b0306518c46488f7239e11bcc7b85b708c20a2433c964301ba0564357876f03123a1c7478e9707521604b884189841e0a5c72383a91cad0616002846f31ee16dc0ba817b0512029c6d281851b42060c6d285b7051219e4b2a912101ba05640d887431b690616a3188c9239e00c423794ab093663dc2db820f2ce20964ac182971b5e367c1d486951b69036633c80d901b9060e14480011b36391c12c8e43036e5c1433c939e828b05140bdc00502ea05ac1448031000211bca31958f31ee230c2db95270f4a1eac4f98679223e21a4450417582ca05ae0008e5482cb00c4bb54163aa4e56320b0c1370f565ae421f8c6f2eb900462c280108257506c86b41178b16045a05ad873016a165c095846102ea65e4b20413f800a34a209dc0692df101ee03d8e408253472400c92ab031e514a002c0051c8902963e786e50da501ee2199516800b01ec00680a5000a04a409d813f007e393c2ff896e827f04ec727896f0b6e601c00083f51caa395c09786ed018504eea1f8e408253003403d80a5000a04fc09d80311c9e11b44b785f5025104ee09f8e531c9e04ec721413fa54a3902002c07b000a045602596431c950016006807b014a0014279846300960454099c47b08ee3b1a08ac7c31ca9001695280e51c8203fc01f959708c603fc914810d2b32012c7258477000903be2318135235e523423d883901de058a052c07b001a02946cd92410002045409f81331d024f1c4618847294e549c08d87ab1d5d04ce920813f00020314018963d28c616dc46188c91ac6211c47b94a7300e549c3d581612f5a3a0c73987bd026505862c1844c827f000473d8ed928c6230c42394a72a4e046c3d58f40822b490400080c51ac6120c46188c9108e549c47b94a71c9e49043d5876f2fb6000409f81151dce3abc1a48184822b490409f876f2fb615ec08a8e56827f1bbc12041158e7e1ef43fd4099800236b437680c31b6a50dc3cf81372d4215ec04c8da4814b01ec006811524825f6c025800102c2029409f86210afa118400084f300620fd4b1e946311864b1ca9395c708725be4583869b0c52188c2978ab1160611dc125416188c2000402584f30b2e4b1c4619463027f590c7634115827e01ec08a89d4828b00046e6413f801a09d46cd413b8b8e25ba03dc13b0002394c09d800d0062051403d8e4f2a5a3942050ce4f08da04a203dc00d00f604ec7268145027e05140508f8100020fd48ea83e32ed90516aff8690827f3e04006803107ea00048ea83fb115e) (ReplayFast.packedGroup 6 0x60842148005001a0a2405380430022011c005866b1b56253c4a69810808f00a400780431b59000e03c842900060044002800d0086003c0148dad0512029c3428dbb041e15eca7b8b0515fe5d3c6cf400b8052010c6d940038086003c0148dad1b6636ac008866b0052010c002800d09d232440018da111822314107800b234100a603c86910052090c04240298852542400781a908524fec0078029212616dc023806d046a15ec002800d002231cc12e8e8c80db3b44032c5fb0159011e002800d0512133a014d0930b6e0314002800d0022120c461919b1db24ea412e8e8e802b00fc0db8028801f1a440078079000a00340258289002a029c02381bf00c9011e0078005001a0a2405380790d2210a400a86430896608402180110d0a253c07b88c3233637346d581392e1e251a00ac0470d22003c03c8b530976237c0228015000a00342148043014a23148cf8049a5ee3682023c00f0d2201e42148043002e00140068289014e00443428b050dee36ac6d08585041e2bfca7b85991b3d003e0078463000a0034144828b008e003c279869108ee118c22c86690cfe012409a91af0ede00140068011017e097434991bd2f5e3aea024c005001a01b41078e88805301cc01440478d22005c007c691001e4fec03c400f8d2202843068171017e19fc03d8005001a083c017801104ba3acc75e858531d21ddc4a587c71186003c0238049074a0eb48cd886316a2073444686930b7619b424e406d800a01b2050c0a1000a003400880af017e11bc12e802f041e3acc2c298e9301e5b7c3e3894b118623042e285bb04e209cc00780470016218c0e484ed09d6512a05fc0051d1102be0028eba81431a4423b804108be10a4204840b0b9e177c0c080a0815b001400680110b0a63a446188cf233602b475740a180821a44214845f0816173c23b8409000a003414480ab01ce086c20f863516090256c35811f11fd02360088005001a121446188cf233602b2042c005135a0032021c0a100f20214057845b000a00340088263005a023442388c3012a13cc002800d0022098c016808d108e230c025868500861dc44808ec8815f0014006801104c600b404688471186021402598e91d7d0286002800d0022098c016808d108e230c04282890d0a12242c781d701421b9448284828143012c778906880bb0014006828900221a142c7805d239502569038e40810b0044002800d00f202142149257108e230c131809511be06a400a80f708110216002800d002201e4042842924ae211c46180a111be2d4c00a84bb014b03dc46c92b508150286c7480171da10256b4e982a810b004400280f3001901b6a7b8e748087499c05240118d2200440218d568023010c008806d000a003414498e3010901b60088001008600140068289010a01b4c10818c80db010c00880012c860314002800d1a5a34e410f8d18802300040218005001a0a240368011010a62ec0c6401180da010c05080951a6e62ec002800d0512091402089710cf2471c9fa84d32636043409e819b03320b34002800d0512134c6ae804112e20004062801103f6056c34f85171a950286002800d05120214020897108ca19e4b0980d680db00040218005001a0a24036808508ba190c0c6406d808601b469b80a10aea34e2050c001018a34640028227001901b669b8001010a0014006806d0b0a0a2424488c3108e11dc0c880a108de089c68d40a182f2360a036c085085211dc0368015084212ec08585db08ba064a04ac043010b00146a640438086394a039d5973099010e0218005001a0a240008085007e06dc890806b10d225c40399376810b0214002800d0512638c7244085800a003404282890cf201e487591bb0082134c055810d0332066c4b880d7000a003414480ab048a636c00080c526360b347278e4d012a15d4268850d0aba391a042c00531763922021c0431ca501c614498db048a2ada021c00100860014006828900e20214053818d1b6636846d798db048a2adc37c87e529ee367c0508dab0366590c0788ab48143367c55b98e90b0a049c4618ab501b6233c2cc88251032207c4068dad155e2aec55c8abd0e7a13744be88a6810b117433c8001000a003414480a7031a636c1228ab70df20214b21879f018a60ac12d89f31d1e105c62f8e590ee246047374085800a00341448001048a636c55b86f9005a11740428ab104b627cc7468e950f4211bc2c286af15765a142008100810b215442388c3305612242c2808480e3010c03880051b8101c600280011d760284002800120a200b4006828900e2518c41e80bf11863a24b1c8417108e1be404580af22d501c6016867900023acc75a83c1017e01c4a948e88814300040028ebb2c860004002800d08de0284759883d1d12553c03840a1805a001405f800c8087061c0218e53000a0034144867900f210a403685db3006117400c84710d5e4d6c12a87a7072e4f749c9828680f300147244043800a00341448043000219fc7a28f53019210a40538db11d9e565442380792d163b5a03cc0011d9e3d14306807b2ad23b92021c005001a028402180a100f200140068679018a03d46d38dad1b4a60842ed8da1099a083c12c88331b6903d6144802d017e60844f994ce817f3a9c05f8eba814301e4002800d002e590c07f407980f20284002800d0087)))) (q (q (ReplayFast.packedGroup 6 0xb6407490e5210e5444aa44007800e03140098685001a26cc24288c3119e466c02180a91d3a1a1401681d7000610aca84849b002215dc81040438086000a008c685000610ac849802d0b6e5ffc0eb400d80223b44001802f0856014c02380490022001c3428003001a000c2158053047a1e7400485b721423c72024c011000600bc6d54011800e004402480030856014c017804680930124788810904d2081c7fe4049800600bc6d94011800610ac029802f0022011e9d7822f007a01160db920f00830304c8c40118006001c3428011001a0104001842b00a608f43ce80090b6e011c8ef8c728083081c08482691e3d00be215809f212602cca844011800e1a140018011001a000c05c809f1b3d004600380c50d0a000ca1488c31182233c8cd8011001b014c215803d001a6202008c58b0cd6000c029842b017208f404f879d001216dcbff868f09ca1dbc00886f11b69004600180b9013e19ac342859f03c6296452b86db1c6e5ff47a0400d888a47bc03e84208013014c21592f8800f001c76880071e2200340048007016e0042006c0030856014c23b84210982003401e8045005d00460848009800e000c0068dcc800f001c0048011008a39e42c895411186211ca328f1c8013001c001800d1b89001e0088041000e0114004804784d23c02004c003085611dc8f785f90b0a19ac8f3846f0006550463988c3119216dc42389072592519404786bb08963ea42e48124800f19ac020801108de000c215847723de17e42a0811d0b1650a4a2c961b0012230c464800709da13ac46789070d761ae4137838b0092552424d93e50a3a1f14346877d126616a44814041802211bc335800308ee47bc2fc800d0856003caa088c91182241c35d826f008201140238de109520124964844b04a654f41868ee912564b5a023c01108de19ac001847723de17e4006800f2a82232448386b90f721aec13788c3119e10ac0298421098201249649549008e1124225849b0fca094c9f285a50ad60e640ae953d07710126215805308ee108425d84c123de58b42d5879d00925144225825104a606ec6008635256a0abc18f832507a5012620180e70435011e2fc866b08de550446489070d7609bc46188cf000610ac96495490896126c12881172d96300411e80471bbe34ac6ea404784a206ec129953d06463d243788c7e808b000c215805308ee108426091ef001a08bc9d780450b56178cbeb8618808b10ac0298477084212ec01e95490bee0a9a020c46f0cd6000c23b91ef0bf2003400795411192241c35c86bb071609bc461919b00221504009842b11f631ccb8585b70efe570496489370896450c0208de31bd60b3c1e6953d138e238c774404188de19ac001847723de17e4006800f2a82232448386b90d7623ec461919b2e1610ac63985b72a92126c3bf87b9119e0044b65800308564b24225970b0ede09bc3358509008a377c6e98041213e1bc46ee404584de54f46d240418006377c6e98dd5079a427c4148ddd03be34aa008c011000500be05491c280271a1400182890026011414480410026031434280030856424ca84802d0b6e126c0eb87e5031616842428c73005e230c12e919b2f421dbc0b998c11d19010600982890d0a000c02080458152010e05c86f500ce1f940eb4041802603141448685000610aca84849b005a075c0c58ed1005f1ddc45c88c32376233cc54402d800610aca84909300a61bd406786350f3a445c212401380060a24008c00d0152000c01e842b08ee014c9f48420801f16142c88de4801b10ac0298477084212ec8f7845f212654242d587330f0e1c3a002c1130009000e0018d28800b11bc3358087024605240094003800a0034008800304c600b492b8849108e467c4618043042a21ec86e923528c6018417681dc801716442c28e788007366c00580050096000c758400b8006002c002800d001e0854042802f0bf60044002800d24ce012c8fd8ea904de0984b6f402f80060014006804b00223a2c0179242801f003c001c0051c92002c022809b008a0104002800d0006636c144824508be002c0088685008e012433f80770f1e53ac034954503ad0126002800d0006636c14482450156039453f8e40808f011400184d9000a0034c6d845f001600443428f211d5a0974a7b8e7d01de3b5441980771dc101160058479000a00341448045020e01140218005001a08540018011008e08cc7558e8d04c200bc2448483087a427c47e919f11c262540304047808a010c22f800b0022011c3bf8281002200140068261019a63a408c802f1cb21efc7474047800a00340088e87005e63a2022c5fb0109010e0018e50805f23148cf88c310c6085412e802f044900fe13080948053098479e400f8096000c7ae400b80221a140018005001a0a2437a800b08c600a401f800f316a02aa01fc0030022001400682890d0a0914c6d83e304ad00a60058005001a0a24069800b00221a140018005001a0a2437a8071048602aa007c03f05124bd4c1a81b7012e2b2c2258261273e2adc908821506be40aa005c0791c9a002c04285fb08de16140468e46801701940424003808600a403c8003001603244ea400b808600a40258dc3000a003400780430052054c001805d090a23148cf80790852237c0d491b9008a0122001c0290086275401480790006) (q (ReplayFast.packedGroup 6 0x52b2037d73f1c8501b6001800f0072595c04f8069193a08f402c8011009640cc7f88bab294a4182034c059001e0044726800707c65e74001809f09561284588403d8006027c87b9403045e00e4003965701c610c402992d10cc6065c0ca817f007a4bc4156839f3269010e001809f007232740244029800e3d32007c043005a00a4008805b1b8a003c001803b13aa11dca488be503e6325425a80d52ad9019646288cd00c312842714043805a00a40088043001e0194001806129223254b67848080c3012c03040658096000c7108df5292258ec7174043805a00a4008800f00ca001cc9484a10085019671598bd1be900a6016804b0006004402d80292f2a370a014c0030146012c00397ed09565b3457d88af085a231401494bb1c41018601496e11be5016e01680112fda3724021c5bd07ee22bc46291ed091100a62358da88047000c00ac05300850046279801108f605146cd40118022000c0118d9b00c2005402d802900c1016e030805b0006012c00a901480c3016c030806500cf51c479240659f723f6c03a95f080c3001c7aa405b8006016c00a806500b600a60148003000e018437a8431187d00a602595990051019602d800302da005601c959708ee014cacc846309e606dc0738357002a491c213949d0c32093c16c832a80c3566401c959706ad01760038f2a80b7255c02cc0071c9101260258047800e3ac2011c0033052366a009c22f0a12009c96092cd2c6d004600880030026001c027975100a64a3c01180190376198c85289a105bd00460018007009e004c23b859701460044216823d2abe184404183bf02ae48041cf82ac8023000c003804f0026014c2cb80a3002208bc854972f25a2011c1e581372f56592c0d686f31faa2f740378ac6808f001c001804f0026014c00880a30087009c968403d836a57248d995528023000c94e8dc90006001c02780a30021007e00f802f800608bc01d80070a12027438485ad2639009e117803b0a1246cc90740118006001c027859700220f2c21f813701be06b40ab90a504725e8a008c02700064a740038dbf04ce0042016c0071b81009e001929d1b7500466e08dcd006e460a006c003004a3c0a003c003000e1a42004d9451d921b9402c4007801200940068007002211e48f7861300a610ac9269491007a117c84995090436080c46c91172b4e1d42008c0a903a50036003800308f247bc3099491085600240128001007a02f410e845f0151002600380011ca6002402480890006001c000803d1f0258c4023800d002210aca4880431e424b6c019850f0116211c4618ecd1cfa4f1c0588146802300340048027009600447614027801a001c001815f1ca10046720804b000e4a3c00f96311f020124001842f047a1b9c3ce97970b2203541d18f090022217c0be400d800e002494781bd003e011cb188f810092000c000803d0c420184283800d085611e492692ff23de4b6c224800b004e0344103805b1d1d009ea0c8e6e801b001c7c0804900960172004c00900ca000c0038691292210ac0248089007a3e045d28ead001a04843bf884d109646f486880268013019434880670092001c7c0979300120424739877f2f2639bc2df96ed1145002600380010d22000c23c91ef0c2652447c092ff089209f433f806500ce10ac0248089007a028c96d930f25b21a641df8009005e00b47234067800e11e4001845b281e1f0a032c061000e1a44001949100023e040218f6680c3000c0038691292201240008f810086050a02ed4191d15016e23c8625098216940ae8cd10d8215aa024c00327aa366a023c317241500b63bf802c805f4adc1918c6a805b05045e08ba117220d0c5bf4009a2221ecc3128008803b161444a401787ae0a82009c04b005d001e72a804b0026001c725401180663c6a003c0032716001c22d803d0856014ca0794512c5602ec9a19433094a174c9868793002e0094054801d00226374b168425052603a200bd62b0ba602eca28938b01460044c6e82a90d590046215803d00920044af480c705aa1864074401180221092009c0131c96000c012800708b600f42158053281e5144b1584a7094a02cc00b884125c21bd40549599003a075c3f283df0e8e168c07c89350fc20a64212401d88b611dc3cd82b108b21da400e40178006001c021845b28a258ac05984a5094e0094023805b002e49140f1802d03ae1f941ef85a301f24cecae2825280b72c5c00140478006009405440138026392a017c003253a36a2009c003000e116c215805328a258ac01780b30146004c0238f0f0006116c420962b0b6e223c6cf40138006001c22d94512c5602cc051842b00a600bc0098047808e010a024d56528161c02021c45b3101004e00380430b22000c22d9451007a10ac029884100fe58ac25292b50b9e11bc02d84851186211c02482bd0066651c0458f450026562a024c00308b62104b1585b72142390a021c003000e00bc6e585910085004e3cb80128087000c11e98dd01aa116ca28842b2c56129495a85b70cd631ccaa088c31192232c8cd890710c21a3c00b8683222e10942fc86352c6a09bc12982af063e0e8c0be83551b7d004e098832106e90036756989b1e41001e3488013001a001c7294013852a000a008d0e505aa206a006c0030856014c01e8025216a028c96d92d905b6) (ReplayFast.packedGroup 6 0x8402581690002000c0548591002e36a2010c001000a000c9e991991b5a368401b97b32d49006e08a8004802b000c0148001000a001c00193d31b3e0264002800100064f4c0078d9e800300040b58004802300149cc800300720094011400188de000c0088289004a0164000803500360054a2c812928c6563c461825b108e529c0028f1d10a6553c79f401b806a000c14480250595000601780150022008402c828908de164424288c3115a000c01d8025000a0004b2a9121036e01ac0f2920f0b6e0fdcbf6939906be015200ac02f002201641449463118622b4001803b000a000433c9655224206dc035886901ba078414385b705ba0b5402883f703fa005424d801b28fe604c1af9376805f04bc02c40278006009473796e11cf10086001803f002100560028185000a06dc06c878101f6256a008ce4508de004402c801500410046002801100b211bc2c88021006a058cb4287ab2f590086001800527a6366a008c00d00b20044001800527a611bc6cd8015ac2e3932008ce41000a000c0518011045e00849e98d9b006a005409b87ab2fb25b4472b40158006028c008822f000e009c00a8430804f000c01d802700090046001800527a6001cc9480111c86596c45788c52d623bc4016c00508c203acb218eda8023000c051800527a6001cc948e4b1c8646b49c185710b1e393c0b08e57019600447234027a45a4e1a011c0012caa448402a81b706be01ac0f0401d800a43e4001961f045e141c010801d2fda550446188c5115a23341fb8dc91b9e16dcb43926301aa4b42010c6ef2859007e4eb979e803324440024017885a25540024013800a000c01c8fbd02d219e40ac859107be24242d18ca080231e7c3778016801f001423080070006013c376823d2c9a028c05a8755098608ec13d827900324bc2002ce53001e004c002814f00b1003e00280590022000c0448021003e008c0dc800f0151008e02582751d350086002801300b200d400390030d99007e002805904ea5382009c00500b23904008c00700060244027400f807607ccbca822f0089001600180111b36004c01280050d22002601c81f3046e06dc0209210800b00140098003004a366c008801f0042009c011802d278e230c460919b001e0024a488066801300140088d9b0026007c010802300060094013804b005a4f1c46088c32336003c02185c704ba11b475f80091d8d003e1f2866b27a25a8c7468e59001e103a016c0050022366c0018013004a007c0108027004600c40258e8f00c65f4a011c003004a009c02580070046093401e846d0006009433580071d66041490b814b2d92397a013c0071cea39e4b7f8e7a8043007c0028013000600946cd801113663a14006805d07ca0ae42e38e9d1d36524475280e118e6396c90b8020803f001400980031b3600e40088463005a007c0258027005e5f4c2c193c71186232c8cd88ad10c2010c4ac85c727da1a5c24d876f29a60124a488e6b1f7a044475740499cc23ef40888ea8808751ac74a402f8096001c1268002804f004c016801f00b2009c9e388c323364f447214027800a007c02c866b26223a3a011c0071d11007e0028011002600b40018e9f0b063a1400f805d05726414752401f8006366c01c801312b2001474f866b00ba171c89940139b36004400980050006366c04f80110072327400f80430046390472585830572390a011c003013e00e464e929d2cae012c7548e8b03e23afa00fc003013e00e464e810f047a001c75a8e8f219a22bc462801f1c825ce476d86f12f023d045d58022803f000c0038eb5013e08f400f8023a94a3b6200fc0030072595c7a08bab1e3d004600280591b36004400f8e4f004639449e388c3004e22b42de80ed07ed009eacc8e451c8e4f1c46491cf08da098493682bb0255008e00280591b360044016401f8046007cbce846d0a6e3c82011c01f08da00440118583005d008e2368003004a54e401b8f00803f004474f94711d1d004600f8027003e393c008846d004615d4017d6eb1c85008e2368f1d1e16160cb75401f800600e4b2b801f00be06dc017401f803e000c94e96ff08da14fc78e401f800600e4b2b809f000e0124117805f0046007a024c0030072595c7a0929d1e3e5cfc7b2401f803e5aa201fc289005100f60038eb4802360a4001400f8b1600fa002c00f002200f400280030092014c02b805b00721a4423b8be5096a26240f980d50b1601948df40638b8e059a02dc057001e004401e80050006009405489d503720f9c6d04053801e3912024c003001e00a2016c0030053009472040058052000c0128585000e01740168e4100920924237986b2a8223040038943000a397a01ec00f00b20044029805700b6018c01e858b237e230c467919b2e021284b658f43242e3be2031c03d1e65015e0088e4c80a7014c001802500c639f2029c003004a39e201ec58b00ad003e0078069007a004e001809f0372004c0a680fc8027000c04f8012807b00f4013c003013e001c036843100a64b444c58003065a009a009c32d002501b6117809f007211cc040988f103501a6001800f013e00e40348c9d00b200440368e411c9a19c40f490f3219a22c48688003297a01bc0498e4680df000c04f8039193a0ae4730406d8006003c04f803900d2327402c965700da390c01b806f2822))) (q (ReplayFast.packedGroup 4 0x342c18011006a537400a99372d0a396408d84171d0d00560078009001a0044a6e800500060004b0f846f00263a1472d8417003d0046007800d0b06002400280030002587c23780071d1200ccbb38e5f082e3a9c08d9684801b003c00180090022005401289f90019005600980118a8200142308001000e000c73a804f0dda03ac0268ebc801f001400180012c3e0024237800f0096004400a80172c86054474740178012012c23781511d150046004800f009600040028007002a005cb218e9f0dda004200bc00900960014230867900023a6c37695b101d63aa40e28ec8802b00140038eb52c86011a007c0030052003c009ce9100010046061802c801f00040038e75001e3ad2004c0590026004400481690b3e164400080030d2210b400380ed09563302004c0130022016400a801708de164424088c3119e1a440028465000605a400080ed1c9a52f433c800932a2584c72c4017802600442c881690002000c054804b003210b46d44015802600442c8805908de0004002800327a608f46d5804b28521af46d488c5005611dcb7788cd17ca035425a80608023004c02c846f000600540128d9f0022009a00ac01300b211bc002800327a6367c6d580a3003a05ba009c059002a006c01080170d22000c000842d0025005e00a80590036) (q (ReplayFast.packedGroup 2 0x240038035001a11bc440800700260022003c009001e003400280030002587c23780071d666054744400f801a00242378003001e00d400980250c95003e006800500060004b0f8009000e39d47598e89009e028cb2686ed047a25a47538585056e09945be819d1899003600280030002587c004846f001e) (ReplayFast.packedGroup 1 0x2816b001a001400180012c3e0024237800f02d2001c01a801128b23a3400599368023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40189 : (runProg 6 (evenMask 217) (s40189,get4 s40189 0) p40189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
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
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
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
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h36 h38 h44 h56 h71 h74 h85 h86 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6101 u7 7) u10 10) u71 71) u74 74)
  have u89 := (R (R (R (R Z6102 u7 7) u10 10) u71 71) u74 74)
  have u59 := (R (R (R (R Z6103 u7 7) u10 10) u71 71) u74 74)
  have u123 := (R (R (R (R Z6104 u7 7) u10 10) u71 71) u74 74)
  have u40 := (R (R (R (R (R Z7045 u7 7) u10 10) u71 71) u74 74) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3291,Z7633,(R u1 Z3 1)⟩,⟨(R u91 Z979 91),(R Z4476 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1752,Z5372,Z1752,Z1752⟩,⟨(R Z2615 u59 59),Z6973,(R Z2615 u59 59),(R Z2615 u59 59)⟩⟩,⟨⟨Z192,Z3564,Z192,Z192⟩,⟨Z1183,(R (R Z4736 u8 8) u86 86),Z1183,Z1183⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R Z5634 u56 56),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7080 u7 7) u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z660,Z3816,Z660,Z660⟩,⟨(R u91 Z1426 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),(R Z5847 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7188 u10 10) u74 74),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z805,Z4124,Z805,Z805⟩,⟨(R u27 Z1560 27),(R Z5101 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u40 Z2443 40),Z6835,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3179,Z7296,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3308,Z7680,(R u65 Z27 65)⟩,⟨Z1016,Z4552,Z1016,Z1016⟩,⟨Z1813,Z5417,Z1813,Z1813⟩,⟨Z2647,Z7003,Z2647,Z2647⟩⟩,⟨⟨Z393,Z3615,Z393,Z393⟩,⟨Z1236,(R Z4765 u8 8),Z1236,Z1236⟩,⟨(R u44 Z2128 44),(R Z5710 u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2791,(R (R Z7114 u7 7) u71 71),Z2791,Z2791⟩⟩,⟨⟨Z691,Z3866,Z691,Z691⟩,⟨Z1483,(R Z4886 u8 8),Z1483,Z1483⟩,⟨Z2359,Z6721,Z2359,Z2359⟩,⟨(R u57 Z2955 57),(R (R Z7211 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z821,(R Z4216 u36 36),Z821,Z821⟩,⟨(R u91 Z1598 91),Z5146,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2485 u104 104),(R (R Z6887 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3199,Z7384,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z7737,(R u65 Z68 65)⟩,⟨Z1036,Z4612,Z1036,Z1036⟩,⟨(R u37 Z1885 37),(R (R Z5472 u36 36) u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2680,(R (R (R (R Z7038 u7 7) u10 10) u71 71) u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u91 Z541 91),Z3689,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1344,(R (R Z4801 u8 8) u86 86),Z1344,Z1344⟩,⟨Z2214,(R Z5754 u36 36),Z2214,Z2214⟩,⟨Z2837,(R (R Z7140 u7 7) u71 71),Z2837,Z2837⟩⟩,⟨⟨(R Z722 u74 74),(R Z3984 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1510,Z4988,Z1510,Z1510⟩,⟨Z2382,(R (R Z6747 u7 7) u71 71),Z2382,Z2382⟩,⟨(R Z3074 u59 59),(R (R Z7243 u10 10) u74 74),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z894,Z4312,Z894,Z894⟩,⟨Z1641,Z5184,Z1641,Z1641⟩,⟨Z2555,(R (R Z6907 u10 10) u74 74),Z2555,Z2555⟩,⟨Z3221,Z7457,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3475,Z7785,(R (R Z166 u8 8) u36 36)⟩,⟨Z1110,Z4672,Z1110,Z1110⟩,⟨(R u101 Z1939 101),(R Z5544 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2696,(R (R Z7059 u7 7) u71 71),Z2696,Z2696⟩⟩,⟨⟨Z608,Z3773,Z608,Z608⟩,⟨Z1394,(R Z4836 u8 8),Z1394,Z1394⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5783 u36 36) u56 56),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2887,(R (R Z7169 u7 7) u71 71),Z2887,Z2887⟩⟩,⟨⟨Z773,(R (R Z4036 u8 8) u56 56),Z773,Z773⟩,⟨Z1533,Z5039,Z1533,Z1533⟩,⟨Z2425,Z6787,Z2425,Z2425⟩,⟨(R u121 Z3138 121),(R (R Z7263 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z930 u86 86),Z4396,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1657,Z5261,Z1657,Z1657⟩,⟨Z2582,Z6932,Z2582,Z2582⟩,⟨(R Z3262 u123 123),Z7516,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3295,Z7647,(R u1 Z7 1)⟩,⟨Z989,Z4504,Z989,Z989⟩,⟨Z1760,(R Z5381 u36 36),Z1760,Z1760⟩,⟨Z2621,Z6982,Z2621,Z2621⟩⟩,⟨⟨Z247,Z3570,Z247,Z247⟩,⟨Z1201,(R Z4752 u8 8),Z1201,Z1201⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z5656,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2760,(R (R Z7085 u7 7) u71 71),Z2760,Z2760⟩⟩,⟨⟨(R Z669 u69 69),Z3830,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1430 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2332,Z5851,Z2332,Z2332⟩,⟨(R u121 Z2939 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z809,Z4148,Z809,Z809⟩,⟨(R u27 Z1570 27),Z5116,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u40 Z2449 40),Z6850,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3183,Z7314,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3312,Z7691,(R (R u65 Z34 65) u69 69)⟩,⟨Z1022,(R Z4568 u36 36),Z1022,Z1022⟩,⟨Z1847,(R (R Z5439 u56 56) u86 86),Z1847,Z1847⟩,⟨Z2662,Z7022,Z2662,Z2662⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3620,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1246,(R Z4777 u8 8),Z1246,Z1246⟩,⟨(R Z2164 u108 108),(R Z5716 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2801 u86 86),(R (R Z7119 u7 7) u71 71),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z700,Z3875,Z700,Z700⟩,⟨(R u85 Z1493 85),(R Z4891 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2366,(R (R (R (R Z6731 u7 7) u10 10) u71 71) u74 74),Z2366,Z2366⟩,⟨(R u121 Z2975 121),(R (R Z7227 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z825,Z4244,Z825,Z825⟩,⟨Z1621,(R Z5156 u36 36),Z1621,Z1621⟩,⟨Z2511,(R (R Z6892 u7 7) u71 71),Z2511,Z2511⟩,⟨Z3203,Z7400,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7756,(R u1 Z91 1)⟩,⟨Z1040,Z4628,Z1040,Z1040⟩,⟨(R u101 Z1891 101),(R Z5487 u86 86),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2684,(R (R (R (R Z7043 u7 7) u10 10) u71 71) u74 74),Z2684,Z2684⟩⟩,⟨⟨(R u91 Z550 91),Z3694,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z4806 u8 8) u86 86),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2221 u108 108) u123 123),(R Z5761 u36 36),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2842,(R (R Z7144 u7 7) u71 71),Z2842,Z2842⟩⟩,⟨⟨Z727,(R Z4004 u8 8),Z727,Z727⟩,⟨Z1514,(R Z5014 u36 36),Z1514,Z1514⟩,⟨Z2401,(R (R Z6752 u10 10) u74 74),Z2401,Z2401⟩,⟨(R Z3100 u123 123),(R (R Z7247 u10 10) u74 74),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z904,(R Z4328 u86 86),Z904,Z904⟩,⟨Z1645,Z5190,Z1645,Z1645⟩,⟨Z2563,(R (R Z6913 u10 10) u74 74),Z2563,Z2563⟩,⟨(R Z3236 u59 59),Z7478,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z175,Z3508,Z7790,Z175⟩,⟨Z1114,Z4688,Z1114,Z1114⟩,⟨Z1958,(R Z5583 u56 56),Z1958,Z1958⟩,⟨Z2700,(R (R Z7065 u7 7) u71 71),Z2700,Z2700⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3784,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),(R Z4842 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),(R Z5788 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2894,(R (R Z7173 u10 10) u74 74),Z2894,Z2894⟩⟩,⟨⟨Z777,Z4052,Z777,Z777⟩,⟨Z1542,Z5081,Z1542,Z1542⟩,⟨Z2431,Z6797,Z2431,Z2431⟩,⟨(R u121 Z3149 121),(R (R Z7280 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z934 u86 86),Z4416,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5292,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2586,Z6942,Z2586,Z2586⟩,⟨Z3267,Z7525,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3300,Z7655,(R u1 Z11 1)⟩,⟨Z1002,Z4520,Z1002,Z1002⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨Z2630,Z6989,Z2630,Z2630⟩⟩,⟨⟨(R Z272 u38 38),Z3577,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1212,(R Z4756 u8 8),Z1212,Z1212⟩,⟨(R u121 Z2100 121),(R (R Z5668 u36 36) u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7091 u7 7) u71 71),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z674,Z3841,Z674,Z674⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z4870 u8 8),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2345,(R Z5863 u56 56),Z2345,Z2345⟩,⟨Z2946,(R (R Z7200 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z813,Z4164,Z813,Z813⟩,⟨(R u91 Z1584 91),Z5125,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 (R u40 Z2453 40) 44),Z6870,(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,⟨Z3188,Z7339,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3316,Z7696,(R u1 Z39 1)⟩,⟨Z1028,(R (R Z4576 u36 36) u56 56),Z1028,Z1028⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5452 u86 86),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7026,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3637,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1250 u86 86),(R (R Z4789 u8 8) u36 36),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R Z2168 u74 74),Z5736,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R Z2805 u86 86),(R (R Z7128 u7 7) u71 71),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z707,Z3881,Z707,Z707⟩,⟨Z1502,(R Z4901 u8 8),Z1502,Z1502⟩,⟨Z2371,(R (R Z6737 u7 7) u71 71),Z2371,Z2371⟩,⟨(R u121 Z2979 121),(R (R Z7233 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z829,Z4272,Z829,Z829⟩,⟨Z1627,(R Z5174 u56 56),Z1627,Z1627⟩,⟨(R u121 Z2525 121),(R (R Z6898 u7 7) u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3207,Z7410,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z7761,(R u65 Z117 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4648,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1896 101),(R Z5493 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2688,(R (R (R (R Z7049 u7 7) u10 10) u71 71) u74 74),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z558 91),Z3745,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4816 u8 8) u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u44 Z2227 44),(R (R Z5770 u36 36) u56 56),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2852,(R (R Z7161 u7 7) u71 71),Z2852,Z2852⟩⟩,⟨⟨Z753,(R (R Z4012 u8 8) u36 36),Z753,Z753⟩,⟨Z1518,(R Z5020 u36 36),Z1518,Z1518⟩,⟨Z2412,(R (R Z6758 u10 10) u74 74),Z2412,Z2412⟩,⟨Z3105,(R (R Z7253 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z909,(R Z4344 u86 86),Z909,Z909⟩,⟨Z1649,Z5201,Z1649,Z1649⟩,⟨Z2571,Z6917,Z2571,Z2571⟩,⟨Z3246,Z7502,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z184,Z3530,Z7835,Z184⟩,⟨Z1155,Z4704,Z1155,Z1155⟩,⟨(R u37 Z1969 37),(R Z5594 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2722 u21 21),(R (R Z7070 u7 7) u71 71),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z621,Z3794,Z621,Z621⟩,⟨(R u27 Z1402 27),(R Z4852 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),(R Z5798 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2903,(R (R Z7178 u10 10) u74 74),Z2903,Z2903⟩⟩,⟨⟨Z787,Z4088,Z787,Z787⟩,⟨Z1549,Z5085,Z1549,Z1549⟩,⟨Z2435,Z6823,Z2435,Z2435⟩,⟨Z3160,(R (R Z7285 u10 10) u74 74),Z3160,Z3160⟩⟩,⟨⟨(R u27 Z945 27),Z4436,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5320 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2590,Z6949,Z2590,Z2590⟩,⟨Z3274,Z7533,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3304,Z7674,(R u65 Z22 65)⟩,⟨Z1011,Z4536,Z1011,Z1011⟩,⟨Z1799,(R Z5412 u56 56),Z1799,Z1799⟩,⟨(R Z2642 u123 123),Z6997,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3596,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1232,(R Z4760 u8 8),Z1232,Z1232⟩,⟨Z2112,(R Z5689 u56 56),Z2112,Z2112⟩,⟨Z2780,(R (R Z7108 u7 7) u71 71),Z2780,Z2780⟩⟩,⟨⟨Z681,Z3860,Z681,Z681⟩,⟨Z1476,(R Z4876 u8 8),Z1476,Z1476⟩,⟨(R Z2353 u38 38),(R (R Z6713 u7 7) u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z7205 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z817,Z4184,Z817,Z817⟩,⟨(R u91 Z1591 91),(R Z5134 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2471,Z6879,Z2471,Z2471⟩,⟨Z3195,Z7356,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,Z7719,(R u65 Z62 65)⟩,⟨Z1032,Z4592,Z1032,Z1032⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5462 u86 86),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2676,Z7031,Z2676,Z2676⟩⟩,⟨⟨Z512,Z3644,Z512,Z512⟩,⟨Z1307,(R Z4796 u8 8),Z1307,Z1307⟩,⟨(R u44 Z2179 44),(R Z5749 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z2827 u56 56),(R (R Z7134 u7 7) u71 71),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z717,Z3890,Z717,Z717⟩,⟨Z1506,(R Z4911 u36 36),Z1506,Z1506⟩,⟨Z2378,(R (R Z6743 u7 7) u71 71),Z2378,Z2378⟩,⟨Z2998,(R (R Z7237 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z866 65),Z4292,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,Z5178,Z1631,Z1631⟩,⟨Z2544,(R (R Z6902 u10 10) u74 74),Z2544,Z2544⟩,⟨Z3211,Z7432,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3456,Z7766,(R Z139 u71 71)⟩,⟨Z1106,(R Z4659 u56 56),Z1106,Z1106⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z5505 u56 56) u86 86),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2692,(R (R Z7054 u7 7) u71 71),Z2692,Z2692⟩⟩,⟨⟨(R u44 Z583 44),Z3750,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1387 91),(R Z4827 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2235 44),(R (R Z5775 u36 36) u56 56),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2856,(R (R Z7165 u7 7) u71 71),Z2856,Z2856⟩⟩,⟨⟨Z763,(R Z4028 u8 8),Z763,Z763⟩,⟨Z1527,Z5026,Z1527,Z1527⟩,⟨Z2417,(R (R Z6762 u10 10) u74 74),Z2417,Z2417⟩,⟨(R u57 Z3118 57),(R (R Z7259 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z923,(R Z4360 u86 86),Z923,Z923⟩,⟨Z1653,(R (R Z5218 u56 56) u86 86),Z1653,Z1653⟩,⟨Z2578,Z6926,Z2578,Z2578⟩,⟨Z3257,Z7509,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z188,Z3543,Z7845,Z188⟩,⟨(R u85 Z1175 85),Z4724,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1996 101),Z5606,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7076 u7 7) u71 71),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z643,Z3810,Z643,Z643⟩,⟨(R u91 Z1422 91),(R Z4858 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R Z5819 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2910 u104 104),(R (R Z7184 u10 10) u74 74),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4108 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1553,(R Z5091 u86 86),Z1553,Z1553⟩,⟨Z2439,Z6827,Z2439,Z2439⟩,⟨Z3173,(R (R Z7289 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z970 91),Z4460,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5359 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,Z6955,Z2594,Z2594⟩,⟨Z3283,Z7554,Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3292,Z7640,(R u1 Z4 1)⟩,⟨(R u91 Z980 91),Z4480,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1755,(R Z5373 u36 36),Z1755,Z1755⟩,⟨(R Z2616 u59 59),Z6976,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z193,Z3566,Z193,Z193⟩,⟨(R u85 Z1187 85),(R (R Z4741 u8 8) u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),Z5636,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7081 u7 7) u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3818,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),(R Z5848 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2931 121),(R (R Z7190 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z806,Z4128,Z806,Z806⟩,⟨(R u27 Z1564 27),(R Z5105 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u40 Z2444 40),Z6837,(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨Z3180,Z7301,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3309,Z7682,(R u65 Z31 65)⟩,⟨Z1018,(R Z4556 u36 36),Z1018,Z1018⟩,⟨Z1814,(R Z5431 u86 86),Z1814,Z1814⟩,⟨Z2649,Z7005,Z2649,Z2649⟩⟩,⟨⟨Z396,Z3616,Z396,Z396⟩,⟨Z1237,(R Z4766 u8 8),Z1237,Z1237⟩,⟨(R u44 Z2129 44),(R (R Z5713 u36 36) u56 56),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2793,(R (R Z7115 u7 7) u71 71),Z2793,Z2793⟩⟩,⟨⟨(R Z694 u10 10),Z3868,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1487 85),(R Z4887 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2361,Z6727,Z2361,Z2361⟩,⟨(R u57 Z2956 57),(R (R Z7212 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z822,Z4220,Z822,Z822⟩,⟨Z1606,(R (R Z5153 u36 36) u56 56),Z1606,Z1606⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6889 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3200,Z7387,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z7740,(R u65 Z71 65)⟩,⟨Z1037,Z4616,Z1037,Z1037⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5477 u56 56) u86 86),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2681,(R (R (R (R Z7039 u7 7) u10 10) u71 71) u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z544 91),Z3690,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1351,(R (R Z4802 u8 8) u86 86),Z1351,Z1351⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z5757 u36 36) u56 56),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2839,(R (R Z7141 u7 7) u71 71),Z2839,Z2839⟩⟩,⟨⟨(R Z723 u74 74),(R Z3988 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1511,(R Z4992 u36 36),Z1511,Z1511⟩,⟨Z2388,(R (R Z6748 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3089,(R (R Z7244 u10 10) u74 74),Z3089,Z3089⟩⟩,⟨⟨Z896,(R Z4320 u86 86),Z896,Z896⟩,⟨Z1642,(R Z5187 u56 56),Z1642,Z1642⟩,⟨Z2557,(R (R Z6908 u10 10) u74 74),Z2557,Z2557⟩,⟨(R Z3233 u59 59),Z7460,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3489,Z7786,(R (R Z167 u8 8) u36 36)⟩,⟨Z1111,Z4676,Z1111,Z1111⟩,⟨(R u101 Z1940 101),(R Z5548 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2697,(R (R Z7062 u7 7) u71 71),Z2697,Z2697⟩⟩,⟨⟨(R Z612 u74 74),Z3775,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1395 27),(R Z4838 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5784 u36 36) u56 56),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2889,(R (R Z7170 u7 7) u71 71),Z2889,Z2889⟩⟩,⟨⟨(R Z774 u71 71),(R Z4040 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1536,(R Z5053 u56 56),Z1536,Z1536⟩,⟨Z2427,Z6792,Z2427,Z2427⟩,⟨(R u121 Z3142 121),(R (R Z7264 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z931 u86 86),Z4400,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1658,(R (R Z5273 u36 36) u56 56),Z1658,Z1658⟩,⟨Z2583,Z6935,Z2583,Z2583⟩,⟨(R Z3263 u123 123),Z7519,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3297,Z7649,(R u1 Z8 1)⟩,⟨Z995,Z4508,Z995,Z995⟩,⟨Z1761,Z5397,Z1761,Z1761⟩,⟨Z2623,Z6983,Z2623,Z2623⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3572,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,(R (R Z4753 u8 8) u86 86),Z1202,Z1202⟩,⟨(R u57 Z2067 57),(R Z5659 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2762,(R (R Z7086 u7 7) u71 71),Z2762,Z2762⟩⟩,⟨⟨(R Z670 u69 69),Z3833,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1446,(R (R Z4867 u8 8) u36 36),Z1446,Z1446⟩,⟨Z2336,Z5852,Z2336,Z2336⟩,⟨(R u121 Z2940 121),(R (R Z7196 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z810,(R Z4152 u36 36),Z810,Z810⟩,⟨(R u27 Z1571 27),(R Z5117 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u40 Z2450 40),Z6852,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3184,Z7315,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z35,Z3313,Z7693,Z35⟩,⟨Z1025,(R Z4572 u36 36),Z1025,Z1025⟩,⟨Z1848,(R Z5441 u86 86),Z1848,Z1848⟩,⟨(R (R Z2668 u36 36) u56 56),Z7023,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3632,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1247,(R Z4781 u8 8),Z1247,Z1247⟩,⟨(R (R Z2165 u74 74) u108 108),Z5732,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R Z2802 u86 86),(R (R Z7122 u7 7) u71 71),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z701,Z3876,Z701,Z701⟩,⟨(R Z1496 u89 89),(R (R Z4898 u8 8) u56 56),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2367,(R (R Z6733 u7 7) u71 71),Z2367,Z2367⟩,⟨(R u121 Z2976 121),(R (R Z7228 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z826,Z4252,Z826,Z826⟩,⟨Z1622,Z5158,Z1622,Z1622⟩,⟨(R u121 Z2516 121),(R (R Z6895 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3204,Z7405,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3376,Z7757,(R u1 Z92 1)⟩,⟨Z1041,(R Z4636 u56 56),Z1041,Z1041⟩,⟨(R u101 Z1892 101),(R Z5488 u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2685,(R (R (R (R Z7044 u7 7) u10 10) u71 71) u74 74),Z2685,Z2685⟩⟩,⟨⟨(R u91 Z554 91),Z3696,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z4809 u8 8) u56 56) u86 86),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2222 u123 123),(R (R Z5764 u36 36) u56 56),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2847,(R (R Z7158 u7 7) u71 71),Z2847,Z2847⟩⟩,⟨⟨Z728,(R Z4008 u8 8),Z728,Z728⟩,⟨Z1515,(R (R Z5017 u36 36) u56 56),Z1515,Z1515⟩,⟨Z2403,(R (R Z6753 u10 10) u74 74),Z2403,Z2403⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7248 u10 10) u74 74),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z905,(R (R Z4332 u36 36) u86 86),Z905,Z905⟩,⟨Z1646,Z5191,Z1646,Z1646⟩,⟨Z2565,(R (R Z6914 u10 10) u74 74),Z2565,Z2565⟩,⟨Z3239,Z7480,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z176,Z3509,Z7792,Z176⟩,⟨Z1115,Z4692,Z1115,Z1115⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5587,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R u37 Z2703 37),(R (R Z7066 u7 7) u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z616 u108 108),Z3786,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1399 27),(R Z4846 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2281 37),Z5789,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2896,(R (R Z7174 u10 10) u74 74),Z2896,Z2896⟩⟩,⟨⟨Z778,(R Z4064 u86 86),Z778,Z778⟩,⟨Z1545,Z5082,Z1545,Z1545⟩,⟨Z2432,Z6800,Z2432,Z2432⟩,⟨(R u121 Z3150 121),(R (R Z7281 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z935 u86 86),Z4424,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5294 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2587,Z6945,Z2587,Z2587⟩,⟨Z3268,Z7526,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3301,Z7656,(R u1 Z16 1)⟩,⟨Z1005,Z4524,Z1005,Z1005⟩,⟨(R Z1786 u36 36),Z5402,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2632,Z6990,Z2632,Z2632⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3589,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4757 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2102 121),(R Z5671 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7092 u7 7) u71 71),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z675,Z3854,Z675,Z675⟩,⟨(R Z1470 u25 25),(R (R Z4872 u8 8) u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2348,(R Z5869 u56 56),Z2348,Z2348⟩,⟨(R u57 Z2947 57),(R (R Z7201 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z814,Z4168,Z814,Z814⟩,⟨(R u91 Z1585 91),Z5127,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u40 Z2455 40),Z6873,(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨Z3192,Z7340,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,Z7699,(R u1 Z41 1)⟩,⟨Z1029,(R Z4580 u36 36),Z1029,Z1029⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5457 u86 86),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7027,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3639,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1251 u86 86),(R Z4790 u8 8),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R (R Z2169 u74 74) u108 108),Z5737,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2806,(R (R Z7131 u7 7) u71 71),Z2806,Z2806⟩⟩,⟨⟨Z711,Z3882,Z711,Z711⟩,⟨Z1503,(R Z4902 u8 8),Z1503,Z1503⟩,⟨Z2374,(R (R Z6738 u7 7) u71 71),Z2374,Z2374⟩,⟨(R u121 Z2980 121),(R (R Z7234 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z830,(R Z4276 u36 36),Z830,Z830⟩,⟨Z1628,Z5175,Z1628,Z1628⟩,⟨(R u121 Z2529 121),(R (R Z6899 u7 7) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3208,Z7425,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,Z7762,(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4652,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1898 101),(R (R Z5495 u56 56) u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2689,(R (R (R (R Z7050 u7 7) u10 10) u71 71) u74 74),Z2689,Z2689⟩⟩,⟨⟨Z560,Z3746,Z560,Z560⟩,⟨(R u91 Z1379 91),(R Z4819 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2229 44),(R Z5771 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2853,(R (R Z7162 u7 7) u71 71),Z2853,Z2853⟩⟩,⟨⟨Z754,(R Z4016 u8 8),Z754,Z754⟩,⟨Z1519,Z5021,Z1519,Z1519⟩,⟨Z2414,(R (R Z6759 u10 10) u74 74),Z2414,Z2414⟩,⟨(R u57 Z3106 57),(R (R Z7254 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z911,(R Z4348 u86 86),Z911,Z911⟩,⟨Z1650,(R Z5204 u56 56),Z1650,Z1650⟩,⟨Z2573,Z6918,Z2573,Z2573⟩,⟨Z3247,Z7503,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z185,Z3531,Z7836,Z185⟩,⟨Z1157,(R Z4712 u56 56),Z1157,Z1157⟩,⟨(R u37 Z1970 37),Z5596,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),(R (R Z7071 u7 7) u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z639,Z3795,Z639,Z639⟩,⟨(R u27 Z1403 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),Z5799,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2906 u104 104),(R (R Z7179 u10 10) u74 74),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z789,Z4092,Z789,Z789⟩,⟨(R Z1550 u86 86),(R Z5088 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u44 Z2436 44),Z6824,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3166,(R (R Z7286 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨(R u27 Z954 27),Z4444,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5323 u56 56) u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2591,Z6950,Z2591,Z2591⟩,⟨Z3276,Z7536,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,Z7675,(R u65 Z23 65)⟩,⟨Z1013,(R Z4540 u56 56),Z1013,Z1013⟩,⟨Z1808,(R Z5413 u56 56),Z1808,Z1808⟩,⟨(R Z2644 u123 123),Z6998,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3599,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1233,(R Z4761 u8 8),Z1233,Z1233⟩,⟨Z2117,Z5691,Z2117,Z2117⟩,⟨Z2781,(R (R Z7109 u7 7) u71 71),Z2781,Z2781⟩⟩,⟨⟨Z685,Z3861,Z685,Z685⟩,⟨Z1477,(R Z4880 u8 8),Z1477,Z1477⟩,⟨(R Z2354 u38 38),(R (R Z6714 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2951 57),(R (R Z7206 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z818,Z4188,Z818,Z818⟩,⟨(R u91 Z1592 91),Z5136,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2477,(R (R (R (R Z6884 u7 7) u10 10) u71 71) u74 74),Z2477,Z2477⟩,⟨Z3196,Z7358,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,Z7721,(R u65 Z64 65)⟩,⟨Z1033,Z4596,Z1033,Z1033⟩,⟨(R u37 Z1879 37),(R Z5463 u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2677,Z7032,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z518 27),Z3645,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1329 u25 25),(R Z4797 u8 8),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2207,Z5750,Z2207,Z2207⟩,⟨(R Z2829 u56 56),(R (R Z7135 u7 7) u71 71),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z719 u74 74),Z3891,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1507,Z4945,Z1507,Z1507⟩,⟨Z2379,(R (R Z6744 u7 7) u71 71),Z2379,Z2379⟩,⟨Z3052,(R (R Z7238 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4300 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1632,Z5180,Z1632,Z1632⟩,⟨Z2548,(R (R Z6903 u10 10) u74 74),Z2548,Z2548⟩,⟨Z3214,Z7435,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z7782,Z141⟩,⟨Z1107,(R Z4660 u56 56),Z1107,Z1107⟩,⟨(R u101 Z1936 101),(R Z5506 u86 86),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2693,(R (R Z7056 u7 7) u71 71),Z2693,Z2693⟩⟩,⟨⟨(R u44 Z585 44),Z3754,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1388 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2236 44),(R Z5778 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2857,(R (R Z7166 u7 7) u71 71),Z2857,Z2857⟩⟩,⟨⟨Z766,(R Z4032 u8 8),Z766,Z766⟩,⟨Z1529,Z5029,Z1529,Z1529⟩,⟨Z2418,(R (R Z6763 u10 10) u74 74),Z2418,Z2418⟩,⟨(R u121 Z3132 121),(R (R Z7260 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z924,(R Z4368 u86 86),Z924,Z924⟩,⟨Z1654,(R Z5221 u86 86),Z1654,Z1654⟩,⟨Z2579,Z6927,Z2579,Z2579⟩,⟨(R Z3258 u123 123),Z7510,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨Z189,Z3546,Z7846,Z189⟩,⟨(R u85 Z1176 85),Z4728,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1998 101),(R Z5610 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2738 101),(R (R Z7077 u7 7) u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z647,Z3811,Z647,Z647⟩,⟨(R u91 Z1423 91),(R (R Z4859 u8 8) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),Z5820,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z2911 u104 104),(R (R Z7185 u10 10) u74 74),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z801 u8 8),Z4112,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),(R (R Z5092 u36 36) u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 (R u40 Z2440 40) 44),Z6829,(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,⟨Z3174,(R (R Z7290 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z971 91),Z4464,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5363 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2597,Z6956,Z2597,Z2597⟩,⟨(R Z3285 u56 56),Z7555,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,Z7643,(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4488,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1758,(R Z5375 u36 36),Z1758,Z1758⟩,⟨(R Z2618 u59 59),Z6978,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3568,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1189 85),(R Z4744 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R Z5648 u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2753,(R (R Z7083 u7 7) u71 71),Z2753,Z2753⟩⟩,⟨⟨(R Z666 u69 69),Z3823,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,(R Z5849 u56 56),Z2325,Z2325⟩,⟨(R u121 Z2932 121),(R (R Z7191 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z807,Z4140,Z807,Z807⟩,⟨(R u27 Z1565 27),Z5108,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 (R u40 Z2446 40) 44),Z6842,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,⟨Z3181,Z7303,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3310,Z7683,(R u65 Z32 65)⟩,⟨Z1019,(R Z4560 u36 36),Z1019,Z1019⟩,⟨Z1815,(R Z5432 u86 86),Z1815,Z1815⟩,⟨Z2651,Z7007,Z2651,Z2651⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3617,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1244,(R Z4767 u8 8),Z1244,Z1244⟩,⟨Z2148,(R Z5714 u36 36),Z2148,Z2148⟩,⟨Z2796,(R (R Z7116 u7 7) u71 71),Z2796,Z2796⟩⟩,⟨⟨(R Z697 u10 10),Z3873,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u85 Z1488 85),(R Z4888 u8 8),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2362,Z6729,Z2362,Z2362⟩,⟨(R u121 Z2973 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z823,Z4228,Z823,Z823⟩,⟨Z1615,(R Z5154 u36 36),Z1615,Z1615⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6890 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3201,Z7391,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,Z3372,Z7754,Z88⟩,⟨Z1038,Z4620,Z1038,Z1038⟩,⟨(R u101 Z1889 101),(R Z5481 u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2682,(R (R (R (R Z7041 u7 7) u10 10) u71 71) u74 74),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z546 91),Z3691,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R (R Z4803 u8 8) u36 36) u86 86),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z5758 u36 36),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2840,(R (R Z7142 u7 7) u71 71),Z2840,Z2840⟩⟩,⟨⟨Z724,(R (R Z3992 u8 8) u86 86),Z724,Z724⟩,⟨Z1512,Z4995,Z1512,Z1512⟩,⟨Z2389,(R (R Z6749 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3096,(R (R Z7245 u10 10) u74 74),Z3096,Z3096⟩⟩,⟨⟨Z898,(R Z4324 u86 86),Z898,Z898⟩,⟨Z1643,(R Z5188 u56 56),Z1643,Z1643⟩,⟨Z2559,(R (R Z6911 u10 10) u74 74),Z2559,Z2559⟩,⟨(R Z3234 u59 59),Z7474,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z172,Z3491,Z7787,Z172⟩,⟨Z1112,(R Z4680 u56 56),Z1112,Z1112⟩,⟨(R u101 Z1941 101),(R Z5550 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2698,(R (R Z7063 u7 7) u71 71),Z2698,Z2698⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3776,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1396 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z5785 u36 36) u56 56),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2890,(R (R Z7171 u7 7) u71 71),Z2890,Z2890⟩⟩,⟨⟨(R Z775 u71 71),(R Z4044 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1538,(R Z5073 u86 86),Z1538,Z1538⟩,⟨Z2429,Z6794,Z2429,Z2429⟩,⟨(R u121 Z3143 121),(R (R Z7278 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4408 u56 56),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5276 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,Z6940,Z2584,Z2584⟩,⟨Z3264,Z7520,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3298,Z7650,(R u1 Z9 1)⟩,⟨Z999,Z4512,Z999,Z999⟩,⟨Z1762,(R Z5399 u56 56),Z1762,Z1762⟩,⟨Z2626,Z6986,Z2626,Z2626⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3574,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1203,(R Z4754 u8 8),Z1203,Z1203⟩,⟨(R u121 Z2093 121),Z5661,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2771,(R (R Z7089 u7 7) u71 71),Z2771,Z2771⟩⟩,⟨⟨Z671,Z3835,Z671,Z671⟩,⟨Z1447,(R Z4868 u8 8),Z1447,Z1447⟩,⟨Z2341,(R Z5853 u56 56),Z2341,Z2341⟩,⟨(R u121 Z2942 121),(R (R Z7198 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z811,Z4156,Z811,Z811⟩,⟨(R u27 Z1572 27),Z5121,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2451,Z6855,Z2451,Z2451⟩,⟨Z3186,Z7333,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3314,Z7694,(R u1 Z36 1)⟩,⟨Z1026,(R (R Z4573 u36 36) u56 56),Z1026,Z1026⟩,⟨Z1854,(R Z5443 u86 86),Z1854,Z1854⟩,⟨(R (R Z2670 u36 36) u56 56),Z7024,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z405 u104 104),Z3633,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1248 u86 86),(R Z4782 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5734 u56 56),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2803 u86 86),(R (R Z7124 u7 7) u71 71),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z705,Z3879,Z705,Z705⟩,⟨Z1500,(R (R Z4899 u8 8) u56 56),Z1500,Z1500⟩,⟨Z2368,(R (R Z6734 u7 7) u71 71),Z2368,Z2368⟩,⟨(R u121 Z2977 121),(R (R Z7229 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z827,(R Z4256 u86 86),Z827,Z827⟩,⟨Z1624,Z5165,Z1624,Z1624⟩,⟨(R u121 Z2519 121),(R (R Z6896 u7 7) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3205,Z7406,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,Z7758,(R u1 Z103 1)⟩,⟨(R u85 Z1079 85),Z4640,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1894 101),(R (R Z5490 u56 56) u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2686,(R (R (R (R Z7047 u7 7) u10 10) u71 71) u74 74),Z2686,Z2686⟩⟩,⟨⟨(R u91 Z555 91),Z3727,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z4810 u8 8) u86 86),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u44 Z2224 44),(R Z5765 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2849,(R (R Z7159 u7 7) u71 71),Z2849,Z2849⟩⟩,⟨⟨Z747,(R (R Z4009 u8 8) u36 36),Z747,Z747⟩,⟨Z1516,(R Z5018 u36 36),Z1516,Z1516⟩,⟨Z2404,(R (R Z6754 u10 10) u74 74),Z2404,Z2404⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7251 u10 10) u74 74),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z906,(R Z4336 u86 86),Z906,Z906⟩,⟨Z1647,Z5192,Z1647,Z1647⟩,⟨Z2568,(R (R Z6915 u10 10) u74 74),Z2568,Z2568⟩,⟨Z3240,Z7482,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z181,Z3512,Z7793,Z181⟩,⟨(R Z1117 u21 21),(R Z4696 u56 56),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5591,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨(R u37 Z2708 37),(R (R Z7067 u7 7) u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3789,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1400 27),(R Z4847 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2284 37),Z5790,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2898,(R (R Z7176 u10 10) u74 74),Z2898,Z2898⟩⟩,⟨⟨Z780,Z4080,Z780,Z780⟩,⟨(R Z1547 u86 86),Z5083,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2433,Z6804,Z2433,Z2433⟩,⟨Z3155,(R (R Z7282 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z936,Z4428,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5301,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2588,Z6947,Z2588,Z2588⟩,⟨Z3270,Z7529,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3302,Z7658,(R u65 Z19 65)⟩,⟨Z1008,Z4528,Z1008,Z1008⟩,⟨(R Z1787 u36 36),(R Z5404 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2639,Z6995,Z2639,Z2639⟩⟩,⟨⟨(R Z295 u69 69),Z3593,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4758 u8 8) u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),Z5674,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2778 u38 38),(R (R Z7093 u7 7) u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z679,Z3858,Z679,Z679⟩,⟨(R (R Z1472 u21 21) u25 25),(R Z4873 u8 8),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R Z2350 u38 38),(R Z5870 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z7203 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z815,(R Z4176 u56 56),Z815,Z815⟩,⟨(R u91 Z1586 91),(R Z5128 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2464,Z6874,Z2464,Z2464⟩,⟨Z3193,Z7343,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,Z7701,(R u1 Z42 1)⟩,⟨Z1030,(R Z4584 u36 36),Z1030,Z1030⟩,⟨(R Z1867 u104 104),(R (R Z5460 u56 56) u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2674,Z7029,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z450 65),Z3641,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1252,(R Z4792 u8 8),Z1252,Z1252⟩,⟨Z2170,(R Z5747 u56 56),Z2170,Z2170⟩,⟨Z2817,(R (R Z7132 u7 7) u71 71),Z2817,Z2817⟩⟩,⟨⟨Z712,Z3884,Z712,Z712⟩,⟨Z1504,(R Z4903 u8 8),Z1504,Z1504⟩,⟨Z2376,(R (R Z6739 u7 7) u71 71),Z2376,Z2376⟩,⟨(R u121 Z2981 121),(R (R Z7235 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4280,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1629,Z5176,Z1629,Z1629⟩,⟨Z2537,(R (R Z6900 u7 7) u71 71),Z2537,Z2537⟩,⟨Z3209,Z7428,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3441,Z7764,(R u65 Z129 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4656,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1899 101),(R (R Z5499 u56 56) u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2690,(R (R (R (R Z7051 u7 7) u10 10) u71 71) u74 74),Z2690,Z2690⟩⟩,⟨⟨Z565,Z3747,Z565,Z565⟩,⟨(R u91 Z1380 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2230 44),(R Z5772 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2854,(R (R Z7163 u7 7) u71 71),Z2854,Z2854⟩⟩,⟨⟨Z757,(R Z4020 u8 8),Z757,Z757⟩,⟨Z1520,Z5022,Z1520,Z1520⟩,⟨Z2415,(R (R Z6760 u10 10) u74 74),Z2415,Z2415⟩,⟨(R u57 Z3110 57),(R (R Z7255 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z913,(R Z4352 u86 86),Z913,Z913⟩,⟨Z1651,(R Z5214 u86 86),Z1651,Z1651⟩,⟨Z2574,Z6921,Z2574,Z2574⟩,⟨Z3251,Z7506,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z186,Z3539,Z7837,Z186⟩,⟨(R Z1173 u7 7),(R Z4716 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1972 37),Z5601,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2732 101),(R (R Z7072 u7 7) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z640,Z3799,Z640,Z640⟩,⟨(R u27 Z1404 27),(R Z4856 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),(R Z5803 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2908 u104 104),(R (R Z7182 u10 10) u74 74),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z793,Z4096,Z793,Z793⟩,⟨(R Z1551 u86 86),(R Z5089 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u40 Z2437 40),Z6825,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3167,(R (R Z7287 u10 10) u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u91 Z964 91),Z4448,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,(R Z5348 u56 56),Z1712,Z1712⟩,⟨Z2592,Z6953,Z2592,Z2592⟩,⟨Z3277,Z7537,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3306,Z7678,(R u65 Z25 65)⟩,⟨Z1014,Z4544,Z1014,Z1014⟩,⟨Z1811,(R Z5414 u56 56),Z1811,Z1811⟩,⟨(R Z2645 u123 123),Z6999,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z390,Z3613,Z390,Z390⟩,⟨Z1234,(R Z4762 u8 8),Z1234,Z1234⟩,⟨(R u44 Z2118 44),Z5696,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2784,(R (R Z7112 u7 7) u71 71),Z2784,Z2784⟩⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,⟨(R u85 Z1481 85),(R Z4883 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2355 u38 38),Z6717,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2952 57),(R (R Z7209 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z819,Z4204,Z819,Z819⟩,⟨(R u91 Z1596 91),(R Z5138 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6885 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3197,Z7361,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z7728,(R u65 Z65 65)⟩,⟨Z1034,Z4600,Z1034,Z1034⟩,⟨(R u37 Z1880 37),(R (R Z5466 u36 36) u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2678,Z7033,Z2678,Z2678⟩⟩,⟨⟨(R u27 Z522 27),Z3661,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z4798 u8 8),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2209,Z5751,Z2209,Z2209⟩,⟨(R Z2830 u56 56),(R (R Z7136 u7 7) u71 71),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z720 u74 74),(R Z3976 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1508,(R Z4959 u86 86),Z1508,Z1508⟩,⟨Z2380,(R (R Z6745 u7 7) u71 71),Z2380,Z2380⟩,⟨(R u44 Z3066 44),(R (R Z7239 u10 10) u74 74),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4304,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1635,Z5181,Z1635,Z1635⟩,⟨Z2553,(R (R Z6905 u10 10) u74 74),Z2553,Z2553⟩,⟨Z3219,Z7438,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3465,Z7783,(R (R Z163 u8 8) u36 36)⟩,⟨Z1108,Z4664,Z1108,Z1108⟩,⟨(R u101 Z1937 101),(R Z5507 u86 86),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2694,(R (R Z7057 u7 7) u71 71),Z2694,Z2694⟩⟩,⟨⟨(R Z586 u10 10),Z3756,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1390 91),(R Z4831 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2239 44),(R (R Z5779 u36 36) u56 56),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2858,(R (R Z7167 u7 7) u71 71),Z2858,Z2858⟩⟩,⟨⟨(R Z771 u71 71),(R (R Z4033 u8 8) u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1530,Z5033,Z1530,Z1530⟩,⟨Z2420,Z6774,Z2420,Z2420⟩,⟨(R u121 Z3136 121),(R (R Z7261 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z925,Z4380,Z925,Z925⟩,⟨Z1655,Z5241,Z1655,Z1655⟩,⟨Z2580,Z6928,Z2580,Z2580⟩,⟨(R Z3259 u123 123),Z7512,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨Z190,Z3550,Z7848,Z190⟩,⟨(R u85 Z1178 85),Z4732,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z5613 u36 36) u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u101 Z2740 101),(R (R Z7078 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z650,Z3813,Z650,Z650⟩,⟨(R u91 Z1424 91),(R (R Z4860 u8 8) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R Z5839 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2915 57),(R (R Z7186 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4116,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1558 27),(R (R Z5098 u56 56) u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2441 44),Z6830,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3175,(R (R Z7291 u10 10) u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u91 Z973 91),Z4468,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z5366,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2600,Z6957,Z2600,Z2600⟩,⟨(R Z3288 u56 56),Z7559,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3294,Z7646,(R u1 Z6 1)⟩,⟨Z985,(R Z4500 u56 56),Z985,Z985⟩,⟨Z1759,(R (R Z5378 u36 36) u56 56),Z1759,Z1759⟩,⟨(R Z2619 u59 59),Z6979,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3569,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u71 71),(R (R Z4747 u8 8) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R Z5649 u56 56),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56)⟩,⟨Z2758,(R (R Z7084 u7 7) u71 71),Z2758,Z2758⟩⟩,⟨⟨(R Z668 u69 69),Z3824,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,Z5850,Z2329,Z2329⟩,⟨(R u121 Z2933 121),(R (R Z7192 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z808,Z4144,Z808,Z808⟩,⟨(R u27 Z1566 27),Z5115,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2448 44),Z6843,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3182,Z7308,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3311,Z7688,(R u65 Z33 65)⟩,⟨Z1021,(R Z4564 u36 36),Z1021,Z1021⟩,⟨Z1817,(R Z5436 u86 86),Z1817,Z1817⟩,⟨Z2656,Z7008,Z2656,Z2656⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3619,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1245,(R Z4775 u8 8),Z1245,Z1245⟩,⟨Z2160,(R Z5715 u36 36),Z2160,Z2160⟩,⟨Z2800,(R (R Z7118 u7 7) u71 71),Z2800,Z2800⟩⟩,⟨⟨Z699,Z3874,Z699,Z699⟩,⟨Z1489,(R (R Z4890 u8 8) u56 56),Z1489,Z1489⟩,⟨Z2365,Z6730,Z2365,Z2365⟩,⟨(R u121 Z2974 121),(R (R Z7214 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z824,(R Z4240 u56 56),Z824,Z824⟩,⟨Z1620,(R Z5155 u36 36),Z1620,Z1620⟩,⟨(R u57 Z2490 57),(R (R Z6891 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3202,Z7399,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,Z7755,(R u1 Z90 1)⟩,⟨Z1039,Z4624,Z1039,Z1039⟩,⟨(R u101 Z1890 101),(R (R Z5484 u56 56) u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2683,(R (R (R (R Z7042 u7 7) u10 10) u71 71) u74 74),Z2683,Z2683⟩⟩,⟨⟨(R u91 Z548 91),Z3692,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1355 u89 89),(R (R Z4804 u8 8) u86 86),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z5760 u36 36),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2841,(R (R Z7143 u7 7) u71 71),Z2841,Z2841⟩⟩,⟨⟨Z725,(R Z3996 u8 8),Z725,Z725⟩,⟨Z1513,(R Z5013 u36 36),Z1513,Z1513⟩,⟨Z2392,(R (R Z6750 u10 10) u74 74),Z2392,Z2392⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7246 u10 10) u74 74),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z901,(R Z4327 u86 86),Z901,Z901⟩,⟨Z1644,(R Z5189 u56 56),Z1644,Z1644⟩,⟨Z2560,(R (R Z6912 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3235,Z7475,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z173,Z3495,Z7789,Z173⟩,⟨Z1113,Z4684,Z1113,Z1113⟩,⟨(R Z1957 u104 104),(R Z5568 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2699,(R (R Z7064 u7 7) u71 71),Z2699,Z2699⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3780,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1397 27),(R Z4840 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2276,(R Z5787 u36 36),Z2276,Z2276⟩,⟨Z2892,(R (R Z7172 u7 7) u71 71),Z2892,Z2892⟩⟩,⟨⟨(R Z776 u71 71),(R Z4048 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1539,(R Z5078 u36 36),Z1539,Z1539⟩,⟨Z2430,Z6795,Z2430,Z2430⟩,⟨(R u121 Z3144 121),(R (R Z7279 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z933,Z4412,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5282,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2585,Z6941,Z2585,Z2585⟩,⟨Z3265,Z7522,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3299,Z7654,(R u1 Z10 1)⟩,⟨Z1001,(R Z4516 u36 36),Z1001,Z1001⟩,⟨Z1763,Z5400,Z1763,Z1763⟩,⟨Z2627,Z6988,Z2627,Z2627⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3575,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,(R Z4755 u8 8),Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R Z5665 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7090 u7 7) u71 71),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z673,Z3837,Z673,Z673⟩,⟨Z1450,(R Z4869 u8 8),Z1450,Z1450⟩,⟨Z2342,(R Z5857 u56 56),Z2342,Z2342⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7199 u10 10) u74 74),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z812,Z4160,Z812,Z812⟩,⟨(R u91 Z1580 91),(R Z5123 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 (R u40 Z2452 40) 44),Z6869,(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,⟨Z3187,Z7338,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3315,Z7695,(R u1 Z38 1)⟩,⟨Z1027,(R (R Z4575 u36 36) u56 56),Z1027,Z1027⟩,⟨Z1860,(R (R Z5450 u56 56) u86 86),Z1860,Z1860⟩,⟨(R Z2671 u36 36),Z7025,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,⟨(R Z1249 u86 86),(R Z4788 u8 8),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R (R Z2167 u74 74) u108 108),Z5735,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R Z2804 u86 86),(R (R Z7126 u7 7) u71 71),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z706,Z3880,Z706,Z706⟩,⟨Z1501,(R (R Z4900 u8 8) u56 56),Z1501,Z1501⟩,⟨Z2369,(R (R Z6736 u7 7) u71 71),Z2369,Z2369⟩,⟨(R u121 Z2978 121),(R (R Z7232 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z828,Z4264,Z828,Z828⟩,⟨Z1626,Z5172,Z1626,Z1626⟩,⟨(R u121 Z2523 121),(R (R Z6897 u7 7) u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3206,Z7409,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,Z7759,(R u65 Z116 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4644,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1895 101),(R Z5492 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2687,(R (R (R (R Z7048 u7 7) u10 10) u71 71) u74 74),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z557 91),Z3743,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1363 27),(R (R Z4811 u8 8) u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2226 44),(R Z5767 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2850,(R (R Z7160 u7 7) u71 71),Z2850,Z2850⟩⟩,⟨⟨Z751,(R (R Z4011 u8 8) u36 36),Z751,Z751⟩,⟨Z1517,(R Z5019 u36 36),Z1517,Z1517⟩,⟨Z2411,(R (R Z6755 u10 10) u74 74),Z2411,Z2411⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7252 u10 10) u74 74),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z907,(R Z4340 u86 86),Z907,Z907⟩,⟨Z1648,Z5199,Z1648,Z1648⟩,⟨Z2570,(R (R Z6916 u10 10) u74 74),Z2570,Z2570⟩,⟨Z3245,Z7501,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z182,Z3515,Z7833,Z182⟩,⟨Z1148,Z4700,Z1148,Z1148⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5592,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨(R u37 Z2714 37),(R (R Z7068 u7 7) u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,⟨(R u27 Z1401 27),(R (R Z4849 u8 8) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),Z5793,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2900,(R (R Z7177 u10 10) u74 74),Z2900,Z2900⟩⟩,⟨⟨Z783,(R Z4084 u36 36),Z783,Z783⟩,⟨(R Z1548 u86 86),(R Z5084 u56 56),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2434,Z6819,Z2434,Z2434⟩,⟨Z3158,(R (R Z7283 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u27 Z941 27),(R Z4432 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5317 u36 36) u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2589,Z6948,Z2589,Z2589⟩,⟨Z3271,Z7530,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,Z7673,(R u65 Z21 65)⟩,⟨Z1009,Z4532,Z1009,Z1009⟩,⟨(R Z1788 u36 36),(R Z5408 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2641 u123 123),Z6996,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3595,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4759 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),Z5677,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7094 u7 7) u71 71),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z680,Z3859,Z680,Z680⟩,⟨(R u85 Z1475 85),(R Z4874 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2351 u38 38),(R Z5871 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2949 57),(R (R Z7204 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z816,Z4180,Z816,Z816⟩,⟨(R u91 Z1590 91),Z5132,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,Z6877,Z2465,Z2465⟩,⟨Z3194,Z7347,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,Z7703,(R u1 Z45 1)⟩,⟨Z1031,(R Z4588 u36 36),Z1031,Z1031⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5461 u86 86),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2675,Z7030,Z2675,Z2675⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3642,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1253 u86 86),(R (R Z4795 u8 8) u56 56),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u44 Z2175 44),(R Z5748 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2824,(R (R Z7133 u7 7) u71 71),Z2824,Z2824⟩⟩,⟨⟨Z713,Z3886,Z713,Z713⟩,⟨Z1505,(R Z4906 u86 86),Z1505,Z1505⟩,⟨Z2377,(R (R Z6742 u7 7) u71 71),Z2377,Z2377⟩,⟨(R u121 Z2982 121),(R (R Z7236 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4288,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1630,Z5177,Z1630,Z1630⟩,⟨Z2541,(R (R Z6901 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3210,Z7429,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3443,Z7765,(R u65 Z130 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4657 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R (R Z5503 u56 56) u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2691,(R (R (R (R Z7052 u7 7) u10 10) u71 71) u74 74),Z2691,Z2691⟩⟩,⟨⟨(R u44 Z574 44),Z3749,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1381 91),(R Z4826 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2233 44),(R Z5773 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2855,(R (R Z7164 u7 7) u71 71),Z2855,Z2855⟩⟩,⟨⟨Z760,(R Z4024 u8 8),Z760,Z760⟩,⟨Z1523,Z5023,Z1523,Z1523⟩,⟨Z2416,(R (R Z6761 u10 10) u74 74),Z2416,Z2416⟩,⟨(R u57 Z3112 57),(R (R Z7256 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z918,(R (R Z4356 u56 56) u86 86),Z918,Z918⟩,⟨Z1652,(R Z5215 u86 86),Z1652,Z1652⟩,⟨Z2577,Z6922,Z2577,Z2577⟩,⟨Z3252,Z7507,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z187,Z3540,Z7840,Z187⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z4720 u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u101 Z1995 101),(R Z5604 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2734 101),(R (R Z7073 u7 7) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z642,Z3805,Z642,Z642⟩,⟨(R u91 Z1421 91),(R Z4857 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),(R Z5813 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2909 u104 104),(R (R Z7183 u10 10) u74 74),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z796,Z4100,Z796,Z796⟩,⟨(R Z1552 u86 86),(R Z5090 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2438,Z6826,Z2438,Z2438⟩,⟨Z3172,(R (R Z7288 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z967 91),(R Z4456 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5354,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2593,Z6954,Z2593,Z2593⟩,⟨Z3280,Z7552,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3307,Z7679,(R u65 Z26 65)⟩,⟨Z1015,Z4548,Z1015,Z1015⟩,⟨Z1812,Z5415,Z1812,Z1812⟩,⟨(R Z2646 u123 123),Z7000,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z391,Z3614,Z391,Z391⟩,⟨Z1235,(R (R Z4764 u8 8) u56 56),Z1235,Z1235⟩,⟨Z2122,(R Z5703 u56 56),Z2122,Z2122⟩,⟨Z2790,(R (R Z7113 u7 7) u71 71),Z2790,Z2790⟩⟩,⟨⟨Z687,Z3864,Z687,Z687⟩,⟨(R u85 Z1482 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2358,Z6719,Z2358,Z2358⟩,⟨(R u57 Z2953 57),(R (R Z7210 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z820,Z4212,Z820,Z820⟩,⟨(R u91 Z1597 91),(R Z5144 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6886 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3198,Z7383,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z7736,(R u65 Z67 65)⟩,⟨Z1035,(R Z4608 u56 56),Z1035,Z1035⟩,⟨(R u37 Z1881 37),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2679,(R (R (R (R Z7037 u7 7) u10 10) u71 71) u74 74),Z2679,Z2679⟩⟩,⟨⟨(R u27 Z531 27),Z3663,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4800 u8 8) u86 86),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2211,Z5752,Z2211,Z2211⟩,⟨Z2834,(R (R Z7139 u7 7) u71 71),Z2834,Z2834⟩⟩,⟨⟨Z721,(R Z3980 u8 8),Z721,Z721⟩,⟨Z1509,(R Z4981 u36 36),Z1509,Z1509⟩,⟨Z2381,(R (R Z6746 u7 7) u71 71),Z2381,Z2381⟩,⟨(R u44 Z3069 44),(R (R Z7242 u10 10) u74 74),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z883,Z4308,Z883,Z883⟩,⟨Z1640,(R Z5183 u56 56),Z1640,Z1640⟩,⟨Z2554,(R (R Z6906 u10 10) u74 74),Z2554,Z2554⟩,⟨Z3220,Z7442,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3470,Z7784,(R (R Z164 u8 8) u36 36)⟩,⟨Z1109,Z4668,Z1109,Z1109⟩,⟨(R u101 Z1938 101),(R Z5508 u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2695,(R (R Z7058 u7 7) u71 71),Z2695,Z2695⟩⟩,⟨⟨Z596,Z3763,Z596,Z596⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4834 u8 8) u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u44 Z2242 44),(R Z5782 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2886,(R (R Z7168 u7 7) u71 71),Z2886,Z2886⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4035 u8 8) u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1532,(R Z5038 u56 56),Z1532,Z1532⟩,⟨Z2421,Z6778,Z2421,Z2421⟩,⟨(R u121 Z3137 121),(R (R Z7262 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z929,(R Z4384 u36 36),Z929,Z929⟩,⟨Z1656,Z5252,Z1656,Z1656⟩,⟨Z2581,Z6931,Z2581,Z2581⟩,⟨(R Z3260 u123 123),Z7513,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z191,Z3563,Z191,Z191⟩,⟨Z1181,(R Z4735 u8 8),Z1181,Z1181⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R Z5616 u36 36),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7079 u7 7) u71 71),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z654,Z3814,Z654,Z654⟩,⟨(R u91 Z1425 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),(R Z5843 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2923 57),(R (R Z7187 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z804,Z4120,Z804,Z804⟩,⟨(R u27 Z1559 27),(R Z5100 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2442 44),Z6833,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3178,Z7293,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z977 91),Z4472,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1749,Z5370,Z1749,Z1749⟩,⟨Z2604,Z6972,Z2604,Z2604⟩,⟨(R Z3290 u56 56),Z7560,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40189 ok40189)
