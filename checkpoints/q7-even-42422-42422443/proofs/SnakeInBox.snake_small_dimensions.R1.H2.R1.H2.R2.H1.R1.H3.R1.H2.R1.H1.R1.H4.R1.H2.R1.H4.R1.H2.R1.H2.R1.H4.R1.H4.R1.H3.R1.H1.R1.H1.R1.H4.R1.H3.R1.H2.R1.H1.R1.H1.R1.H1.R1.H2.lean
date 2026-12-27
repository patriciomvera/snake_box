import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 123705863905425) (lf 1134992877669023772) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 882803943590625306) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449976939) (lf 6493947546356924235790) (lf 7449976939) (lf 7449976939))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 15906250925) (lf 1080956280014962716) (lf 15906250925) (lf 15906250925)) (node (lf 1679555) (lf 16577495108) (lf 1679555) (lf 1679555)) (node (lf 811091) (lf 1062934181703024666) (lf 811091) (lf 811091))) (node (node (lf 10268893331) (lf 878300893853155356) (lf 10268893331) (lf 10268893331)) (node (lf 7084346957107568115856) (lf 1080969475228434476) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1108003719927611542) (lf 7305550239107557474312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889492573) (lf 107763951239216) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280076) (lf 1116999922454822970) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 720650710592782344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 5682236762817187397644) (lf 15101304993) (lf 15101304993)) (node (lf 3326223) (lf 13288603718) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 125355869667460) (lf 900825488254632000) (lf 125355869667460) (lf 125355869667460)) (node (lf 55531042054213) (lf 891800691847618592) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930565189677) (lf 792711605111881742) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9961593105863866925062) (lf 3416479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11142112670088899641358) (lf 1080962877084827676) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062970472097415308) (lf 1071965574978715718) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566549) (lf 990876589007536154) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954929289) (lf 1026927928028200990) (lf 88520954929289) (lf 88520954929289)) (node (lf 16443187381) (lf 9371846811632964010042) (lf 16443187381) (lf 16443187381)) (node (lf 16711950489) (lf 720650711196762120) (lf 16711950489) (lf 16711950489)) (node (lf 70927023825007) (lf 11812208688) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 10551816850933027127318) (lf 1008916280780783688) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 35738221977645) (lf 9127223304) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676963) (lf 6493974566855176880140) (lf 15906676963) (lf 15906676963)) (node (lf 3473695) (lf 14764998748) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 131956831551590) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 96761050193968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368015970476) (lf 891790796914212878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 97316511015049) (lf 107213927612460) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583343) (lf 9371846795140289593372) (lf 16040583343) (lf 16040583343)) (node (lf 184724396580942) (lf 16576938064) (lf 184724396580942) (lf 184724396580942)) (node (lf 1040503) (lf 7305793446681575456800) (lf 1040503) (lf 1040503))) (node (node (lf 102815008792731) (lf 900827139401121836) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 1144046259633373248) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 891787497708158984) (lf 14832853147) (lf 14832853147)) (node (lf 70926889590881) (lf 15838576700) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1318945) (lf 1026938375871692886) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 891811141905858572) (lf 4362592315) (lf 4362592315)) (node (lf 13208400242012120989734) (lf 8781442889593360089100) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359023))) (node (node (node (lf 9740061028098481635332) (lf 3359079) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416524425) (lf 7822284261949826400280) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 1466428) (lf 13490512069) (lf 13490512069)) (node (lf 9372026984762366017742) (lf 130851414065166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 878294296514854936) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526737) (lf 7379562412976084877352) (lf 97318524526737) (lf 97318524526737)) (node (lf 7852433477) (lf 5239505895649074839560) (lf 7852433477) (lf 7852433477)) (node (lf 8389615675) (lf 87969520812064) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378253) (lf 900827139937992756) (lf 1946378253) (lf 1946378253)) (node (lf 4362543129) (lf 1117024664016584800) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 891787501600555016) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178761) (lf 130855037943876) (lf 3178761) (lf 3178761))) (node (node (lf 88521357631633) (lf 1117019164512288870) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325179) (lf 806241099852414990) (lf 17114325179) (lf 17114325179)) (node (lf 16175112393) (lf 8781541968785162420236) (lf 16175112393) (lf 16175112393)) (lf 3473719)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 864785696119324716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115624206496) (lf 1062947928685772826) (lf 106115624206496) (lf 106115624206496)) (node (lf 8255299691) (lf 6493974567954688507918) (lf 8255299691) (lf 8255299691))) (node (node (lf 1206988891270258698) (lf 3506547) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686285) (lf 6420241642551826022428) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 107764153057348) (lf 1794255) (lf 1794255)) (node (lf 2056439) (lf 8707745992987516633114) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 954870333855924252) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 9150422825756193669166) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101255881) (lf 8707502788712033533960) (lf 15101255881) (lf 15101255881)) (node (lf 114852675792889672658419804) (lf 8117459201921619902512) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682637) (lf 954870336271843392) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001528610971) (lf 98415417982984) (lf 138001528610971) (lf 138001528610971)) (node (lf 6913024035) (lf 7231763265011608305676) (lf 6913024035) (lf 6913024035)) (node (lf 3277077) (lf 14764703824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 2751782947) (lf 1135012668878323776) (lf 2751782947) (lf 2751782947)) (node (lf 11953940559313576148996) (lf 87968916832288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441399517228) (lf 8781442890692871716878) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702695) (lf 7379562406379015110684) (lf 11879702695) (lf 11879702695)) (node (lf 5436465167) (lf 135802974634054) (lf 5436465167) (lf 5436465167)) (node (lf 16980582645) (lf 7305703374689027883040) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780617) (lf 1144021518340046878) (lf 10805780617) (lf 10805780617)) (node (lf 466983) (lf 8265042170506912530496) (lf 466983) (lf 466983)) (node (lf 1117010369560772760) (lf 8117288043145546956808) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 14093884496544902529086) (lf 13153894460) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357615247) (lf 1117002671837872200) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311917) (lf 98415418540040) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 720652911562194956) (lf 16443547845) (lf 16443547845)) (node (lf 3211553) (lf 130857722298476) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9597689991) (lf 3195229) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606218145800) (lf 139654084034686) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489772093634) (lf 98418102501424) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 69826438291503) (lf 8781541969884674048014) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97317584773261) (lf 107215269789760) (lf 97317584773261) (lf 97317584773261)) (node (lf 8781505959783715618958) (lf 9150593952646429409308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 1071977669606621276) (lf 6107619411) (lf 6107619411)) (node (lf 2089207) (lf 8707745996286051516448) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 1116999921515298860) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564839) (lf 9371900862525073948744) (lf 1564839) (lf 1564839)) (node (lf 68725987057755) (lf 1071931485487333384) (lf 68725987057755) (lf 68725987057755)) (node (lf 14167680482238421467200) (lf 108864805060676) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 35736342749209) (lf 1026943873429831776) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 990890333708189708) (lf 4228341807) (lf 4228341807)) (node (lf 16040911015) (lf 9395732492) (lf 16040911015) (lf 16040911015)) (lf 3178801))) (node (node (node (lf 9740205152083657170948) (lf 3506535) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15704899756) (lf 9371846792941266337816) (lf 15704899756) (lf 15704899756)) (node (lf 13490512009) (lf 129750358917180) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762097385646) (lf 1071934785230585870) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3557007385) (lf 878307490654584856) (lf 3557007385) (lf 3557007385)) (node (lf 132503030849705) (lf 9371810772940340330536) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785989) (lf 7231754255613330292744) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 990879887542419488) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 131954483036212) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 9372063005305799114848) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 1071931485487497224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3326217) (lf 1071964472044535876) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910169) (lf 138554572824700) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 1112496869630050318) (lf 1581121) (lf 1581121)) (node (lf 15369576617) (lf 1062926485121794060) (lf 15369576617) (lf 15369576617)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 1306097771362959395) (lf 1026915282704957484) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 565315) (lf 1112485875721568288) (lf 565315) (lf 565315)) (node (lf 1941739) (lf 720654011073822734) (lf 1941739) (lf 1941739))) (node (node (lf 918820095555379332) (lf 3424633) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 990900775847247923) (lf 1925339) (lf 1925339)) (node (lf 2056371) (lf 108861986488346) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 7822284277342989189172) (lf 483379) (lf 483379)) (node (lf 16711868569) (lf 693629113432489992) (lf 16711868569) (lf 16711868569)) (node (lf 139104664527069) (lf 891809491833110576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 1035935129564659776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026797) (lf 882803942382665736) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930162520133) (lf 8707502790911056789516) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473689) (lf 15838576720) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (node (lf 6912598055) (lf 1035937875122503752) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 1062937480237834272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127639725) (lf 9529950222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394321764486) (lf 3539327) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318524477583) (lf 8412580074508629049372) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 1466448) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 8707655924293503942688) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 954870334661230632) (lf 1269787) (lf 1269787)) (node (lf 417831) (lf 9298113881832055013440) (lf 417831) (lf 417831)) (node (lf 6241869907) (lf 720650715760164872) (lf 6241869907) (lf 6241869907)) (node (lf 140204511772862) (lf 990900775847247932) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 87421577519247) (lf 1008922877850550356) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 720652914179440652) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 8781370831999322030092) (lf 16443613413) (lf 16443613413)) (lf 3457315))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 11879653543) (lf 7379400274593406222360) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 16577331248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503584176538449985582) (lf 1062927584633421838) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 792713258540826760) (lf 123158389719136) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416622121) (lf 1135039057962696732) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 15972810803) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259515448) (lf 8117459193125526880288) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 981886983952629915) (lf 954870335063883822) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023575) (lf 9150593976835685220424) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 8707745983091911983112) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227907) (lf 13153992772) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777241) (lf 1135030264486920288) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 9396215820) (lf 8523341871) (lf 8523341871)) (node (lf 16175128805) (lf 107761535320076) (lf 16175128805) (lf 16175128805)) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3244397) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 9371954879332323426328) (lf 1417261) (lf 1417261)) (node (lf 1646729) (lf 107764152664132) (lf 1646729) (lf 1646729)) (node (lf 16175194289) (lf 7231916395095520575514) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182836931263069306884) (lf 1026927927625547800) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 106114751766697) (lf 9298167911833444024360) (lf 106114751766697) (lf 106114751766697)) (node (lf 134705007206597) (lf 76974940848136) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816731) (lf 8781713116566119088160) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241394717) (lf 878307492936286266) (lf 6241394717) (lf 6241394717)) (node (lf 16711622837) (lf 1144052859924365436) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 8781641045777941495816) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 1071965570347958342) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454623) (lf 1144052856904466556) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 9529876494) (lf 70922862567473) (lf 70922862567473)) (node (lf 16711753897) (lf 8781641047976964751372) (lf 16711753897) (lf 16711753897)) (lf 3522875)))) (node (node (node (node (lf 106662426886276) (lf 3408201) (lf 106662426886276) (lf 106662426886276)) (node (lf 12148121733) (lf 1144008873016803372) (lf 12148121733) (lf 12148121733)) (node (lf 1630403) (lf 882793492458659872) (lf 1630403) (lf 1630403)) (node (lf 1925347) (lf 8781370833098833657870) (lf 1925347) (lf 1925347))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 61027123601455) (lf 9297942725255005323292) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758931085) (lf 13289021510) (lf 13758931085) (lf 13758931085)) (node (lf 8121131109) (lf 10335420442) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797321) (lf 878300893987373086) (lf 2214797321) (lf 2214797321)) (node (lf 1532083) (lf 1080987067951611956) (lf 1532083) (lf 1532083)) (node (lf 16711852233) (lf 8707556831907562078216) (lf 16711852233) (lf 16711852233)) (node (lf 139105000063196) (lf 120958090969136) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 18144022454295) (lf 1144021520621748288) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504349) (lf 135798813491208) (lf 33539064504349) (lf 33539064504349)) (node (lf 1603345245797105732) (lf 7231817308207136849932) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3244315) (lf 129750962896976) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 15503515783) (lf 1144024266179592264) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 1071944679626792992) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 107761669537806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724190736521) (lf 107212585435160) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221903) (lf 9371810766343270563868) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 135805658841168) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547829) (lf 990879885126238240) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590831888008332066826) (lf 1116999921246863400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123072213014) (lf 9298167925027583557696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 96766150443016) (lf 8255135771) (lf 8255135771)) (node (lf 70927023841345) (lf 655420) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 855771900802187414) (lf 1117009268907638868) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 95509714830349899919622172) (lf 98415686418444) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 61029808136231) (lf 792710505600253964) (lf 61029808136231) (lf 61029808136231)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (node (lf 1515689) (lf 1080956279746527256) (lf 1515689) (lf 1515689)) (node (lf 44535120453641) (lf 108863664209980) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 8707854072781503954958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 136352529252472) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430828) (lf 9372080982320913285148) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 51132995625029) (lf 2023552) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039993) (lf 891800695740088352) (lf 2039993) (lf 2039993))) (node (node (lf 2214830107) (lf 1116999921649516590) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 1144046260170244168) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 8117459179931387346952) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3547567) (lf 8707854102468317904964) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652056) (lf 1117018065000661092) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 98415686975500) (lf 12953575583) (lf 12953575583)) (node (lf 16175128777) (lf 891789697402585100) (lf 16175128777) (lf 16175128777)) (lf 3522869))) (node (node (node (lf 7379454317793767399558) (lf 3162479) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723149) (lf 1080950782456741916) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 1112510067393658948) (lf 647179) (lf 647179)) (node (lf 958563) (lf 882790193923850266) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 1237015) (lf 1237015)) (node (lf 106114751733905) (lf 9372062974519473537064) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104419007622332438) (lf 5682236760618164142088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072701) (lf 891809487940714544) (lf 2072701) (lf 2072701))) (node (node (lf 4093878285) (lf 1008913531397734458) (lf 4093878285) (lf 4093878285)) (node (lf 12416524441) (lf 806221308240166920) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 9127854088) (lf 70925010214945) (lf 70925010214945)) (node (lf 3211535) (lf 8781641079862801956934) (lf 3211535) (lf 3211535))) (node (node (lf 106113677893777) (lf 711654512695427100) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268288241696) (lf 792718200235491354) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117019166727536808) (lf 9396289548) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 900806796556959774) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 98416626106394) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742819) (lf 693632411967373326) (lf 7315742819) (lf 7315742819))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 1417357) (lf 9150341751067296202780) (lf 1417357) (lf 1417357)) (node (lf 1794253) (lf 1062957276212330564) (lf 1794253) (lf 1794253)) (node (lf 111830139851395718072385586) (lf 882790194729222170) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 878304192388087836) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 9298023798844391161900) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255893) (lf 639585919246123016) (lf 15101255893) (lf 15101255893)) (node (lf 70926889492541) (lf 8707746005082144538672) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521223397517) (lf 1135014320964337722) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 806232303356608520) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101296800) (lf 5903597691702104670220) (lf 15101296800) (lf 15101296800)) (node (lf 3178773) (lf 8781713137456840015942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3342667) (lf 106501) (lf 106501)) (node (lf 125356406538372) (lf 1008911879311720512) (lf 125356406538372) (lf 125356406538372)) (node (lf 55531042021381) (lf 891800695136108576) (lf 55531042021381) (lf 55531042021381)) (node (lf 68726792429613) (lf 8117360104038119899150) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593105864873598986) (lf 3441021) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11142328850567662002214) (lf 9297969746852769595420) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695823) (lf 108860241657907) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 129752707727386) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 131954482855966) (lf 10805780631) (lf 10805780631)) (node (lf 134152768102578) (lf 1080987068354265146) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711753881) (lf 7231844327605877866504) (lf 16711753881) (lf 16711753881)) (node (lf 70927023726655) (lf 8781713125362212110384) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 10551816850933027094542) (lf 1026930679290298440) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 35738221977629) (lf 12013600776) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443613413) (lf 720652910220017676) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 8781713149551467921500) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 1333096279248805926) (lf 1117019161089736806) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 98531217821732469624815622) (lf 882803945067020336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298226494919463764140) (lf 8117459183229922230286) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97317584773263) (lf 107214061830190) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040452239) (lf 1080980469271134236) (lf 16040452239) (lf 16040452239)) (node (lf 184724396580936) (lf 14764703795) (lf 184724396580936) (lf 184724396580936)) (node (lf 974951) (lf 882793493264105504) (lf 974951) (lf 974951))) (node (node (lf 120407194837147) (lf 954870334929666092) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 9298276011418640646208) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 990866690986704904) (lf 14698569883) (lf 14698569883)) (node (lf 70926889590849) (lf 15972810812) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18144022470681) (lf 131955758227542) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 1112497969007476748) (lf 4362592303) (lf 4362592303)) (node (lf 16040911075) (lf 882782497342455820) (lf 16040911075) (lf 16040911075)) (lf 3408175))) (node (node (node (lf 9740205143286557491204) (lf 3408231) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550791341) (lf 8265006119719660945432) (lf 12550791341) (lf 12550791341)) (node (lf 110514274869385) (lf 974908) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372026984762366017710) (lf 9530507278) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161240211) (lf 878296495538143256) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 8265006128515753967656) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262509879364) (lf 5903588682303826657288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523833435) (lf 120957017227296) (lf 8523833435) (lf 8523833435))) (node (node (lf 4093878299) (lf 954870335466537012) (lf 4093878299) (lf 4093878299)) (node (lf 8120705081) (lf 1135039062526099552) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 990866690986868744) (lf 139103053717661) (lf 139103053717661)) (node (lf 3211529) (lf 13154385988) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910173) (lf 1135033563021803622) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226783) (lf 78069352521742) (lf 12819226783) (lf 12819226783)) (node (lf 16175112361) (lf 891789700623810572) (lf 16175112361) (lf 16175112361)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773784) (lf 900814493138354220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 869299194036617376) (lf 1071955127940530202) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040960235) (lf 720654009731645454) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906250925) (lf 7084324429206577840156) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 107760730431556) (lf 1925327) (lf 1925327)) (node (lf 2023635) (lf 8781532969282489057306) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827363070096) (lf 9371846805035894243374) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711950551) (lf 8781289765007005958152) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672658288700) (lf 108863462883376) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87971467575436) (lf 963877535526600768) (lf 87971467575436) (lf 87971467575436)) (node (lf 16845856923) (lf 74774777135112) (lf 16845856923) (lf 16845856923)) (node (lf 15504023779) (lf 7305550241306580729868) (lf 15504023779) (lf 15504023779)) (node (lf 3326229) (lf 1062970465587003472) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122437) (lf 3260753) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 1144019868133081152) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 10737836064) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 882783596854083598) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819243183) (lf 7822284264148849655836) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 120958292295760) (lf 7449731143) (lf 7449731143)) (node (lf 16712114405) (lf 792721500716531744) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 878300894658461736) (lf 12416458905) (lf 12416458905)) (node (lf 466967) (lf 9150485886046581620800) (lf 466967) (lf 466967)) (node (lf 1117015867253129368) (lf 87970057289736) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140204578824383) (lf 1062957271447273532) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014166282395) (lf 1135017070347386952) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311901) (lf 135798813884424) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 8117288045344570212364) (lf 2007269) (lf 2007269)) (node (lf 3277089) (lf 15838740588) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 1333096279248805896) (lf 1135043455203901560) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 7896134315035445444742) (lf 990888681219186736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13503584176538450182222) (lf 891790800135438350) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 97317584773257) (lf 109964250185800) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450033) (lf 9298167905236374257692) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 120954869743667) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023655) (lf 8781532972581023940640) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 1135014320024813612) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 9371909869724328706120) (lf 1564823) (lf 1564823)) (node (lf 51133398294557) (lf 882780299124572168) (lf 51133398294557) (lf 51133398294557)) (node (lf 14167680481138641207360) (lf 8781541999571487998020) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 53328528793625) (lf 1035951072684589152) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 1112510063635562508) (lf 4228341791) (lf 4228341791)) (node (lf 15503777959) (lf 7305793435686459179020) (lf 15503777959) (lf 15503777959)) (lf 3211569))) (node (node (node (lf 84122371432583) (lf 3539303) (lf 84122371432583) (lf 84122371432583)) (node (lf 128655344124076) (lf 1080980469002698776) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646789) (lf 130849870561340) (lf 1646789) (lf 1646789)) (node (lf 9372022478413690945710) (lf 7231844337501482516506) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704491033) (lf 900827138058944536) (lf 5704491033) (lf 5704491033)) (node (lf 106114751783057) (lf 9371846801737359360040) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804037) (lf 7305541231908302716936) (lf 14832804037) (lf 14832804037)) (node (lf 16980599003) (lf 129753110380576) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 1116999922052169780) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 9372081019704308629600) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 74775381278728) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3178765) (lf 990900775847329862) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954585) (lf 139654084452478) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356260913) (lf 78070694699022) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712081609) (lf 76974404534284) (lf 16712081609) (lf 16712081609)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 12148121769) (lf 131952939237420) (lf 12148121769) (lf 12148121769)) (node (lf 581699) (lf 87964957171744) (lf 581699) (lf 581699)) (node (lf 16040943843) (lf 8117288046444081840142) (lf 16040943843) (lf 16040943843))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189316623) (lf 9371720694350722990108) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053962173398220994) (lf 990900781685899334) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9224480056518695862450) (lf 8781541976481743814682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 1135014318951071772) (lf 2214797335) (lf 2214797335)) (node (lf 417827) (lf 8265006135112823734324) (lf 417827) (lf 417827)) (node (lf 15101239497) (lf 7231817306008113594376) (lf 15101239497) (lf 15101239497)) (node (lf 1139548161054703836) (lf 990888681219424304) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120956816408716) (lf 131954483134528) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738222026781) (lf 891811141637423112) (lf 35738222026781) (lf 35738222026781)) (node (lf 64328745918533) (lf 8781289767206029213708) (lf 64328745918533) (lf 64328745918533)) (node (lf 3490073) (lf 15972810832) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (node (lf 11745435815) (lf 131954818285640) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 1062947929088426016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 1062927584633257998) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837190414786694) (lf 3211649) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131403519221927) (lf 1080969474154692636) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 2023504) (lf 13893165199) (lf 13893165199)) (node (lf 16980549845) (lf 8781442900588476366880) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 1008913530189774888) (lf 32437673631771) (lf 32437673631771)) (node (lf 417815) (lf 9298122889031309770816) (lf 417815) (lf 417815)) (node (lf 8255152219) (lf 7231916385199915925512) (lf 8255152219) (lf 8255152219)) (node (lf 140204243271870) (lf 13288128572) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 105014032031887) (lf 1026937276360065108) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 792710503654096908) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906676933) (lf 720652914783420428) (lf 15906676933) (lf 15906676933)) (lf 3522851))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 8264843990133075312664) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 107764152565820) (lf 1646665) (lf 1646665)) (node (lf 13503584176538181550126) (lf 1071934784022380558) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 792721505079378060) (lf 125357412974692) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 35737416605737) (lf 1144046257217454108) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 15973376110) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583224) (lf 108862389141536) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 981886983818403986) (lf 1008913530592428078) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361316282518) (lf 9298167929425630068808) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 8781532959386884407304) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3252619) (lf 1062957271447371844) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 1144037463741677664) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341855) (lf 16577036300) (lf 8523341855) (lf 8523341855)) (node (lf 16711999717) (lf 8707745985290935238668) (lf 16711999717) (lf 16711999717)) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 3260781) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350157) (lf 1117024659184746520) (lf 33538393350157) (lf 33538393350157)) (node (lf 647235) (lf 990899676335603763) (lf 647235) (lf 647235)) (node (lf 16175177905) (lf 792718202181648410) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182981046451145162756) (lf 131951596077067) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751766673) (lf 9371954888128416448552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364932) (lf 8707493781512778776584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114816699) (lf 1062937481580478496) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537319477261) (lf 900827140340645946) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 9372081032898448162936) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 990866693402886152) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293453) (lf 108860241739846) (lf 3293453) (lf 3293453))) (node (node (lf 88521223381137) (lf 702645114417414168) (lf 88521223381137) (lf 88521223381137)) (node (lf 70922862567457) (lf 12013649934) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117024664420122824) (lf 990868892426141708) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3195197)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 15369412781) (lf 1135002773273673774) (lf 15369412781) (lf 15369412781)) (node (lf 1728707) (lf 882803943993278496) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 720654014295048206) (lf 2056427) (lf 2056427))) (node (node (lf 43432789794823) (lf 3187075) (lf 43432789794823) (lf 43432789794823)) (node (lf 61026184060943) (lf 9371729701549977747484) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906611405) (lf 13288529990) (lf 15906611405) (lf 15906611405)) (node (lf 8121131093) (lf 1071941381092147226) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825475609) (lf 878307491057238046) (lf 3825475609) (lf 3825475609)) (node (lf 1466515) (lf 9298167918430513791028) (lf 1466515) (lf 1466515)) (node (lf 16711852185) (lf 8781343808202534502408) (lf 16711852185) (lf 16711852185)) (node (lf 1139548161054703836) (lf 8707854091473201627184) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18144022454287) (lf 954873085252239432) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 990866690986631176) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676963) (lf 693631313797922828) (lf 15906676963) (lf 15906676963)) (node (lf 3277083) (lf 130850474541136) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583082487942) (lf 131956428898400) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687899719) (lf 1071955128343183392) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368016167116) (lf 8707745986390446866446) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520417992845) (lf 107212853870620) (lf 88520417992845) (lf 88520417992845)) (node (lf 11745419407) (lf 8265042150715703230492) (lf 11745419407) (lf 11745419407)) (node (lf 1513262256791076936) (lf 8590590003) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443416757) (lf 10737909792) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957989897477251082) (lf 1135014319756378152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515699) (lf 9371954901322555981888) (lf 1515699) (lf 1515699)) (node (lf 12765696388745191374874) (lf 8707655911099364409352) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 70927023808609) (lf 14764703804) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 855771900802187406) (lf 1135023667417153620) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 95509714816837451367415836) (lf 882782497342382092) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13208400242012121219142) (lf 8117360102938608271372) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3391845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384585) (lf 7084324427007554584600) (lf 1384585) (lf 1384585)) (node (lf 44535120437257) (lf 135802974158908) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735727) (lf 8781641049076476379150) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221203) (lf 138551552508028) (lf 221203) (lf 221203)) (node (lf 1369129474381430824) (lf 9298023791147809767454) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5704933445) (lf 1071986465699643500) (lf 5704933445) (lf 5704933445)) (node (lf 2056315) (lf 10738073632) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236557) (lf 1135014320159031342) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 9372062992111659581512) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 108860778528776) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3383707) (lf 8781641078763290329156) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225564) (lf 1135032463510175844) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 135799082319884) (lf 17114341567) (lf 17114341567)) (node (lf 16175128745) (lf 8117459182130410602508) (lf 16175128745) (lf 16175128745)) (lf 3359031))) (node (node (node (lf 7379454317793767399556) (lf 3211631) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351139265865973805) (lf 6346436651858344083484) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 876635) (lf 13153894451) (lf 876635) (lf 876635)) (node (lf 958515) (lf 891797393312808986) (lf 958515) (lf 958515))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 9372080988917983051816) (lf 132504104607913) (lf 132504104607913)) (node (lf 1540295949585793046) (lf 5903597689503081414664) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 70926889607277) (lf 11811651632) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6241361933) (lf 1026927929907249210) (lf 6241361933) (lf 6241361933)) (node (lf 9150449853405299277976) (lf 639585917299965960) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1585337444088905760) (lf 8781713103371979554824) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3244303) (lf 990900778263347270) (lf 3244303) (lf 3244303))) (node (node (lf 123705863938193) (lf 774704907478728732) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268288176160) (lf 792718204798894106) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117024664419893416) (lf 8781713105571002810380) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 900812294115098664) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624272048) (lf 990890334647713818) (lf 106115624272048) (lf 106115624272048)) (node (lf 8255283307) (lf 7231817309306648477710) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094170578948) (lf 3391859) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1941677) (lf 9297915703657241051164) (lf 1941677) (lf 1941677)) (node (lf 1925325) (lf 1071964475467087940) (lf 1925325) (lf 1925325)) (node (lf 2056437) (lf 8117450182627737239578) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 878307490923020316) (lf 10268893319) (lf 10268893319)) (node (lf 8855234388183685070992) (lf 9371846803936382615596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711868629) (lf 8117206978352254140424) (lf 16711868629) (lf 16711868629)) (node (lf 70926889361469) (lf 8781532981377116962864) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506840682651) (lf 1144021520219095098) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325083) (lf 806241099449761800) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 6493893502061884063756) (lf 6913040483) (lf 6913040483)) (node (lf 3195157) (lf 1062958372301406278) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 125356406571140) (lf 131954281414720) (lf 125356406571140) (lf 125356406571140)) (node (lf 11953940565910847266882) (lf 87966299349024) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639378441399517284) (lf 96766553096206) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 87420906365063) (lf 3539325) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 7084387479601361141788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 108863664685126) (lf 5436465223) (lf 5436465223)) (node (lf 7852564565) (lf 130852219371546) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893321) (lf 1116999920575774750) (lf 10268893321) (lf 10268893321)) (node (lf 466995) (lf 9298167921729048674362) (lf 466995) (lf 466995)) (node (lf 1008923978503880856) (lf 7305631303900850290696) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 115457138711704186634747966) (lf 891820483057057852) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10551816850382935736334) (lf 1035937878545055816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723839311925) (lf 1062947927477813256) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 7231844329804901122060) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 1062970466929311836) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 1333091880732508168) (lf 136355549151352) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 98531217821735768159698950) (lf 891811144321777712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007367613317292) (lf 108861181181966) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520417976457) (lf 107214464483380) (lf 88520417976457) (lf 88520417976457)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 14765416540) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 8117450185926272122912) (lf 974935) (lf 974935))) (node (node (lf 102814874558611) (lf 1026927928967725100) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466535) (lf 9372062987713613070400) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 9127297032) (lf 16846119067) (lf 16846119067)) (node (lf 70926889394241) (lf 1048636) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 35736342749213) (lf 1117010368419266646) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 98415686582284) (lf 4362592287) (lf 4362592287)) (node (lf 15504007367) (lf 891789696731414540) (lf 15504007367) (lf 15504007367)) (lf 3440943))) (node (node (node (lf 9740205152082650513412) (lf 3424615) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772016813) (lf 9298023787849274884120) (lf 15772016813) (lf 15772016813)) (node (lf 1646791) (lf 2023484) (lf 1646791) (lf 1646791)) (node (lf 8855513644349823500462) (lf 8781713106670514438158) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 945853788618670227) (lf 878300893584719896) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106114751783081) (lf 1080969474959999016) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 6493884492663606050824) (lf 14832804051) (lf 14832804051)) (node (lf 8255135803) (lf 8707854082677108604960) (lf 8255135803) (lf 8255135803))) (node (node (lf 6241361947) (lf 1008913530995081268) (lf 6241361947) (lf 6241361947)) (node (lf 3825541145) (lf 1144046261780856928) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 9127460872) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3227913) (lf 8781713136357328388164) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954589) (lf 1144040762276560998) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325167) (lf 98415820636174) (lf 17114325167) (lf 17114325167)) (node (lf 16711983305) (lf 990868890010124300) (lf 16711983305) (lf 16711983305)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 954857688666898476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115221553312) (lf 84670985691162) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906726115) (lf 7231844330904412749838) (lf 15906726115) (lf 15906726115))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 7379472334386467536924) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 108863664291910) (lf 1794243) (lf 1794243)) (node (lf 2056419) (lf 882790197950447642) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 1026927927893983260) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 1080987067548958766) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 639585922467348488) (lf 15101255833) (lf 15101255833)) (node (lf 114852565098911132447113276) (lf 8707755012281399296048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990879889489084556) (lf 1008913531800387648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 135798813327368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1053968771944571074) (lf 8117206980551277395980) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 3375385) (lf 1071977664975962192) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 6912548903) (lf 954873081829687368) (lf 6912548903) (lf 6912548903)) (node (lf 125908377247941) (lf 12013797408) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399468076) (lf 891790796243042318) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702671) (lf 7896071240443822080028) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 135804450734160) (lf 5302181903) (lf 5302181903)) (node (lf 16712114389) (lf 8117360113933724549152) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393353) (lf 878307491728326696) (lf 12416393353) (lf 12416393353)) (node (lf 974905) (lf 9298059838636526469184) (lf 974905) (lf 974905)) (node (lf 1117015867118911640) (lf 8707583853505326350344) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140204511772910) (lf 1071964470836232252) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 88521357582479) (lf 1144024269602144328) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 806222408020246540) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876165) (lf 87970325725196) (lf 1876165) (lf 1876165)) (node (lf 3326241) (lf 15972958318) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 6346382606463792283672) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 11811577904) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538450182190) (lf 990869989521752078) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6493974569610265067656) (lf 116557896908867) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 26941189365801) (lf 9371954881531346681884) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 135804451029084) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 882793496485330976) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 878307492130979886) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 8486511190180933402696) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 8117450172732132589576) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 891820486949388356) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 131956429316192) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341883) (lf 9395658764) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 882782498147827724) (lf 131407143297191) (lf 131407143297191)) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 15704998060) (lf 1080987066072563736) (lf 15704998060) (lf 15704998060)) (node (lf 13490495625) (lf 891820490371940420) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 720660608143589402) (lf 16175194349) (lf 16175194349))) (node (node (lf 5704687641) (lf 954870333587488792) (lf 5704687641) (lf 5704687641)) (node (lf 132504104607919) (lf 1080987067146305576) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 630578719991365640) (lf 16443482325) (lf 16443482325)) (node (lf 16980598971) (lf 130852622024736) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830093) (lf 1135014320561684532) (lf 2214830093) (lf 2214830093)) (node (lf 12416622761) (lf 1135043461646352504) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 120955406614536) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195149) (lf 13288210502) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910161) (lf 1135043458626453624) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356162593) (lf 98415820800014) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712081577) (lf 120955675049996) (lf 16712081577) (lf 16712081577)) (lf 3473723)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 11611218053) (lf 1116987275252531244) (lf 11611218053) (lf 11611218053)) (node (lf 680003) (lf 98417028595744) (lf 680003) (lf 680003)) (node (lf 16846282987) (lf 87970459942926) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828892453732493) (lf 3473785) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026184060967) (lf 1080959578549895196) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832738501) (lf 1112510067527876678) (lf 14832738501) (lf 14832738501)) (node (lf 2007157) (lf 891797397205205018) (lf 2007157) (lf 2007157))) (node (node (lf 1677910025) (lf 1144021518205829148) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 1080969475765305396) (lf 417811) (lf 417811)) (node (lf 16711950549) (lf 8117261021547782684680) (lf 16711950549) (lf 16711950549)) (node (lf 139105000128748) (lf 11811815472) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 120957017759884) (lf 1116999922857476160) (lf 120957017759884) (lf 120957017759884)) (node (lf 68723839311931) (lf 1112497968739041288) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382426180) (lf 639588121490604044) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162395) (lf 1048656) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 1117002668415320136) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 1062937480976498720) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823917) (lf 1071934784022216718) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837191354318991) (lf 3309953) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015240155279) (lf 9150449837458353291292) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714383) (lf 135805524607056) (lf 16040714383) (lf 16040714383)) (node (lf 16980549813) (lf 882793492458733600) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437539397651) (lf 1026927928699289640) (lf 32437539397651) (lf 32437539397651)) (node (lf 319511) (lf 1080987068756918336) (lf 319511) (lf 319511)) (node (lf 6241869851) (lf 7305703361494888349704) (lf 6241869851) (lf 6241869851)) (node (lf 70927023841401) (lf 1062958370958917692) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 7010483411371519295630) (lf 1035944475614822484) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919687724) (lf 806241099718197260) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1892455) (lf 7231916387398939181068) (lf 1892455) (lf 1892455)) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 11879653513) (lf 1080949682676662296) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453701) (lf 107760126033980) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090799) (lf 78073916162062) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 792721505079378056) (lf 126456924602470) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11215908654132681343016) (lf 9298275991627431346204) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8043744303020015894674) (lf 1048627) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756623416) (lf 8707755003485306273824) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 981886983952621714) (lf 1026927929101942830) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 9371954905720602493000) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 882780302345797640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326211) (lf 107760730112068) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293657) (lf 1035953271707844708) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 1062947927746248716) (lf 12953575611) (lf 12953575611)) (node (lf 15504023721) (lf 8781532961585907662860) (lf 15504023721) (lf 15504023721)) (lf 3473717))) (node (node (node (lf 7379454313395251101828) (lf 3309933) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477755949) (lf 9372080980121890029592) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 990899682174271556) (lf 745551) (lf 745551)) (node (lf 132507124990128) (lf 96767358402586) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182981059645553131524) (lf 131951596429336) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 132504104607917) (lf 1135039058768003112) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 8781280757807751200776) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 1071944680835235872) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521677) (lf 954870335869190202) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 16576380979) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 129751499767816) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 120959567364166) (lf 3326221) (lf 3326221))) (node (node (lf 106113677893785) (lf 711652313672171544) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 1062947927880466446) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664420122792) (lf 129751768203276) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3277117)))) (node (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 98967590600836) (lf 131953476108340) (lf 98967590600836) (lf 98967590600836)) (node (lf 1859779) (lf 882793495881351200) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 7231916388498450808846) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 7084360458003596869660) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 16577511494) (lf 14832738445) (lf 14832738445)) (node (lf 8121131061) (lf 84670985928730) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410057) (lf 954870333990141982) (lf 3825410057) (lf 3825410057)) (node (lf 1482805) (lf 8265006138411358617658) (lf 1482805) (lf 1482805)) (node (lf 16711950537) (lf 693629117995892744) (lf 16711950537) (lf 16711950537)) (node (lf 139104597410012) (lf 129754184122416) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 18144022421519) (lf 963880284506996808) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 990890333439754248) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789637) (lf 8117261023746805940236) (lf 15369789637) (lf 15369789637)) (node (lf 3490077) (lf 129757136912476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 1117015862554853472) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 1071944680231256096) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007368016167084) (lf 8781532962685419290638) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97316511015053) (lf 107212988088350) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040452263) (lf 1080973872201269276) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076936) (lf 12013535312) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023543) (lf 1062937480237908000) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957988797898440714) (lf 1144021519011135528) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564857) (lf 1117024661869101120) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 8781442887394336833544) (lf 14832853203) (lf 14832853203)) (node (lf 70927023808577) (lf 1062970465587003452) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 855771900802154638) (lf 1144030866671910996) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 95509714830349899516968988) (lf 882803942651101196) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13208400242012121219110) (lf 96766418878476) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522857))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 12416589993) (lf 7084360455804573614104) (lf 12416589993) (lf 12416589993)) (node (lf 1477220814650114056) (lf 120952453562419) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507191861423) (lf 990869991937769486) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 679955) (lf 139651064135806) (lf 679955) (lf 679955)) (node (lf 1369129474381414440) (lf 9371846796239801221150) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 64327672045637) (lf 130853897240686) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523849851) (lf 1062937480238071840) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537319477275) (lf 878304193998700596) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 9372081006510169096264) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 8707754990291166740488) (lf 139103322218709) (lf 139103322218709)) (node (lf 3424519) (lf 990899678751719492) (lf 3424519) (lf 3424519))) (node (node (lf 10625756967207516225560) (lf 1144039662764933220) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325103) (lf 806232303759261710) (lf 12819325103) (lf 12819325103)) (node (lf 16711999657) (lf 108861046964236) (lf 16711999657) (lf 16711999657)) (lf 3408183))) (node (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 1450157) (lf 7084306414808068325404) (lf 1450157) (lf 1450157)) (node (lf 12175328519692063621130) (lf 13154803780) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007735) (lf 990876586591354906) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 1144021517937393688) (lf 5838675991) (lf 5838675991)) (node (lf 132503030800529) (lf 7379562415175108132908) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430134471) (lf 639585917903945736) (lf 14430134471) (lf 14430134471)) (node (lf 68727732019261) (lf 7305793455477668479024) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6241624093) (lf 1035935129162006586) (lf 6241624093) (lf 6241624093)) (node (lf 1531963) (lf 806222407751811080) (lf 1531963) (lf 1531963)) (node (lf 1585337444088807456) (lf 1062924287440945160) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3260687) (lf 129755660517446) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454621) (lf 864776900026302492) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268019740704) (lf 84666422288410) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664285675688) (lf 1062926486464200716) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3408193))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 7084274890716363292816) (lf 1134999474738790440) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115624272032) (lf 12013748250) (lf 106115624272032) (lf 106115624272032)) (node (lf 7449960547) (lf 8117261024846317568014) (lf 7449960547) (lf 7449960547))) (node (node (lf 1206988890263601156) (lf 3473779) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906218125) (lf 9371702679952213475356) (lf 15906218125) (lf 15906218125)) (node (lf 1695939) (lf 107760730013747) (lf 1695939) (lf 1695939)) (node (lf 2007219) (lf 107762474844186) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 900827138327379996) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 1080987067414741036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150809) (lf 78074452492296) (lf 14430150809) (lf 14430150809)) (node (lf 68726792364093) (lf 891809488611885104) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 900827140743299136) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845889723) (lf 74770817638408) (lf 16845889723) (lf 16845889723)) (node (lf 6778806307) (lf 639588116927201292) (lf 6778806307) (lf 6778806307)) (node (lf 3227925) (lf 1071965571556163654) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3211601) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 1116998270368809024) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 98417028759584) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639370194860933164) (lf 8707655914397899292686) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 96216999387271) (lf 3359103) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 108860242059334) (lf 7449747535) (lf 7449747535)) (node (lf 7852564533) (lf 7231916398394055458848) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715631349897) (lf 1135014319085289502) (lf 101715631349897) (lf 101715631349897)) (node (lf 516153) (lf 7822320312737077985344) (lf 516153) (lf 516153)) (node (lf 1117015867253227672) (lf 720650712538939400) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 14093889002893577470014) (lf 990899676335603772) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 88521357615255) (lf 131954818703432) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221912093) (lf 1071955126732570632) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941733) (lf 7305631306099873546252) (lf 1941733) (lf 1941733)) (node (lf 3178785) (lf 1071977666184069212) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79187223900077411688054791) (lf 3178845) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1333096278779019272) (lf 138554572406908) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 127008023060679) (lf 96762392371248) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 8707754993589701623822) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 107214867136570) (lf 97316510998665) (lf 97316510998665)) (node (lf 131404458745999) (lf 1080987066340999196) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 1112518865097424988) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 107762877497376) (lf 2040055) (lf 2040055))) (node (node (lf 120409073885339) (lf 131954482970668) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466519) (lf 9372081002112122585152) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 1062924286098374664) (lf 1810525) (lf 1810525)) (node (lf 70926620958785) (lf 8117459212916736180292) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53328528793629) (lf 1135024766928781398) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523358271) (lf 135799081926668) (lf 8523358271) (lf 8523358271)) (node (lf 16040911047) (lf 990868890009960460) (lf 16040911047) (lf 16040911047)) (lf 3457327))) (node (node (node (lf 9740205152083657170950) (lf 3457383) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12483674284) (lf 9371810764144247308312) (lf 12483674284) (lf 12483674284)) (node (lf 13490512009) (lf 129749620326451) (lf 13490512009) (lf 13490512009)) (node (lf 9372026984762365821102) (lf 1062927585975828494) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704458259) (lf 878304192119652376) (lf 5704458259) (lf 5704458259)) (node (lf 97318524493969) (lf 9298023796645367906344) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 630578718649188360) (lf 14295916741) (lf 14295916741)) (node (lf 17114833147) (lf 8781641058972081029152) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 1026927929504596020) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 9298276029010826690656) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 1062924286098538504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260681) (lf 1062957272789778500) (lf 3260681) (lf 3260681))) (node (node (lf 88521357598865) (lf 136355549569144) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 882803942785318926) (lf 17114325151) (lf 17114325151)) (node (lf 16711983273) (lf 9395896332) (lf 16711983273) (lf 16711983273)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 1008900884195442732) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1597507) (lf 792721503333777440) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 7305631307199385174030) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907479523460) (lf 3408249) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 8264916049926136627228) (lf 15906218125) (lf 15906218125)) (node (lf 1925315) (lf 135802974240838) (lf 1925315) (lf 1925315)) (node (lf 2056403) (lf 8117459189826991996954) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 131954482839580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 8264979113515059462196) (lf 434227) (lf 434227)) (node (lf 14430052505) (lf 6493947543058389352456) (lf 14430052505) (lf 14430052505)) (node (lf 139105067180253) (lf 8781541988576371720240) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120957017759898) (lf 1026927930309902400) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738222026805) (lf 882780298319126536) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 120954869743696) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155205) (lf 3342673) (lf 1155205) (lf 1155205)) (node (lf 6912532515) (lf 1008916277358231624) (lf 6912532515) (lf 6912532515)) (node (lf 8412670172896167502018) (lf 16577200160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104396091627) (lf 990869989521588238) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206245908614) (lf 3473791) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040468655) (lf 8265006121918684200988) (lf 16040468655) (lf 16040468655)) (node (lf 7449731087) (lf 655411) (lf 7449731087) (lf 7449731087)) (node (lf 16712114357) (lf 96767761055776) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635278472) (lf 900827139132686376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516147) (lf 9371846814931498893376) (lf 516147) (lf 516147)) (node (lf 1794139) (lf 8781370829800298774536) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678910) (lf 107760730013756) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282383) (lf 963886881576763476) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 720652909616037900) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079493) (lf 8707583855704349605900) (lf 134706081079493) (lf 134706081079493)) (node (lf 3391779) (lf 1071986462277091436) (lf 3391779) (lf 3391779)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 1384615) (lf 7084252369413516525592) (lf 1384615) (lf 1384615)) (node (lf 8486466154191170060422) (lf 12013928496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503516619794991923246) (lf 9530114062) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 720655664502898824) (lf 116561319952468) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737416622125) (lf 1117024659453181980) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 15839158380) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 891800692518862880) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 900827139535339566) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023591) (lf 1080987069293789256) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 107761266884616) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 990899676335702084) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 1117015865977405536) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 12013633548) (lf 4228243487) (lf 4228243487)) (node (lf 9076870067985174806694) (lf 8117450174931155845132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326257))) (node (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 15704998062) (lf 9298167903037351002136) (lf 15704998062) (lf 15704998062)) (node (lf 13490495625) (lf 1112497972765573188) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107185) (lf 87971265249306) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704687645) (lf 1008913529116033048) (lf 5704687645) (lf 5704687645)) (node (lf 132503030849681) (lf 9150593959243499175976) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 8117197971152999383048) (lf 16443416773) (lf 16443416773)) (node (lf 17114816747) (lf 10738466848) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093911069) (lf 1144021519816441908) (lf 4093911069) (lf 4093911069)) (node (lf 12416622745) (lf 1144050660901109880) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 8707854069482969071624) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3244301) (lf 1062958370958999622) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954577) (lf 1144050657881211000) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221944865) (lf 990869989521514510) (lf 35738221944865) (lf 35738221944865)) (node (lf 16174882985) (lf 8707854071681992327180) (lf 16174882985) (lf 16174882985)) (lf 3506491)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 15369412777) (lf 1135001673762045996) (lf 15369412777) (lf 15369412777)) (node (lf 1614019) (lf 135800423940128) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 8707583856803861233678) (lf 1958123) (lf 1958123))) (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34637904994319) (lf 9150368772665060474908) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 13288128563) (lf 15906480325) (lf 15906480325)) (node (lf 8389599349) (lf 990876586591518746) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143619768329) (lf 878296495940796446) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 9371846808334429126708) (lf 1482931) (lf 1482931)) (node (lf 15101239449) (lf 84671522357256) (lf 15101239449) (lf 15101239449)) (node (lf 139105000128732) (lf 1062946276331094064) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 98415418146824) (lf 33539064504365) (lf 33539064504365)) (node (lf 1603345246266892386) (lf 693631312455745548) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3195163) (lf 1071986461069115472) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 1135017066924834888) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 1112518861070893088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091565) (lf 8117450176030667472910) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837191354310790) (lf 109964249595915) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458762415) (lf 9298023790048298139676) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855776862350) (lf 130853897093200) (lf 130855776862350) (lf 130855776862350)) (node (lf 16443547861) (lf 891800691847692320) (lf 16443547861) (lf 16443547861))) (node (node (lf 85231410240267290920763402) (lf 131954482937896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 974887) (lf 9150593972437638709312) (lf 974887) (lf 974887)) (node (lf 6107586587) (lf 8117360100739585015816) (lf 6107586587) (lf 6107586587)) (node (lf 70927023841377) (lf 1071965570347876412) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 720663361889681550) (lf 131955624009812) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 95509714830349899919687708) (lf 76969840893964) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 61029808365639) (lf 7305703363693911605260) (lf 61029808365639) (lf 61029808365639)) (lf 3408169))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 1450153) (lf 9297861658262689251352) (lf 1450153) (lf 1450153)) (node (lf 40136939708425) (lf 108856349261875) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735783) (lf 120955809267726) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 792721505079361672) (lf 16107724944) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369121227842879528) (lf 9372062967922403770396) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 1048695) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 8781541979780278698016) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 131954482987054) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 9371972920119112007752) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 891787498379329544) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3514795) (lf 120959433146436) (lf 3514795) (lf 3514795))) (node (node (lf 10625612834976808796184) (lf 131956697751652) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 1071955127001006092) (lf 12953575599) (lf 12953575599)) (node (lf 16712081639) (lf 882782501369053196) (lf 16712081639) (lf 16712081639)) (lf 3506485))) (node (node (node (lf 7379454317793297612932) (lf 3342701) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 7084261378811794538524) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 990899678147739716) (lf 876623) (lf 876623)) (node (lf 1007733) (lf 8707655920994969059354) (lf 1007733) (lf 1007733))) (node (node (lf 10182981059645553180676) (lf 131954482806808) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 132503030833297) (lf 9298275998224501112872) (lf 132503030833297) (lf 132503030833297)) (node (lf 1540295949585891350) (lf 630578723212591112) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9372081034554964132026) (lf 882802288551755824) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384602653) (lf 963877535123947578) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711688377) (lf 12013461564) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 130851011411976) (lf 70925010313249) (lf 70925010313249)) (node (lf 3162383) (lf 8707854103567829532742) (lf 3162383) (lf 3162383))) (node (node (lf 123705863938201) (lf 900803498022076440) (lf 123705863938201) (lf 123705863938201)) (node (lf 96716463925156082222497824) (lf 720660606197432346) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1080990369708572840) (lf 130851279847436) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3309885)))) (node (node (node (node (lf 73733) (lf 3195211) (lf 73733) (lf 73733)) (node (lf 125356406571176) (lf 131953878761530) (lf 125356406571176) (lf 125356406571176)) (node (lf 1613893) (lf 1112496870838009888) (lf 1613893) (lf 1613893)) (node (lf 68726792478821) (lf 7305703364793423233038) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961593097067773902854) (lf 3391869) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61027123585039) (lf 7379508363183486566428) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480269) (lf 1062958375723958342) (lf 15906480269) (lf 15906480269)) (node (lf 8389566565) (lf 120956614574106) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428900450345598984) (lf 1008913529518686238) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363716799950966136882) (lf 1080969476167958586) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101141145) (lf 6493974564656153624584) (lf 15101141145) (lf 15101141145)) (node (lf 2089087) (lf 130853695766576) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121423) (lf 1008916274136809483) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860061) (lf 1112510063367127048) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876195) (lf 84671790792716) (lf 1876195) (lf 1876195)) (node (lf 3440927) (lf 130856648556636) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663433) (lf 1144037460319125600) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 87969520574496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855504637150434525356) (lf 882783600880680974) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520417992841) (lf 107213659177000) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819226767) (lf 9298059818845317169180) (lf 12819226767) (lf 12819226767)) (node (lf 184723389923400) (lf 8590909520) (lf 184723389923400) (lf 184723389923400)) (node (lf 991351) (lf 1071944679626866720) (lf 991351) (lf 991351))) (node (node (lf 87421711769747) (lf 878307491996762156) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515687) (lf 1135039060378615872) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 882780298319200264) (lf 16846135515) (lf 16846135515)) (node (lf 70927023611969) (lf 1071977664975962172) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 855771350710796430) (lf 1008923977362178134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1112496869495832588) (lf 1564735) (lf 1564735)) (node (lf 13208400238163494748198) (lf 8707655913298387664908) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391789))) (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653513) (lf 7379508360984463310872) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 491571) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452463) (lf 129751902421006) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 878287699444989976) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 7379535391378320605224) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820741) (lf 130850474614894) (lf 6241820741) (lf 6241820741)) (node (lf 8389615707) (lf 1071944679627030560) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521691) (lf 878307492533633076) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 9150621006130030886998) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 8781541966586139164680) (lf 123709890928797) (lf 123709890928797)) (node (lf 3457287) (lf 129755526299716) (lf 3457287) (lf 3457287))) (node (node (lf 10625756967207516209176) (lf 131956831969382) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 1112477078420455438) (lf 12819325087) (lf 12819325087)) (node (lf 16712081637) (lf 8707754992490189996044) (lf 16712081637) (lf 16712081637)) (lf 3424567))) (node (node (node (lf 122891) (lf 3309935) (lf 122891) (lf 122891)) (node (lf 11879686285) (lf 8264898035527627112476) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 13154312260) (lf 1695949) (lf 1695949)) (node (lf 1007667) (lf 10335256602) (lf 1007667) (lf 1007667))) (node (node (lf 5838725143) (lf 878288799225069596) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607889) (lf 7822284272944942678060) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430036119) (lf 7231763262812585050120) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 8117450194722365145136) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569869) (lf 131954483085370) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104751533025091634) (lf 806229004821676040) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12987084341976316379168) (lf 1071931486695702536) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3293455) (lf 130855172161606) (lf 3293455) (lf 3293455))) (node (node (lf 106113677861009) (lf 131951865495580) (lf 106113677861009) (lf 106113677861009)) (node (lf 96718788228420168508112928) (lf 98416625942554) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1925227) (lf 1071933685718958092) (lf 1925227) (lf 1925227)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p36842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b630b8666a1cb11d487250eb858602d2874c865112622b2873c0bb219e0034058474b8952129c716874b1f0143962ba8adaa1c721cc7f98556a1c3185c24950df8506087286dc0b5016e435602480d69c5b435472382751c59435613890d516623cda86ac27104ea3e0c598c2c30c2e09a23a5c4a91c8a435423b8f7d0c5221bc44e84a30e962ccc5988d409667012405c80b096631f2c25183f105b20a4405a80b91ab52b6e0bb85568e97435423b8f7d0c5221bc44e87cb09461d2c05d80b505220b641f88f328e97435423b8f7d0c5221bc44e88270e963adc2bc84c308a6116c79288b3882e126401890da8e970b2c20484771efa18a4437889d104e435445987cb09460fc416e82d904820a4405b800d002a437c38c8adb21c2130c3a58b3900be299428b850d16622ccc07f904aa1c315e42b98ed0a1bf209c24e90dd0986114c22d90691e9143762bc8ed2a1b716b421950d59efa12a486a90dd1b15435623b8f7d0c5221bc44e87cb0946436c86a90d719d6437601190baa1af012405f80b0a1ab435c02490d5016d436e7be8ddd21b3007485d50d78596035c05a90d585220b641f883f51d6d434e1be90d18c2e09ba581c173011128a6581808d1451431e23b8f7d218e3cca867c49d017643260c48090a18f09d431450c5803a021a85dc477217942be24282bb04d1429e242847f0b8e19c4332509fa13e125486390c5094e12a423f8e57215e3e7a84fd0c5213e129c254847908ea11fc7b18579213a38e47b08ec700aa429c7af849d1ba242ec23f90a103523a1c0cb849d1ba202fc6a7801d2191433606190cb857202ca85dc48504e209dc85d8f00a193021c3b5889b0f2a058483650c7a18a129c25485470ae64274731805508fe42a47d650c5894a43142b98f80a18b12947a484a5092a3dd2861c01d00c9419e0ad909301b6419a3cdc87d0f3543060168076a17f013c231844ca17b42c404350b98e0e42e285dc2b904d142e613c817f216f18a47e48088a16b1204859c31b003142c67e48628a15f015485450ad8166196451950ab824e01ca854c5c708c21132853c2c3016d429608881d500ee08f416e50a38df218a2850c2c30165427e24d8497213b3d8c84dc5731ead1f3642787cca13320bc42684bd08ea1552832c02520c9425e0079095893e025a7f8c49b1fe1424e03e802302da0212848c1ad035e0d4a7d9c22d1f65423e2ba84c2a11b008c0458fc90c4d422e4278874a113126404b5087806610d2817c6c907c240ba842c6ed0e29420e016846d0869420618b836f06451dde031877711361d82411c82308f941fe4038826a0fb12f483dc7750ff220ba83cc3db08091d964458764a0ef1de483ac89d10dd0e061888133070141ce1888380914f22a4453507183fa1022837c1f9081141b606d8138a0d7418c0434807913a201a834c4eb0861419e09c8fcd0ed54196042842720c71dd43fc880ea0c31b0c7d948019002200c45247e791521f9a82fc34b025d41762cd8692a0b703fc26284f88e631b24398834b0a0141660948072a0af139434941bb8d7e0d740dd505587ca199281dc6b12075414e1b983db05f61012825c6bf0d363f143698837a09620da803c2431fbf0ce47ef87b48fb3068419c90070f3d1d663ac87d8a0a31b24373872c90672284419504f9b4e369422a8da8a09b0c5c1b586b506451f6e19c86d30fb6412e454888ca0830d9c35f90408f77220c3dd50498c6e1c62448c8931121411e3588716a08b047c3ab8896a0871b9c38a504184921b4c81fc7bb1106225281ec31706d60c8a81dc6330e2906ee369831f0fa6223a0dbc1b7069606ea81cc89d0f5140de35a8716a06b1d64400503387b6102a818c83d10cf220c43347d391421f4a817c6f30e611d6e3ad87db06711ee644987b890c322a4430478d86723f7c3c6502d8d220d4a3c8c3650492047c3dd88830f211fee3fd83f6a0571b241f287310e661a441598352a05311c4813c12900ed1e4e22a8b928eaf1d5c3c9502586321b243798692a0470f24810c6e106ff0c441bf501f90c222a43da501d915220da80dc6e70e5d40666768ce908aa33aa80bc61104d14056405878990fa1e2238ec541029d1c6638e86850e311036359871a8813103419e8408a02700c4048501187b61cc2807c4a71c9d4036147849f005e024a805c8711013222c40450098692101227dc6c509f53ef60188fbc8f8b0a9419c87c5200f224c3ef444d88321132802c0310932024a801c289012522be45787c791061f1a800c2d71fff1db444e87ca9ffb0abc3324753810e1dbc3a9880908513fee07683bc9ff30dac2034ff78aae3fd63b88ff390fa212a7f8c61109253fbe143863e9fdb137c2ac4feb85363fa2043c07d010d3fa603f80a09fcf0ab40594fe586ea102a7f1c4f70d0620e47f0c8a11109204644d88109fbf22a43ed4fdd84aa01d27edc11903b13f6602180a09faf096c03a4fd587ce3f4e3738fc29fa31dac7e7c89b0eed048609083529f9b226c3ca4fcb8f2e22743bc4fc990ea213c3b94fc787820c441c8837e9f8b131427b4fc38d921cc27e0c3e10de60e327dfc4b5016d3ef624c84329f770f140e683fc9f731b2432f8fb7846e173a7dac357061e0e8418f425184ba09441a94b5f8d861b145af4b0987820f0c5844fb38b0a16f27d8c2150031) (ReplayFast.packedGroup 6 0xce63f183388f671f8419c47b18fbe0ce23d7c7dd067108463d882108ebf1ecc108475d8f5e0842023c75f008d1d3e3ae804680171d3c00547558eaa002a3a8c75100151d363a6800a9fb312b403f8fd8a35300b42195083882e420a80dc6c92035421e20b9086a0231b24808445188321142224c41908911cb6364872c8e5f1b2439744d588361352218c41708611cce364873281cb0c6c0724323862e0c8a7dbc6cb1f6d173e36585ce9f6b1a9c7da444f8832113a225c4190895163620e858c885f105c2174437882e10da21ac417086910ce20b84328a031b34280514f896a453a8d3c285202d2d7e35f8b5e9f7b105c7de51a581860ab40d480b52347122c13451a189ae159a8cfc0c300aa12cc7f3519d84fa09a28cdc8070ec5466613e8220a30310448c051978d6a1c528c0d181084d465620884292327163c8c8c25704411d2e2c0874aa31f12c424951338a7e44ca8c6c02b00311d2e24a874a90ff213c43f518b84fa087a8c4c59d0b521a4a8c3c495082e13ac21b518584fa0ab413382690916186c1c680b4a3070ae433250cb896a432a8c0c0eb00c545fe065847122b50286021807f08261d8c3bc881300c6019404f80a1087e03f41e7822b22dd45f6376826ca2eb012c8ba517b88020adc1845179847a16d42fb5177819212740c4827f0129459603e9164a2d303148b45175809a0d4a8b9c0c92193127486451718c0219428b7d0c300c60d94803516d8b1e18b280fd01f048545ae8058626a2d312740c49167805202428b0c455004a458425f47698ff21da28b2c02322c2457a8b1c1850e394586413876d0109457e22c84bea2bb0a44134515b825201ee12f807980f2003403d5159882e125427580330861455e30b82af04d145563838556a2a700f48614fe186721a0c7f087dca2a309641a9514f80a60b1405941b183620d4a899c53d0d254436899910ca29b11c4039512b84c20d4a736ce6d02e644aa736cda902ce39b23f2c33910061f923cbc89d0f2d452e1418b30a07318641374849a07221222c5c5fd0bf6162c2e751498d521c52834c417092a11bc0169068a28f1d8c3b6c89d0ed9451620d8492a287105c01984329e5f3c9c3808f2ea2830464031513f84de3f0618c8fc09fdb26344cc873b132911ce013847508e6137c2ac84271097212c43e880a8eeb1dd43fc884d1fd944f689e8ded02d6367a89ec16702fe3a7a89dc6f11f8544d638386289fff3ffc16e4af795ee2bc439d8afaa1ff3ffc16c50fd857e0d4a1c6c31907be0e32879c01321c70b0c7df4a2b88ee11d438390e2944f28ac511873b144d439e2bb855699730c641c64cb78f56075a439c3ef05b111e630d8692827704ec2528f39027612b425284791c9d21be14190048feb0fc41dc47cf850609b223cc7f5027612ac25284a30f9e11e443781a91f263a6487e816b1f1121be251813b094a1fd43e780bb21ce12ac23c80b1001a004c88090eb1f1a05ac74d44798fea1f3c09d84ab094a128c23c847708ea21bc0cb81a91f263e4474c90fd22523e24383862921e621b2437c7f50f9e02ec09d84ab094a128c05a82c310dd2196449886490df128c05d80b1016a0a44028805321ce11dc23a8f97196e32e47c682750e0e18a44378873113a21f43e5884b0aae15c415f835321fe04ac10747cf8fea04ec25291350f9e065c0d48e992252379c0b3847908ea0224879876aa16f185c13547cf827612943e790b6a27305e40be8de48f9f05e46f3420d8ff21f3a104c20d041244de1ba8404a16f128c3fa90d70276129489a9129226e33b46b384a321ae11e423b8d6b0e0642da89bc13b094a44d48948de71f2243643818f94a26b1294899c4ab1f2544c62668692a1c7438c31447f5827612943fa8f38910b22143414a2994522ada897c0ed03ad44b61f88ee08f4721543d1512b82ba366a878c291032e436a3fac13b095a129472784a508ee3e547c88edb0e060fc413a862910e621f43fa816f095612947c990f1077144a61388b30a1eb21bc44e90f4a24f3ec40385125a1de209a891c86f113a209a09dc13b1e651e163b18069913a1e12033c0690002019a890c023003e33aa88fc0f50f0f222c3c347958f2a226c402483b912620ea88ec61b0c321a4a88dc049017202ca876c2c321d943f686780bb21f944660248029017201d288bc82f0f5b1fe43d651158c2a184c349511387de076a888c417005a11b4219413b82763df43818f80a21f0b640ed8291032e02da886cf6d2217129c7bf413b82763db2884c37d04d943e601790f8a20f107434951058c2e440e1418268a203060c88080908fe722743f951018906053a87fc3e905b143f600690a0a1f7124413750f789ae1562872c02f21bd431e43e87f4a0db09d41398dde9d231fe43ba413b827638b62548e4490eb11e423a906c8e9713ac2b3413b8e96065c253887503523dfc79990c71d2221b444d879508f211d4878813a96070b0c86848759e6612a42538e2d094611e476990c707de21bc43a889d109e1f2c3b982d9052243946ad8049016602e45818ddca1cb3b4c863887310fa212c8728f7507de12a42538e2d10de22743d48f7d0e96065c86c8ddd093a00bc87b815721f30a0c04b50f78232075a3d5c87d0f5504ee0b1813aa1eb1f2c16c50f391361e5409d90f18586434a877c89d1091)) (q (ReplayFast.packedGroup 6 0x66c9048138a5b31d6c3da8248a5af0e141c5872ea5ab199c2e8866aa5a7169421752d180564b3e039807704aa034a966c05906a54b2e0cd887590ea027a964c0db01e54b1e95d8778a58b010c256819b02b63f4604f8fd101094b0e3008626a583180431252bf806e018a95ed29301094aee3b69092a5731dbc3b29140a56f09a41368233256b0f7416452ad893e4ab2959c029018a0242958c5c70bed4abe24f828f005e025a956c287012d4aae24f80c9051a0252954d06323994a9e04292a58f121dc23ccc7870f314a8e3878693251e49e2950c4f509ae14a2948d2911fb101ee065807aa53f00ac8a6529d84e2088294dc3d708094a6605f84b5229e424486b52978092428625a90a0a19b12d48665295810e4a4e8318428a5231de43b68086a51f183c946c60d0d254a2e22082910b6a1992944c60f0c1a049a943d1330d26183c2495273896a19b430585a724e54a1620b849709254a0e3548716a50315141c58152a4b7104492d527f8dda1c5a93ec23d00c949ee140863ea4ef125c93b51b98c1612c433691b8a4f317142c652778b66450a93ac371064548767e7921d1fb149ce8d79260a4e30a14110526f8a7e150465c526d84e2021a935c1a9016d49a62a18692a35b030c8d682b9229e06bc0d6909104a2100c18452678586469a932c585045a16f4352926390c620842cb5261893618ec92fc711228b1c3c89991450d25497624d85a30b3644cc2b585670e1e415a91ac60b051648d292dc17b09be226a92cc8070eca46028c3c0330b66461a92bc49f0052031492ac2870125494e25a8b32a4a312c4832524f89be03ca926c28504b6488a923c497248d492e30882812429492624b8463248f16cc8d44437886e0db435d8322a48b0fa410752438df218ea920c0330b6610da91fc0b303c202da91ec3e10de61cba82ec5a320b948ee2cb88450fc548e623f848b0c7d1ece43387b2a46f02c40288352a46b19bc31f523399721bb4918c6730c81476e25791daa45f182c336863ea45b0ab48d345af84e200cc2d986110b5e0894110922b86da0c8a093c4e709de1a4a090c127024148a640792279d220212912c45320b1488e01592218b4e088290fc6730b4e18fa90ec291234d486e1ee8cb88b5f125c2d786430d6610da90cc6b30e2d485e4088760a42b125c33985a50c7d484e26f8426a42300bc144808ea41f036c0b28138a41b1bd41c6520b9f9e027a904c79b0efa027a903c5810ad54816380862ca1db1644876461f8c3e1562901d02f0cd548062e38448a3ff201429a87dca3fb10cc21891fb89ce1adc2ce8692a3f33fa43bf87cd05ad47de1488fe8a3eb11b421851f388de01ca8f8c04f003147be0728018a3db1c0431451eb886201cc8f4c5070895442613482911fd21de43cb9109238d3f2e3e7826905220df47f48fcb0279479e8cd8428a3cb036c09c51e388ae109a8f0c12900f1477e01791dea3bb03248ee51df8506023a3f8c37f0fe21c9a809c4992025477613f9004a3b700dc7f551d98196083a8ebc84310c547562598055052202da8e9c291233922c638085588fe31fc445851d18c52473e23d8556a39b137c21551cb90fe193a8e4c17b011100267e68535027a00243ee51c78a6a036c09e51c588de01e28e1c02b04aa01c28e0d15d1fb146fe00e8084a37b185c8ddc4b12373171c33251b7806e027a8dac277218946ce13b915ea36312c422551af8b3e170e2e1858ca35b030c15c84b5016946ae01b8fe8a34b12cc02a90a090032004385518d8966015405b516f8b9208ea8b2c76d22bf008c043510d810e00047f4510b84b601da876c2110f6542b614d8fd8a153001404f508d8c020a6c328506788ca1132832c5c70899416e02a87f8a01f12cc02a80b09f8b00dc3b58fb39f9e3fa245ac04f0832463241ac83509c522a610887e291430ab405b489f803a45ba44ec4b52159226e03e906491270204833488b80fa4232444c4af201d1d4e0128752910f12948b24885894a457a441c27721b106ee34e81ba90fb09f48d248798d8a416a42ec6c31f6516fe36185be8b831b0c2e045bb8d8616ea2dec6c30b79109e208842688571044215442588221092214c41108510e0e188838289ef1b1427b485b8d8a3f1236ac6bf0da91b4635f86d08da71afc36944f98d8a13e2393c6c10e4d1ca636087288e4b1b0439244458826111209bc081026d04f6040813c887b104c21e44438826110a220c413088104e60408138814701fc051431f861e0c7a04ec07f0139027e03f809e887f104c21f408580fa0212044c07d0111022e03e808a90ab200c886484f896a43b2401c4a522151fe625890a88ebf200c3af47f190061fc23dec8030f791e9640187a48f63224c3d8474f91261d3a3aac7f90ea91e2e3fc878a8f031fe43c0447d913a11f2005c89d001514ee42a853a907f215441f483590aa20d240dc85510351e7642a879c8423220c10840479106011a422c88310b9210e45088848fc322843f0475d91421d72418c8a1113d2086450885a8fd322843f447bf91421efa3e0c8a90f81207e42788b48fef213c3fb44cb90fa132a3a8c88b0ea1205644588148fbb226c3ee474d91361d3240ec89b10f11a0e44486828fc7221c341453b908a14ea3f0c8430a75132e41884ca88fb207c23e47df904211f23eec81d08f9) (q (ReplayFast.packedGroup 6 0x517e01e8440a8bb09dc04351a182ae4682a2dc27721752036406908b0c49489e2d3863c909b155c913884ca78f4f1c044514388c2450aa2cc0ff10b54b3602b92cca8af1264218544f8046513aa22d4451dd551561f38154a6c7061c9b1545380da0de4097545185060892a27c085289b12949ff537b806e12a4031876526f5512e44c86d2a30312a401b9181097d512601b92b8a88f116c79c54458af23e429acd35900c5510e01e845700c5510601d875aa87f095c10f503f848640fc369543d85fe1022a1dc76d24d9507e175826896230f640dc8341080d2976a0f8a5d01d62c4283ed07d01092c460748b1094bb2974527518f8832463aa1cc23f0fb52986075940a94bb29740778a60a86f16147f0543582b64b2aa19c0550966112a900c45b1ae92ac6258920095572aa45558421156150c61ba8406a85f0b9c133542d8da62084447542b88be10baa14c00d0445509e25384bea0bf0dd482f8406a84b0bcc2045423833604daa10c4ad2765507e5278a9d01da2aaaa0ec4a90979506e0bc8084a83300bca0bc2830125505624a842ea82712740c48094a8230f9c399540f8d7e0da407d87b0a7e7036c01193f30279503601091e72815040608281010031502e22d802100c550260128086a80f12a47f44777806e1ddc7f45405857a0b041a945c38b3a170aa01c825097d500641284c0a7ff1db49fec827097d4fee9cc8f32a7f3166c89952bd804a4af29fbc10900314fd60158222a7e71e6c3b8808aa7e31b2c364866aa7df00dc04e53ed87c64fae1ef90d090a3229c42853e9895212fa9f3d07f097d4f960138426a7c712fc013939ea62f1a7498b53e1804a41ac21353df894a12fa9eec6cb0d9219829edc03700c94f6602b844ca7af45943e553d5806e4de23a9c4110ea54d0616c813b0f9a4d029e9c2d923963f62223c501088e14b29e8c601094e1f72905c03724161daa9e7c4c30c4e114c2c78434a79b09dc31453cb8052031403953c982f64e8c9e3cff50aa94f169d284552787209c4039212a783141422553bf84860a8c3e0c7c10f6915be02184408ad315a4241856ea617056498553bd82b609dc04453bb8dda4df29dcc02526b54ede039807504664bd29dacff30ab54c3e014930ea16342c404553b3808610fa8f5c02d23d54ec68e380f507361562907c535241d4ebe14393ad8c2209b2425c84b0ab14eae213884b0aa94ea683d84c0a74f007401b91ab013e430c03183cf01f60b34115889ea74b11549a553a3804605ec04253a1807a10fa9cfd07f084d4b2e01280848f0704640ac80db01e61e0c7e78fcd25951f8e3dd87e2a61f127c987539d896a446a322c5df044118f631e84850c891bae02f90408dd31ba43758492a7370b1c0d780b4a73311a40279250a72f115425e5395882e125424953938822116c3a953918c2e46729c7c6e70e254e3634e86d2a71707f4203538980aa12cc059538787ca196c80d53858dda32e41ee91a6a7071ce41e383f8a703195c399537f878a0fe29bec14107194dee41484bea6f312a425f934d1fd14dde305864090271744006844c8f7f1dbc3b68809102610a213dc24304f61efc3db5185806616b48c8487d90fa46129bad34511094dce13e84910a8214fc134826d055632e225dc57309754dc626a928ca6df17fc37c8640a6db1f744368628a6d700bc801486590ca20ec2de868109ed204e01e87631026018c0328441203f0d9480f531f807a4c7a9b4c7bb0fa94d7e121935f0b2d46b633891aca6cf124431f5365830a4d8e2a08566a6c30a447ec535f90421eda8c0c021104e20a43b688070eca46040425141803e45029aec01d26b705d40425359a69212f2095c54102a5048e095812306a54d5e9058760a6ab1b1c2fa528d8c8a18fc374928ca6a7413410f53518ea21dba9a7c60f0c1a13c42748692a69b1e04417534b8aea12f29a4c769105d4d1e01e92b9803a4ae29a2c81510514d0e83d8084a68320b425f533f8c4e3f267e48086a67b41ec043533b8a6a11f299cc4a51e654cde41484baa3973f3c3e447dfa3961f7a99ac19703ad4cce23088b2a663163c37c8642a65f1bb465c532d8b4a11ac7de532b8b1e3ef292ac49f24a94ca61e487c4a64f12141345325900e10a2991c043095a027a990c4ff08954c7e29985310042115c21f806301fa109c214843f088213742c28fe2a63b11c403c524788de491a98dcb3307c6446a98cc29b01454bf601492fc9fd712bc7f5531786ba1b428a6c0b9009200a48a653159016203c3c4876926234c44079531388ca4942988c00500c5484e0139212a3d7012423184b323d54c3e063930d851a024a965c03725954c2e00f803722821d8c3b087971f9e4b2a984c19b236d4c1e275845f08614c1624c90f8a60716b4111530184fe025a97fc03109324bf60639002a5f700c497cc49909d611ac21852f7893618fa895c25322554bd6096812506a54bce238804900e601d4096812504a643f41a981b3015d4bc63c5884ca5df10844c752ed81b2088c18e80f0a5d719d42fe52e9858a0b1c1a952e7832e0df409b50fd857643f2972c02b009203047ee52e38ec61db48df52e18bde18fa96fc5ad210d4b76300864e9117180444552b982da4ae2221c4f7088506c60d981b0a5b712cc20c8ff0a5734ae4042501f845a407c42e52098a6a) (ReplayFast.packedGroup 6 0x1e3c6484751876e1044012807f062a0c4c021874d0ed6506a1dbc3b718821d4401b8831170d1d46012841100fe0c54189874d0ea21dac93648318136010c4184751aa8e317424d80250822553466885a7245d0ede308954718ba026c5fe849b16ea0094208807f062a0c3418982810ce618fc320858f0d62166c3878693076e2e1c01b875126a21dec0ab9474876f026c01283b71063315c3c7c4690f1d0ede208807f062a0c4c021874d100a10a422a8f38813705844189547082201fc18a831126a24b2c3b5876d1f9a209c09b809b1986317c24d8caf23b253541db51d989ae447a1dbd2cb0ed6551c661807f08224d4401b8ba1062a0c447e6813d0a5e04dc0cb87730fee0c3c2b286f907760edc953827307d204448ec8c4ca9b7056c0b38c1290630c54188816125961dac7e68137033630aa3c7c78f106205b40bc8c12906302643c7804f004a020c18a830f25961dbc3c380f102224b423c7d17f00ba070430e9547004a0ccc19283150cfe19ec188830f1062536c62e878f1895536e24d858129b6555e2a081850ad520c60128333064a0c5433f867b06220c3c5fc8bfd0f1f506c0bc82730ee61dbc3fb878707660eec07883f1023e1c24418878ea9b70094188830f0df2555c5fc8bfd283605e413994daaaaf160424d8541030a159c26b911f02f2317aaaac4d707761be42b6511f804a0c54187911f2595554e1fa82d8aaa30f5c164554f84b601e2aa6c07f062a0c4c3a8877b1fd554e61399538a6a30c54189802526a24b2a82ad0550cc153ce01594f2aa97008c0425547804a0c5418793a309be551a954c02525524e8aaa4c5730981551e0bd911fa23e1dba8d0d46723424b2aaa2c4111135550e254841100fe0c54189803708b6008425f8755105d42260189088aa830c54187953f823203c2a9ec463235154ee0199306aa730c44187817307de0eca953c315061e008c9535537807a502aa9ad3c3269554ce252845928bd418e83191c8aa63173c2fb552fa5ea01daa96d4bb20f6533282cc049017e4162a95c1af22553f76016846f1fb954a641393e8aa4f069c1a954038086500c04f5525831e404aa91c8910fd55486014827f018e023aa8fc14f091202c2a8ed3e72425546e1e7822b01f6227aa8cc49b0acd545e3b68085105254563b28a61807a2982a89c16101094bde30892f6aa230154989550f8d5e49d2a86c5412a17124c883c41b220d297e0778a5ea6230a3c3215099817a432a3c5c57508b6008426f811902e242643b4878b2621542623588b2a59305649645507a1de41d42aa847b0c4d5416a5f8fd89ffb185c3388ffcaa07140c224474b8a8206143a552d3807a450222fc49708be4b4a920c49724814d8e016846308614c1e24a9306a41b12749b1414b82964832a80c27104d14ece22b93b2a9ff00c42759456a9fb12a49a54669830e425c38e41e983d250c2331c6690916198aa7dc17b02f2350a9c8c2af272153e635d90808da31a641b386d0a9ef017c12454f58d3a0c7aa79c255044153c61f28732a9df1ce4a76c6dd0e4d482e254920b237d02760af809ca9d71b741e387d1114e1c9aa4dc4af293553a641684c0a9cf0f947e952e3803a00dc9718064a9cb41ec04454e38b1e4af2a70c03f00821ec2a6fc3d9080d537606d80f4a51712b494554db8776431e8638770a9b31aec81e54d7914e1ed2a6ac57109814a9e95380f0a9a7234400c507986ee41e2880c1a903064404048801308fe02c29dbc3e3276d53460b681da846f08dc164437986f20d4aa67c0a323960b62a66c17501114e76161939ca9970b5c1af82d89e573cac1398dd2a993061c04b54c784e605fc044407180e617bc03854c58b9608eaa20c4a9027315cca4340df81be03ec09c403980725102a16d42d0b29530e44786d2a983015400c54bf85224412a5ed20321a1500e7e79402a97715d426054b9891e19aa90bd217228152de01e94b588b245027edc1711fb5459e1f89166a92300f422c9491110952ce08c8066a963185c335549ba9363fa28f0c0cb23c152be0278074a95b0e1413354ab86fa1f3a892d1250aad468e13f91a2a953528425f54a7807e067404f5357a6ae018aa52c3db0e65528e01b9140a9434aec413549f8e7e2caaa4ec00d0441526e3bf887f0ca15266255945ea92f00ac8cc47858f0a03c2a4ac1af04a1524e2548037097e52469a48064a91f1164442934922a55236442948b90521d948a051678e0a0ee23d4c7790eda4e8a3d3c49d030e459a04ec19b03b61ea43d387971f9e028c04e8475000a04e20d3c0e1034e053a7e5c2831f95444e0bb9112a4a30154928424d849a0872a44cff50111521e9d493a2a90b02dc0f780b2a13f12fc84f84c2a907129c7b0536789064d9aa40c02d086951fe3838601216112ee253921320fe12eaa3ec31107961f92a3dc22d28f316142df5477894e1302a3ac41b01c6150c0a78493032e128c04f523b850a09b2304c6010c1248eaa39c8ad0e4d4c9e2d3849f051e48ba945c0431f9e20449458fe8a34702f41569327012600348d180b2a64f0ab4993547184fe127c919c61104d209b41559232a8df0fbc16e546d8a6a057c09c51f5805212648fa546b8042116c2135469a2364c6c9db5467804a109aa32c46b282b13aca0a54638b0a18148eb9060a8c3126c248862f0ad9)))) (q (q (ReplayFast.packedGroup 6 0x44be1f7912eaad30fc438183b4a70b4e145ca9569094a0ccc413880704b600ac024847100ee04b4161956caadf1d6c3da8246aad355a49c284a50666209c403825b005601245ca847100ee04b4ab6c0270852163c11183230dae4baaab5c6750bed55a69c284a50666209c403825b00922e547df916f2ad144be9f2816f225e0ecaab4c25b005601242388077004e10a42c78223062e4fb497a487384ea21caa97c4712a5d4e169c28ddcaacf202441483328293041c0a45565804e10a2a4ac60122d54e16234949526a1475608581b8991f0b645ccc19723a92e569c29565218e2e545cc8457191d2e5622d84551729431e25990c6aacb4e14229956522322f1aab2c6cd0d96114c024844f08aa44645e1524f82be008408c80db249d44d613a9134aabf1c0c31451e582b24792aa3c45b08aa356a9c2d3852abe2f14aa38b9708ae323420c8055005e42caaafc45308b611545d1949522322f02a4ac049083242cc0148bcea70b4e14a4a955f2ac521260ef88490ab54db6300936caac73db422b8d64aac312740c390f8847706c42e4823aa9931274a64555f88a64464a4a8de6847706c4054823aaabb0a0c054910304ce186c9be5555a7a220928a8c24f22a1525622a845b270a356ca4a954788a6446612d9118a92b11546ee9385a70a52546f351ef805e47baa9cc4df0aa953ae1fa8f98a92b12cc2298055267b11342e2844b09fe13f499e54698fd21eba9c2c45b270a33c4a4a8d38a67b015420c8283005e4cf400c90fd04b208842d5869301ca186ca34549588b6114c6ba925100aa12cc225844d1aee129c2da84ff2929536e26085791af152563008283005e4cf414890fd0c9e096443d822120ea163c31382751a894cf602a8419050600bc99e8018a8d30a0c01787cf04b20e2c11085ab0d254e162299350a6ab15e46fc535180aa12cc22584fd09fe4a1c22685cb0056096c45a807701ca04b40d890fd21b54cf68c6826702930f7c0a481b8a50f012405c802928d1310624e8c40a4f7193c934c81d0f91486e0b981da860f012401590b2856b0ad405a83d9060d0c2e10f904d0615447e0078220a18f1b2c366805508a105460d4815085630a2c33985a704ae4d5410f8317056141fe24d863d28c2190a831c17b02f23ae2665c5351a2d1e569098795241d31762538f9e989b129c2528d5e880715cc6bc42b1818648e462682b1056a48dc12ec40304ba0c2a626c0c3016602d418280512929312e2528d5a988f418c9094c3f804a304e99e84be981b34c42b98d2897ef184493d4bf1894e129476b4be38ae63bba5bdc49b250d2dd625593a091470c743d0c11922820014078474f8ce6489a384c5351d3119fe30882ad04d519ee2ab855b08ea108425e454586360c640a943bb8af23e82199c455097d011e1428046813711549ef40478136011c5f843318d724202197c54524d106962c0925c808f169c5bd87a1189a126c012804718be09cc04387730fee06941398311061e1be41dd83b502ce0fc4606430d84da486c134413da70a190a023cb7b0f42011c626849b06220c3c01281850a8204f413980870ee61fdc0bc9555223d04f63d08541008e06a40c2814f001e069c5ba830d234e0894110836d21f9011e3d08b7b004a011c6238f3917c63092023c54716f6026c19983150cfe0cc433d831106260c3c30e8025082201f4626804718be09cc04387730ed61db43fb8fcd0e9a209ca9c8bf729b604f41d983bb08ea0fc438484bf22c2228c22d874e808f2dec6268311061e0094098804704e6021c3b987f72a7205e41d983f1187d011e04d833306620cbc208807d1826424c0b6876f0ee21db49a887870f56209c9c680471e891e865bd87a12a8e009462e8273010e1dcc3fb8311061e05e41d983f119952fbe2138beba0fe130a3d0d547189506963088642808f15e41fa84c303b611540d280470f412f8e1399539218e021a5bdc67329d6026c5f5809b29d62f8c9268b7b08b62fbc2c7817925792fbe04d94eb2a8e4bdc5f7555ba7520212aacc0110439553623f848b0c8555062438018a46f424491b54f58d9a042c1a953558d964d52a77c36b29bd53ae30882ad04d151fe0b692bca8eb20744124bfd804a11545fe93dea8af4ee4a0dd07b2975503639b94eaa7e709e4a3f51fd88d647f2904c15f241100260408008a21b12a488653a5894a4e929d9c45b28194e6e0b093f2a17301f485c4831851620c29c6c01f2a814e2e25693b2a54f009ca0d526d8d321b4a3c1c01f0f0521f6061887ca43f0dac9c5475f8516487a3aec3130ebd0846189821089970c4c3ae4415882a132a8e6c027239906ee18781ba83d30f640f4523b86ba53d2126c02b0499440605d91008c330f1ca77456f895a15ba2e1c6190b85461613e9184a4470d749c651d9896a4e6a8e3c165238d45ae8b58428a35f184491d518f8062515a661c6190b1932be35a908098af184c8d7475197fa12fa04dc2850c22026c24d87510132169c8d3923b245e190c1ee87110f1f0b2419f824f076f0c8c10f409b8ea20edc04d9547004a104403f83150626312c13980870ed61d34021803719221e3c5cd4c418a82463a5fed07f08511d4614083b70ea22ff4aa3841100fe2e6c01b817926a11d4614087509063097c91147518ea220c45fec49b0c22487a418c09b2a8e) (ReplayFast.packedGroup 6 0x2f365e68bd1097e209c403946b10521d944128811004252449d09537253e16e412080fd10821f943918df8a147180401084bf104e201c214859128d61a9426b88290eca41d4412858128be02dc23f8489091615948518268a8bf2f3c5e68bd117a6135c4088411035e06b40d48d9f01024f4429c884310724a7c6ee84b308ca4e24225844d03ce13f42e584470db20d4a94fd3a12a6e03f442d46fd804212fc4138807085251ac4148765104a204432395111bba00f4304d49127421bf422046078c0e1822906c37d04dd2ec630b94bc8afb15f46784b958352458a42bc6b906451e96363852a8d072f4c5e790908afb04fc06c4121a3b2453c090929e827f02fc0248129253d03665ca813f01b21a0c78a857d1db51d9e37c85688afb35942be8f39005e0fbc010811902de1e943b1876700d2201c3d584270852077c26b858f0ae2483474c80db28be03c23d2ccb11966450401a803d17623db22bed3151f11037e909880b1fe61e244028fcd09be059406d85350f2a471c07985550ab2037c1e58701034615f43d28856a95755ec214545f863a51429dac5ff29554db630084ab0fb94cf630084ab08f93f8e26e84d91fc54c5601081192426137c0b89314a02b484c80a924ea4cb1c1c9b6468381b2379a08bc4652ae1036609f8b95022e03648a586831fc3129c78f468381b23abc06c8d39097e1a0c3c58f188d07036469c8021104e20a403488070eca10a42c795908a7714ec3414c398af23c8261bd3b51015308ea888f0c90d300f42528021104e2094414880710221d94a35842928be499403246fdaa6e131407e885d10d220fc27b40d9aaf2036461b86fd00aa00bc20c90b3218e2ec6259846526791bf637e8885284e452c76b46fd8042209c40384290b22164c2c7946b10521d9441687cd20ea04ec8a58bb10c0230e46118c211d6e09d431495750dfa08f4033806505ba0b5c26d811d022a00ec1e18fe09873008441388070852163cac74bb18042209c40384290b22164ca358825102241d461e8c391dae3afc5d894912742517c13a8629098a217437e91d6a1fb0084a484c3781b230dc77293c3098615cc7794c3781b255e4ac68055186e509c9898ef0986f015420c849d005e30cc61b8021104e20a4403876528d610a426b858f050655d487c8093044a006411e955d06da019c8c68323022243f4357810908ca14a2ac6ced52b1a509c8a58ef0ab1b00f401088271052201c3b2842900ca561e2c79576a14709c485140d9aaf2452c06c9587284e423c7cf5589890a440a3c2c27528dd03668a5958d2af25624a1384bf08ee04ec08c80550832127401080d90b1e45ac13a8f4281b300bc141957521f2089400c823d02ae0c7406c878500cd564624e82830232019c11e802f012e087c0ab88a2ab1f55dca484bb1807a2ec2ac6d14b2b12562ea138fa8ab1355e4ac3c021104e201c214858f10521d94889c1192aee019a647cc8f2225560e11f9262aaf355e4ac15585a42620244149426a237020488d55839a5a452c69786011a4209d4a13882720ea18a43818d30aaf335d48a595792b03509c6bb557f84ea1c1cabec6010c5155e60139578aaf7163caba5579904e201c214858f105a1f346a2827528de55de11e9575805e0a0c11051d184ea1c1c0bb91d0a91b163c212546381ce1d32931c58524c616f28a6c885225f00f4a454117822e36f25d8c4a50042209c4128829100e20443b2946b0852517c9d080650d4a08b426294628e171b4433ec8671129045e6d6867d172a1c2c6fb81170966523208bcb950e162ec408b867d052237dca1388290eca20b48a684a70c0221fc32785b520ce44baa46d42710521d9408c95371bb944be09f80d70162065c5ca867d0e1637dca13882f0f5a20a43b281192a6e07746f14bb18e1619f409f80d7172a4e245d88827105220bc3f988070eca1eb4897914d015d44be897914d806a4502897c197271202cc245826904de09c41be92d3225e37125d8c885284e3782385c13f19e119f608b813f01ae2e5433e8ce305861c2a3e8c84310c62172385c02117622ebc25a8647271202cc6d3800d110a1294a488827104a08f411f9075100e2044a35842928be4e84352858f0b222174262822110c6518c13888430c521bec6d9467d8586453201cd38d0f420c7c3e887590072229433e870aa29b04fc06b84b5172a4e2405990db006a2cc48688271027612fc4148765228220bc3d68827100e1fcc1be8197225e339a1a8c861111a1b4a08bc13f19e636fc6d780d7172a0d446fd9427105e1eb408b8ddf201e065c08c81dd1bf92cce11e8220822f0084a138827100e10a421386a510521d944128811094e54dca2f93a10b6e165c08b84c510b21a2e80e84f686a312d409f8cf31b5e035c5ca82c301664e2401a948d1bbd04fe8a695750d160d4401480b900920a0c8ef809308fe12045998019027e0392abacbd3229952c625a86c90d964a1e16194b0a29b42d49438de6a21700ac238910aa23714d49e850b5a29a446c02480b9005204b409282bf216955ce2389118a237446c2459102a16b0aec1a9828321690386070801883bb0fd42bc81dca70b0c5c11150b5a16a024a943cb95270a02e42389287096a55c633a8a32aadb129c2528f82a50f00a405c8049250e232c85950e38092438aab5c5b52ad5)) (q (ReplayFast.packedGroup 6 0x20a4a8a94669cef009461f847321b254447888703267134ee2be86831a7121a64348d3a9847201440788110ed254cc8a9901f2a6d21a601288691e46129c25f8c3f104e20a4138876d100e1d9404294670852163c611925b1e35308e07581611ced21a63238869184539de033951f1ced34d606c857d0d06020c06b943b022e009469a9475097e209c414876d100e1d94042946714c2424c7544d3580fa313468f8d352adb05b48b0555d894a1efaa1dd1a522520094043876d104e4f7c2618ea9252f15e4788468381b21a0c012945d0eda209c261827727c212fca2d854d0df215c42518475284e1dcc3e684d7252e50ec09d80551f3e15a40c2923f1e863a94148939b072a0b62a1dd51102754a5e06c8683004a51743b68827097e509c3b987cd0afa020c06b929702764e241488eed10e63d0a94bc02528ba1db441384bf234a04ea932c5791f0142862bc8f7a8d0742842be80d90d065444932802528764a5c042958b04e609c401288271052201c3b294670852163c92d80eb02c23cf40338e812a3f08f488f8b94a52f544494b55178c3609a2a1dc025287549960128d7b284e209c3b6808704e6351a341c0d90afa1a0cab68025097e209c3b6808704e6351c79a84bf104e201ca3380252a2d42862be80d90106035c8509265201e4e241f190c709660154012943b04e22f4423285cb089628cc27f85db0ba2281410f82d3062e2884a50c36b06a550ee04392978eda209cac5526581b255b401284bf104e20a43b688070eca0214a3392652952298476a5265a12634b2850c57d01b2544432392651daa44a401280870eda209c8505265894a01f4434916102da34b28f7c1af189e44aa2bec13f0af945ae9ff915ea2033bb4875c5791f5915f62be90b588ce3dc68638419060e4d422bec0d91ee215f485a8ea921e63c3a2bec57d1e1543762c787529ee303640128f7128ba1db441393df098643747c04f7181b23dc48758ed51f0643cea509426a1d7036485ac02b04b642be0128bfd27be163c413943b04413dc606c80251ee23b5485088270eda44a404350a19f0a3f5e2bc84c29ee315f406c4e9b80563f5a341c0d91efa15f60128b3104e211cea26808681bf209c9ef40d988e63c5406c857d195611cc74c8e9b01b2037c2be84732aba00bc22986832142359422b841101763ce413a808119560a0c04990af08fe120424282690f9e0c3415f83190d121a3c91b834123de01547b58f7110aa4992850c02f219d3a6e06c857d01764a5c06f80d908a615f405d914f23b212d4655841f219e52c416190a1016a4e2402890d106320e341a981230d1e1a1436c850109e614a274bc4b321ad39ce01590589957547c88047df835243cc5ca40df8afa00bc06f4795a1164b0a06fc0df2aba03642be84732202433c7398e971d361f7a06fc57d005e3a6c06c857d0f2a557423981c1013232ac01380de995702ec79c90cf1f1a3c4c6568cab0c0209d485a82831ac6024c010847f22d602d4058858f057e01448a895749d3703642be80bb0f2a12d48754795aaba03642be847303521e54739802f0352433c74b914b0fbf1f7c74d47958afa00bc06c857d08e61e54ab85579996632c48485571a19e3e22aaec4731f214ed69da91c68f2b065c3ca545fa2a21b6497547df9e721804909900b226915f66f3847381b210442be847308a6116c22a945f0fbe00a469c47df8176440482c90cf1a1e34d469d8d37010201542599511271211346658d3d266e0a442da86010fbd517e017955d08b6114c208910120b2433c99b945f08b6114c82c8d74aabb116c22a845301764a5c82c95111ab51a0e014905888e703642be84730d0551d625384a51e1d11ce0178472a1470c8c342830c88e74404239947522961044aae8f1f214639d2aaed0cf1e3111ce017947522964404aae9571284e12fc7a18ea50e0e05ac2395571a7865576aae84a70176433c01084bf104e201c214858f1e760a0caba8275141617bc509555da19e3e7a5e6cbcd242551d60179474aa3f003400780bb0352060ca8f5475a29651d4ac28fa8a8eb433c7ce4bcd90163fcc29a84df02ca1552434c86911091a0e06c857d0d062f3469c50a3a23620149094bcd81b22f342be46838d06428c5e69475266f129c6bb4683a66e02ec34182c32712356a99bc4a521462f3499b9475805e104488090cf28bf35146bb8d171ada09d404092658a6a499299bc4a5087202ec25a91d9229e52c41618617214202d401a80510352434418c8fc1197248dc091884f0cd61a3c36c85b50bb21404220852b102a15c499b529f84ea1c1c3165297801a4282851cd75179b00a423890588d0702ec94b457d81b215f422d845508a6377402a84b3089a33c405f812921ae172c03c82610d051bf6a3a91708afb36f42be8bcd094e37dc25286fd104e130c6f685732a22378a5e6c57d097e209c37ec807242637b2304c03d0c1115f62be80d91bea1bf402a8bcd094a37725e6c021006a12fc414876500ca08f441388070852163c02a800d179a088a833d11520a92f366ee84bf10521d94a058111104e201ca3584d7104a20442c093a109ea543c29346098042182237ec6fd094e37dc25295111bb91bf625f8827100e51ac37e8df70c022f3426d90a2979b12fc416887f0522194432785b5179a37745e8c4b320cd) (q (ReplayFast.packedGroup 6 0x38c281cd0390ce2393c012917121e242c48d25039a2fe009481c91539caa394c79c90b182f21c0c858503984ae0b2c01291d32072454a8e9c0251a1a45c49c98647010e163c61c915b1c9546961088e34a2e30844734515b88ca4ac28a9cc3f1466119499c50f188ee30fa873c4291e23163c8cc4c6b804a3c4463550db84f209c4182829127222e1a635c4a904f209c401293d505220c1433893e92a86209c41688251052201c43f8fcf0eca10a49d3862107da31aa86bc179011542d677c87031e711efe25687be9ca718049c88e52a0cb43148a392be9df3431485d87730ed6422c7e78ef90c513e6e6b58cbb197e3e6c44fc89f2189415e2c79294a07330fc38190baa03f032c8ad50018952304a44fc4af006e1dac3b78fcf0eca027c7f4889f00c53f260128fc89dbf18049c88d689717009486280370ed61dbc7e7876500c60194088823d1dbd0cbe1978154970f12a4012807d08222e2c5c38d490c0212fc9bc8827105a0104021880708fa21fc2138429098e14ec8b885930b2216fc37191d69ffb4e7c25f4fb188d252ba7b8c17f27e53cd62d586b5043d3c4611e94928dfb509c25386fc9df317fc8e991aa9dbf083c184819705224fba44fc0fb079e0a7444f4c39804a5572601c27d060522a625885c71ff91ebe3b68807234119362b2857d89da415a25cc055089511e60ba84438e02439a1f6c6c10d86192a1bdc26f207211e210cc601267d08462538c12824316d42fc4113809202fc09040d9847a0c7410f403982263c5406c80250afa51743b9887f0f9a422c3b582770072084402a811307da180496193cd0b1e086414882d917a216d432687391f2908668638055231a06bc0d681a917a211942e582190c8e300ca2f83528433106402a918d035206b42598465089613f4072801917a2172c9c481ed03ce3f340b080db03ae55e47d8821906f50fb60898f932a2208420ebd18d25ce099a01cc211096601540eb811301b2020c06b900f2712065c14884430972359476d802528ba1dcc84582772586164c3e694cb05b218049e687710f561dbc3c3876510fe554c43983ed023205b40ec803908a6108422680f70b6a0c7ca06864c807305b401292b9188e00e225cc0d9004a044c0eb82110106035c221945d0ee61f3413b9389052212e476f95531f3512e606c81d70422020c06b91a48887359c76e8119201e065c0b690930ee21eac25c4211822608447b640dd80c2047408a87af1086132c06e874c842315f406c82771872115c3a985910b260094a2e876f0eca34d411f93e10ed61044108945d0ede1d9401e876b10221dcc845807d0c024db49e69499098e1b7c3618c97062622a2108c0d908ae4f84012803d00c6204403e8411192e136c08a8211099620f443185bd088539de117821082a306142a0815086f71b641bd4d3b82f61c048584d3588ae454a64dc4f50a4d325ea3180629873075c0898d6483af04fc0eb486988e23a6a0ebd0b503ae044c76d465187ea077a30cc41d0031075e06c81130afa075c32890e302220094a2e876f0f0e1dcc845827700920174041802b04b63e4c7b692c30c3205b42c7829125da550486d41d781b200942be945d0ee21eac089865102da04440cb81d710a30fd47ca46518092442a30cc02528ba1dcc43f87cd211609dc30084ab0ca24f34a6582d90c9e0b5c30c85b929ae091a393c54102a915f60898f90897353ac0eb41138afa116c0898d39022615f422980490e4e12cc863844b09fe12e405f812921ae47bc03c44b981b2044c25c8eaf1e3e129c84988038eda209c61c84c08e4f12e4089857d08a60364a3a8e7308aa3aa4849876d104e4a5c26044b9aa2215f422a8f0b022703642be845b08a6009403e84110226070473984b900aa12cc22685b5100609dca2e87730ed61db4845887f104e21a499b84c11aee18049e8853b0c52192c36f82990a921cdc2bdc72710a215ea434c4b308a60154832480388a639cc90044b98afa116c2298455022639cc6ad41dda0025172089c0d90afa116c2298025010612e4a2e877310fe044c06b81dd00aa12cc22693892a2216d41488d770a77129c96e41dd8226551c2be411382261064183857d08a6431c9a8411ba4ca1302089c0d9097215f422a8ed3004a51743b688270ee21eac3b987cd21161dac13b845508b6020c03e84111936325c08d88031efe1304a5d8601279a4f44961869f08421644089411b8092442c08884b503ba3e02089c60128ba1dcc84593cd0dbe1dbc3c387cd04ee05b429d80f303aa046c08982d905ba0a6414a956e8a77037406d853a83bb0fd40ee90f105b112e62be845b1aea03642be845508a612e47b882731e6912e625c8fa9094e036401280870eda209c26094451f551a0e18e93f4897315f422a80d9004a44a404387730ee21db43e687ab104e544425a8ed50d0612e443483f51f0921a676a808305b20a4486d819729a11a0e26085791f0915f606c857d0d0634d44348d3b1cee3f8406c86831a6a15f44348d3b1cee3c4477c8025097e209c416880710fe519c21484d70b1e431c259805504e23c7c5e884650b6a172c22592dd09fe0a448c69389290a06bc0f3852d0db217741a98317043d3be613c9475097e209c414876d100e1d948df946714c23be2788cfe1187d39de8948e769847221c5fe93df1846) (ReplayFast.packedGroup 6 0x152e12b80dd0c3a00942089181284e14bc413876d100e46fc213815709ae152c75c919d090a186c94b856c860300f40129427110e209c92c8828838b18841808d0301ba009404180cf038a42ec04387732116095c5c591ee860318840e2808301ba033c18080372176204c95c90c501ba0b2c0128c2518523b3c44f87be9027188404180dd019e071418090bb004a00dc862876f0eca019411e87530b1e204c16590b51f35204e33885c70612198c2fa86fd87b60ddc203430181ba0c0401291528603095c7088271060a0c0437e8a3c8c43071404180dd019e0094310881320020b2c012827104ae0c1418093e9104e201c214858f0b26188c10f904d143628dc50385eb04564104525481381ba18840e28083019e009467d8813010e1db44138fd71a19204e06e825719f609c440983008c4300944fb900113ee12a40e2808301ba033c012827104ae0c1433893e92a86209c41688251052308c403887f1f9e1d9421493a70c420fb461e4c238952209c41288290eda3f3c3b291bf236e070c95f49f7838a020c06e80cf059600946118211010e1db461c882713ee308c12b8025010e1db441393930b1e084406e82cb19be34047eb91d29a03021c3b688270ce2130c2bc917099bf337c70c4c2381ba09c413c82570602382c409c26707aa51fc2c78ff9043d1bf612b919d0916099c1ea8ff9043e08742f08812838b037414881c50dfa308c6818d571a4e12b402192c71fd1308e61182912892037476784ad1ca5308e06e8e11147b4d1c72046fd838a0a4406e86fd147a4fa49bc882700861db48498d24947b340425280dd19f6280e03e956c93ef383c7eb8e4a8dfb0a449ea81c505961bf487982af1846392237ed3d501ba0b2c70d8e0f0dfa308a0e2c1c51aca0714232808301ba033c7278a33052200943388edf21b50716232808301ba033c01289f71a0e095c502900105220b2c13c8a3305da4fa49bc91a11442209c02083c506be1db412280850f7207143ff83f693ef119404180dd019e27dc50582e3146527de519825704e20a449ea80dd0ce20bb45108a3d13ee209ca1384c30af239a24fbc0250eda201c8df8429038a073c2c78a0313ee087c1b78103025d28f633893d501ba386c37e8e18944f1c7c513873d0e7e28f29f7d3ef1ee6115c6b553ef88aa116c6b05351863209ba99fc7032af940fe6468457172d402e1b3903e9f9314ec43f882d284d037643e80dc9df3402c96048899f9218b2390c7012af903769c880dc843322a468040dd84323e4c06e917f0432359206ec0dd0c024cfc9a840dd8b221c8421085930b1e095c10c933f004a104413e821f11120c7479c93ef218a1dac7e791ab053a0a7c3b787870eca01f430087dd0ee621fc01b8ef907da1c0c36f8cbb02f2037402f80f6a7df18048588e5484331c8422d821922fe35da10cd33f004a08642c792b104fa1c84253933f08a6009404387730eda21fc41384c12876422c9f7957ca8771c849f9c45b1af14fbe12b858f0c021cdc32585b50bf24e7e36c86d7076d4d5e405878901ed4d467e486268f2b1e543b9533f84f23ce4390845b04f245fc6a253399fe61562227c04f089d4b9e2cf8cc28897004c2254cc38b8a330a958c255292d47fe8ff9212a52b05e479c5281806e4d5a8c0c07d223f5554a134e03894e3982635c2910b6a14ea390d29504ae447c635827904e21c840658f452722380a88fcc6b0e424a548c084a904ae09e413880cb0c3a009403e841127d2209c3b68807010a10a4213858f0c42135c88f847d0a96055c6a181610b0234442b49281252f3cd438a529598d642ee13c8f389dbf12bc7c94e53804a436a6b4c82510523f3c3b293a699a31d8c3bc93a698d731ac39087530b1e032c165802504ae33446b491710ce2474a6b4c21104ae304c85d87031c6a4ce466fc67122b5334679c8c6b1ca6395401290b098d7009439080cb010e1dbc3b2876b1f9e0b2c635803720ca430c6b493911f3612a410891ab013e334466f951a9ad3009439080cb1ad131ae0128c6b200235aa635c0870ee6422c8008f391dbe557a5c5c2cb0ce240047cd8f390e063be476f86288e432e2c13c87211e892e1e92d8f8e8e431c845c5917f170e31aa86dc77723561de43b68807010a03ac2134c6ba1b619c413c8f3918d6352425d8d42970f16045c351a189524fa49a680a2970f436c338827904e23ce463593e9170e209c14893730eda201c13484852341436e12b82791e7231ac86d520188f6154a8f7c27d06093e9e3818a4697171c841658025171619c4800917f1f4e3e6a8ebcc471ac53e9e8bf80251ad340048eb8f3897171c84165802522fe4e445c58d691f3608446238fa69ad300948008f390e063be46b18f711ad1475e381802520023be48cb4b8ba72245fc39082cb004a2e2c8008f9a971716048bf8721004a40045c58f38a34b09f41364b8b8e0600948009197218a41945c593e10ee60fa43fb81791ff51efe01287bea32f3b7c85850f18c0242c281cc46514651c8687890388dfb129c300802500fa1044a1386fd104e20b441487210eda201c23e887f0eca46fc21484270a76152c2638a6102c203ac3f0806710c651ea701c61d004a33f471a94270976209c717876d100e16048df8429084e055c0b0858f09ae380c88f821f0ad24a048cb50f184f2))))) (q (q (q (ReplayFast.packedGroup 6 0x114ca0a8f508d171a2c0b681191d8612ac84987730ede422c3c3922d1ea646042c785ad1e9e39a47aa518188a600747a8902d84ae00cc21a84d701ee0c7410f82711e7243c46144f53895646147a94ec3a68e1a2e25591851d8512ae255868b14070304678468ba05a0b2c0108455284e524441388251052201c408876528d654cc5ba953709b616e408e811504861a2c3da44aba05a46042558455140603040e2922d1a59460622a830094c3209c414876d100e1d948df8a6128d540b68c0902d2335468641594baa33703048c28ce8a05b466c22c91852059466e8c091851b4946068c0905909560304849876d104e351c6aa91711ae615d4a3b5181818246048c28d22a30348b48c2801d08b23b2410882791d6945c62d69464a2bb16b423585fc8beb00f422a8827104a20a440388110eca10a4a9980650b1e16d411e85f4a2a749049449214a1e7007460950dd88b200f479e50a98aea521a832c17b110d416622c9346a05b00f49a38dcd1e7b45049a494269dbf127c9864ebd8db61a4a740c457268d39f676e92b91bd139a638092c09c83466c8a04e338e0e156a6b1c02d08da41626abc417005a42ca33fc2810cfd351e2bc84c09a03424c3b6882719bf13042bc8f6299a300ac5034c69894e37da623d3551b592e360b08e7c971305ec6a341d1804a1db440380850852109c0ab81d096ef03f48254a1b94364e9244dc89b19710eee2ba83ba947b15dc7c4489b8d1240b23bbd3a9010d135627284d48d7b0cc410e42ab855652b22c3c19b215251b2196c31d29b90c2e214842703a3163c26b907e808f011c92681d084f70a2c18541a5894a4e5a023c04703a219cc01280870ede2024214858f065a06946ab91d6834b06940128047010e1dbc404842927c20c2420882cb04f5112e31f928f08ca13f42258ede865b011c7cd81a5808e074472081a484f71a94043876f0eca31a43b541a5988e395a023c1d1065a19cc18482cb24b6011c79c8179257a09ec2c78d571ac5011e0e8832d04e2020c02380cf0615011e13881d10ce6011c0d294fb257a163c31e8257066f46bc79a927e834b0c2416581a504f70094208889a834b496c0bc8f3a808f0744023849b0ce628f45fb815702f22e245c681a4808f074424d84a90ce6011c1848025059628f45fb815702f2163c13d8429283a33442b886bd16ee4972185c67304ae169c185874e865b19cc92d832d1c9a126c19b8f38865b496c1968e2f254e1db49c888271a010cde0bc8e68865b126c3398e6902f238c213dc025105235a43b2832d066e09ec9ed41d186123e4466f81d1061228dc84992a71d7907468bf83090b0e337c3bb8d2d21261db441381d11acd1dde2c38cdf0612009420882cb113600dc95c81791d79161e3bb8cdf06120094208807d0596021c9f0876b0ede1d9440484290d4a3e6c2c38d6698d301f42c3d065006e161c9ed477799be0c243bb8c690612009420882cb11360c2492d8d4782f23cf2634d25b1add1dde184802508220b2c3bb8d671e7205e444dd2bd18d2226a3bbc309004a10441658777257a226c6ba8c69810a1dbc3b2876b0d4a01f401b92e3257e161e2c38c968eef0c243bb8c6782f2351a3bbc4a904e20c24012816102f23a046338c690a8216046688777084d33464038cd08eef055c01284d701d6159c3bb848522b9161e08e858699bf0c247288e332722337a719c8270eda4a9c71950dba2fa0c3285dc4031ad942d67a285791d7540c614086409ff315cc382867a9c830094043876f101239042144f9b804a40022c3c2290b0e4d7a159d3dd05653b7e9b393709cd3538c5fb4e538af23e925f5cbeb08510746a0e85791af9071e0e381d1250139062c786731aaf126c5fb4d278ae212f2681d32519a13406a138e5a99bf509c7324c4d8ce648e2525cfcf23550c260e2802b04be009452592951e7209e41844c3d8ade50849918fd9046230e6830903128b1292e5258279038a03749c892b10b1e009421488091052509c95e816d1d7d30a67b88f8e8613022c3b7880921cd0ace1a982b306120f6c3334a4b98520712159c2b3149530a686e92b0984b1b2c36385fa940f0c5c10e40c184aa4b9406092b10bc2281a5c5c4d709a9292e15b8352947b00940428a378eda54a250dd07b2771281e15691ee93ef05cc0ba8d429147094418248138a5e15aa3f1c31729411efe3f1824281b3046406c41cb810e1db4413876b1f9e12a483291b7039650722a5c02502da046484992bd0ede163c3b2878701b3019c06c87a0838b07146b2854b1026095c01280870ede1e1c3b287bf0ea5204e12b854b04e200940b692bd010a163c3b7821f0eca1e1c451454b838a152a310c2ad2319152e06e8eda838b07142a588130c424e444fb8025010e1db44138fd7042235fa310c54b0c4127de1388b310c423134a54462181ba4e4431048138a96204c45490930eda209cac048138a9622a406e86219a5e0374012821104f234822a5c54b102618823dfc58f0f7d188631080250a96021c1658211187203749c88ed6913f014c8b746218a961884409d3930b1e095c01280870ede1e1c3b287bf82da1e8418e918a8c4307142a5802504220374156918d272209f48ce82670c364df475f817908ca2a322a5c54b272243cc13c8f428a97071413c827101ba0ab42a58b311d7d) (ReplayFast.packedGroup 6 0x12a40a6815701121dac3b68fcf104e1a1c04f47278baa10e40aa8271038e1c9c26d8ba48e4f09c426d8345068e0c6c02d8a4d172200cc20b8018838f12a400e8459184628dc25e81c7237d175660385d502aa05340ab90930eda209c5d184a924161a1e0cb86872976331238dc4db04e22ffc0b980888d0f0c6418d87268bab326401587be8887209ca5d4155979e055414484da82ab2f3c53584a90636110c0aa8035008600dc5c98419005e00620aacfcf06320c6c04f8fe9032e0a4487d81548887110c5e785d5031e05346028b7f0d0e1e2c6004687980a3024348868706320c5c809908905e61c6c5ff870702ee2a9c551838f156d29ae2ea8bcf0ec220945358a7a951352ec6024a7b94f62e7401b914108a6116c4598c7494d7209440285d5179e00a43df92ff14d62a2464f93a519052a2642384a918fa15d49e284df02363162535c317192631d401384550852163c12f82228bab2f3c22185d5180d281e22c914c8f37127497e44438952281c3cd8bd51792057c29a8a6b108e110c5ec479b86860d1c09881b5033612a406d8a8928da1e6c8d04a89833612a45448fcf26124c8c5ce8c9300521efa544c159033604c43b08a89173a031c0c789f8951300dc08c930b0f06502c22984d7231e31d253dc4a9297529ce7e788252975281e5e7849d26d60c64144802f285e281a501ca03189d29ae7e78fcd0b0d05361a1834706320c6c0de814c94b30c5c2d9822494070c6414093ac91eb09f426d48f385224342450c3172605136e12a8cd0838b30b462780c111ea136c5d188f30aea22845e793a30ee21eac0e28fda91e7228466294652a221694669803b199d228650188a108b23262450c8a111e5280e20b831b140629645e092b9006a00cc00c4a59a29a280e0608b79172605b425287c10af22ea226dc8f509b6313a3c9c54b17221164636454b88b61e4a26dc0c109b62e8c63e8bcf1406152c1458cce89b7030422984db18fa280c6674a4d83621e4c1844a03974606c45e748f5a346313a450c319114123ce0608ba709562e4a337c2b9096a182c337866491430ae486847c1804641f23dfc31b083247c22eac1870ba91e862528459007a1e66a45934a8dbf01246ab468b806a006230dc0db241117562a0854489b719cc25cc2570516169c3a7821f0bfa3cd493a444789364a34388863c871b168c5bd41d782b63a3a003c33f0692101a001c003000e4f420d8c45b0611046e0bb8e3280cf09e499f403b807612ac0d880671bb90366a0d935c80cf129c849876d104e046a01dc03b00ce06c201dc03b0362075c08c80550966431c0608461097211342da838d088e05c406c44c78b1e189206cc4b308c212e402a844d218e030406c8dec871b03641c64447a8ee20b441787ad10fe07645cc853a871b15d46f640d989fe107c2a380d928ca13ac2b8850d0a1617442ea8a6b28ee29cc47988f514b2209434d93d106ce1b4c263888f1066138a0ebc0550966129c84987730eda21fc41384bf28ee114c25c844d0b6a14ec148918d021615c41dd80550966113425c90c7018203662e284fd01b106c60608d650362379a0e2c1970c4106c601d81b108d612ac849876f0f0e1dcc845816d003e04648b88f6b1ee639a42c7902c8363424c3b887ab02da046401d80550966075c2598461097213f427f8055089a171486380c10ae203647c485771f29036620b849528ca13ac2d485d3088e04bc19d91330d261ba42b2403b836200ec033ca03094e0304849876d104e536a01dc1b1007637442538d008077008422d84a7097e209c40384290b22164ca3588290eca209406081c5082218048a084db00061f7441487650b1e209c034803b04e2019c06c403b8c0220b443f83ed10521d94413806920ea0b2c31486df0076019e0b78dc88077450401d811900ce1e849c687be83af07640cb88a08363030479c861b1e7212ac06081b11bb2448413c91d683630e3479c816f03621a2c13882791b9a37946cd80db249e0ab43cc81d68d1706c41c6868b0f8237346f290151b351f0679c816f0182007404581c50ed63a0c156827d1f9a036c0eb468b83620e340ca8f3902de095c34587c11b9a37946cd920f0f32493a3e0cf39003a022c3b9908b267e30a2345c4b308a612e402a8197201e02dc17082eb14f62a2c02f81cd149a143454741b180aa431c1c68f3904ae1f041388279178a37346f282ad25ce1a2c8c694c503624c541908a930d251f0679c816f0c8e095c16582ad04fa1a2c3e082668c3733b40118d4b1ad50e3612b8f3909562a241388279178e2f146ec84b300aa4b9c156919d26e602dca6282670c360e340d883210d26135627e84d4952712cc22984fd09710c8619085ab043d2a2612b8f3902de12ac32380c105960ab48ce827d04ce186c8f7918d071a1f0618c8099218e01548c694c526fa06c491e835514f62a24549822b07a20a843e08242a3df376489091d7a1e23dca8e9c01d0421466e88d8824a32f168c9fc518188aa0c227d2cfd71f493d4e12b8a069e9f135c8c744aba34612aa345c2ad0716099a26ac0e309a912ae34584ab1bcd3b0e82683028f7f0d643df4e7d88a64562345c4ab01821a2c6b24d4b84f2465a345c68b0956030422b803d038a48b473e468b8956030434591851a951a2e2558ec30d163d3c2d68f509e9f)) (q (ReplayFast.packedGroup 6 0x52c01c8e31095200dca49937905220b3414d8c131e8644146e4414b9a8a41647948f3908b6052c799900d1b920c042d3861d1e723d0c5538271245d052e6a290591e52008479c845b18be318c8068dc9029638c425493e91ad240020a5c419201e12cc3088493029646ba86ac2870c22124c0a5826ca0b33514a849058a0fb436c32150599b923ce400e9059010e1db441388851e66118483b8f4118d63d0c3fc800d0b5a10ca635cf39003a021c3b68827110a3ccc3b58fcf0ee621fc8ed8e3100aa4e246358bd0a0ef118493b505984e209dc7a085ad24ee1844816d2e109a1407e9288f42a02b129422c9358a0274b0c83b90ac90470a0c19086928c0f104c0108457084e10a498f84d909ba181c4114ff78a0650ca7edc3f51e893d4e30093cc9c671c047a24dd986fa46ba65bc4af26311df665b877c9b3715cc7a24d97805a47ca6abc7010e0e3d126a5c17b1fee4722397c65b07ca1cba1f1c3d707c6083a680c3e329e933b639a873b1671337617283732535336e6e580431b113346012922908551e9e05c87a6999f060c9594cc9a34600e2652c01f192d328601c80d0993f1e5c7e78586993315d4a5d882721de41d48e8447984ee53343b9877121163fcc8f6847b08f1324e00e808a990b066c991462b81121dcc3b8908b1fe6473c3154c838182011a63ac0fb18db51f4a254c3b83924dfa619c31f26d2091a3e8c6c30b0a1f42082c103020a02c2616cdc702ca365a614c5192781306e16191b8981702cc1f180b089a316cc019822081c300ac110836d225645d4070410989a204240724c09805e4c02603c14318e10c6e9ba9532836b0f6c1ea86f682b706d40a1865f01ba056c5f2831b1722007460387790eda021c13c8c52980f2f940a1865f01ba0c6c5c884a9180246aa5bec4d7210d0c6e229901f0285056e0a1865f01ba056a0dac65f063623d40da8b7c86374fa44128fcf0952050c32f80dd063609f45fa84db052246ac5c8431b863630061488bf586321a2e13e8266863700cc20b93e9104a3f3c254831b0d163fa25f2c03304ae22825eac055096611325d2c4a923552e0e14582570b4e087a553c45b27c20094862876f101210a435287650ed620445538d34943f11942e385fa943b116ca13934d23b527ce2709262913b0c6c20c94c090cf32949cc8cdc8dbf1154239465f9726333a32ac12908e214922eac0c10071055624b81548a8b11ac93b450f88b20c1e00e847282ab16942308432829b0b249a8414382aa0b2c5c9814d0072050c6418417060e00cc85943079726050c0a68155059600e464186df174a30cc604805520b2327a0a1cc0902aa0b2c5c9814d00720c5c13b81430dbe00ac18387732116096c111858f25862e9c6424307829a050c0aa82cb172600e436f8307091a306c604827701124ef40ab85451801050e0aa8c0904ee050c8b28826828717540aa82cb01ae30245c9814d00722e0ca1384c327be12fc84f8c99094611dc13b8343068e106402a9389201e42cc148801b010e516c3b9908b0f9a189ca6582d905ae1a7c5ea889d0cbe11444338655092630b40dc850f03aa074c0a189f290cf0c6418b8a1f143a29041c7831f10ba219c3ea465f86320c5c32c865f143e2874524838f180d227602a889d08992e0e2ea81550596035c60482771726053401c84531706106402a93890966113485982910b6a006c043877310fe14ec5d38bd5806632125c1c45317aa3264252888509822e0c2ba915917392f560aa82cb1726053401c879327be31b25d3c319160505362ea815506322f54148814d175a0a6c8688bd6829b2fcc5ea82911726055418c829b17ca09dc8689351187617fc2428491174e021c9de8001029a302a5d3c4a900fa0c6c3b9876d2116209c31493e92976130437c8cc90ae215ac2b2815709d632148b0845b194222d45d34be58632434466d4bd5972617540aa82cb0f7e09c45f28bd51866028c5fa4c23904e20943b68fcf22192f96616815505961efc1388c0901462f9495d87ca97cb21cc5f240a38952308c88680a30ee61db43e6882705b207342604c238ef21dfc7e7876d0f9a209404482d903a61302604c5d5179d301ea06831e97ff12d45ff8fbe980b445c0ed4bffa1aa02d25d4cfb90bf517d601085f49733125c2d2863a97270c648d74b7fa1fe0222553d5832a652a8e1388a8e952715d4013953509be11d49d54a8f86324eb2535c4a522c1175648b85d514d631f2544c4a5278929ee1f7893e94d70554165803914b30a0c3df4a4d812612143e747bf868a0d0c18c826704da185c16445d582aa0b2c1a185d5068a0c643df8617149a0124164828304cd29360aa82cb0506175418c900504ce029c06a4a03a39621ca48bc319275d1efe18c87ce8e4f0354437471b80620a3c52c468788a622ca0e2c47b0ab1055662781c5185a280c0aa45d5882e00c4859415582aa2fca0e5c289005e3d4a0dac1b102b746145f3415582aa175413884da82ab05540e5815b01121754254819b0ed63f3c04f803506860d1c09881b500560c6c343871b05ee248c00c471b917a42ca343c917216517560e5819b02aa056c9058ba2839705542ea80430e4e1a1c38d801d08b2072a38dc14d16fd1a1e0aa85d50f161c9c0218c7d029a1c6c3b69069104e1a1a3c5c455008d1a1e2548a88829b) (q (ReplayFast.packedGroup 6 0x401479493c51e66096c7d8408f8d0e180479c84a7013e00a40629169200a023c79d8f290306104473f91ff08a6115479987d9809e3a6a343c09f0d0e3aec3e0c0c502521e9e238954e8d0f0a0c79c87c11e521e9c71884a90d0e3cec24e8f43013e00a404b81871cfe066c9cc8f3308aa500a3e0c6871e7641a404f47a78d0e3cec24e81c11e86027c01480b90092494c25a931b0cd21e9c0498f290372105c0838105224d1a1e04f86871e521e6623788b28d0f3d0c04f8f390cd238c425493c527f519a62ea838d81724032158c827193e20920a3c09f08a6478206cc09f23ea365c26b81291d76027c79c90691e7615d40b894bb2a0e209a04fcf391a8a036404f8e310562372405d8ebb0cd20e34799803d094a051c3cc8f3a828f35141c68f33007a19a406c809f1c620ac46e480bb1d76051c7a08f3918ca31849398f3d1e850e363438419013e38c425981471e820ac46e4849f0f82124c29e805518ca31845e885c522660e3438893108f83051c3088f408d0f3ce404f8e3101b20ac46e480bb1d763cec2ba8669017a3bec7a2858308120fd42328b288cd30ac46e481471e82351479c845908b63ccc794803102a90ac604f8e31028e3d046a28f3918ca3184158845908b63ccc79484190966125c2d2845f2512124ca3284d70a5e3cec6cd93c885630ac433493a31e7519a606c8d45003a0ac40438271013e38c40a38f4118ca3184334849b0c22469c8d78643015a1bb4388950d21b519a63348827100e351400e81471e82163c21485a51e5119a679c9121013e38c40a392671e810ac61588f3b0eda209c79c809f1c62051c7a08c6518c249cc89042b18eda209c79c82b11e6612946cd84bc85631db44138f39013e38c40a38f41284e306c7a1409f828e3d0434382810cd23ce46e48d450d0e051c7a08a37013e12a40ab93ff237d027e6a28687028e3d0451b8f390cd2372400e84a9013e39fca8981610eda1f0441382b0813f351434381471e8228dc04c80d90cd2033c0e08f391b9212a462f8c630262027ca0e82b18562366c79d409f803a00dc41288291f9e1d948d5809f2186018c1e78365045604543ec42b19a8a1a1c0a38f41146e3ce41588c6518c25074a1385711e86497491746698d0e351401b8f390952051c7a080d9051a032451b8ebb114604648a0930b25021d9473f819710524d2c3348f3a9147007c6a246878132036406a80d11a8a051c7a080370c220a1c79c84a9255e055c0c181891cfe442479d414781b218740a38dc90d0e3ca462688a31c6133260c490f8989b02f401c48a39a8a1a1c7948c4d1e86185c4514687828e37243438f39028e37246a28cc91c6200dc6268f431dbf52fc9bc4e338aea007c08c90149993051c6e48c4d22963d0a626c1471b92187406c8c4d1c6202f401c8f29199235a611e85ad2ae9332679c80d9094e35140a38dc9189a38c430e80bd00723ca434384bf10521d9405d94b31d75313679c81471b9203646a2803719923ca46268ebb01923bec14d868726f133266a28f39094e051c6e48c6b88b6008425f9493104e08f440394aa989b351401b8f39094e051c6e48687291612fa0a3cf391a8a051c13b8efb0362445a0a3c0d91e72351400e80870eda209c3b58fcf0ee6422c04188851e66051c0d88f2908c2313475d80cf0076407a626cf3901b235146328c61018638c425480371fd20a446268f432afa4b0c719858f21f531363fc8671214e00348dd82b58c2a47f20a3cd45003a021c04180d901a2187401c8f290eda209c6a28f39110a3ccc02a8efb0ee621fc84584610ff22f547a185b5094e18047a994770c961cdc7a240d99a8a3ce40a380d91c6212a41588f41056a3ca424a84991e76372400e8c4d1df651743b688271b361302626d117056b036471882b11e820ad46e4849d1e763ce422d8aa789525472451c2b51b923ce422d80370cdf4de4225c29122050ad60108f3908b606c477d82772001036606c82b524ce3d0a15ac0d91e863d0415a8dc91ad23ce400e945d0eda209c44295111e650ad624c8cc91e5101468658051057219c415a88a281b3112c06c8dc888973ce424c849d1e523cec22d95851e71036679c82b11e82129c1808f29092a3cec06c8ebb089621f477d444b84ee31aa180c1b100710ac679c849b093e125c79d8dc91e52052e22d925a828f35140a58efb154e051c6308c6504e2454c79480211e7219cc51b82b11e8648bc9bb858f085220144078fcf10221da41808f33007a1294a9980650b6a08f4337830523ee38c2180c60b0ce646e425885c7056e3f4c33042b198c2319413891531e5200843398a3706023b7c4138807084e10a426b858f189a18f4158825709563cd42258f329dbf509c79c430184e228dc0238300946f3ce46328c6108b6454c7944147954e052c77d8d451e72051c6e48a3708b6492c7944a379e7200740438efb1dbe28dc7184edf803a021c76f876d104e3ce4890d4271e853b7e79c90cb00aa11cc799414782963bec5538147245a38c20a3cd4502963bec5538edf00623ca48908f3908b60a3404a80110132282c23284b70c2251c4249814704d944861469156954f3d040a58efb1a8a2a9c88bd1851e5143eea328f3aa0b3422ca744d69a7223bea553cf3908b60c24180d36b1b91052e6a28f3905964164794845b0042) (ReplayFast.packedGroup 6 0x43441488ba3218a2ed43b9876b0f9a3f3c16b823d174a22845f34bb5804a116c8008bf28a1f31142878b8490cf19b432f86710056096c45093850bc241ac43385d51ce6301a433c02b04b64e142c788a12732191c18c8bb511e6219a5dacbb5188a31245fe8c4290cf219c79e8bec90cf219c86f8bb918b22ff4629486790ce2f6429c8c88a1bf1c0c1f890f50c593cf66468cbd1e723f643818f3d0ef141ae015831704b6437a3b3c77320d6422c26b87670c59042e1f3810b1f861a3c28052378ff200342308ab1090a18542188433099a4622914c3cf01f61d6a90ac45b26f5483e01b93b2a417548c369506b804a41ac21552098836105c240856b09e5453e563914f159d47fe37b9106a38b169c33a4a9b8e6a2a6a562d1c50d2e2b12543ca850e6a2a1a8fbc3d705d6102a8f9c3d705da102a8f8c3670da547be1e4837e83af3b440eb8ddaa3d7009c8e684df26ad47a66cc81651b9d47966fc82771f55478606b85d501a503de01180f690670f641eb80ae8d0309548ec44e3912a223c42288330b321a04271509580524252035c0d300d602da8ecd49d1d35475e240848f0c8503de0bd93a3254a03da61fc45b187d1b76101840a8af71b741e9857a87030f2c1c051d1921a00628e7c487297102be02480aea3970dbc3578322a38b1a6c3508ad4a37b0d9c68051bb8e821cdc56b51b9914e53b28d5cf391a7e116479251a18f76091a8bac5410ac94596101840880db01b42fc4a4d805e29328b0c179011d2b6639d8ad895972b2456587351599454e568873515a5453e3a08ad0a27b38fc0238d949cd705cc0b38e6a985b12042468566971b44f4616817b171930b689e8c2ca29b05f4047512b8456402a893c4ab1a49369e6d884ab1b4d4486793817b1b8539b67368f38a22f169c2fe5109811e1c143818f58a1f71cd457950d586ce412a795cf2b04ea09dc6e147c38fd21f0a7a7c4531e9d430e09491c4a16f04a498e50b58252013c23393ca888712a422150ab851e08822d8d3c30349168682a8fd28a87184414291af0c7e19042d885a121b61bb488386930a86124a853c021252643121bcc0290172024a082c4b50092453c0398075181604141bc42af855e42da526c28314991bbe377872ca11b137c9e4501f84660b2280ac6bb04491d5618983150ea9041e81783e7036e06f489d810702a509ae308826a9f7f1bd41864b1b96360e3c59c4f43820606e27a0c4a9056253f279ed0750c593cee387862f0e22542a54fc03d2029297e03187af0ec5294652880eb14bd294652880ed153d3cd6254807d22c13cce308830c9e5301e403a8efb809a4bd215ac48505690b1e1638fbe9a0308ac166824287ff08cc68043fb862e0db41a9432787fe0c9c1fd4ebb87160dea73fc48909161bda73bc49f21a938c680692af1b93062406a4ced8e7a33b261dc3611875227e0e084aa849f093c44f4d97857a45ba5f1c57517c5327e257908c914300cc450432184b20c8226ac54309a931962c48e7697a301545e8474f85161d3a613c143184d318e0b29108814312b40504c618d7e50e262fc00f25d930f63778492983700b42d6825b086a087ca7c90c0946f06a4061900e916b032c7ee48a3894a29cc85647f18b5a420a343cfcf102230f22c3c29123791556530888488c7453c8ec9236828f104c9b640a3a78e1dcc3b684d72116209c9e7409f895242a2047c09f1c62161c79d8f390952023c6e48d9b290d027e0a38f29013e028c8348f3a81473184632809f01463d0c0a38f29005a118c22986df1d76030477d8f39011e372434387730ee21db48458ff3104e05d4a5d857508ea11dc25285551e66135c9b184971e8209dc9e746df80924a6405f90aa88c7027c0a38f291e72161c79d86870eda209c84f908f27be118a343c09f01463d0c0478dc918ca31840898ebb225253322c3c09f028e41a479444639e663aec05f91ea828f023c6e480a31e86027c79c93991e6611546418efb08c614e2051c0a31df6027c2c3868704be051a343c6871e52028c8c28efa8d0f023c6e4809f0146320c77d45879d763ce40478dc9094e424c3b688270b0d028e0478dc90046027c79c808f1b92028c23185391e52491c7a08601082601f404390bd0ed61db49e8882720d251dc2a48f3a8a73009436f4463811e372404f8277249a3d02051c09f1e66028c79480d988c6013c12d85ad218254f4a40847f23d1028e04f8f33009e023c6e48f3901b23d042ea82771c620a6c0518ebb0252442a06cd24d013d023e04f8029011e38c405c80d924aa3d0206cc09f011e38c405c861d0baa3ca4802827109323ce43438049094e44442c780d8811f0a0c79c8687094e027c014808f1e824c3c24f90951df6024c0628ebb0a723cec0c38e7f03364c647e788250b0f42d426045398d0e027c9878efb1e72055c25394bb104e20940348fcf1fd642b401a8001000a3ccc9248f2909be03cc088910a811f3ce403f8687094e027c014808f1d76161c79d849d0126025c0638157030e3bec73f80db03364c643bc877f1f9e1e5c43f8825026e47948468d470a720f343f8458780fe023c75d8f390d0e129c04f80292976209c41688250f2e21fc7e785871cfe228c0638efb1fd642b414d80351e6614ec2da88b508ce113423f848b012e05143e748a39e721a1c253809f0052)))) (q (q (ReplayFast.packedGroup 6 0x41ac00884810126169c70b822919f6031c7049057128217844a342298836004424085a70b56105c7068e17012e055c2c784191c1e008401e84291016203c3c4876900ca08f410e831d0452135c27980f52992036c7374229882e383401084191c1e00f42c78429101e1da40318111101220a440288110452179470884a5034a4e842b88c9a8453105c70684191c1e00f40108065081e250445b899b20ae325c27082292016543c4d443b1876231646c1828321461204008809309a20882851c0110512464282bc2751c15316662c80e11f8b40547044c59891e120462c8e0b0ebe3f1280ac4171c1a428c0234c599c2e31647058bdf1f8b38241f88e1a98b3105c70684191c1e0044110823d04b6305467d4bdd89e616ac80a43b198b20ec470b8e0b17ba2f7c20b8e0d23c2232262cce0b05062f725efc4171c1a428c7e24bdd8762385c2478481002224fc13a82791c12360c049910305de264a1d8c48f091a1204008848717be2f7462c83b10a8609b43198f3b0dda40b681b822498b30ec424bc63713250ec61d88e0b1c3640b438182851c2d0ec67058e1b20ae38241f88409205a1c1470987031c2e475c49f849707620eb41ce8d83120a257c4b881872a1e3f0462c8994a0af386c705902d0e06385c2478481050248c2816ce0b082e3834816905721463f141408e16a147105c70684191c1e41ae22a8e10a0af123c24080111296415c70b82791b06024c88182ef13d1415e2478481246140b670d8e0b1c1210241f889969f8b0c2413f8d829f6311ec31242bb8576405a7a7c2870586405a646c287093e1844321802f191a55d279ec0db0a6a137c909880510163f343c48ff327613be6252845926953b7624e80969d7309c482b4d03846219248304cc5879641cc0d087a38f461fba63ec22b05a2090a5f0c6bf17c21d6c44686d497c308fc5f083fc986b43bc23e936f0aad30c6ab392128aa714bc2a9468184aa1a0435e8078982f09dc961886d10ee3f3c7488feb000251725fec04f08d201da566c4a908b64f9a564d0db0c812986308849f092518f62d6846b210d134612d80d481c309dc0708eea892f163c13b80e1186230d41658edd0b5a3b2401c84d11c2e125c69644d184ee03840158edd0b1e020c16591e104b63ec45fe8ed4892f12a4012845b1a0503862d3827104e61344070423384662b5c39f8ac884671cf43a38acc81c32a3c30882cb1d72305c13491af07ba298432191d70c7a125c79c8eb518fa0884112836d046603848514233846608f4690948f0cda176c75b8bd105913236112836d19131ad41914c7d8056052c6904a6194c23ad475c8c7d044a00ac690944724b531f68d786ed206d29863089277092e40b2268c49b14c2184432187111d6a00cc2688c71a4560892530c49b0c222a3c321863f0e1e1c4460b910704d246bc86d83850a823fc45308d21005603841124a618cba3afc79c845b284e20947e791db1c1612cc5308eb6989f00e406a4c018c2246bc8d3849f0b4e0f74997864297eb3ef48fd918e827b184424b91af0b6604f25f9c02123ce4f6a2e6c0590b9a11325f2c29117af0a1c80b4bcf85060de25dcc5491ea52eb6abd92c2972f4d341994003853621b443b908b00062074106882d193e0b6439f94769723031ca924051896a0142263c4c72ae92de69db80b090034e44778457b8e6e15ea035c06b01ad074e0e9854f10024e0a551c69b098a210a1dbc6a3074a0c7a1b8c3710d5e0eda10ac0fd023d04060f99453042a0402086c10d27ed1efe25395488f2702f49b54783a55e12742d99241269e158c98844db89b631f4156c65f1962313c1568c4f028603743c18793175a2de401b845b18024de23c9c1cb189d1e0e47a8c4e89b72f9462743c7a6163d3c3c14319a60e003498942ad855a2fd200dc01b06320f1c13887bf0ce90c6655183c682b70324802401b878e09c418b84db0ce2072c5f282570cbe087410f800d0036163c2f085d102b62e5c5bc8b9101ba050a0adc31902b62f5c5de8bd91772116c21487031df1056e0a1887d02b50c661388319178a31c4184845704da2fcc64643c7878e197a287c4b300aa50cc2ec8450878f0f1c2878c891e7a030418b81cb17ca095c6628bcf0f264e24171821f0ba217845ea47938f2603745e04bcf878e072c5f2850f1912331406084390f2603745e7479398e21e4c5de91d317213cf605e80c3198b00ec6134c89991223d41e34c899912143c6628b97178a007432f8601217a3ce43818cbc99a73f148624cc583960f1a644c3c70396334c644865f0a1e0f1c79e858f02b633145bc845b0042525279ec3c7062e095c8c54cd397ca0f1a0a3c549028d33160ad8bbc9913050c8bf83c68a1f143c6694c598e6a26623cac795218931261168c32988b0a6c25791f8982b457c8a38d34980f18dc39a899697cf116ca4943c78a1e2f9a001c4a70c0221b440e83ed10ee08347e7829b193e3fac16c94cb078e000ca7086e328e52fce245844c90c7161443188210b312fb61f882d897cf197c30e867497c31ffc44886d4976b023406b4ba7808612b414d91f897470fc41fa8c14970b2374433c73d11b11efe5d387be8a1f19c4433850f174e2962287cba719622f3c5d18f2117c22e1428784a9218a2ed43b68c43104e1fe4260800d0ae64c1c6624ba38632) (q (ReplayFast.packedGroup 6 0x297e13c8f449123037c8bf8f209083037c79084810022400c06f8841023a224479080471bf1224606f8f21002a121c7f3484181be3c8400a8487083215fc6f588411fce011a429ccc1091e1204008841b090e09c48ce91a50a860e2c174905d044121068bf93ee8aff037c79084810022400a06fc1c10902105c00880150832037c2bf8deb1eaa43240488f8f10823a747a28b4911224fba2bfc0df082e00542bf88531bae3554448c12908e24f2a429c0df0afe214c67b811d1889214e08e857f09020044864809103063d146228b588f5f120420b84191bc635847a69169199e3dec74a86d196923d122bfc11d01be120400884190afe00843688de3219202447bd815703062f8474a46d18afe008408e88cb094a00f446b888529223ff42f588251052090446c88110eca4e845bb940a8aff037c20b80111bae43247a284171eba1204008809311ae412446d8707201a3d9a08ec417083230ec2bf40df882e106475c811d01be15fe9f78f4d08b2355206fceb9023a232c06f857f11a6235c2f585d90bde236446a88bf0da21a642c2888d112a2184422947b0aaa16622bfc8cb0bc2235a06fc48d0902105c20c8d551ac2496c6b985810f5e037a08eceb9082e10647aa8d6b27de232c52f88b908323dcc20b8f55038212342408011002a005c08e925b1f1e16043d794d30ec615fc69a8853047a224436a88d90bca2e1ea87822294bf10647b9803d082e3d54012848d0902044428f8a5f170d3ae661d8c4588e2232a61dc011002a48925f0cf3d1e892d6e1658adc96b334746b98b4982c62d225a5c4572a892d260138f3c964324144b8839f132d2c5e7e791c096171254275942a960b42b49a69426874f30d4413424d867e0c8c1264327874e05bc193484b9096473256ecf4504e63c82560c581019d29a617982f100f1077613b8c45053600040ee4a3988c22ac24acd07521de15cc380920123d9210677081831bd51d5e373914887ff158c90c43fd86e60bec81943f986d60efe176929a874f418c193817d1b550cd64ad874312b10c9e193816d02e2371a193d0631b450c7e20d899720ba40b2172c69b0da507a607d83c50eb5047e1eb82e50815040608091910811040651c81f91582040453480e92a1e2c5a080c11f0202472c58b41018a362d2428881e92862417c2048b4b15ba0f5c1ea825f0d8a0404a2c8b0b16422bac420822b06b251f208fc1ff1471040607d80ff14d214445a540cd96b62cbc1b18101162e0c7c44a87bb019a047c5828327195e2d741ca8b2104262bac63e91e6864f2d6c5978b550e8e3d1208fc0cd16b6040458b8b2f16aa1d1c7a283a9195e2d72066cb5b063e226481a8b2f16aa1d1c1b183ff15d60c9c0668b0505a60e9c7dd8adc819b0c9c1ff8aeb16aa2cbc53481d516b6040458b831f113240d444b8757112a1eec3a38363019a0ff479083c316160b8451c40cd86c60b2c1f583bf161628e41318b2106220e4c560808d019a2f8408f40cd866a03ec1238add00ba02a40f080cc864f0ffc5758b55165e29a40ea8b5b063e226481a874706c60fe419383c307820b4c8fc8b0a87ff2d545978a6903aa2d6c0808b17063e226481a83170e8e0d8c1b68213160a2d641fc8c3b07862b7458583ff0a552d661d48c8916b90c7e5978b550e8e0d8c36a410196b62d545978747262e2d6c5978b5502021a741b1831e881b0234069431f911e1f4c18f41018e8e0d8c4d683a107460e941c78b0515822d7459082630dda4eec5858add262e226481a8fbb05a228e45758b590c6e040453480ed1692158c20643a787522d741c883a716424eec5604b57880a0a0484243bf86ce0b2c16682d1160a28e4597821b16ae1a6474f8409077e0f541ec81c103fe2c8456e8a69062203ec6308eb8a3f7158482451f99642098c58251e784c62c2a8c8cb5905fe28e28c5d3ff0111451e1029424a26710ec6ac50f58d8a0ce441f84fa830345840c04cc58266331286fc05f20ad312602f8c48a02b04cc80a50a381da2422835c0ef01d62392822d161208a369282cc0e91221415e3538c32a08b05646cc4fe583fe3f9280ac0fb19893f1681794a50cb6434275cd0450da53a7e1b58404856312a415884c09d230f0c115835f25b12dae380857316d53846305866d0cc13826139808e993713cc29647a58d9a1e9264bd39124ce00e2638c57320b2481262cc60121792f7e012945c8dd314fc374856c8eef12a43bb4b6ba8b62cea5b4cb6116c61d0c59a4b3ba75251724a3d0b70f1306b4a95453d8d9a1b2c224416182c205ec74f442f892a14f429f9189085e13c43c448b78b6a2f423c4c49124f244ca274cb6916d61d0c59d44e1a26613a488a939482830cf41a081e5028206e21d8c28318e255d2114c3b11c2e08a424784810022138480a8bdf1b06507c04944e1881208a2268c3d507ae4342207c36b06e6088a1d8c4171c1a1064707906b082e38341d88d830452011c20443b1850e105c70684191c1e41ac0088481012608a420b8e0d0832383c2478409261e0bfc67d8e110c7e0084252858f0ea108a620b8e0d0832383c1d882290506360c83584171c1a009475c42298762163c20b8e0d0452360c012840f0852203c7488fc501c2021a207c3b1082e383420c8e0f00220054229845719f6096c35e80768453105c70684191c1e) (ReplayFast.packedGroup 6 0x30417186091e9a355444f95331ed219ee2da91828c1302243b78809083200949f7842906121822171c015090e0b8c17b80b28c13163c044876d104e1dc47f9848f090210643048575143619ec9218f848c1302840a1870b1d022eac304470b891e1074243841919523e149308f7a8c13123c20e84871afa49846b94543814202747ca848f082e005424384191bae36cc6f184550a86030444f8cf71bfe00f486582f7230616d490b95328a87105c04e8dd71f2a10646f18455014236cc7a28f2108120fbc464898708e2035a173cf45013a028416583ef0812034c464409d81420274770860905ce3c842a1808d1e8a10241f7870a8a870b9c790809d0a863e640508ee11e8a10241f78275127d0b9e04e8b330a8618246268e5508323dcc2478011018e35ac9f7802104fe09a414882e71fb21de440390e68c131204008809304fe02740508ee11e42102442888c88a87150c339809d0a860a3465e8cc1091e120420e84870c7e1904358914522fa1c5a2a1d24d013a330424384811e8a3c840508ee107de102465e8543166610649f78609130d2f86077898896ef3e1422b8d7c96b34bbc4c44b33813a105c7aa409d813a3c84240841708322ccc5ac936b1812031c5bb8f4d1aaa38fc22c8be1030e4c2c7464be19aaa116471f8f5d1df220a43b294a296ef027479084811812055c9b580c7166610649f78b7715263e825bbc09d1e4212049b580c7051230245ac8b33002210640c38b771c96343401e811923264eca5bbc41927de00445bb8d611a3a32140138779100e46525bbc01123260464907439d873a0e441ca894a873b24fc1ce899696b312043c94b33813a3c84050801508323b645998e1b213212ac77a4b338142106476c80430ef60274790848f112309fc303c269063f0a449bc409d8142105c20c82cb0c0e027476c8ecd0ef60c7c33a8039045220560218ede863f028420b809d1d9a106476c84a5066620947e7831f1c3620541c68d30902b028420c809d1db2129420b8ecd066620a43b2877b004200f4032823d16b10c7e0218be5280d027630382cb0142105c20c809d1e9a0c7c7a2840907de18244c38459249a3552385c16f120918262f08c8c863f0b2c20b809d1ece0284304409d8596028420c809d063e3e14304cf4508120fbc13a88c90c1224fc0468904863f0b2c303809d0cea191c22a8f45059602841f78409130e17842f785d90bd6263c4968991132a1c2c42e409d80224ab4448809d0c0e028416584091e8a0fbc464808d1666232404686f90142050c24780110832063c40a826d07160c7a448c09d0c0e028416584091e8a0fbc464848f112202340c390db166711544c3848f09021784321489180224ab204ec0a10596181c2048f4507de23240a1848d0902121c20c8ca9013a3cec4488609120922462478481011a169c321409d883232a405082cb08123d141f788c90c0e050c24784811ef615d40bb8905011a1f3c881829111221bb41c586431d2a471404e8f4f1c95224624784810022106c82e831f0df24c4240acca915123332303c6070596028424784170832224440a8ed91d9a00e411480430cdd224640a877a856315d41584815859602847a2840907de264a3bdc0a1082e106476c84551d9918260b78f448c0f123c24085a71fdd047631f864122fa417206fd05d0e1e1902050c0df0ef602ec20c80a1023a18243038e4b1caa03146868021094a1ebea4895870ea11dee20c80df014204743048607112200446ca80390b4e1dec11e92708ef70474050841901be18243038d951bc637ac05f90fd19ed18269f780c51bd611546f14607883204743048de30086181c6ff877b095212fc9bc88250522204486884410b6a40bc8e746098f5e010c3bd848f0cdd109e0108acd084e10a42548885104a20a440887650c111ebe050877b023a1ebc0108acd0852163cabb94928ef7028406f811d1bd603146b5802108323dcc247844b0ef21dec403876508524f6c2c7823d1029112e2258fd8902b0474aba8dea8c0f01fc04c88911e42028406f8481083212bc599805d23b603443bc877b1f9e1e044038765102a2094a138cbf1ee632ec3038cc91f1d2d6600885a721552cce25788911e42047405080df0f5e42b47e78825066635ac0628dea9123047406f80c91bf115fe91487b50485047605080df0832047404c857f01964fbc023457f8106047404c80df01a204a4041811d0132037c2bf80d0908303b4478411d8142020c06f8011083204747b98e55017e030c6b58ca11e420a145ad85a71666305208ec0a10106037c20b8419023a032c06193ef22790476050808301be106456e94090eda209c08e8841017e325c9f794270a723e1a420d24d01a1047601c85391c95028606f8417002210647aa8f4d094a0284790811d1bae210471f80bf1aaa116400e8c13292209c413b823d0442169c7b34841823a028406f809901a204a42bfc0152215047620c84171e9a037c05d8e3f00863d54252848f090243e4141818303123a346318f5c8143105c247848101421d7c7b340a1882e3d5420c8f4d01be032c6aa84590192375c00e80c31c7e0b2c05040df882e005424380df1e42210408e8fe71c7d047620b8841091e3d5408e88911aaa15fc6eb848101be3c843af8f67003a10647a680a19916321c050876d010e))) (q (ReplayFast.packedGroup 6 0x3b447046cd8e7e24dc9c3893c85c72d6c66494e705c5168e28989b685c70b8c24b8b5b1992047430e8087091a120420e8417090e10642d1801b0cda18dc7db89e5127225244f089ef0bde1cfc4d489cf0d9a3cec6b5843b138a143428188f9137203b44b590370dda096c65389808d9b105c20c86cd18de10ec4e249e586c61cf44ee89e50d321614a1645a3891e120431f8ccd13cd0b8e24b8b5b010e18cc1718b5b0c72168c247841d08361656812826c892f2d6c6648bab010e123c240841b125a125c64585950d924e1c373863f151e41722cac9950c3a26644c9873b0c6617bc2ed898d131e261c4c886990b0a165442c882110c2223c34c86d306520da4a3c88e9087614344c544979756125c5adccc91756021c5ad8c9719761c2c3368d1d29e2301a68ec08716b632ec64b8d1d199a37fe4f7873913d934766648b5b010e2eac65d8d1d0e1535ae20b84191dfa0fc47924b5b99922eac043892d16b624dc68ec66d29e133265d58cc9125a123c134826f1a3a34d631b89369a3b021c5ad8fc1126e19b496b4ccf8d8e123c240841d090e1bb492f92829993123c20e848726a209bc66486c70bda179c65d92610dda4a0a664c48f04de09a45d580871992301c7e092d70cda264a603c9951332301c4c94cc9891e09a40438cc9199a27bc4f387390c6e27b2666c7430e7a27c431b89ea9993123c817826e99834074a2c4cbf810e1d0c39c941113dd32f60438997132a1cd4a0889989977123c24085ed0bce18ea654cca91dee0fd475a4ca987e20fcc7534ca7872246aa651c8db190f1d0c46c4bab823a123c64383731755325e24784810c82178c8eb4c8b891e12042f685e70c7d321e08e8be5190e0dac49b86372ab1321e043893b126e19b464389390e6a529449e4c87823a0ddc5f24c81926e0dcc4c94c6383f62362622c7430e8a273a61dc8f90e8623a25f2c48f17574a6c5d5840497b700542438bd9816607b405b4bab87aa09ba5bbc33f20112d6e49d873912792cce10288d6962f1b243739106876f0d5c1db4add87fa0dcc8f9866a929b26a44d5873513590cd619a894c94f729ec49d4a6b94d6278a53dc92d0e8624e2535c9e10e86264250dc98713521d0c4d5485393d6279c39e8992823b105c640811c90a30bcc46b477b891a120428d85210ac906d6247848d06ee06d4203470b93d2279c3a189928cf7033c46b42e785ce273208ec673091e120408e90308c13236c0fd89d085cf27a43a089e6823b0b2c26d811c85c727ac39e89e6846b259439f896e823b04740e3c48f050209b208ec6730902106c376905d17ed02864f5873913d1027602f88fa810f105c04e80871bae0b9c6aa867b046a221c7aa408785c619ec17380a1083204740438d7d1de62ddc9a34087823a00941738419010e19cc9f7877a810f047401282e7038e123c24084190c7e163c043876f10124fbc2144087823a18240128add010d182624781c7090218fc2c7811d004a19ec4288455257a10a4023880510221c2c3044851823a19ec429845710a1214e1738d6a90a348b4023411d85c6071c04e848f0902106c5ec8bdb1bfa047433d82e7013a33dc22b82e31bfa02840e380110ce6035c46585ef0bc208823bdc0a10cf62b743bd84731dc10b8e50d867b05ce028420b88511d9a35549a3867b05ce105c171885194362144173841910a5286e42881c70022464c20b809d1bae19ec1738cf708ae008442881c70852455c4048829082e02746eb867b05ce33dc22b8dff284e37aa428c67b05ce0274050841710a2375c6d98cf70042115c01e8a1b0b1e39042144a1b813a214433d82e719ee105c6eb803d08ae00840e38011044208f40328765105222146f548519e420b9c0e3809d014209dc4284853a7de0c22428c0d711810b9e04e80a1083221446f18ed90ef6106404e88511bc6105c7a680a1038e0044060804708a60b9c12f86bd29e5214604e8df910a63d1404e80a11b6605e404e80a11b6601f4428841714d63b3244fc07d14d5214e20b8f6310a201f4252956c90a302740508deb1dc221443bdcf2116b63c840e380a10ef63d12428c09d1bd6105c7aa81c7091e030472a885128122c5c3b54851813a37ac20b8f5501423b8401280c11caa4b1474e8cbd013a37ac7a2885304f23e623bdc40914f51c5e1b9811e8e1705cc7a2467b88323e02173c011002a4b3a171cd5508b23d5211ac417013a375c050816d1d9908a611a85ce838f09c47ca80a1013a0b8c1148419038e392c25484171e9a378ca04876b1f9e529c7a281731946329c1738f21002200548c58c3f08a64fbc12f8075284a0bdc1708993126e3a444ab41c7813a3e5413881c70a7237e20e3cf95094a0b8c050809d04e208a41738f211e8a105c00880151bae38fc0b9918b038e02242298d550ed61db47e7882704be4c8c2608075039a509417b89928a871ad41114229813a028420b8db31d9a1dec7cd822885c702847ca8271082e10642a182e31db214e476646098142106476c848f090e03042558d311dea19eca9942e39f2a150c13882e3083214e47c042e3813a02847ca85431e8a05cc17184091e420fbc46480d704e202243b688270ee21eac3b987cd082e004400a848708323d349ef946f05b2114c11e829100ee02dc088933485c709c4044876b1022123c20b84870832) (q (ReplayFast.packedGroup 6 0x543c1118bdb0ba61dec4ef896911ee24dc495822d06ae0e94351805f186516563048087091e107420d85ed108202843eb82130d5e16523ebc0870bda182442085e7092e151c0878bdb0e8a25a44e689d70d4e1f5a4bbc0870ac21ad48218844927f273447fc74713cd211642289d30e7a273a422c7470e7e27ba420c11d0eae043c24b85610c12021c41ac9eb0e7e27323ebc50b0abe270c1db89b7098a20d43eb47ff81da148447b47d5908226ca37fc9c90e8e2762304c0710dfe263c24b8547021e047404384170ffe265c34f86091ebe1c0c311893f11fe26543a0898d0abe26243ea8213125a138c8f847d5931e00444af82232476176c3ea8991108a240a47fc7ff0c121bfc24b848d0902004447f85650d5a49d42f6822291ff105c20c808700e21ffc4cb811d0c123d7c3818f250bae17ac4c88977130d1ffe37f84970a8e043c03885610ac626344c4899300e2263c352811d010e1ffc4ca873b1332138c37392230e2a1ad44af47ff802217b45c346ff892e043c038811d010e1bfc2b086b10e2a263437389990e76264c2ef89948dff01c44c98071132e0474043841d082e106c20c8f5f0e061bfc7928c550b5624f42f185df0ba224b44ca89910e6a1d041b3822d087626644c6898b204a042c28687ff12e1125e24b807111fe150c4cb47ff923631d4474460980e2264a24bc417010e047488485431976043c03880870e160e7424b8cc9082e32a21cec08713da1cf44f880710e16123c30441999296021c4f6873d13e21b241b186bf00e21c2c00d841d0022106c49d8221043a0b4c35c9107204a174436d898314d60c441e0839d045a090c3da87b90fce1d6c3ff907323de0fdc19a81990cb65044493460984d2123c39786f304d902c600a8487016202cc32d9410892f125c3044ccd87e6023a664c2f711b532ee2a18bda994f1ab42794bdb96660044a878bdb0445310e07688fa97b717b44f44b338bbe27a2481c5850b31150e08e87188733179caac410f80e204740438905021e0e6448885430e8a1cfc48989150d524e3a2a1c54312020e64a8789108a87242c1cc8911021e105c20d854311be240c48986a909e6428a481c10f11ff047404384172211150e1cc852112210e660878071120a047404387430e8e1cf4489890b122a4e3c35986b51212240407688df0b06242c10088ba821f01c44828087091a105c00a8487002e043c1cc89110e8e1cf44858915121e157436493871faa1b9c00d8909016e053c47f91071f821ad44818901071e39e471580ed0336237c45d82011d690e660388905021e0474043839912161cfc3ab8914873301c4482810f0aba148448488df2a1e03b4480410f810e1234240856b122615b43a18515122101c603885431666043a0fac9e713d61cd44f4410f80e2021c1cc8bdb021e310c0fa89cd13d6158c39b89e8988701c408e8087082e1c6488489e883eb150c1cc8bdb03ea01c4a8789e097b701c42a1839903ea047404382e70e32158c82689e0821f52942a190790596136c08e875706ee0f6c240839903f207d40f18087091a105c08785050aca442446d410f8d92005400b810f20560d4c128916e875f1cec4f343998a860704038811d091a12041d78719209a159c35987150db61bb45ed81ed03fe243c4b4897f124623dc1cc901497b712341d7811d09021c642b386b30e2a1bb40388417209a150c00890c9121e25a44bf839922c2370a1d7c071010e1234240801105ce15aca878bdb0122105c48789e912d20ebc8904bdb810e01c4173950f0a8607fc5ad4851891a1ab49044543891e150c134807108120bac46b4543881201c442844d180221ac42a1426384ae5562038c071188a1022038c26300e20ddc17a8be484c7123c621807106ee123c94d826880e301c42478c4300e200441318cdd25360dac10e426380e2123c1344071823a0bd433a807117b6098c5814071823a01c40ff828305ea19d4008801501a2134412d80771d3e325e2f0822280e30bd408e867500e21c642c080870022005400b84d111b2534c202873b081e0c1e46e86e7207501c617a8271023a021c33a807117560f6c829865b1d3e123c20e80110836088c13785ab204901c620b8f5f0902004400a8419040a45940fe809100e2236c3818f251b863ce469f91ab060d322e32d826e98a7105c0b0c1610b024112622c2f5091e310e1768268980f47dc134416182c247a25d5cbab180e274c39a89d0980f1cec3a089f0975727b44f78737139d2d6e4b488f701d2243a4f2c6b309e527864b488f701da26da08ec285023a08f4008922092fb1c2c1f2865b0e650ca620e84190cb23eda125c1331cf109161258329048925de21d850b131524f64c388e10bca1c2a495c8e10e1617944d348e18bc2177c50d409d813a26aa366c6cd13e21cfc4e846cd8e8a1ce44e944978e8a1d1c4f64371988a27b43a389d085c7004400a9028846b00442d38222823b047430e808719922d6c24b82e30d8e1aa41b888e10a2a141428c865f220e333c373823512561b34499492b8bba24ac04748e186e2238449885ed136d0dc62d3893d1a6a0dc249ec213191523863638d6b0d52105c47085ed0be2177449e91070dce27ac4d389df0e7e10ec4e6850b138524f662183f118a524ae1c78d6b12e625f421d897691c324ac36689330a42) (ReplayFast.packedGroup 6 0xcd446c806b12920b3c8f787eb0fda1fa43e387fd07ee067411382310b9e29aa0cec7b1033a0a820f2c37103ee24941e2819907d21c2c24386470cae196c5358335046223640358949059e47bc3e182a280d70bdc046806a82070e54370831107d2021c3a18199037a02c449283c50e160d840e480fb02061ec40d1c1a30cae196c53582310669068e11380870e16107420c85cf14d608c4116833514f60f9417482c90132068c3d1837e837b021c385841d08321b0c53586570b9e0d243994103810e1d0c0588925072a0f143f590208163021c0cc837107d21c2c3a1841907ce079465f902f02164e04323865b130227145358b5f066a2c2418886e1072a08c437f808707d21c2c1b8819907ce4e04535823103d6040c09881bd20e6026405887ed28a61f1c53d82d105491bfe47c836101fa1ec43f5902283d70f9c0f58f428c130f9c7e145438a4201da24bc071010e1bec4d885df05a710844e441cf80e2179c2f6810f93ae10844db4091821e543c043874307d201c41b891610122073c4dc80eb1876420435c89d90842147c50d41cf882e106c0b0c6bb09e502460ab808706e206641c983e90e1601c42468481083a105c008841b083215b435d90251302160428b851311f2286c0e78e6f209e04cc0488925282206dc3368c4c821f055c043874502c2043c08e852112ca03bc4d841618e860fa41b8896b01d203bc61d851713710476835896301d223b2087c51510a101c60438071021e058437f8609023a092c24b851505a5125e043811d092e043c304873912da150c07488fa8a87058404386ff023a01c4290824a892f043c0b0860900e2257c07480ef11d2146c4c4424b8d9a26644cb87371319047630486ff02c201c40438011023a054c2f685df0445054e41a8992823b1dec2a1855d02c214843548609021e055c038811d010e123424084170022005c38a86ed02a6125c0488a5d049632a405e81b68ef716042a14497a2c2370c0b18d988497055c00b848d029e105c52e84970496257407488e68dff01c442286ff132e05840878157023a021c20b877b221121160b086a910832c5c3acc3431fa51bfe0b0810f02ae04742468481082e1bfc28d856d0eb2043c30481610dfe146c4b687d781de26ea37fc6ff021e055c0b0877b023a105c3acc7591ebd1dee24684810ad614542b64759821e0eac20b8f2e8dff043c30488fb01d225b237dc9e90e8a2732304d50f02c1138e35a8b16873b21147f64161821e055c038808702c20e744ca89970e6a26641c98fc1021e055c038839d010e05844cb89950e82263439a89990726047420b870b1ebe1c0437d8703091e138c48d8c8b1979138e4b88157091a120420b813307023a143f7856d0f3a06040e184d18a2e23a21cec11d010e01c40b0870b021e055c2478481002206641c9839d012e024417b86750cb644fa1cec10f02ae021c0b083710332314c1c9c48d002e13420cccdff0e861cf44f84161821e055c08e8087091a105c00b819907260c5c35a839d02a62c5c271873d108a26144f58161062e1ad458b81570902105c008809701220bdc1258ca903de24a2271c3170d6a2c5c087815700e2047404384810022266439d898d0c12025c109892d0e320d9c2a3855d043626244c782e50d36138a304c071010e0c5c35a8b1713321cec4c68017021e055c246811d073a054c6294595840223222bec6c90dce006c8834393821e01c420b841b0726257c2be80ef13ca26222bec08700e2043c2ca857d13321cec4c6855d17c1165600d89928afb1b9c36491070d662f821c9c087083a105c20d87470e7a0e4c35984f30aba21144e686c90dce006c2be44d1a05e054a1c9c10f02ae123420b801705a63f540a78fc1092e092c4ae80ef12e9092e1c9824a892f2464077891c85a726f4077896e8333043c0388087132a0b4c2a1855d13720664043810f00e22654169855d137232bc1dbc0eb11f10e7635a908485a721144e786c90dce23fc00d91070d661ad44dc819981de25aa087c071023a021c2478481082e043c24b86090b2a06641ce85610ac6211436486e7076e273c47f801b270e441c268825705a50ede043811d00e2043c24b86090b2a06641ce8561108a1b9c2b1854706c61d1c4e689b10d3640ec37f84e30da50e7620b80110e160dc47af855f073a29ec111955906be23842e88a6b045a0edc3a189bb12da1a6c80583f103750ede385896b137227b435087031866017402f8c3b11b207dc17b8bb4873b1c2c2f185db14d60e7442f88210eb2223c3bd896b076e27b23bdc743244625b21cec39d0e8626ec4ed85850d3616621cec9d913da1a7c48142d399524d9489f419985a6021c3048595023a043c24b897706e201c438584170022066435c82210fae236c20b8087021e18242ca8071023a125c4bb870b06e20b4c0cc80110d7208843eb8c8685a7047420b80870b2a043c24b860912ee3d7c10b8213073a1d0c4ec86231291066608e8417010e1654038810f092e18244bb870b1ebe107420d8a7b06be1dec10d85d1033229ac3a186fb045a37fc4a4902505a6260412187b50fce3f1a3bdc70b00221dec11047d783f60bdc654477b86e2105c2c08ca905ee328a2cac0110b2a1dec2ef8b868ef7182424b810f023a021c3bd85610eae20d23bdc5950c12125c03880870022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c4b6806b132e021c38f81f517560674289893b13b627b41ae8bab0bf249b4194889512b61eec8de894b228e236a0cec09d1376040c4f6896d0d3a0d7418780870e3e07d45d585d10bc2278c4a6822d0d82145c28186d311f6271c44680fd087621843ad87230b81027608189ed12da1a741ae806b132e021c38f81f5175601c40de89e30da6223443081e5127608b40f485e1129a067422b809d11b617041ba820323ee19244ad41e98bf2147c62141e5810e040c38f81f500e2178c2f789db084225320dec103010e1c7c0fa80710ba206f20eac205081506f64ed84210bb226aa0cec10313da1a7411680870e3e2eac82082cb00d6265c07780ed122623ec0fb84088207543c0438103033a14544db87ff12d106764f487371399040e2f585df0206276c0388011002a10644d584211376175c2f6851b0a0a278c49d8077013a06f44e341038bbe021c39b81031392543c29085df12ce14543ea41038bd6021c39b8011002a10640818199033a26c428d850511de17b44df85d7126601dc4e5805f037b10ec6ad419daa1e14542ef819d0bda24c20cec011047a088a0ccc9a10a2a266a081c10306ee01c421085d70bda2694497950f12c20d6411680870e6e01c421089a103321ef4076824311d60b2c8b2419990d6340c1df894e82071c7c0358071010e092c28a89931312177c28e898f014310844c3406b80e2021c1f4806b0e3e1ce412581990142147428a85df135626ec21089da80d701ac4f8808702060fa44f68363033a276c34c81d506a206f20eac06b13e2021c081837107d227b41b1819d13b6075450d8509138e1a6435f9411247a249c4c183c5062203fc3ed80870e16073c2f78a7a83ab27b40388087084226ec936888d1132218480e81bd2822249c91e898303aa140c4e341d58d7e03fca3e8087083a106411385cf14d610ec27d41bd8e16191c32d8657066a29ac1189060833b067404383e9020601ac4be89f0833b021c1f4810300d627c438585d114d627b41b1819d037a29ec0e78a1b00e20cd416881e5129607a412482150c8e075210ac7bd11321ed443085bd0cf21b4a0f4c41908b6115c46d82f71e0d07961b18c7d06c61ed43de87e711321b4c20e841b0cee1a547e390251305075631a8cc90ce9073e385822d045629ac1948334837b021c2f1870a833b040c04383e90bc21c2a081c06b166601ac038808713b6040c0ce86fa820701ac4ed8071020627440cec51d1356108428a89ba820701ac4f885d713c6276c038841d083617b42f5893b135610844dd851b0d5a23ec81281d5130608b436183c10622146c47d836100be14144e380fd0f1a0852048c6ad24e901ae043841d08321d14048806b0206067436686fb1f721cbc2ef89cb0d0a1bcc4e485ed12f224cc1ca835f045a17ac4d084970a3623bc02f905724ea25920cec103012201ac0388515039e067428e83290426142c32d872f28221b6c37985210bda07940de83c5054624c44da88ed135e07a44ba42a3884224d44ea88f1138225ec0f4c35f045a03f421d831121e90796497899b134623ac4ce8973134a0d7c11686a101fa1b142628311078250da0cec1cf00e2043c0ce41cf810e0fa420e841b0bce1aac2e985210bbe02844db893711ee277c285902506be1b0c11689c312fe131407e831107820ce441f84f9087624aa081c09100d6021c038810303d214540e781e5014214742ef821283cb01c424784870a1640bca0886090db6148428e81e50ba6177c33241e58c8e07944d3892f1336268c4ce89730cae1a84262831105431f444d241e5821e195c150842112aa24d44ea88f1138207944bd42a192a224c44da88ed135e25d40f2c2d10d86017c07e81e4839f14742f681cf134d084e4d689dd084226f20f4c0870e8a106436686fb12a6042c4df85ed010e1bec499835f04560b442eb85df0bd6272c4e489a1092e10ec28d947911de21ac3de94f68207024403580870e8a040c37d8953123e17b449982d1010e1bec366841d0836175c2f589cb13421b0c24b851b0d5a23bc81280fb00be25e40f2c3111d21040e048806b03ca17b4048806b0a2a079408185df0a3a01c42eb81e91366255449089a3126a275428582cf06be08ac4e080ff098a10ec27c8521107a23c43dd94f683d31a7c31181e90842084a0f4c92f129e07a44d2421392a224c44da81e9859e0d7c115858526bd07960358087083a106c05089571246145428583c3136e270c36281e513ae179c35589370a4240941af822b05a223dc4bf81c906220e540f487fa83cb01c4210819d8a3a269a081c09100d601c40088015002e147408189070bbe474421085151211040e048806b0a3a005424380b7020606742f681e4833b25040ce88ca83cb145403881e5119e10842ef88d283cb147403881e505ee177c28a89450842250a0f2c011002a150c06a41bd9242108448e410383f6230c0fd88bd012201ac28e81f703f6070446588b901f617b445f805f04560b443c840b1934a176c497406b810e1d0c1f48015090e24443858371033202c403589810de61cbc05b81031292318c46c819d85ee1032081c48f2a0101ae058808707d21d0c247837d0dc20e540818c3b00d60d7c1ab8a7b12d6084c136406b810e07941f48199037a53c40f2837103ee0c4449283c507d21c2c20e84870832) (ReplayFast.packedGroup 6 0x40c04e801513d60f6c284811f0d7e270c08582cb02c225a40f2921f12fe243c1c983110a3e23dc1b480fd0266248ca088647020e026486582b905f2255c49b822b265104ce0e181331cdd058608081610a3e23da0b0c10101da168a098c48f0345047e05089e68203042c050810102620244081848100220054243816112720dcc17c811f05e202cc049825f0cf505860508101026202744f58091091e08f40b0818103470bcc1344181814223620b0c41d08322ea2098c091013a04044f583db020601ac34b89a702160b2c203841d08320dd464088f70dd608ac11689571f72277a080c1010217024408184088203311404840f991a6232c21088ce81d30b4c4d840a181220ddc081809d014203a44f540a18122040c04e80a101f2042c08085230a3223f407689bc82170ddc81982ff0bd6232a07cc09106ee03e42f585df00361b1c0488103013a01c4247848d042625bc35681e523fd03e6048810301d30f6c20340a18122040c00d86c7013a028422985df00e21a143569011042502860da9106812302740358071083a106c4cc809112be02844c985df0bae0a944c7899111d20d6c074842113121ab481285ed12e224b41cd822d21bd03a603580a101d2123424089870a32159411340e9814201ac048895f00d614544c4852101da23a2050c06b0122257c04389950e822634074898b0a1a140c05040e9810e01ac04e89990122257c351870b132a0d743a0898d205e25c41cd86e101d203e465e81eb0cb604c419a83c9241641ca07cc0e900d62654043809112be1a8c385835d0e82263407c8a1b00e2246c28b89890842263c2e88a6b087621e441b86d281d3021c03581030122257c4ca8741131a03e447492a11312160c4af855f01d2241207cc51f0a26028647480ed13110246035841b083a02744cc810b204a25c418881030122265434b80870e8226340508b210d920c5c88386db07261afc385807102c2246c65e83e703d606dc323865b0cae06e44748099066a29ac07c8369079208c43f285830f8a22942a382cb0e1a187401c41618836107404e806b1332042c81281030122265434b80870e8226340508905091a12040cb8181038623a428b81f6821701ac04889950d2e021c3a0898d0142241403886bb0d7226244c784211436147c12440a180d6021c04e8999021626240508a1b0a12262c0b086850c12246c07f806b132a021c38585ef21aa29ea0b0c995143614244c586bf0e160c5c364841d0836441c81286db12e20c4449e85ef0bb2263c53d8a6b0b0a0d9c55194c2814301ac08580a11311042e20b841b0abe0582050c06b132a021c38580710842263c35c85e314f647c444a87bb0142420447440a1810e1c2c2f18a7b039e01ac4ca836700be091a048c06b132601c42ef85eb012202844c74103813a01ac24684810832040c0de8999034626344c985d713220a94474824b120a082c2b5854f0216262c2f685eb05c624b44c3805f2265092e03581bd0206264c2ef898f00e2092c04882a2814302844c4424b80d6040c0de895f0496089a152c5df131e01c428d89890842148c4c342279326177c4c78071044e0a8e4c484210bd6261a125c06b037a040c0d189930bbe263c34f809d1332175c4c8848d090215940c2851b0a323f0447485ed130e25c41ad892d073631220d1c06b037a068c0de806b020614542ca89051312092607588e883e307c4472890101d6258a0f8c11d121203b446f41bd820602740f8834307b60f540de89850d5e25bc1cd808e83e307c408183770809089e20b841b194d07c604e8c4513d61004399848f22ae0b7c137809d188a40bc4f5419d88b63562081c09d00d606744cc902f010e040c3a0806b033a26340f881ef119107c6035819d010e040c3a0898d038206040d1c1fb11910606035891b12e21b840438741131a2414590838102661fac3f7879d030215444c484d107960c4404e806b1332021c38580fb0346503a0cec087020602740ce8bab1f8a0b9a0cec0870e82089c0ab81c1091a005c0f882050406053c45e88dd117206747e088c6833b03ec370819c844f089c0fe82051175089e0088015002e242c0fc94d283eb0f5474f4103813a01ac4ca89ef07b6040c1b5840500d62654043822705460b9a081c06b132a040c1258227122225ac0358995010e0b9c1018248820701ac4ca896b03ea040c47c424b83f223620fac06b132a02744f783db226d040e46c81f920b1027603580870e3e040c5d581f5013a1cd44ca824b0547081446c424b810e1cd41138408849303a447c422785fe23620f2c36b07aa101a0cec39f1989027604381030e3e2eac0358997033a26ec04e851f11f607940fe821581d6244a0f2c08702061c7c0fa8bab00d6265c10a81e520e1085604381030e3e2eac0ce848d090207de2b68582813b06744dd806b132e02741b5808702061c7c0fa801b175601c44a6842113b61ae40de921f03d2080c20341e9922626ec07588fa833b040c0358997010e1c7c0fa819d03cb0bfc46d419d8e3e021c08181f5003601ac4cb809d0d7606f45d5836b033a102a0dec48f091a0d341ea91fe833b081446d409d820627b40358997010e1c7c0fa8bab12da0d7404e837305f6176c4f185e313b649b444688611a06256c1eb811f0dba07f447d80e91225027649d809d1376)) (q (ReplayFast.packedGroup 6 0x14ac0dd82a1810e0a84151c33513d50a86050841b08320bfc280834106961012114c39d010d03be07782a3045101b6365806d0f4908a60dd809c81df02c419481bb042603bc050822916b20bfc043873b01f203a2114c73d010d07562fe82290be506ee1ad82a103760c3c2fe80a100d60d5c1ed82f903a90d762a5903e86b706ec18782e686af01ac1b985fc86730ce422b84551acd0ce66ae845b1edd0ca608780b0862f107420d8316861f0a840dd80b10eb2089c08742a185421d6418842e785ce021a150c09105410c1e19f836d03010a864f481bb9f8a006c05882a100d62c5c11383110d6a03bc5ac8307061e06ec4b1430f81620c1c21081bb06ad0c1e35a830f0842258c1d083a3060e250a187c35707420e8c4a28307a3f62424210890c8543006c150831100d50a8615080b10036263c210830713110a8600d80b105420c3c043837106231ac458b430f8036272421089b1060f089c03542a18036021c1b88747162e1acc35880ee8497006c18740b1934e006c15080b1060e092c187c30f00d5092e05882a1130e268412589a8860f261c4d089ad0e7e021a150c0b101420a84098830707b63f944d3801b162e1acc354852c860f0a8405889a1135a269c043873b135217b42ef904d05fb004411142fb812e4782098c1310141068e17581a282630bac09880a0816302c44d342a1812226aa0ccc2ad0596102a058c0b1125e06644d483670142021c04889ab05f6268c34c86d3112a1eec15082fd0c6e19d42fc8657135a1cf48a3898685fb26a44978941237a253c19485f88543028417782f7129e34044a04199925e028400d8571083a106c36385210bbe142c0cc809111d6268c4ce86a513560d9407e86c5098a1aa458b8693135a1b6c376897306220f340f2898705420bbc17b894f128208aca348fc6854302444d586c70036107420d86a90d261bb44b982a10c6e25041c8808e854302444d586c70036107420d86a90d261bb44b983110db6177c4d186750c8e175c15041e583ca0282058c0b10bda26a2058c0a105fa02444d582fb134602c407c898681631a6404889ab010e08f405880a105fa006c1b1873d0da626b4446888f270e2c5c43087d3129e1ad4118896120c23ed432389410c6e19d217dc0a100361ac40438b17135a1cf44c381e585fe03e6102840881df03e44dc40a191ae079418380ef119e235c00d80a10d662c5c17d8b85010d0c1e28a833881f326a421089d881df135c03880ef03ca0d6c290830701f10d6e07781e506b6142c1ae830709ae0bec038808711a6084c210873d13510d76050841b08321b9c398430785f6021c43388d7060e02821adc0ef09ae235c0f283390a5103be17d81e50a3a147c077836106c623e2077c0a101de0d6c35888d286b70bec46b808706b61cf42f089d886b7235c00d80a1162e17844ee43578d621ad44b340ef8d4a0bec46b81e501420d5c07780ed11be23e48fd86d311c6223c3e98fb486af163c46b81e5014200441ab896b11f203ac48891fb19120db4110435785f6021c39e835b010e0bec39e835686b7235c00d80a111ca138c47e435783ca028407588dd117623143738561206d0c5e18b86b50d250bb6373928284971d1c04341e5810e079417688c9049623421a8c93f13250bb605086a905da23421a6c2751dd50bee0f288c885db079446480a10e7e235c2be88dc84971d1c46c41e58142079446786b30496004400a801705da1574a6982fb067a2f9217dc0a103ca233c359824b010e101419d8377162e236439d88dc85db105c20d84f284970b2c0508071055a092c3598b1711ba0bb446b82fb05ea021c008873b0c8a2362176c2ed11a10cd61d789cc861f1aa458b42ed83ca233c05082a3882e106c2ae89e48497079446742278d662c5a101d01d10b5079618780a10406079446b864701421b9c364841d0836006c32b869311aa1ac435486b511a62364462885d0cfa488a101c8dd11ae135c19a88d100e20c3c19c88d906ce092c2f085d111962354113822d111a225443087bb048e115c02f85c1117219241ba820323e6230a125c4d7066a234403888d301f20a8c461824b1a06176446a424b8546230c26b833911b20c3c43588610f7a22348de824b118222e417a916485470bb41eb83f90546231407688b8867301c42ef851d01f10cd603880870e76236446b85df0bd603e2187c4d7117e235c2f180710bde03e2180c54908f908a620e841904510bc61b48361132902ce5bc80b285d30f748d742e59c3a1154710406b80d602444cb409d812202744f842e39b561c1c6d141bd84f206f216fc02128850b4e1418c00859f0d7c63e42c58e361e0a152c6cf15890a8e1ba86dc8207008c081424f8b3e49e2125c36905c909262d6914283c7078ca77413d850a04f211dc3772065089e34d91f083ef0b1412741eb896217320f2c3db2035024637c8090814b029411d41cf88aa42ba0e1c24118c106f601190b0836b008c69d4181984a162a0b0c61d060104ce2378c1a823f05c4549410b803e54fa083c4a71a8d00ee0e0803a820709e4878410188264cf2050c8db0123024404380a102020b9c08582ff0022005400b88d90e82534a080c1010122040c04e810702020284048810308120ff416582ff05da236445f88c30d2e44aa083c40905fe2372080c1010122) (q (ReplayFast.packedGroup 6 0x740108da483ab129422c822703aa369211ccec51b563ab401081d4846b00841134229a06e087a113c4a508b2085626f8ffc8427129422c809b0ea23ff418d882510521a942c2822d10221d942cb926316ea0b7c42c80fd0405082e0bf915483e31c042b990d9098107a622d875083ab0384609411d8a5a047429541d3aaf61d420e3c5a7191906ee2b98ed882c3191c8d18da7095605849168ed482c305848c28ec0834b03048938d2e834718441374199817e02ba0a9c313062a1d320a6d0691c7104c60709408823b1adc898410f871647f207cc4d7290103be78080e98072389205bd343020d02c62a0951881430ddc35483d516ad0276003823900310246003913b187a3f0a046c07d17724f42038c17304f20222035c6010006189a008c4592031001e0388011000e01aa043c4a5034a4d14220406f894a17d425e40178756074a00ac0212429001e04880150022001c4f68519002203a2003c6cf0022001c00b80871f8a2eaa00bc6cf002e001e00a85150a26001a00ac0a1026203e400a401780220b9a00ac0150022005c1734015802a0044050848f034602444dd83db014208ec7f281f9042a23ea00bcfc5002b0274008c017002a01bc008808d010d004600880a103f204c420440979a3235bc6968f411a11004605b80b100de005400b80a1091a120400880870546054ca128519012e159c193890e816f005c2f580b7016201bc00a80a109020044043839d284a0bfc17d40b7816e02c40378015010e0cd41ce40b7802e17ac058806f002a02dc0438b930332054a05bc06f002a0a8c04340b1816212040088097050e1c640378c2d00de005400b80110a3202dc8268087054617bc64b40b780de005411440b180de005400b80a1010e02c40ff8523073902c6043806f002a005c00880b7041602c415185f10bca413411140b1802e02c40378015016e082c05080110bde178417f8ca10c6e088205bc087014207b4046c1530bd60e72037c017002a01bc05b80ef0a3e144c826851d010e0c3c046810f0e7a0eda087c0eb11f903be03780170a3e144c82688e9131214741788509131603f4826904b132902de2b080a103f6160a037c0a100de005c28f851303e102364de89b90e7a2622037c1fb038d005600880150d921b9c18b801700de17a4112406f802a1b2437383172ab1005636486e7062e005c00a85ef0bc20bf200ac0ef0eae03bc00b80a1002a01bc36486e7062e004438a86b104450056077801500721b9c05080d1011a404400b80a101de313c04386c90dce0c5c1a8890f0a26080408e401581de005c2388719010e02841798351090e0b8400a8fd5016e160413f80ce81df120407782cb0ce60ab41888bf681df005c07785ef0be205340dd851f021d06ee36486e7062e27820a6c61d0cbe089a087c0a1010e0d441ed8fe481df1b243738317046902c62388017821e1064058812b000e004400a81bb00ee17b42f3801701de001a00bc007002200540dd80770bda123c24385dd0cc2028400b80cb017e1aa4363814d220e1bb420d8253010e054caa8837a837704a400b414d802e001c05880a108320ab41ae80bf02520b2c00d83450686123c0088015090e01dc2ee86610299043e087800701d21aa400b86c7016210643738b17062e0d74094801b16b5043e00b80a103f607cc0fc80e90162004400a8419021e01dc095410f810e001c35485ed1082054a074c06b091a005c05081f9090208142b581ff000e105c20d809101d21abc279809103d103a6489800712da21443eb4017800e02840488017013a01ac11d82ff13d1005e00b80070142123c074810f06ee301a087c01701d2001c354848f090207540dd86e7049618fc08785630e2506ee003808703aa06ec2f68212837706ec003421383aa005c07480110441075600b80e9000e177c0ea86a9162e2a3c3ab41d5810e054c0e3c5610b0503a60438007014250940e380e90c72177c38c87570ac2054a0e3c0870a2a0ffc2b186e72092054a074c0a1284a001c354808701622d640e38b1701d247ec19441c797460ab2095d5472ac5043e00386c7016201ac12583170732043a074c0870162028410980e90e7e043ca1e8b58802f021c00b801b055a04ac61383f5132506ee0a980ef8a2a0ca200bc00701de1aa458b80170142123c20e8487083206ec1bb840923ee0bfc17c9425080e199c1cc83492a6106ee07780070d522c5c04380170376001c00b85ed0bbe0bf20ddc1530a42145408e890e83331b1c354841d08361a4c37681c7081103be003809d0dfa01aa00bd50f000f06ec0508087002e214c1518205000e0be420440078376005c0778087054602844298205091e121c20c840905d64b54003818082570cec1a18198802f03bc0dd809d0c661c640ea858101de06ec04e8633091e005c81d86ed01421f3c8f04017837602740ea8561002e03bc31986b10bc640ec376812b010e02c4050848108320bfc17b86711812098c187835706720a842c08e6d08aa116c6af803b1a490d5e0088015210201da187c91512221cf448242a1958202820eac1bb010e02841ce82ff03a90796012929083ab06ec043839d01420a8420481ff0a5503be0dd81d501de08a20eac1bb0142123c243830f040a07942fe81d50e2e199a187c1bb01420c3c0ff83358142021ca1e82a2861f) (ReplayFast.packedGroup 6 0x1a0c07b4381a48e3ac21bfc4a51a5a347c070927708a645aa1bdc46f0b5a096c1b5954f290253e4a14436b88de3a6a1b4c72122461efa0d2c1a5066a0da48c08ec686d302f40d283351d8e14e413b8d1f0056096c0e7435d84f2023a19ac1bb1b590ca612a802b10d20c4435e949c844f2f8c77441a5817a0694691924d1d91069605e8329044e4e4422a80bd034a011a113ceeb249a009422a82271a3d0ca60dd8daf017a06ec9268ce28623097c98e42ff88aa320a17ec573010d07562da866a8377075424e81bb05fe00a4a0b41d5aa12075211dd2471dc907560dd82ff03aa0da476980290086050c11d8c1f04be09fca9092fd031e0bf4229807500f20aac77d42fd890a19ba11dc23b08aa2a9a179d19b284d08ee0218ec508aa4de4148958925f907561b582ff03aa3aa41ae8ed083ab07541b4823b06523a9a11dc1d506d60da411d833483ab0bf4188836b05fe07540478eb10e0e0bca188c3111d590dce9e1809a86d70bfc0149255037702f40dd80c71a550d362c79564861f1efc69841bb83763aba170c29b26f106ee0dd82fd01aa41a47698ec705fa06ec06a82e106520da2178d21d10490b8625282fd061e0b84926834d06d60bc460c8ecb174e000cac392c285e3010c22a937905360bc477a436b9de23b24199d0ad269a026a170c2fd094a0c3c70c8e0d0666209c83a82e1069a385c96183638b1e096caba42e180520b821adc45517990d5e26f841121de201c23e8559239a17fc99841bb83763aba179cea91d4e115475994270c02209c83a825b098d06ee17e80d506c60754a84833506d612a411d8eb71daa0d34383825b05e606ec26042f386b6209a11dc08f095208ec22a8ec906ae1c1c41390ef20ea44d423d82f302fa155a11dc647095212fc413880720ea0d3411d83718e0e44d423d817d06750dae17e8e0f1c1a0d86252836083ab1e6417e831106d607546108ed71d6e0c5c76a41d585fa0dac5f8830f06e211540ea809a86e33b2c60c83171d910dae5f88e0f1c1638647068e170666448cabf436985fa38521b1c2fd249a03520eac827104a201c7e790ad03a90c465f883111da10d8622a8c3086bb3b5417e8e0f09523adc13a825b2aea163c6388ed886b741d48b6957486af0bcc260433b894a0cec25f43518d0e209219dc827104a43bc83a85590d0e18b219ac2fd1da23b14709832988aa205218fc68906190c5eabf827500050c563df87050ae64492189cfbf04d90c3e7058ebf061e3ad2188cec51c263b9c187cb9721590bf68d182ff061e41a417e830f05fe54940188143185e4bca187c30f0c3a00e4763430f85fa21bc17f838d0baa3b2217fc0bd1a550bf605e80b91a55029e003802f234e46bc64680ad014e298400c86f509a6417217dc61115910be62d08e1085e715cc766423ba4263b220ead2131d9502f605e918503a9058618d823108b252449bd83650afd039e17c81a0817b039c05e8da51832307411d81d51da6129422c93df08e620944148fcf0eca4e9c9c88e0d02c23b2a073c0bd047607541658ed3094a116417d84ab008e360c03f8ffd242a039c17942fb817a0bec0ea8ed3100246049c88db085f702f411d81d505963b4c30e82628543033c13d420385162e0c3a7867304ae0ae476140bd854212740ea82cb1da60a24017936b299202f473780810406383400f80db05e700f422c8413110a0c6ca48937b104e08b41b2800b0486162426587b68407075412b82f31da503f61b280fd0486080c3da42a19da607541508459094a2214412881127423f3c01e841304ae0bcc7628ec927223b2c25586012236383403f937926461f7414f80ff034214c417cc79f107613da179c459094a00840e942c5805e0a3412b92208543075430e82cb1da6007c7638263894a11643a88ffd01360c6ca4885850d4a20a4116876526be0d9416f4229893e0a343af82570e9e169c307822883ab0a841318da103aa3b4c2aa91711d4d098e1508ed303aa098c97d8ea685433b4c0ea82c522e20a82178cef10cea3afc204827507e20a0c58042a18542116411d82271b4a221401c88251b063f3c856842685430a841788ecd0072026c4128fcf215a386a178c2a104c63b2444288271d6a41d413a933e85430bc4131803d08b20a82178c4591d9600e42138e1885c714942f58526858b075476982e3058a461c75342c5858a15546d042c5982200bc14782c51d4e007c173c4a508b252443a8823d0b1e0882171ced303aa0b8c8c3861d04761164a48822704263692171c1d5005e0b8614794c905a5092e3a88ffd0d4a498a0eaced303aa092c1708da120ca3ab2170ceeb110a209c3b68807236a36ac170801f00662214413876d236a36ac5d78459094a209440893a110521d9441687cd0fe641d418d86c3007a5244031823d047e090407e85ad05ce088c1108da305c60c74138862d10ba21ac3f283eb05b20f241da42e7aafe368a170c45924263692125ced303aa007c12542a3a2961c9a125c24b1ad25242125c24b1d4e098e01084a508b21eba125c24b04c600f422c8885104e201c90982a1a296441418f8e0c84c7007c12584592922221411e882720ea201caba858f08523b24765957f1d69092e25284591d8a08e601087ae83ab15140ea422781c211ca0eac1c71da611642528239047607541138ea68477)))) (q (q (ReplayFast.packedGroup 6 0xf5c0a183af006637c42d683f908a6116421a8cef04b606968c280d3034a01e21fcc04326f20a6c8c28dba87af050c1d78d8d1b2615d4a3b85ad104e43bc86e8ce108de520426b811b1b0d0ebe1d783d707fa123c12d802b084a15d4a3b88251f9e1294a538601105a21fc1f6807f104e04042998811100e41d4877882f0826010c2008455010e50842db84cb02360fe47f184230ea9132e5db8fe3291a4ac2212c57528ee20947e784a5294e1804416887f07da01fc41381010a6620448778043114636d45d98455010e023c2129420891f43745448ce8884b16dc7f1811a8803370c78883f887fb2a246ea43d7808601fc5e58df11b9e1154199843b01364de46dd8cef104e2094148880702023f3c408827d256214bc64294212a2e163c2d5859f1b3a13d421284010d250ebe6c6835f9512362213dc06d2a1209ec1af8575075e228ca3b882721de41d454483d704b655d42c783f9011d0f5e2ba83d704ae55d42c78e6907f23d121ebca071a650ebe13d835f094a0ebc544848f06523c121d7c043151238cc6a9435f84f600bc0a183d7075e0d7c2658eff0512031c9b5848507fa114c34044cba15a3f3c41281071eb90d7e1af83ae89271154225c4a503a50ebe1d7804300fe1154199843b01364de469b8b9f104e2094148828904ae201c0808fcf102255d4134852f190a50842c785ab223a345427a84250803038c5c543d7894a3d6c22a841d1ae20f2612d81d3804e074a13dc27b07920f5c19484a51512387464c8e2a87af15d4a3b88290eca2a24a5b8cfe87932a2471e427b9c6e396c13d835f84b60d7a1c0c25b293a21a21afc455284e0d36413880705430d34aba427b88aa509c4148765079108a61e6822904f601b42a28dfb1bde364445191851b7d09ee1e6822900da09ec6f78a891ba509ee1e6822900da0a841af924d0aea033c1c088a304f633941db8db4870337541db8cf486bf36241c0924d19c10a866f88d8d1b9e0ccc6dd924d054108a6a8483d706be01b4114840108962a2471d88a31e060ca614480c70651112e5448d5087cb543c2fc435f87ae01b41148fa31cb23d646b783331e36031c1af936b104a12147e7844a8453493411443d780da00f4719845900ba01b411483e51cb108a6806822901a90f36252806d079a0f5c2498df70956101c6de44c59b6a32646e14493879a124c26580330b5a15142628cf289a7069486044d19bea491c678449380da0f5c1e6847309962a24249447388e6374a265c06d007a38cc1ebcded079b01b41e683d72a12187425287a109a212ac20d84ca89a33d843348d768997101c78043d7aa120f3426581c707ae55cc6a844cb8f4201b2263c02108b21294a48822d04950f36a8483cd0c3a01b47cf841b140e55cc6a643cdaa12071c1e68f58898b11bc024825b092f52040d280768927493467443f98e0e3ec41fc448f99323cb2246c8290eca52d21e6c099079a00e2243c4b5073d12068cb839088fb461c6ea4473883637ea1a8c4a501361d441a88ffc888300e472f42138042084a21ec453265510ee1998601094a1154a13882d10fe0fb4010954302c110760218455228204643b187612766201c34393e4883712ac01c43d78baa0f5c01c43c3878633347904419a5f63d8a20bc5791a190ede01083b6881b23cc7ec440b81823c02203cc99011d10065448f6487ff2a2471d43fd8086181a1dfc3bf09810d7e22a84a51ca612f2167c35f1fbe0b3a1fcc70715b50fde36186c508790f961f284591f490f96021948a87b742b414d8a0287af12ac6bd41618086509c41293791f9e058499143cd9f4612ac72c43cb8f7e35521d7cd4d08b244bc1d742638042098a1e4d2d31a090f1624f86111fdd0f0e1f78fda8783186c74343a7874e52ea1dfc5791eb90ede08c8a9e876b38ac7028535062a38fa1d7cfd71eb9041601480b902090e06010838082bf05dc0af8d108733020499d43818c3a084e109949082675274099406d80da3b4a19ac46f0b5a5204356825f06690dfe23785ad290217f435683358db20c8c9fa423b88de097c01685ad29020696a7c822280db01b48c281a4837715ccaad40e7808601fc2528413284e0bcc9bc8827104a0a7c0808fcf102214c4991843f01fe039a05ec0d306f501b619a806d0376069405e80d306f608ea1b5c6cb0d8e17e207bcbe31dc501b60d280bd066a03dc11d846d009200b40a1863d06d6096c2d681f72216049409685170a3601b4a9792e927d60b1a11dc4a522e234a4606948681ef0cd40d280bd047603dc68f83991d6503de19a80f704760e040d280bd06fe11b430e81bb01a6553c12d85ad0c7a146c975438181ee06ec06981a5017a0dec697423b834a02f411d83811a3d08ee19a80f7034a02f41d783b520d208ec9238e170f5242b21dac5451a590ebe69792471de1001e00386e8821b001c08643ab800e29821d1c0071ced0e860038b7a873f001c870439d800e42ca1c8c0071fe10e3600384928033001c00c40f781ee0e4475980bd034a0cd41c68399a0d23ab41c9c6012172023a1c8c0bd034a0cd407b838d20d203847768ee30046051e300807d094a2cec0a3945c871b347c697837f8c02038403e84a522e234a401194872746051e85e81470ed503de19a81a5017a0dfc024906908da49dc77285ad04b6442c31e811109ae) (q (ReplayFast.packedGroup 6 0x127414183051a723c7c1bc9427104e201c15090691c390c1669c939d1c490bce07881c100f2018c24e8439190a3f3c4128fd71e424dac09bc0c727220692078c439045e01b203cc079045e018c21c8799059603c43934079887208bc0368a0700f103c68a581a480f3018c25280f1097e20947e7882d0f9a209c403822f00f204dc17982a11cf10bce031849d179e03c425284bf105a1f3421c822f00da21cc14882f31c0a010c170848c85e703c425284bf105a1f3421c822f00da1e1411e834c826f04dc04742a1804e096ca554137894a03c425f88251f9e10e4117806d190a209c0319075105a1f3403c8807093a1e14439823d179e0a4413a82a1220a2eb471e4079805e1874165849d00f2344c627941680f310e403682cb190a01e409b81a480f3187403c8039060904dea5f887281e303c497d806281e3018c09b822f093a0c7c09b82f3059603c218fc02f00ba0b2c1d742f380ba08bc0a182cb091d0b9e1e1840915c104de09b82d31d4504de03192fb00c608bc09b814305961274252828305ce0c7c1bc80391aa10b9e017828301260b2c06a82d3079238ea09bc22f087201b40218c8503361de43cb80db02b204dc1be82e1235e1f3c30b8fa8845f018c08ac189093a43e2078c0391ebd002e00f803d01b6020425284130015018ea8480f1027a3d5a005c885104e2094414831b001620443b293a100c604542c4822f010231943ae883d10d616f4080853709ed0aa6146923284bb468c67e413d810610e4028813d087208c6064936b090a0a2401791a3233a0c34154868f0d0a0ec412b90e521020c8c1a0825d01ca178400c954f00b504f607880830872014409e82d30462036c0b295090a6a12942098f0305e61f047828d33007a452c30b8fcb1c3908c6a848e70827b08c409e9509094a3a2425f882720ea0d6c702804305cd0d6e8a58e8b2afe39e2173c2e126f20a44246413da01a031405d813d1a263814993803d05c23a2a118c4a508264ff43cb8398839715d403640f1810610e4028837306b611f420180c92422055c0178289094a072ca13882700d2009c06d875105ce163c12b943f293a0c740788111238635b20e5c0c903960a2401784a5004e1d44173858f070208c223ec35b008603249b5848511210d6e1b9835b045311f43e0822888fb1874269843b0926096c23e44d38c3a0d443e0847c84632e7c6b891ad1a0906869918fd90ade50841e7823101fe0684432879e8807468c703435b84260d6c68b92571d450d6e1ad8403093e3e745a4808e880703140148093011e0a1c5a48f9c86b735b4201835a899745a48678cfe898f0a1c308907c898b0a1c17d4497a72238f2247d00d01aa0c7e147900d014e184418f448da20a3a2a23ec0391a6e341419988151ae1112e22a84591a9910960e080e6884703148ef4351804211641a84401ab1243e21ffc459284e20947e791db08763bfa1fec459284e20947e790ad1c7608d472c43f9898e0c6a1ebc4731bf6374c6df83331b210f3620483c314410d7e23e90eb076d069601792f900df00bc24e84a500da069414482570f264daca64806f233243942d5859f0662543c1918341067e0cf402d85cf00320424072868f099e32e4345829105de3f642fd8fcf08a62094693852680df12743c9806f1c7a437467f406f893a1e4c1af802f051253249b58257233243942d583312a1e0c8c1a0833f067a016c00c810901ca1a3c2678cb90d160bbc293857100de341a0d2c02f093a01b40e381a5075f0354a0b435f88aa116467f4305940e33f20d2c039140e353a03cca071a7d01460d28051040601e49c8837b01a60a8e2d6846f2902096c015804909a5041601585ad04b6041203cc20300da0a8c0d28051094a52ec9c8807904f711546e8407984f6026406988251f9e1294a53881104b615d4a10847100f228bc50285210a2e28d486a8a2c84f709ec9c8830506bd09ee9268d910baa374a101c1a500a233c403682a31df209ec03682a3094a52ec0d2939100da069402882a3040612941d78ce51932339a1d7c8290eca52dc03643058c3a129401c84c4840720a43b281a500a201b410194b719c1080e414876500da0694028830504060f32182c8290eca209c877806d054615d40d28051060a0ebc1e6d4b719e50ebe25a860b0cda49045cc928509ae1be42a94305834a014418280391ba50c1693381a4854706940288dec84f7010c246410588de125a028c10500da0c149c880510f320a8a028c10500da0144544827b2296387213dc4a5193209ea1ccd3b5073109ee8a58e2a820b01b402881052a1200bc0a1881508aa116463c8d4d04b60ebc77f80c704f60adc11c43afa20a0a447ec877f0f9a0f5a11cc4711e510416a8481430472114c22a84591c6e31e40828d4c847301441d783cd04710f5e4398f26879b096c22543afa72208a411cd14b1c6d08a630e84a5007208e4682405180da01441148305894a29cca82427b84b60a2433880c7060908a6a8493270c8e394c0218f5908aa50740438827104a201c7e78fd90462009c9f289f308510146a84914b00da050c028932707fd014602893271cb10146a8493271eb2331c1148c4d05120142114c0391eb106960368143079a08a413d83af07ae0fe40d288a3230a36f20d2c06d00661e842d68cf508de096c0d2948087f3) (ReplayFast.packedGroup 6 0x45fc80c407981ce509c4148765104a209c40382cb00c645c48bf807901fa10ec6e840fd902212949d0831b0b72018c6c4802128d654dc07e949081cf018c8c28dd3059645fc1318cf2802310e40368213007a21f4008816080f711bc11d807a802310e4036806322fe461400881af01ce363421d8dce81cf509c413880700c6039c1f241af80c633bc0738ce082c3018c6f791851ba610e4036917f046a33ca01ec213087201b4031844b02c20ccc8b8803d1b7a45c4199806309e2115479581ae89e3018c25284bf104a3f3c40890ad1b1210fe2528129221600d421f84f5091f4f8c26b848e807b018c00884f1007a361421d8db4802310e4008403d80c6034421c806d094a12fc2788827104a20a401e880710221d94170843f1b1213d4a35953709ae0444075800b0b0210966c082e3030a27fa199c0631b7e364419991711ba50586031816108aa3744225816108b2109403185ad00f2096c27c8dbb0252442ca4e827106d23c8227cc44b00c6058422c8453084a01e412d85ad09f23634856829b0efe21fcab5853a89f3112c0b08459084a01e412d85ad00661804252841309f201fc85687791f9e41d441284c106024a74abe44f98b5a096c03181292216527413883691b29109603184a51bde36fc6c890ad1f9e2094aa48dfc82c3018c22584f902c214246dd84251b091426a1388251f9e209c4038063215a36341f2d2131b110586225806309f2509c41288110b5a0584278825b08de14246c2856f0b6a0f949fa4509a84e20947e7882720ea018c8568d8d2afe361a27cc0631b22010c27c416180c6112c18d86c30a122ecc0b08d848a13018c225803d05c2363a27ccdbf05c23642278c06319c22c14672444b8072018c6e8917100c6112c22984591ce633c2225c0631b7a018c2258ded284e209c83a957f011d138e11a8db48427138c30e82130a8a0e02271d24d00f1138622992772031134e67a80c11b250bfe6bd8f2305fe3d92268c3e7058d058600f81608997018c6c7411ba2c24b2a07cc1750e0e046c07c862a892b337c03643bf8eda209c1df44938182041c71f448d88aa1232247c5810ca9123679085730b6111f60478179113d092e013824a8897018c6fa444789be37ca218c0391b21092e22a84a5013620947e788111fb215bc149824a88473d6caa48f68883b42eca3b42bf9ae619d43a2873705ba45e43254101aa923eba03ec0231675005e300827700fa129402190ad0536404c3bc877f2936308c3b6907502021f3426080892afa1b8c16c94cb0e6e1a7c00b41c58e0e071485c41af8c02018c25284391b12336c856829b0efe3f3ca4d87cd104a0b64260873f1bad066615f81af0331103683a90ef0e0e44d40be81c4880700b423794b1092a12d4218843309e216742704401a48e358c72c95491ccd0ffe0b6955a87fb11ac13b84a5060a358c73143c98b86049a1d7d2471ac636421cccd6319e10e060318dd086f315e43bb436d8ae61dda1adc535241a4e6a090c12108890c7e0318dd100ba1342182c5730982209c638895901f3163c07c41a583763c8203cc06319e101be13b8c1280c710e4031849d00f20c14017936b22e6031c9c8806e80f301e422a81a5060a3c020d2c063034a0c7c24e9561179e0936141802904b6088487285ab0646093419e82c92a2e32e413341a5860a0c7c03c845508b2018c21c8d53171e00bc0d284cb031216049578edd1aa209c4031849d00fe000c856957d0ef21be44098100860b0c1403c431f80f2114c18f9119264e018c03c831f22d241a422a8f5f08aa38e421c806d094a010c8828291011e280c7f4431f80f2115422c8d4f060b114ca7f8062857b135c9f1407980c6558403c422982de023a101d05d088d04f68d391af028a0e1400c804d0591018e10183050452197c031813d005e020c21c8051030632ac11892af1cb23c6c6638d6f003e4c147ac83fd159a3e8c214828321f210042c7822509060b0415e822106da549a182c13d010610e402887c108a622cc2254229810610e4031822900a208c60648183242108a6041843900a208c409e82288463020c21c805100c632ac0c1813d04624c1471b423180c6060c211813d046235341ff88151eb508c617980628407020c21c87c100a104f6041843900a21f0409e80830872080c21c80c92422060c11842d383060b4a09ec0830872080c09e8305063d04f6182813d030632ac87c8401090a1f3c1ee835b203e0b24872957506e30cfc42b435b830643e424287cf0716120c0d3840119560d6c01784a508720af402d801901c6547420090f9090a1f3c1ee8a5917d2454462b882328090d6e021818326f20d361488400860b22cc2298304863f116422a8d4e860b01e4041843900a20bce0c19304854315cc731422f8e3228020e9c38b081904de25284bf104e41d402182e106e103c6566921280f310e4031849d00f203c409b802f03a601b4150936b0f26031c5038cf883a745cc8678e00826f10e4017806303a645cc09b805d034a4e440e9c07901e22fe409b8bfb003e05840318439045e01b420e82f2826f00bc031849d0872074c9b59173026d074e07880791a1e03c403c84a50f32096c0e98e7085e74bec73842a180f239d4078c2a1140e03c2150c2a101e20704031849d26d6031c9c8843903490a86179807900c6))) (q (ReplayFast.packedGroup 6 0x2243b6882709821dbc3c387730f9a422c229825b0056012485280112586163c62f8018802309dc044876d104e351c0088f68820b002c252810108a611540828e731c6e008c0dd8e3e820b040422a803d0016129421c806d020a42a477f410584ee0224a9683be8203513c00540fd84ee462a075c5ad026501de8bf806c807b00f48c28076810f4a74044407780ee00f423785ad2902096c926864708724fd435d83232a1e19d4183407780ee493407e800b0596017417f808701d503f69c88076810f00f4923800b094a4e8c3b68827020101de01e906900ee00f49238b89001501de01e92471e3a01dc01e800b011e09cc044876b0eda209c4088043094a16b4237825b020a5204a1486bb2a1e42042fc85b5088a130427a85710a5501de01e924700ee0a8c7134077807a491c03b8e650092021a075d0691f45021e082803c80ef00f4834803d248e002c047827300c6129421c8b8901121dc43b687ab104e096c23785ad06d6197c015840100da0dec06981f7009254bc86082c70222065c1dd81d880a308cc557403d807a49347af40458812289201ec25b0056073c005c077007a002c031804521ba33c2022c087007a018c02e80eb04aa11c413d82cb00160114021807f01fa01442a384a50826509c88f9379104a3f3c4088c85294e50842b784c90c9213dc41e88390f761f8412286e515d648f456f40eb80ba018c12d847104f6002c0e080450132018c0698043007a1294a1382e1140a20946da82451f9e20449f187b526463304a10408780c6021c4188df4810f03f400581c100c649341eb403d81fa00f2022c04500ef45c4028404580c6363c03180451ba2187407e800b0382018c20d8df6808b018c6e880fd00c6002c0e0847300a20114255835f01d5011607e8063001607042399355076e33c400581c10b4e1154015825b08e2012403b83c308120b9c59485210a2e17e45958b270b6a0d9c34d86d3010e225402291a081fb01448b8806304f6018c07e8dd12722018c005804317a6026432381c1028612940698351097e4de4678882505224344015825b1f9e32146cf8385047103f69c880fd00c63624031800b0382281c08940fd81fa00e42654113802233a207ec0510936018c2d392350016070420483c324ce034c3368a2480a3002c0e0843900a103ae25584d281cb1cac3354011809200ac871801902922c0a005c00b2722004204dc5a700f1002e0088647001603ac1a8843900da039400580eb0136209422a8811284213d403184a5091e33c2075c137070101e6142922e801703f422c84a500f222144128811274213d44148765104e201c02e813701ca10e403680630b02044c6c480d128d654dc00584d701d60444212411380f2187401c801101fa116409b80e5087201b4031800b0fbe366207ec0790c3a04dc0728011087201b403180fd1b12338404d88251022115421f40798226018c008813702c201e42d3825b0cda11c488b81a1aa1e4fd203cc063002204dc03c8160826f45c407240e78e0a023a072c0110c8e018c07380e508b2068409b84271b9d04de0d0806301ca138c03181a101ce039422c81af0c3a0dcc6e18f2b026d06be008864700c606bc1fc8dd2835f004430b845900c612942d3866d050a48e49458805104a552410941a181ce0394008841f0066315c2d6846b0c7a10cc27384ef08b20752072c0e70022018c07281a11b7633bc6e7825b1be6026c413882520ea1fcc7e78fd90522185c92690d104d237bc1be8dc704e21c0cab4824b0c59068607280e700c606bc0d0848d1b69068630e8063002212940d0825b046a11546eb9549104e209483a87f31f9e3f6414890d106fa370c795929f2ad2092e2c78682846b018c00886170086191c2529379097e0a441498827104a09a44038fcf102209c499194210ade084c6388c3912b1084e9098dd68343004430b80430c8e018c252843920324de425f8291104e209413490751f9e204467382710e0e44d423d833b02d606820d7c0e501ce010c0088063042636fc6728db50b4e19b412d847108aa17dc0d78f208427018c1098dd30022191c125421380c610e492684e10425039607380631bda08d403184a501ca0a447ec8fcf104a08eeaa48df881cb00cc2d6846b0866121423f863d09de139c0088c57013210e403184a521a209a49a8902504e219ac33386cb0bb6172434982231d760c8c1a080e50032016c1828df883ab121423f8043213e4de44128291102243442b7902503a908d62a2841f00c60c7c6794213894a0bc425f40e780c6039c22c8213046a36146c6888506e6209c6c4863d09ae10346c3423581ce004425a831b0c2e0b0c2da92031605084e07381138022191c03181131b2215141fc8d8882270044031811324ce05862188dd2822715146fa40e7802210e40368063094a039c0b08ce10056096c094847100ee044c10983611b11084e238825b0b5a52746ca82710609044e0318ce1005611c421c806d0252096c03b80350022044c6c88d890b4e19b422a85f71b2a06be2da82fc82c3004421c806d00c6058430e839901f90586008843900da018c089926701f9044e2a283af19e503f601c8bbd177e044c67440e797962f246c6811319dd01e69338ce08023004401ec0631bed0046109843900da018c01e887d002201e4229845922b2) (q (ReplayFast.packedGroup 6 0x12d4231413784e604da082c27502090bee14282fa866709d4ab440a7922e029a176c68f05d9021e12d808681d7096c075431389220c4a196c45b17e50be62528e2c85e3126c92f41c38d32070a176c6891d75052e230842e813700bc1d840178a8a493400b40799c5a3db200bc5a7002e126c03c401781360be4993939102960344336801682970a142d3866d244e48bc91c849b05da38442ee939e802f052c00b82f082973dcc7bd8de31e9a052c6b0419d9ed606747a34327a05e0f74331431f84e61d4a18dc5731ee90c1e0368ece85cf0fc417340cd819a0c1c676949e860f2d545a9873516a10436086850085f30c1c33684b10c16171c17c43078cda0c0e1429226844f013c233902681ef089c07b8a3d1db50bde71c8ec703363a1a0f5c4b103d614f417b42ff95ee1cdc3a08af8844f089c7ca40f78af203da17ecb6516c61ce459a42f7a59a4c841a942f185e2289217ad1391e710bc6522873d14910b9e58f8b1507362cfa172cab9156e1cd455a4235835608d2170cab315020b4454a42bf95ee43ec57742a9959646ec56c8ad4836706cc163427b89d233b45b38739166d098e1f88b348497092c58d8b248497092c1d2839b1639092e5878395162508961428224848b2d945b0873d166908e655f8a8d07522aa211ad4f5259a46c2113c3bb044d08ce08c8ee283b307645714213a00a42240c180d4841315d469541f7950a1d1453f41d995e21ce457941d580aa4e2493580d683a74c4c02b92cd04a21b6450f41cf89be212a0d7c17f2ab50686148866a8303127c1438161030602520b0c49f0989053624d84c48293008c86b414784e63ce2090d50f285101161f780448137048424d809a826f05fc8b34121801604847c441338092096c01581f72a5d0486090800b0a8a3d42090d24d0242496c22b800b1ac904869938120824b127c9558183055104860058de68203441414893d281f31974189838c81671f343d583f5221d01de5058a8d03f22bf2031c68f0d0a13ca00bd02f235d004679c83c3225a3aaa005c0770b5a002c008801d08b201dc01984a5291e304c11e929c802301dc008800b016603e473e81010242018c6b88017230a34da031c077230a01dc05980111cfa048431e8b9f173a315c0938453006616b421984850016008c080809901f2018c25284391a6e034459d945d0ae21dac7e78fd92646074c14881971a2a064c1378c85070e0824036412180ee02cc22985ad210e135c0088e7d01f2002c25293a30ee21db47f988272a9253ec0e28f44820301dc0598e7d020204848c2800b002201dc0598e7d004603e46b8860108a616b493b84a51a6e09dca2e8b3b217a1dcc3e6887f057d048603b918500ee02cc0088e7d020203e40058121072634f2090c0f90016004403b80b31cfa04040bd84a5004606ec13b81471afd044e7fa81c482034e4407c8011001604043b987710fee3fcc0898d371a0a09dc5818d4329f60df40828d72822703e4005817b0166114c03b85ad210e135c0e2808e8203008c9d1945d1a6d03e600880770166114c93b8d748167513400580b306ba457a059c0110016552c633800b00ee16bc8af407780ee116425293ff016502f62d392f6816701dc0059161237d029670490c4813b45442fc407780ee11f400540778022353a01ed3911aa5004600882550016018c2528439013a00f4834846f0b5a03ac03d8327032a09c403680890ed63f3c991802300ee0cd42fe407785ee0bd4aad81cd13f900f6008843900ee027400590930ed63f3c7ec84a5007a1db44138d4702da00448c0827d0522297c958858f0b56222c05286711ed1029612a802b060640f410e409d8022095400580630872027483480eb04e201ec036832729ca004404e90690182002c2528d472152397204ec011001600f48c080c1087238ac0118179010a01dc3b6882700220304005803d2302124c24b408788de16b48ec404380e21db441387711fe609e42ba934b08a603e2008c00b22c21294008846f0b5a520412d809d0086002c01180850ed62044059876d104e021ca6a80bc813b0044834809d001612940438d631c46008c0d24087887201b404e84a5001600ac12d80110b5a200c043409d802200f40058063094a09dc07e808908a61dac3b68811104e13042b8809d0086096c2d694810166029405ec25b0252068429540a5813202f204ec011013a358c83480a51cad02ce27a85050241029600583fd00790276252800b007a03f422980110b5a520426b825b20d209dc044876d104e13043b787870ee61f34031843900da15d46a38023013a02940249429065a381a052c5ad2902135c834802b214a4b24750409d80da15d42d6911108fe096ca4088a120d2397412d836b00560124059910b214a0494096851b18be02942fc8619013a173a052d2e9014a2ffa008c01122c2002a008c00b00223cd4780803d00220404229800b1e6a096c30e84a50872005c13b80890ee61db48458827092a044c094910b009a3da433a81811e5a543c381916d27e9044e01e800b04ee02243b58fcf1fb20a443b987f71e6a4344047837d1ec6041638187f48023002c25284390202114c00882e51ce6008c036880301090046080845508a604140088e730299004601e84a5001609dc044876d104e040422a843900da351c71f802304ee) (ReplayFast.packedGroup 6 0x54b47d0814d1ec6502461f87730ed635e43e6887f1f9e4e6401f8fac829b002ca9d8f80828f3e540058f811dde33646fc91e5028600e425980551ec61fe47d684a72a5a3e84834814b01ae4e549c48265142503d6763845b1a55038e1b88f56807f09dc300829b095e305c0ee8feb193e42b465b94cb0c9e08b4a3d803f07a61eca06fc0f525e2156205ec0a101be02cc07181471db603dc05e40e381c6037c05080b302c20f0c204808f02a205320b0c0e30af2037c05080bd8b0602f2071c0b301be0284071814783760582071c0df01423abc07b8583011e102413140b381be02840598edb1bce3c541fa814708120a1458040b381be028400b80e3001606040d785410166023c20483c30516062c5128ddd25b6034a059c0df01c615e405080171ec23c7c6fb83f5004a023c204817304e62894965955b01a6035c3b987710946012405941af835e06020c5c17305cd060605080df0b06038c2bc80bc81c702840a180df002e36b47768eaf1d8e30bc03680e1094e038c2b880f70936023c20483f1144a2c040c080d30e3e1cdc2598bd1048a2cfc2e285d30c6249820b7c1871811037e162820f0142037c7a88edb1bce023c1f9816f03b615c42a080171966126c16584db031605cc24d82cb09b63a047b684d517ee32cc24d858f19a2135c15e917483b715047a8817325961dc43d580171966126c16584db03be04640c5cd650182184414092f70722190425b870f09aa41720b7c0df1bce3d440508edb011e05cc96587710f560fcc00b8f93041e3a640b781db0ae2062a101c4af2611062e00b8f931bce3a640b78edb1966126c16584db0316224c297856b0ace1c3c2728281040505be76d81970336393c25586211ed9037e10d808f02de037a0f4c02103d1037e10d8017041e08cc050808f051615e41f9828d05ce2f4c24d82cb09b6002c6ee84d50c220a0406f92f6857b1c3c82e428d811e37dc0128173001602147bf87710f56077c08881191aee119c060804f25a10a2e6e88f6102e6008c05b421b8142005c6d68eed1d8e023c0bc821a8467028400b82330af2023c1f9828b051a0af40b9815d1b3d041e2bc819b180a041a15ec2e71b3e023c1f9818b15660af458880c114f2066c6c742e7804a02da15ec08f07e62acc013905f016e295408c8cf0851b37dc752943500161dc47bf87ab2436065c0cd86211cc10a2e1f985791ba23d8473580b7020e00744178d4f0f5a030417b921a846736b47768ec71cde023c0b3821ba5961db4413942708b620c4695420f814203dc2c1820f261e086c146930f093e023c1f98b3520be29b41458b630e0a08cc6b6428b960e413418186ed208e2fda10dc0a10b0603dc76d8ec71a5601b422d8465169d083e10780a10b0603dc04783f3166a28ec17591a6841f028407b80171b5a3bb476d8ee3094e521a0ddc287012b061c2a0849b212a025484b80d50e3a02ac1d54181968248f4377821a82a3061c0b78ab281db1bbc39686f10719038e9d48130817b10241e18b348143005c05e8181014232cc1458f15035e06142a08cab02a2069c6f3923d011e0fc40bc8ab316ee0f5420287e306ee0dd41a8833b01da157456340a18302126c05e8017037632ac0508c691ba20b9c2c082bd26c9028605e81810376005c0a88b9501c648b404785410c3a197c050827300160d04253839109663d2464e8c3f041e356a1a0d2db1efd028691e808f030a187432f849b18a205e4569858126ca555c56384ed0e1e1cfc1a886931566166c05092f6837706040d7c49b05f5060605e8181195606bc7a88f891bce0094047817f245a3c54139808b0ee61fdc6ec8136835f02f40c08cab002e06ec0d78ded1bee12ec173c1a91956115422d8ddd1d2e33c20d7c017017a06040dd81a9011e06bc62e922d1e3209cc0058c3f1eea3a5c6b641af804a15cc382817f035e11d442641bb995637447ab808f02f606ec78094c720f60b9a0ddccab1ba2030451b8d4f110e3d220c0c0bd03763d447c48e990e120d040c08de686833e24047816b0e0a00949168f1504e61dd404541bb817a005c0dd8341030237b21a0c1bb070206040478b8d0682367a1c0cdf7017640321a0c535062906ee0478083171a06ec1f88273001602243b9876d0f9a209c16c829105ce00941a082110f7e51dc22d8f75217602fc9c442e7a90655247ab41bb811e06ec1738381245a3c621c0c4a7004a06ba0ddc083171a023c7808f5701821c140dd43419f3e15cc1a0954885cf48b478f421ba0a20b9c10d863a841f02fc2c090b7025209843c4820f106610121bdc02108b608521b9c947201d060605d818086c309cc1b0437188b635b21b3c1ef22c509ae24f82870c220f14320826b0dda411a1b0d0ff28110d7e39f8737077906be2b981ae86a742eca7d955a867f46bc14291a707ba407c164821d06e249c2181cb23072e2c62076ca55158603b45504245848a0c0c3a3873f16dd0c0e1228b410e762cf205ec28b002e0c0c8d78285234e0f7480f82c9067e02f48d786ed050a411c644821e866f13f4224428b866e0a2c05e433784ae0c0c1458336837715cc1a9884d08ea06ea1a9c01d004a34fc66583151aa50d46567873b15a50d0623a8c5d211a31a219dd153159d07d68d382e9203d005e9339391002e169c8d78285234e07d466e821e866b))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc33a808305ea13bc79c8e090036315c32b86590e32049c37b82ed06fa0ecc1f883411f1d044e38187051e3502be08980af02a104861b68f20822702bc78a410da002304c2538e28815f013c9268675015e013c9cc825b005604a42c084712216043407ec5df024103d614d83328163126c2c0818501621354aab925d09da4a8a057c7c1027e03f40578dcf1c6e044c9268f5b18e631dc7af8161236502be07e8dd101fa38e405780fd095203d409cc00b02723d32089c0fd015e002c9cc8f4881fb03f46f6924d022506660058f748227066401280af001603f400b93991c863ddc7bd84a906362cea07ed24d009e19d407e80af2732002c6c58ddf09be12a46f19549104e04dc4ac40fda49a013c08980fd015e002c72383731c9503f6015825b044e02bc254800b026e521c2b98f8501fa3d120ccc675009d03f60bf80fc82274e6433a40fd8e0e531c07e8112826f41b404740fd804a2224a2d842101f902be3e08f511f2a04dc01c8de7004a02fc85b823d04a609840cc80bf1e720bd41f8827301161dcc3e682d5052202bc0d181ad0352226a09bcde7249a00940278f950cea4e6409b8f8b1c9a3dac13b945d03ca185c3b982910fee09bc1be8f3902f2041209bc04f1f2a19d49cc8129221600d4107817b1ca23dbc96584ad0ee61dac3fb8fcf0c2e3fa479c8291241a04da107c02504ee1c04a0490bd0ee211ec7f9820e82c31dcc146876a814309cc5bf404f809e491c02780a102c10cce1f8827327ae0b62195c5731f390c960058db71e12510470f404f809e096c1bf4303805a002c6ed8bc117860da418186df1bc10c162548d8e8607002c18284a91b150af63b9847b21160d146a5404f857a0d8c0b0804f216a45a4062800b1eee023c38c8705148d0af6027916902c203141b190b500161c641a88a470e063cc2153c3f1011d091e0058f0a809f0d8c0a8804f1ebe013c6fa804f0baa0d8c0b082452732397c04783f106c20a6c7d4424580163df209ac00b1e91013e1b18161009e3cac09a8dc317762ef40058dcb27320c0c6ea8d8900064cfa09ac08f02520d8c005804f1e56058402e83f10e0600ac119813b057a02248c5877308ba06f484587f71032180c31683bd10421a9c2cc404f86c604a4027827506ba00ac0058244809f0d8c09a8129028e013c88541478016377209ac47102c204d404794090ee6207c3e6908b004a0fc4381806705ba0b6444490bd047a08ac2c786050bfa1b3c3a483d1054e22bc394413580160094238816100ba051c8008777011e50243b9881f0fee1f343b8802507e21c0c1b082dd111242f41158297047a163c2c88593084211ec30285fd0d9e1d243608729115622b43f487b91076091c192832b06b2210c27d833306be105409a838286e700945b54371901a47320dac17b0e0247240da877108f64ce21b1cf1506c645a41b88f8b02c23ce438291690e320314523437186c603140b091691e721c647d343639f2205846f38f511e720fc48d9810306c245843b98f9305221fdc1add0d106fa04121a8cd57148d0d1e0058e42868b135c2a6916d21050d067908f991ee637ac72a8e9d04ee47243b58fcf26c20d6a198c00b1ef10cb62548e028607431c05f837285f305ec0bc8f2683eb07d493842eb8ece5022162c4b500aa171c8c684510cc60f9c8ea42bd82f23c92146c7cd10fe3f3c01f428ba18e31ba0dfd3ed037d0a060108be684cb0b4459a4263830201b2122cdc50467096c5fe405b868e0d1402d839c845b55d419890e484371c64523410d8a5a043429541eba20a0b040f5410d899a0432107c17b2552137c30f420b801641a46ed41bb82fe06ea0e2c17f2912082a0ddd29f038a163c5be41afaaf607a2022c0451e4105ce23285c702e6287a0c0c4690fb105ce2f9823d0b1e0cb20a8c00b01ea3c2a022c18102a205cc0228f95035e06ec6bc8e631ec628747d641db899e2f720ddc1af03764c4c01a8e6303ba161c9bc41bb8016356c7228f49006e04ac76f41af801642d47c04181837605460b981511f2905ce7d58f95030205cc0d781db01a2119451981dda7e63d8a0edc1af037700e47b141af82e63e540228df9035e11840dd8fad028e398a0ddc4610b8e28e42d6863d0a0a17ca0d7cdf920b611845ea85cb1f5a16d48638055096609dc019863d113a30a48ae823d04b242448c6829105ae49a429d4181808a058607a8172828f077411e829b04ee305c2c785f70b6a14ec43d88810eda1e0488640f58056096c11340e39ba200e46c740459e423eac0b980e302c2051c7ca80451c2a060406a92fb01e90606615939903023bb41b1806a808b3e540b98161035e0354022808e835f013c0d784a70c02398c14d825b2216023c0ed88730b6a49ea0d7d3991f5905ce0a68f9481c73eac0d78f9502c205cc0dd80d501c603d607a903881c7119451980e30aea160c51d41bb9dde3e540b081732732013c12d910b0376129c0ed85b5041e52ec7d0420f905a21fc731829b0a75076e234844f0a2217ea0ddce611f3e12a420341af9f2a051c0b0933302e5060613a808e82e701b417c800b1eea101c7be4161828e00e420c80391f2a05847af8f571d8e002c7a495112906101a0b0cf95028e054624c8249029b002c7c041479e423e547d591e51bf2335466b8eef00163e040a38e630952) (ReplayFast.packedGroup 6 0x425c86d836726c903360c4815a800f030c0058f0b007a116c01080c3002e3f8420f8f21017a3ff426b81af023607a42c7849b09660334a308007071a15040ad86370619056e143907e819b06bc24d8017023612cc07680c3007a107c79080bd0a1e431c22d80211fc23ff426b81b1081212fc41787ad09b62f4423284fd0bae17141d08711019a15c4757811902b506c60c480bb282618dc2c085688237030c00b8f1f018600f422d9427104e36f43b6811a835f06bc0618f1882e702ec0b941af818600f4010845b083e06bc0778214835f030c01e80171fc20dea0b9c4b30746403a077c4a901dd030e0b991a302e648b4061416b894e3eb2061c03d0016030c7be800b03623772061c03d02e6030c0b58df5004205b4a888fa9016e3eaa0b5c03b036201549898df6818705ac061919f1dd5030e0d8845b045e01540d78dad01864e2414888b71f9106be0d78df6845f28dc6d641af8572433433882c4834b469c17782fa82e700f40b99391065a06ba0b9c03d08b6011c6c7803d034a002c01e822f02e64e446f04173807a136c0b98df6845f37d4114c601094e116ca13882d10fe0fb44128fcf006e0a0400a954326f246dc07d8365053e0a7480342279f3e005c7ce41738b8e12c4338846502e614f419b86d720ce074a111c4a7042906be12b81ae841f12a42538e5a834b19cc20f80b31bf1047e08f806c8333129c1bd416b90fa01b2053c0a72019056e0ab83c303bd043e14291af07220c4c1c2926e807b00f40878f0082ab05549ca403d807a043c005953b1e15039625887f908c228e491b85c70b5a315c96f80570a06141428381270bf245441f180e4807b043c01e8f18821f043c6a7810f041a043c01e953b1ad9043e01e816b0332069409a810f0016468c722410f89b64bec0058c950062126413f82af02b601b41e3810f1d1d0696454819982d6468c0b5803d2a123d5c71c8f61093a05bc8bb84a905ee46dc7e78825284e3b1c6a381dc82d74e448c28f6102d619cc0598f6282d737447af808f0c02007413c90bd0e063d8a0b4c4a71f51055658584fd0b52447207ed171033100f601e8d39007a091c07e803d1e0103f601e80fd20b64ccc79081550f7e3c7a0aac8270eda4e8c6de412182ee05ac73740fd807a4ccc07e8dbd1c4a12a400e8e7502d2069207ec0fd1b7a389400e80171e3a0d7409040fd81fa36f478e83931e3d03f626d8dbd18a23894196801d006e055422f85a5001e330c0bd8fd1024e13bc0cb80fc841b002c6ad41f184ba34841588d10838b05f40b88d20835b0824260882721de35140be855b0e0e35d209fc707045d00f68c2803c80c3002c030413d84f20712030c0171ef900f66a7813f007a01848d1813c828b19cc61a413d846204f40a281ad02d6023a0d6c231028a14d4a38808f062a3d9a0a2d4711d1104f6064813d02ae484209ec231076a00dc03f86010192129c2a3802f05124dac242919d061a0a443478685280e2f7404d87791f9e163c83a88250c4a51dc180854d1199018601e91a31d8e136c01e813f00c238e401b84a7078101868d18061027a3b2433980bd1d9904f609e803700c2129ca5d8825105e3f3c3d69407052215d42a381450ce609aa0a2c08f045204640ef83f31ecd04f6715813d023205dc2ba882f0f5a077c1f98e3e80c3468c71c81ad052207c413f806100da307c0178257220605149739517043a122c2d5903d0d26119460185d1066d01860ab829f053a180425385752976209c4168825105220bc034887f1f9e1d943d683ed294e01820a2c27f005e099c15581450032015c128957480c300dc00f8119271a018416781de83e30d340d6c037094e501c7e7882529763b1a0c7c4b10292119429e4151915201b20a4c6710b8e12c498981d300260adc19390550cc61244a2a413fa7223d8209ec7bf1c7d00f66e8803d027a05ec00591bf0eda209c3df8f4d029205ec8df876d104e1efc7b3801d28ee3dc46cd403d807a002c09f93911e9504fe09f81498ce6119425c413f82f646fc3b6882727223cb47b2827903e23da209ed3a30eda209c1e5413b893e184414383c50c82163c37c8c370855044eabf829b10ee083443940fd87160cba075d2af005604f40c740898c5a18a42c7847b21ee10d2027c04f1ac602ba027c089015e00b402780eb044d022604480af009e491c33a4089815e41a402780af0276022400b8f21064a023c08980af1e263c5c6dc81bd06ba052415e81b481d7176c2f190bf08fe54f2044c0af005a013c2368089044e176c2f190bf08fe46a2044c04f015e491c33a8089009e02bc09d80fd248e41a423680eb04e2002c6f183031bbd03f60579069248e013c38c813b08da04a4016801b1e722f1c6f28de91bd60bd438383f104b6442c2d692df18ae03f411185f909de049ca6c8659156e0bb40c9413b88da03147de85e3218502260579247009e19d404780af20d2491c02787190c8e04fc0058e09010604ec2368129005a107c00d805d04b6442c2d692df18ae03f48d4822306d613bc09385f90906121418e83230db6195c32c83550dee0bb41be8b8d032602248c5877308ba1fdc40b881b0766229c44b83eb07e21c9436a8ad6827f02bc9238e090106013c834846d025200b412d910b0b5a4b7c8d4822306d6120c24282f501fa0c7404485f90ee6)) (q (ReplayFast.packedGroup 6 0x3de209dc00700ee043408d800b0042116c2538a1d1ffa137c721411b8016116c00b8cab02363de479b8b491d25046e25381e90b1e127c263410d80ee030c005802108b6005c6f082231bb501de09d810d023601dc00382cb0042116c0a281510852163c24d80958c220a1c0ad809521b5056e308931082a3005c5668e60828b005c086832d027601dc010845b097e04f67fe882709ae201c0c4849b0c220a1ca09815b0615041e30e865f0902041a09dc0c30236005c6fb411b821a01dc00382cb1c6204340038a1d0186363a083c4b3218e126c3088287020d0436259810f00ed041e3218cc305e101de08380770186005c08d813b000e030c165810d0243403495782d301a9046e13880c3000e0b2c010845b002e129c50e81e91ffa163c26f8d8d2aea184495b4107a18e030c00b81070236029c6f8411ba18e029c061811a820f129c0f4858f191a06640618dec80ef041c061801700ee048409dce5b041e31ac6f84121802e0dec2548e60821b116c00b80f11b2501de08380c3000e0b2c010845b094e28740f48ffd0b1e06647178d8d093e1844143864308ca01dc06a8a0a80ef11945058e5d07e201dc57e815703fe41345284107820e030c0038017021a04846f88f3f1dce31741f7845b097e07a4416858f0f9a0b7416c823d05224634957828f043e11940f18afc8243001c086810708b6005c776908f0aea20b441787cd0f5a023c1f78c8e821b041c061810d02e6046e00b8c6906f50436061801702e637c2083c08f08b6001ca13882d0f9a129c0f4858f0186041c64682cb01ae4e2414882d907e20fbc6d9410788b6008400380c3094e3ff4a13882d0f9a12cc1658173020e075414882d907e2111a083c61108b6509c41687cd050a469c86d829105b2064c5c683e908ca08e2077c4a901de30fa061c0071c12030c00b8855187d033614291af234e49c411282bb07ba0fea061c007002e03340618107021a09cc0778e34821b005c1968c3e820f0b2c010845b002e129ca13821103d2209c138858f03a21c44308826905d21e3a061c0071c12030c066800708b6005c862876d104e041c88084c2820f005c22d93e109ae429c2c780550966126c2c09365187e023c752816702d60fc4050829108ca48fc5ec8aaa8187030c00340ef88b612a49f48281104a0b3452540e98d821b0c32940cd800e116c06180170c3a023c11394c7063e05fc3b8876d1fe6209c7fc8fac8187008422d8e090421025e2548d06804f009c06180cd012e061c24e8c08819b030c003810d000e030c0668097011e345c8d18d2b1aee341c6bc815d020d025e00580c3000e03bc0668007007a023c6788d2b1aee062c6bc4027800e35b404b80c3000e136c013800b031e356a013c0e9019a030c003803d2346009c19684df0359009e01e8007018603340748d2b038a15d4339802709be04ea074c097019a030c003803d09b603a40058d59031e33bc6948d431ae2062c6b940e9819a030c003803d001603a46908ce71a8227dc4548d4905ce3d12074c0e9021b002c077c8a91ab503a607480ef19e20cb4a2b40ef99c634bc0bf92cb0eda209c18740e98016107c695857501d2005c25a84a1073e03bc4548d4081df14bc4548ceb027a3572074cd2b245a057a04bc007019a030c01e810d1ada03bc8d1800b012e054410c82b11a2d025e074811b012e35b41048ccb02421c1c2ab8ff31056507468341219a4234447a0825c821b03bc13f91a30236104400b810d002e0cb424f8209199634ac0908cf900fe05142214121893e08246958ccb0ce6020400b832d074d03be08d819101de033c0db89f91a56345c0cd8d0681df107c08d80ef0942002c0908453035e121c29781b1037249440ce41b988a6002c10492511a8204f467541b188a6494419c41af9a56057e6bb803b1ae9048667883091ae903be00b867f01de114c095862128660f7c27f81b881df03bc4138d6d04124cdc25e40ef8eda4b2c67840e98236043409080e91a36342c1588d2e81d308240748601104e07c487790750e0e03bc2ad4121811e34646968d7b1a12041c6be411b8236350c694815d1a29046e090815f1a4104366a18d291a2a35c46828d73020f0fcc08340e9841251da066c0cd018645dc059c0c3000e00f405980dd19e102ce01e8007018603a46ba803d0186107c33980b303b903a6074810d19e503a6023922d1ae9033604780e9019a030c003803d046235b46ba817d0192345c38384df0a6a15644238fcd238e0df452640ef88421892074c00719e20334003803d018603746ba40cd818604940618007007a107c077803d000e030c20f81af007a001c0618017023635dc074922d019906be33980b31ae5046e0bf808e821b107c077c673016633da074d2cb0eda209c3df93f2819b011c67840c39a72001e061803d08b6107c00380ef019a12fc41288291f9e1d9407480372a860a0400a91b726f208ac1b282430f6a48a48a08c0e819b06bc08a803d083e030c00380ef08b6033432384bf104a3f3c0748037050200548db937904560d941e793be819b00e4010845b019a04341ae8f1c819b00e46e08dbf04523612003c1af0236001c061803d019a035422d800b0362119478541b1879a3aba066c45b0042005c7f0841f1e4202f47fe84d703d2163c24d818928c2033431b941302b7) (q (ReplayFast.packedGroup 6 0x422c13b800b0c3a191c25386010f2a3d4ca3b869f010a0a54046802680ef46d43b88ff30ee6422c7cf81bb011d00560018135000637440078003007a46d43b58fcf002a01dc001803d001e3d848da876b1f9e476c71c408584ee1e548da877321163d4c34f887f0f9a002c29d82d7047e023200ac08500060054a888dd4802b003c001803d04ee0214049801521e5024ea889482810b003c001803d01321874165808501c502364319478810b003c30084a70c8e000c01e861d059600748da827723a62cec85e877308a621fc5ea85b5004f192c39b802680ef020471c401588a649447b0400f801e091400a91870006003c09a401580060054007932d026900562a2800f0006002c6e5801700163d2c25381391e8d003e03b800f20ee005203bc00f1ae900560018d4e801f003c999801480cb127476e8dc90125005600180151ebd0116a648108802b003c00a8003007a0b2c090403fa906427426088251f9e3d848ed80031c71005600790c7014d003e001803d001e00546fa8e09218a1dac7e791db174a0a440378fa8802b15146e880171ec200dc7f587790eda0292007c003001e005c7af905b1cbd003e001803d002a00fc0078453008a54ec71d4045a86612cc86380030cbe3d7c0a58154801f54ec007403f802a030c00191871c71005600a8003007a37d40b482cb1c1243143b6882709820cac013c675008900562a280031ba2000c00e801505f2021200ac00329061db4413842328ee000c84d80031ec5003e7958f6523a6374a003c4b1004d000e00580071ab6000c2588015001e009e24e8617073e310429f82830619003e00580071ab6003c0018027010200fa013c027000e01dc3bc4015802a000c01f8065095213044128fcf010312c430b93130b8e00d4a0382912979000e00380031aed01de3b68bdf19e1019600390ba801f003c0038d74807f003c0038095004d00561068007807e01dc003803f001e03bc00582cb000632846ee80150952116c25f88251f9e46dc07d8281006e501c14b88290eca08fcaa18acd28d60084214807f0596002c20880810b220234652875d10d616ec032408d88b6045a040c0150952116c25f88251f9e46dc07d8037280e0a5c140823f2a8603bc566946b004210a43528dfb24c6019203bc4a918d501be258861721a2171c90140658b8e28c452085eb0386290a01fc00f000e0b2c01c800b007e313c722803908b6119451986752626171c558803500ca38542bc8e6280cb008422d84c317d628bc414858f0a161d9493e85f8807f019408a845b0042001c007803f059600e420f80e300de11dc73181bd011d0196003800f059600e472b8007001e0b2c01c800b0042116c032807904290196007800308b600840038077059612c401c802108b6104423285c726262ac429e8337006a0a842618bef17d6209441484d909ba163c3b28065047a456c2fc801b0a161b5c4cf8b4d222a054c3e8858d1d7901de1658039065a085201fc00f00ee001a001c03f0006127401382cb001e020462794188103000c08a803e800702c4013808d010202cc6a18b9b04ea000c99f8d728167009c046808117420c5c04740b1801e009c16580390102341a046c00f1aea020601f80070596003c0408c4f0072023424e9418811b116c01084a71ffa509c414876503d2163c50e84df2226384a040c2cb0072045422d8021094e3ff450e84df1cad01de1658440807f01dc678800f004e0b2c01c8077007e129c012808104ee1804a2e8b3b0ee61dac3e6887f1f9e0fb4046829b02c232dc16c81cd1701023620b8cfa8103003c6ba8077807e191c007845b000e2874a1382cb0016209c06b80390eda02348498130807f003c05982cb194200fc03b8cf10a8e070425380250162020413b860128ba2cec85e87730ed621fc7e78c9f0af632da058c00f012b0b2c01c8d06811b045c6c5403f801e02cc1658ca100ee33c400780b30596328403b8039094e10440128d07053600fc040c00f1ae900fea2e8b3b0ee61dac84587cd10fe3f3c04680e9173600fa03bc00b059600e422d8a1d00ee391c6c5827723a501de22d82cb0c8e045a007c00f0016356c03b8017001e35da03bc0770162009c16580950966431c040810700ed02c606680770102062401382cb093e187432f80170c220a1c1368bd707ba0b24937834f0162436c9034081801e35b4013807701e20204165809581aa4032040c077004e03c4ac284530596003c00b8611050e02540408183212e09b45eb8385046e1134244814f032e03d44128fcf196e341a040c287094e127c00780f5104e332c0478d1702fa02041ab40f5801e1072078c00f019a0824a3b882721de003c0e28209096601dc1d5852f2a7103360b98076812b0a1c04a4077802e003c6bb800f19e2009c03b800f011e341c07a8d7880ef01dc061c4b3021d0256308805904da4ad480b4077801e33c4253802506a6003e00780770016005c7bf400f819a01dc00380c301e2003c25381e90b1e126c1658094819b01dc0618146801f003c00b800b1efe008422d84a7027a509a007c0170016378425381e90b1e28746c58bc30c22043c14284892a9a436c0c28b95034e003c06640f180ee0434078800b08b6005c08d811f1ef1046e25381e90b1e3232078c10d00ee046c09d80770016116c00b8e4901e2) (ReplayFast.packedGroup 6 0x478400580030baa009c3d3811102da392c1fa857903bd011600a803d004600d400185d5004e020c0228181001e034a022c00b1c3e01149c88e48808b05b400582e71c9500f600a8023006a000c041806d007a00fe8f08180807b000c00a8023006a003c03640358002000c06e80ae804701140018015004e00f401a8049007e4c4c5e885b50002008c7b04045800200f400182cb009e3b1a011c601094e002c13b800300ba008c849816d042242f43b980b710fe117429d864b102e0a648dc403d804e0004001840b006b000471c4027802a020c00180990952009c165804f01a600d40128b3b007a06040059264807b000c04c80830596013c0698262806b009c00a80010006008ca2e8035273231fc63d81611ec100d6013801500060b2c02782770016000403683791e99009e00a80990106000c0138035009e034c0c040358006003c013c00b1e16005401f80dd00da0094005926500da12a41ff40158006010c0148015000600fc2ea8044802b000c028804f0086019400a8035004e000a01ac003005201b2013c027005300a4119825b0459009e0058f75004e023a00ac06500a2010c01a806700160264001825b0052023c13a83ef002a3dfc141957521ca00f42d5903d1601019e04c8003009e0054036406580a2010c001800b04b600a4785822d046500569cc8014806b010c0288647013200d2030c04f1d5d014602183290005010e0018051009e010c8f0800b000606046ee40518006002c0078ddc808700046e8400f8056003c119403f800204d201ec49d0506441430b94c901f1009e2ba8026806b000c00ac02905065324126400f84aa00ac958827d0d79000601e8001002e091401e800300ca013c0a1800100da00d4041800b001e019c00a804908de100c64a92df0266442c16384d103660f6428d85171ef603dc0eb818d00a1005601a800300ca013c036800f00ce002c00a90691c85003e03280350016000c027806d002a000470f803f2252003a01fc065001601ac0014035800600040a3939d0016391400ac03d002a01840004015807a00fc00a800b0952010c01a90a100e1010e0018043011d01c60058f31275201c201fc03d002a002c254800300ca013c0a18001007e03f40398c990562316c73d86170f9e11b41c58bf480e7002c0328f0a80d741a4784403f895201940008017000600fc1054065a7220002026c46d005a097c3388fdd06221674612804d009604b497a8693056a0acc39583890e3239fa01ad0690005000600190690016000401e8f748003000c923800b006a00f400180010182013c0e5806d1e1e3e0c03380651bc1019e13b800e806b002c01a803d0006000406084a7009e01b4033803f2a5a04dc1ae8f0c80cf000400180c1009e00f40e5806581721264024802d08de444403a8073231e145c2f18a3a807f000c027806d1b6e371464c8dde800300f40008331007a00041a3803f000601ec027403f807a0004001806d00163cc401f8ddb00ca491c7bb4065801601c43b9908b00ce3dea01fc001007a01b40058f31000600fc78483ef248e002c798803f1e120a6c6488f7704ea01ac21e9340806b491c00140018006491c0008015800600f40368005a2fe013a000c065007a002c0008f0f1c923e0c2548c991e6d000600580650aea00f400180151e1a391ca3b829b104e20b4412876d00d21f347e78cb71fd600d4000800526b6377c0b8846d23ea135c07981110392430411e82da802b00540e0806501a600f40058003010e09c40078ddc80cb019401e80030016392404f92ff1bc1019601e803f0016129c2ba94871bb901160058e44807f4bfc001403d81b2000a007d4cd0eda209c2ba84c108ea11dc00740158f32000a007c003005a53340ba80a28007000c00a8d4f001e0054625803c801f00f400780152a22025a01ec00b002a356c0078319002a42ec032400f808a00fc8b0800f00fa01dc001803d007e09dc00a888b0b1e2c2c85d407d802a35da03bc015266e0196001803d001e01f401fc03f008b0054106403f802a4ccc678402784ea01da00ac027007e002c6ee803f002a11ac0138065060a000c01e82cb01a201142e384b10ff228e49ec853d006a16b412492df090a540c28285f30bf2006c8a880e500ae1cac6238add147e19ac2608a27052220947d98d9480cb002c013803f008a005482d8ddc808b01140058027007e3772022c03f002a118496f84d72a76009c6348003007a003c6f6823b104e1034047403f8006002ca848f492a120114001803d05961194017803f0b8e12c419b8007050629640f586d904b243941b78e3917ba12a4040852d1f9e15c4a00403f805e0114001803d05960a0c0328003007a0114a84803e808b000c00595091e9201542329433010a00bc1418044810b00bc44e8465286613f45e885cb09660154001800b2a120a2c04280bb201e293460590910506477c0a081230db20c8464d4085aa2254240019483007a003c7ab84071d8d0116022801880ef32640bb8a2a80af0f2431e4027803a020c00a802708d64564005814d000600f40078b6b1ee9009e0078003007a46d43b987cd04ee005423080272a7616b412492df08fe121429e824f00ee1fe42e38a3900ae14142f985f9003608f48a8812705ae1cac0d04027800600f4165800f236a1db4413877310fe)))) (q (q (ReplayFast.packedGroup 6 0x453414491a506fa0c34342809b0b1e1894436887100122024014405780ae00dc194805080af023c0328059006e09fc0bb8045023200bc02b4059a30a00de02c8007013200da02cc08f00b200f403b80210226019202cc05b00ee00f4143806f093e4cb402c406f83064aba02dc08f007a0084abf886d1f9e476c0664059812e0084257807f019a009c02291db02ca0d5c3bc405784ae0874110831d0b1e47aa027d11d04d100a68e68028809b1d7c06a404ba61e03aa01bc02f067d00d601a80210536023c1998066806b001c021804b006e00d2025c077011e040c0334037809600dc00380b08097492c01bc07700420e4c8b8806c806b02bc01e4021800e010a008c68505d900160028050800f005c03b804d006e020c0108011000e0264047819304f2015c025915f0ed63f3413c805100da1c1c8e3837d0c2e4e44137803d052200d2025cb8d011e005c094804f019611b445a804b0e3201c45488a69037e081a02bc021004d01368b88006806f01aca8480068043005c03b9391000e00dc008804f0e96014403693a30ee6422c02684b10b8e2ec41488067007a09dc0108cd2809b00449c8804f00a201bc01b800708d600449c8804f013200cc31e85ad0866016c277847f090a0d74669829127e2029402b40378022001c179806a805b1bc48fe401180ca00440418099005a033c00b800700a201dc0b680372572114c8ac806d032a04fc047402d80ca0134008800702da4e8c3b88ff30ee6422c00b807708da00b404782790e0e0222026c00720d201b2008c081009a01ac032805d000e02dc02e8017000e0264047806d02ee01dc9c8821304e20042026c051010201ac026801700ee160c07b8017011e1c6402c404d800e47d427784e708da3ef400b88f51722031c0264081800e4bec0354079820a0a44869406f813212b403c40118022038a02cc011081201c459c4007802e001a01ac88319a5001e022800700ed008623b91ec802709dc0da40078042001c00980dd00da00f426f8277036a019a010c007006a004c035806d004200dc033870100b2484c402880f1f9e1da49ed823d0c2e440caba82910b1e3fa423b837080b301b402e80670e02137c010812b2626003402c8027012e036c0b280df039e0c742c7945080b30174036806f00b200f2037c4df019201bc095921310163fcc1188027012e059445886d080df19c4040807b013e095c8bd40598306023c38c8d5702fa09d41418a90808f09d45f64013800e00d402e808100ca01b408c931509be05c4229812b002600f403380f70181004e25885c727b20cdc29e8671013e0cf482a8583025e185430991150dae028c2f94007806a001c02380b3004251743b58fcd1f9e1dcc3e6808300ba0b2c6508277006e01bc03d80810b02008c25885c7262601640099161004e21d40cb8bb105220b0416c81232489004e9898059002612c423285c727b21604040807b030a458c11a82eb03561b642c7809c81670084a2e876f0eca1dac4088fcf04ee00dc03f84ad03ca4c8c9c58297052603fc010841102a6204413b8457182a429c9f083f7194a0904876406f806a001c023802128ba1dcc3e68277006e017403280672572554c095829100dd011e15680470166037401e40b38106026402e80cf004600f403d80650962171c2328149013e04649ec833d025e02ca023c09908ae011c01e400781a2034c03580070045034e0358067011e09d41f8810081a3034401e88a90045034601a806b007a115c068917700c9034624e930b02de009a01ac051006a0112030c4090e322ada01ac0d301a24e4403b804f01ca01841838bdf04ee1dcc0f287f7052200d4047916106b5039684987730ed61fdc7e7802302da3f64148803d00ce0d6c04740d3a72201ac03b80d101a5038e0478719081201c451440d381a6013c03240d981b60564a1140d380464414148803d1fb21dfc3e68873011d03469cc80508163026405840718e061c1c03840cd809e0142061c541071902ce04c80b3036e27d2060c3f50e02212205bc051078e009a020c601053612bc1f7827507b621cca6787cb0f92067c83a8fcf103a18a499f92c31fd64b7464f8591008253b487485be8167066c01340b1806616cc0fa40af8ce602f403340a7850a3cca052c69105d9028e3d2811c813f19c40e9400180020bd2008c0010021025e0008708812b00047cb4093800232d2046c0011959021e0008bc4810b00046f44081800232c203ec0011b5101ee0008cb280ef00047c8407580023792039c0011f1501c60008f8e80db00047c4406b8002379a033c0011f2901960008eda80a300046b2404580023d42021c0011f2500fe0008f8c807b000478a403580023b82014c0011d05009e0008e98804700047b6401580023dca007c0011b99002e0008bc68007393c000c001249a000a000c003001e0b2c02780010046020c8f08015001606047be40238006010c0148026801f000400780150006008c0058f0d038200fc0018015001e002c0148f0c801f000c00085d5002a01443c58035001e391a01ac003001e005400080030baa01443c5802302da12a40128f850af2556a013c0150489008e00a8eeb000645fc00a8003009e3ac2000c0011ebe005600180150106008c01a8045059647840c08045007a00540118bdf0ee21eac01a80830596) (q (ReplayFast.packedGroup 6 0x1a3405685cf0b5a17da00ec003004240bc01e858301ee1bf401c80a529e202745868265003900260048004807300140e3800980ba002201ac0bd01650086010802b8152175c02c4021800a0024015802f006607cc0fd800f804a008401a85eb001d00ce00180050112013401e808f2a1e0fc454e8ab7075a1c0c3828a8b050a01ca017c0030012001402e8583038e0274012402b805e0ddc0028099012e028c10283d5235e00aa017c003000a00040448098805702745638ad10e6e2b4a011c37729bd003e02f800e803f0054076401d812a2bb2007c00f165a008c597400f801e2d4c39f8b5c801f1ce402b400785fe0afa002c007000a00740158a19001e1cec39f8737142628545048a170b4e17b49a9400f800e0074007801f007e05ec4fd803d141e07f41538a088057005c03086ef20a211fcaa680af0c81007e0248004803b023c00281c7007a09cc035400f800600fc00281c7007a003c015857707ea160c04c8a22801f001c001858301ee283a002c003000a01cc01e800f00ea09dc0038a1300760272002c077001e001401e806b08f20192002c00f0e02001c01e803b000a007c035801d0085003e00390050165001e01791df009a00bc4ff8271001201340038c930ee61fdc025803f007a0274052837d22ce023a003c003009a012c01c802f007a002c0438041001e023c38c83f115a2001c55b809d016216b4019404d80060002025c003000200fc017808f0e0a280431b89fe807f000c036402f80060024138803d02ae0a0c025807519261dcc3fb828500e600fc017808e807f000c025828300ea0a14039803f0206023a025c28302ae00f404783f100960a44050806a80970a0c025808f02ae0024138803d03460df48b387f70ee6324c035404b80060a0c02580290326065403f809b0101012e0738003013a086a022c003000a160a020c00300ea1c040424003800645640204003800600e423580448083000c0594025804a0bf43a2873f16e1009617e8b410e6e2cfa011c7371651007613b8c58802b40bc0524003801200742c081c700ba000c00a8064800700742c0849b00d211940258002802b00740e3806b230e01142b8803d0232424c0b68e810ee200543d58650803b01ec00e85410a7e029a00ec009007a071c0358e090082006c026849b071a009404584eb008a01040e3806b0036013424d838d00d2009404584d7009e15ac0ab8c930ede202400e91e30045013e020801b009a126c0e3806b071a009404586370ac6023c027817913f5013e020801b009a126c1c68025011613b4272805b009d022e03481c700d6010424d856702ae00248c382e3008a0444965876f0eca0b7c01140258936010400d804d071a128c034803d038e01ac27a80b50ace15940ab86f90c6618dc8c3808f008a09cc012808b0ee61dac3fb8811001202dc02e80a303e602e41f8801508ae4e8205cc27314b63fec57f40b7941a284421093a1004502d6004849b0082006c026838d00d213ac26b81c700d6008c02291611695027e0fc802c80830104033409595ca1d1457a405d80ba027a028c09500a101be0378050804f1b2401340b380720112026c4850099000e034800280fb00a496a402b805600f2029c0531b2d0166014805880c35044a7880808057038403e402180420762001c02b0005001e003806081630cd400140af800e471201cc003000e00e2056d18d000502aea4280028153213c00140a59606000a051c00720dd027e00380d680a7014c001409d800e19d201ec0070079026e16180028133001c2044097800e101204ac0bf0005022605d8002810302d4001407f8352000a03cc0a9000501c6055800280df02e400140698966000a02dc0ad000501669438002806b00d402c8a750e8a299a02cc7370e7e2992019c033081d00ee5988002805b09ec01687410e761d1c5a3402d805a1cfc3a28b72805b2d0c39b8b44800f000c43e800700c9009e001802d090d001e01d8007002e010a003d3910006009c01d80950106001a01dc003004e020c01d8077245a000a02ad4b10005009e013806a8093071c03540478006144c7fb4041a30e02f201bcb69006e1d143a08b3c806f2cfc3a38b6c806b29c4537873914c500be0bc80790665008601087450e7e2bea015c055201e50cc60591d4805312d40014027a346000a010cae90e6e2b9a00cca55157a017c540400980a2006492680030012175427580448033000c01580490012008402285d5050a0062010c2a3000500660ed80188013000c004924d0ba900263f88044800f019401d80428007000c004806d000e010c0138021059600d4066805100ca41a40228041011d00860138035011e008414d91db0efe1f340238066804f00f4014803700b645dc13f8037005200bca64808f004201940288059004d016e01b879b005101660b180db0232080c02c877900d21e5c085838f01b101660cd877d0405015e3a28b54809b1244306860f0c5e1932025c611018500de004806c806b01dc0148035201a00bc0038099006e032419f4037800e403404c80370c22127c0264037a01a03140254035805e001c04c80350f360cfa01ac28f005e53249578189201a127c04c81a501a900260048029806a01aa004c009006e049402b400980ee0084300803700ae032425791dd0462023c383936b090a) (ReplayFast.packedGroup 4 0x8e61291890bf9007e2a2801780060014008800f0166005c00f8021000e53c4a5294110e661cb4056834b0d1e018c280802315062a143a18a7c8043000c00280890001001e0088005001e001c0fd8a871505007e001800500220224000801d0022003c0028021004e07e400f40278022003c00282e5040a0aa2010c003003a008435f80050022014401e823f048202cc00b800f247a53c4a5294110e661cb4056834b0d1e018c2808023154a2ab453b82a501fe31b2011c1f303f6149a010c003000a004401a80b3002e003c01094f1294a5044399872d015a2ad41a5868f00c607cc0fd850105c50086008800f000a008410281f905510086008800f000a2ad400fc1fb00590076153803c8023001400e800f0132007c0028011006e006c02e81c7016602740188499004d007e00185830059007603780088023000c2c1400f800a004400781ed0045003e0018005002201e401e800f00a2079c04481ef03c201fc5c682e10bd6007400f805f03ee29f200fca57149e1d14529401d957e2aa43a28aba801f003c002801100e202cc0048499003e00ac017400f802e00e4008800500a2079c0f79411001d0046001800500420074044803b002e1ccc39694f1294a0d0c0198011032500ee010902f014a02cc01087330e5a53c404e834908d6))) (q (ReplayFast.packedGroup 3 0x14044806a800f007c00b8005002200f4044800f08d600840068013003602740058029000e005432b872b0bf210b404840158022003c002809f0551001e0028011013a00f400781fb002a001c01382d1003217e432c8a9715362a6200cc5d100b1004e00b846b000a004401e800f0bf617f4009859d03f60814023833b1f720b82006c011002e007c010846b000a0144006801303f6080400c40138022003c002803703f2453a006c01708d60014008800f003602740298055001a14b40f9812305520f84052400d8c2e026c01480ab014a0034817807d0869002e001846b09ae139c011809d0792024c04680130015) (q (ReplayFast.packedGroup 2 0x1e001800b0132000c0048007047a001401e808f0b0601141f8808903f6000455b870500ea09cc00640098006003c0038011205e00240e3808f01ee02cc12580310932085c21b4011800e00b42f68024801f000c005c00501120004047803d001609cc005800500a200f41f88007047a00367ff8c928017) (ReplayFast.packedGroup 1 0x19c00e8003000e1c6401c8003001200f404782730106000400387190df200140288c930ee61fdc6ec83b88013000c00380490e31)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36842 : (runProg 6 (evenMask 217) (s36842,get4 s36842 0) p36842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h47 h56 h74 h82 h85 h94 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z821,(R Z4766 u8 8),Z821,Z821⟩,⟨Z1640,Z6254,Z1640,Z1640⟩,⟨(R u37 Z2703 37),Z7056,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3825,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1125 85),(R Z5084 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1890 101),(R (R Z6552 u47 47) u111 111),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2926 57),(R Z7350 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4140,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1248,(R Z5460 u56 56),Z1248,Z1248⟩,⟨(R Z2222 u111 111),Z6739,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3172,(R (R Z7647 u47 47) u111 111),Z3172,Z3172⟩⟩,⟨⟨Z695,Z4504,Z695,Z695⟩,⟨Z1470,Z5969,Z1470,Z1470⟩,⟨(R u108 Z2474 108),Z6885,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3390,(R (R (R Z7790 u47 47) u111 111) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z4849 u8 8),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1726,Z6313,Z1726,Z1726⟩,⟨Z2760,(R Z7110 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R Z323 u8 8),Z3875,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1169 u21 21),(R Z5123 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1957 u104 104),Z6594,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2952 57),(R Z7387 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z596,Z4232,Z596,Z596⟩,⟨(R u82 Z1348 82),Z5671,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2268 108),(R Z6782 u94 94),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3213,(R (R (R Z7681 u47 47) u111 111) u128 128),Z3213,Z3213⟩⟩,⟨⟨(R Z747 u47 47),Z4564,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1511,(R (R Z6009 u47 47) u111 111),Z1511,Z1511⟩,⟨(R u82 Z2574 82),Z6934,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3464,(R (R (R Z7836 u47 47) u111 111) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R (R Z4894 u8 8) u56 56),Z1006,Z1006⟩,⟨Z1788,(R Z6449 u94 94),Z1788,Z1788⟩,⟨Z2803,(R Z7137 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z385,(R Z3992 u8 8),Z385,Z385⟩,⟨(R u85 Z1189 85),Z5156,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6628 u104 104) u128 128),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7444,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z647,Z4332,Z647,Z647⟩,⟨(R u91 Z1381 91),(R Z5749 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),(R Z6830 u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3276,(R (R (R Z7724 u47 47) u94 94) u111 111),Z3276,Z3276⟩⟩,⟨⟨Z777,Z4628,Z777,Z777⟩,⟨(R u27 Z1554 27),Z6066,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2619 u52 52),Z6980,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3536⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3784,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1035 116),Z5003,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1847 116),(R (R (R Z6514 u47 47) u94 94) u111 111),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2853,(R (R Z7165 u47 47) u111 111),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1230,Z5363,Z1230,Z1230⟩,⟨(R u10 Z2137 10),Z6713,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z3112 57),(R (R Z7467 u104 104) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4432,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1400 27),(R Z5847 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R Z6855 u128 128),Z2371,Z2371⟩,⟨Z3351,(R (R Z7761 u47 47) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z805,Z4700,Z805,Z805⟩,⟨(R u91 Z1592 91),Z6122,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2685 116),Z7007,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z825,(R Z4802 u8 8),Z825,Z825⟩,⟨(R (R Z1656 u94 94) u128 128),Z6282,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u37 Z2714 37),Z7070,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3840,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u82 Z1133 82),Z5088,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1895 101),(R Z6566 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2935 121),Z7359,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4156,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1252,Z5529,Z1252,Z1252⟩,⟨(R u108 Z2254 108),Z6745,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3179,Z7654,Z3179,Z3179⟩⟩,⟨⟨Z712,Z4520,Z712,Z712⟩,⟨Z1489,(R Z5986 u94 94),Z1489,Z1489⟩,⟨(R u57 Z2503 57),Z6891,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3417,(R (R (R Z7803 u47 47) u104 104) u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z938 27),(R Z4857 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1735 u38 38),(R Z6319 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7116,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R u85 Z1175 85),Z5138,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1962 37),(R Z6600 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2973 121),Z7425,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4252,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1364 27),Z5710,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2273 108),Z6787,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3237 u47 47),(R (R (R Z7692 u47 47) u94 94) u111 111),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z752,Z4580,Z752,Z752⟩,⟨Z1515,(R Z6026 u128 128),Z1515,Z1515⟩,⟨(R u116 Z2581 116),(R Z6938 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3470,(R (R Z7846 u47 47) u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1014 u52 52),(R (R Z4900 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1812,(R Z6462 u104 104),Z1812,Z1812⟩,⟨Z2824,Z7143,Z2824,Z2824⟩⟩,⟨⟨Z393,(R Z4008 u8 8),Z393,Z393⟩,⟨Z1199,Z5175,Z1199,Z1199⟩,⟨(R u57 Z2076 57),Z6666,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7450,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z656,Z4360,Z656,Z656⟩,⟨(R u91 Z1387 91),Z5760,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,(R Z6837 u94 94),Z2332,Z2332⟩,⟨(R Z3286 u56 56),(R (R Z7736 u47 47) u111 111),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z783,Z4652,Z783,Z783⟩,⟨(R u27 Z1564 27),Z6078,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2627 116),(R (R (R Z6987 u47 47) u94 94) u111 111),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3545⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3791,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5020,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u116 Z1854 116),(R Z6523 u94 94),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2857,(R Z7172 u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z471 10),Z4080,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1234,Z5372,Z1234,Z1234⟩,⟨Z2148,Z6721,Z2148,Z2148⟩,⟨(R u121 Z3136 121),(R Z7478 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z680,(R Z4456 u56 56),Z680,Z680⟩,⟨(R u27 Z1404 27),Z5851,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R Z6861 u104 104),Z2378,Z2378⟩,⟨Z3359,(R Z7768 u128 128),Z3359,Z3359⟩⟩,⟨⟨Z809,(R Z4716 u56 56),Z809,Z809⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R u116 Z2689 116),(R Z7013 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4807 u8 8),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6304,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7074 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3860,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1148,Z5100,Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z6577,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2941 121),(R (R Z7365 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z4180,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5599,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2259 108),(R Z6768 u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3201,(R Z7659 u128 128),Z3201,Z3201⟩⟩,⟨⟨(R Z721 u94 94),Z4536,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1502,Z5990,Z1502,Z1502⟩,⟨Z2547,Z6898,Z2547,Z2547⟩,⟨Z3436,(R (R (R Z7809 u47 47) u104 104) u111 111),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z954 27),(R Z4863 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1760,Z6337,Z1760,Z1760⟩,⟨Z2788,(R (R (R Z7123 u47 47) u94 94) u111 111),Z2788,Z2788⟩⟩,⟨⟨(R Z348 u69 69),Z3886,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1180,Z5142,Z1180,Z1180⟩,⟨(R u101 Z1996 101),(R (R (R Z6610 u47 47) u104 104) u111 111),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2977 121),Z7431,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z4280,Z618,Z618⟩,⟨(R u27 Z1368 27),Z5723,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2281 37),(R Z6792 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7699 u94 94),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z761,Z4596,Z761,Z761⟩,⟨Z1520,Z6043,Z1520,Z1520⟩,⟨(R u82 Z2585 82),Z6944,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1022 116),Z4911,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1817,(R (R Z6476 u47 47) u111 111),Z1817,Z1817⟩,⟨(R Z2830 u56 56),(R Z7149 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4024 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1206,(R Z5188 u56 56),Z1206,Z1206⟩,⟨(R u121 Z2106 121),(R (R Z6681 u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3074 u52 52),Z7455,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z668 u69 69),Z4388,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1392 91),Z5771,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6845,Z2348,Z2348⟩,⟨Z3321,(R (R (R Z7743 u47 47) u104 104) u111 111),Z3321,Z3321⟩⟩,⟨⟨Z790,Z4668,Z790,Z790⟩,⟨(R u27 Z1571 27),(R (R Z6083 u47 47) u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2674 116),(R (R Z6996 u47 47) u111 111),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3563⟩⟩,⟨⟨⟨Z188,Z3813,Z188,Z188⟩,⟨Z1095,Z5041,Z1095,Z1095⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6538 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2892 116),Z7333,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u10 Z480 10),Z4100,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1238,Z5401,Z1238,Z1238⟩,⟨Z2160,(R (R Z6726 u47 47) u111 111),Z2160,Z2160⟩,⟨(R u121 Z3143 121),Z7486,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4472,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1424 91),(R Z5871 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z6872,Z2435,Z2435⟩,⟨Z3376,(R Z7774 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z813,Z4732,Z813,Z813⟩,⟨Z1621,(R (R Z6149 u47 47) u111 111),Z1621,Z1621⟩,⟨(R u116 Z2693 116),Z7025,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3653,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 Z926 82),(R Z4812 u8 8),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6309,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7080,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨Z1157,Z5113,Z1157,Z1157⟩,⟨(R u101 Z1938 101),(R (R Z6582 u47 47) u111 111),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2948 57),(R (R (R Z7372 u47 47) u104 104) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4204,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5634 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2263 108),Z6776,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7673 u47 47) u111 111),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z725,Z4552,Z725,Z725⟩,⟨Z1506,(R Z6000 u104 104),Z1506,Z1506⟩,⟨(R (R Z2565 u18 18) u52 52),Z6922,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3445,(R (R Z7816 u104 104) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),(R Z4867 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z6341,Z1765,Z1765⟩,⟨Z2797,(R (R Z7132 u47 47) u111 111),Z2797,Z2797⟩⟩,⟨⟨Z380,(R Z3976 u8 8),Z380,Z380⟩,⟨Z1184,Z5147,Z1184,Z1184⟩,⟨Z2016,(R Z6624 u104 104),Z2016,Z2016⟩,⟨(R u121 Z2981 121),(R Z7438 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z640,Z4304,Z640,Z640⟩,⟨(R u27 Z1377 27),Z5736,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),(R (R Z6824 u47 47) u111 111),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3268,(R (R (R (R Z7707 u47 47) u94 94) u104 104) u111 111),Z3268,Z3268⟩⟩,⟨⟨(R Z773 u111 111),Z4612,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1524,(R Z6058 u94 94),Z1524,Z1524⟩,⟨Z2613,(R Z6974 u104 104),Z2613,Z2613⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 (R u82 Z1030 82) 116),(R Z4948 u56 56),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1825,(R Z6498 u94 94),Z1825,Z1825⟩,⟨Z2839,Z7160,Z2839,Z2839⟩⟩,⟨⟨Z406,(R Z4040 u8 8),Z406,Z406⟩,⟨(R (R Z1225 u8 8) u56 56),Z5192,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2122,(R (R (R Z6688 u47 47) u111 111) u128 128),Z2122,Z2122⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7460 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u10 Z672 10),Z4412,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1396 27),(R Z5785 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z6850,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3339,Z7756,Z3339,Z3339⟩⟩,⟨⟨(R Z799 u8 8),Z4684,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),(R Z6098 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2679 116),(R Z7001 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3570⟩⟩,⟨⟨⟨Z192,Z3818,Z192,Z192⟩,⟨Z1115,(R Z5069 u56 56),Z1115,Z1115⟩,⟨(R u37 Z1881 37),Z6548,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2916 57),(R Z7343 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,⟨Z1244,Z5416,Z1244,Z1244⟩,⟨(R Z2194 u44 44),Z6732,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3158,(R Z7634 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u10 Z688 10),Z4488,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1428 91),Z5954,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,(R (R (R Z6877 u47 47) u111 111) u128 128),Z2455,Z2455⟩,⟨Z3384,Z7785,Z3384,Z3384⟩⟩,⟨⟨Z817,(R Z4751 u8 8),Z817,Z817⟩,⟨Z1629,Z6245,Z1629,Z1629⟩,⟨(R u116 Z2697 116),(R (R (R Z7030 u47 47) u111 111) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,(R Z4774 u8 8),Z822,Z822⟩,⟨Z1649,(R Z6262 u104 104),Z1649,Z1649⟩,⟨(R u37 Z2706 37),(R Z7057 u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u85 (R u82 Z1127 82) 85),Z5085,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u101 Z1891 101),Z6558,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2929 57),(R Z7354 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4144,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1249,Z5462,Z1249,Z1249⟩,⟨(R u108 Z2250 108),(R Z6740 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3173,Z7649,Z3173,Z3173⟩⟩,⟨⟨Z699,Z4508,Z699,Z699⟩,⟨(R Z1473 u21 21),Z5970,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),Z6886,(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨Z3412,Z7794,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3670,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u82 (R Z933 u81 81) 82),(R Z4852 u8 8),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1732,Z6315,Z1732,Z1732⟩,⟨Z2771,Z7112,Z2771,Z2771⟩⟩,⟨⟨(R Z324 u8 8),Z3876,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1170 u21 21),Z5125,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1958,(R Z6597 u128 128),Z1958,Z1958⟩,⟨(R u57 Z2953 57),(R (R Z7389 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4240 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5689 u56 56),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u108 Z2269 108),Z6783,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3220,Z7685,Z3220,Z3220⟩⟩,⟨⟨(R Z749 u47 47),Z4568,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1512,(R (R Z6010 u47 47) u111 111),Z1512,Z1512⟩,⟨(R u116 Z2578 116),(R Z6935 u94 94),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3465,Z7840,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4895 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1789,Z6454,Z1789,Z1789⟩,⟨Z2804,Z7139,Z2804,Z2804⟩⟩,⟨⟨Z387,(R Z3996 u8 8),Z387,Z387⟩,⟨(R u85 Z1190 85),(R Z5161 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6653 u47 47) u111 111),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7445 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z648,Z4336,Z648,Z648⟩,⟨(R u91 Z1383 91),Z5750,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),(R Z6833 u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3277,(R (R (R Z7725 u47 47) u94 94) u111 111),Z3277,Z3277⟩⟩,⟨⟨Z778,(R Z4636 u56 56),Z778,Z778⟩,⟨(R u27 Z1558 27),Z6068,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2621 116),(R Z6982 u94 94),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3538⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3786,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1070 85),Z5005,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1848,(R (R (R Z6515 u47 47) u94 94) u111 111),Z1848,Z1848⟩,⟨Z2854,(R (R (R Z7166 u47 47) u111 111) u128 128),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1231,Z5366,Z1231,Z1231⟩,⟨(R Z2138 u44 44),Z6716,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z3117 57),(R (R Z7474 u47 47) u111 111),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4436,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1401 27),(R Z5848 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R Z6857 u104 104),Z2374,Z2374⟩,⟨Z3352,(R (R (R Z7762 u47 47) u111 111) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z806,Z4704,Z806,Z806⟩,⟨(R u91 Z1596 91),(R Z6125 u94 94),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2686 116),(R Z7008 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z826,(R Z4803 u8 8),Z826,Z826⟩,⟨(R Z1657 u128 128),Z6286,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 Z2729 101),(R Z7071 u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1134 82),Z5091,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1896 101),(R Z6567 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2937 121),Z7360,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4164,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1253,Z5550,Z1253,Z1253⟩,⟨(R u108 Z2255 108),Z6746,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3181,(R (R Z7655 u47 47) u111 111),Z3181,Z3181⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4524,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u85 Z1493 85),(R Z5987 u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2516 121),Z6892,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3420,(R Z7805 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3692,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u27 Z941 27),(R Z4858 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),(R (R Z6329 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R Z7118 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,⟨(R u85 Z1176 85),Z5139,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1970 37),(R Z6606 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2974 121),(R Z7426 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4264,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1365 27),Z5714,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2274 108),(R (R Z6788 u47 47) u111 111),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3252,(R Z7694 u94 94),Z3252,Z3252⟩⟩,⟨⟨Z753,Z4584,Z753,Z753⟩,⟨Z1516,(R Z6028 u128 128),Z1516,Z1516⟩,⟨(R u116 (R u82 Z2582 82) 116),Z6940,(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩,⟨Z3472,(R (R (R Z7847 u47 47) u111 111) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z4901 u8 8),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1813,Z6469,Z1813,Z1813⟩,⟨(R Z2827 u56 56),(R Z7144 u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z396,(R Z4012 u8 8),Z396,Z396⟩,⟨Z1201,Z5176,Z1201,Z1201⟩,⟨Z2086,(R Z6669 u128 128),Z2086,Z2086⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7451,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,Z4364,Z660,Z660⟩,⟨(R u91 Z1388 91),Z5767,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,(R Z6840 u104 104),Z2336,Z2336⟩,⟨(R Z3290 u56 56),Z7739,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z784,Z4656,Z784,Z784⟩,⟨(R u27 Z1565 27),Z6080,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2630 116),Z6992,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3546⟩⟩,⟨⟨⟨Z172,Z3792,Z172,Z172⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5025 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6527 u94 94),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2858,Z7297,Z2858,Z2858⟩⟩,⟨⟨(R u10 Z472 10),Z4084,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1235,Z5381,Z1235,Z1235⟩,⟨(R u108 Z2154 108),Z6722,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3137 121),(R (R Z7480 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,Z4460,Z681,Z681⟩,⟨(R u91 Z1421 91),Z5852,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,(R (R Z6862 u104 104) u128 128),Z2379,Z2379⟩,⟨Z3372,(R Z7770 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z810,(R Z4720 u56 56),Z810,Z810⟩,⟨Z1608,(R Z6137 u104 104),Z1608,Z1608⟩,⟨(R u116 Z2690 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z920 82),(R (R Z4809 u8 8) u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6305 u94 94),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2738 101),Z7076,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1154,Z5101,Z1154,Z1154⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6578,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2945 121),Z7368,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z566 10),Z4184,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5601,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2260 108),Z6769,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3205 u128 128),(R Z7661 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4540 u56 56),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1503,Z5994,Z1503,Z1503⟩,⟨Z2558,Z6899,Z2558,Z2558⟩,⟨Z3437,(R (R (R Z7810 u47 47) u104 104) u111 111),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3708,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z967 91),(R (R Z4864 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1761,Z6338,Z1761,Z1761⟩,⟨Z2790,(R Z7125 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R Z349 u69 69),Z3888,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1181,(R Z5144 u56 56),Z1181,Z1181⟩,⟨(R u101 Z1997 101),(R (R (R Z6612 u47 47) u104 104) u111 111),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2978 121),Z7432,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,Z4288,Z621,Z621⟩,⟨(R u27 Z1369 27),Z5730,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2284 37),Z6819,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R (R Z7700 u47 47) u94 94) u111 111),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z764,Z4600,Z764,Z764⟩,⟨Z1521,Z6053,Z1521,Z1521⟩,⟨(R u82 Z2586 82),(R Z6945 u128 128),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1025 116),Z4914,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1818,(R Z6494 u94 94),Z1818,Z1818⟩,⟨(R Z2831 u56 56),(R Z7150 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4028 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1212,(R Z5189 u56 56),Z1212,Z1212⟩,⟨(R u121 Z2109 121),(R (R Z6682 u47 47) u111 111),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7456 u47 47) u111 111),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z669 u69 69),Z4396,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1393 91),Z5772,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6846,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3322,(R Z7745 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z793,Z4672,Z793,Z793⟩,⟨(R u27 Z1572 27),(R (R Z6084 u47 47) u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2675 116),Z6998,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3564⟩⟩,⟨⟨⟨Z189,Z3814,Z189,Z189⟩,⟨Z1109,(R Z5051 u56 56),Z1109,Z1109⟩,⟨(R u37 Z1878 37),Z6545,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2898 116),(R Z7335 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4105 u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1241,Z5402,Z1241,Z1241⟩,⟨(R Z2168 u74 74),Z6728,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z3144 121),(R Z7487 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z685,Z4476,Z685,Z685⟩,⟨(R u91 Z1425 91),Z5872,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,(R Z6873 u128 128),Z2449,Z2449⟩,⟨Z3378,(R (R Z7775 u104 104) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z814,(R Z4733 u8 8),Z814,Z814⟩,⟨Z1622,(R (R Z6150 u47 47) u111 111),Z1622,Z1622⟩,⟨(R u116 Z2694 116),(R Z7026 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨(R u82 Z927 82),(R Z4824 u8 8),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6310,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7081 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z318,Z3866,Z318,Z318⟩,⟨Z1158,Z5114,Z1158,Z1158⟩,⟨(R u101 Z1939 101),(R (R Z6583 u47 47) u111 111),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2949 57),(R Z7375 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z577 10),Z4212,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5636,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2265 108),Z6777,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3209 u94 94),Z7675,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z726,Z4556,Z726,Z726⟩,⟨Z1507,Z6005,Z1507,Z1507⟩,⟨(R u116 Z2568 116),(R Z6924 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3446,(R (R Z7817 u104 104) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u81 81),(R (R Z4885 u8 8) u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1773,Z6342,Z1773,Z1773⟩,⟨Z2800,Z7134,Z2800,Z2800⟩⟩,⟨⟨Z381,(R Z3980 u8 8),Z381,Z381⟩,⟨(R u85 Z1186 85),Z5150,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6625 u104 104) u128 128),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2982 121),(R (R (R Z7439 u47 47) u94 94) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z642,Z4308,Z642,Z642⟩,⟨(R u91 Z1378 91),Z5737,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2299 u47 47),Z6826,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3270,(R (R (R Z7718 u47 47) u94 94) u111 111),Z3270,Z3270⟩⟩,⟨⟨(R Z774 u111 111),Z4616,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1525,Z6061,Z1525,Z1525⟩,⟨(R Z2615 u52 52),Z6976,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3512⟩⟩,⟨⟨⟨Z139,Z3776,Z139,Z139⟩,⟨(R u116 (R u82 Z1031 82) 116),Z4955,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1831,(R Z6500 u94 94),Z1831,Z1831⟩,⟨Z2841,Z7161,Z2841,Z2841⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4044 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5266,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u10 Z2126 10),Z6702,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z3105,(R (R (R Z7463 u47 47) u104 104) u111 111),Z3105,Z3105⟩⟩,⟨⟨Z673,Z4416,Z673,Z673⟩,⟨(R u27 Z1397 27),Z5787,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),(R (R Z6851 u47 47) u111 111),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3341,Z7757,Z3341,Z3341⟩⟩,⟨⟨(R Z801 u8 8),Z4688,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),(R Z6100 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2680 116),Z7003,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3572⟩⟩,⟨⟨⟨Z193,Z3820,Z193,Z193⟩,⟨(R (R Z1117 u18 18) u21 21),Z5073,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u37 Z1885 37),(R (R Z6549 u47 47) u111 111),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2918 57),(R Z7344 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1245,Z5417,Z1245,Z1245⟩,⟨(R (R Z2195 u44 44) u47 47),Z6733,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨Z3160,(R (R (R Z7638 u47 47) u94 94) u111 111),Z3160,Z3160⟩⟩,⟨⟨(R u10 Z689 10),Z4492,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1446,Z5957,Z1446,Z1446⟩,⟨(R (R Z2458 u44 44) u47 47),Z6881,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3385,(R Z7786 u128 128),Z3385,Z3385⟩⟩,⟨⟨Z818,(R Z4753 u8 8),Z818,Z818⟩,⟨Z1630,Z6247,Z1630,Z1630⟩,⟨(R u116 Z2698 116),Z7034,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z823,(R Z4789 u8 8),Z823,Z823⟩,⟨(R (R Z1654 u94 94) u128 128),Z6270,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u37 Z2708 37),Z7058,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3835,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z5086,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 Z1892 101),Z6562,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2931 121),Z7356,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4148,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1250,Z5472,Z1250,Z1250⟩,⟨(R u108 Z2252 108),Z6742,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3174,Z7650,Z3174,Z3174⟩⟩,⟨⟨Z701,Z4512,Z701,Z701⟩,⟨(R u85 Z1487 85),Z5982,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u57 Z2490 57),Z6889,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3413,(R Z7795 u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R Z934 u81 81) 82),(R (R Z4855 u8 8) u56 56),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R Z1733 u38 38),(R Z6317 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7113 u47 47) u111 111),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z331,Z3879,Z331,Z331⟩,⟨Z1173,Z5127,Z1173,Z1173⟩,⟨(R u37 Z1959 37),(R Z6598 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2954 57),(R (R Z7390 u47 47) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4244,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1362 27),Z5691,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2271 108),Z6784,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3233,(R Z7688 u94 94),Z3233,Z3233⟩⟩,⟨⟨(R Z750 u47 47),Z4572,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1513,Z6018,Z1513,Z1513⟩,⟨(R u116 Z2579 116),Z6936,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3467,(R Z7841 u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1012 u18 18) u52 52),(R (R Z4898 u8 8) u56 56),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1791,Z6458,Z1791,Z1791⟩,⟨Z2805,(R (R Z7140 u47 47) u111 111),Z2805,Z2805⟩⟩,⟨⟨Z390,(R Z4000 u8 8),Z390,Z390⟩,⟨Z1193,Z5163,Z1193,Z1193⟩,⟨(R u57 Z2067 57),(R (R Z6654 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7447,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z650,Z4348,Z650,Z650⟩,⟨(R u91 Z1384 91),Z5751,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6834 u47 47) u94 94) u111 111),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3280,(R (R (R (R Z7726 u47 47) u94 94) u111 111) u128 128),Z3280,Z3280⟩⟩,⟨⟨Z780,Z4640,Z780,Z780⟩,⟨(R u27 Z1559 27),(R Z6070 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2623 116),(R Z6983 u94 94),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3539⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3787,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1072 85),Z5010,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R (R Z6516 u47 47) u94 94) u111 111),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2855,Z7170,Z2855,Z2855⟩⟩,⟨⟨(R Z455 u74 74),Z4072,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1232,(R Z5369 u56 56),Z1232,Z1232⟩,⟨(R u108 Z2144 108),Z6719,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3124 57),Z7476,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4444,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1402 27),(R Z5849 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,(R (R (R Z6858 u47 47) u104 104) u111 111),Z2376,Z2376⟩,⟨Z3353,Z7766,Z3353,Z3353⟩⟩,⟨⟨Z807,Z4708,Z807,Z807⟩,⟨(R u91 Z1597 91),(R Z6126 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2687 116),(R Z7010 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z827,(R Z4804 u8 8),Z827,Z827⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6289 u128 128),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u101 Z2732 101),Z7072,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨Z1137,Z5092,Z1137,Z1137⟩,⟨(R u101 Z1898 101),(R Z6570 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2939 121),(R Z7361 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4168,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,(R Z5568 u56 56),Z1254,Z1254⟩,⟨(R u108 Z2256 108),(R Z6747 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3183,Z7657,Z3183,Z3183⟩⟩,⟨⟨(R Z719 u74 74),Z4528,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1496 u94 94),(R Z5988 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2537 u81 81),Z6895,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3432,(R Z7806 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),(R Z4859 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,(R (R Z6330 u47 47) u111 111),Z1755,Z1755⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7119 u94 94),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z336,Z3883,Z336,Z336⟩,⟨(R u85 Z1177 85),Z5140,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1971 37),(R Z6608 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2975 121),Z7428,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4272,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1366 27),Z5715,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u108 Z2275 108),Z6790,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7695 u94 94),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z755,Z4588,Z755,Z755⟩,⟨Z1518,Z6030,Z1518,Z1518⟩,⟨(R u116 (R u82 Z2583 82) 116),(R (R Z6941 u47 47) u111 111),(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩,⟨Z3475,(R (R (R Z7848 u47 47) u111 111) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1018 82),Z4906,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1814,(R (R Z6473 u47 47) u111 111),Z1814,Z1814⟩,⟨(R Z2828 u56 56),(R Z7146 u104 104),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z400,(R Z4015 u8 8),Z400,Z400⟩,⟨Z1202,Z5177,Z1202,Z1202⟩,⟨(R u121 Z2093 121),(R Z6672 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7452 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4380,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z5769,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6842,Z2341,Z2341⟩,⟨Z3317,(R Z7740 u128 128),Z3317,Z3317⟩⟩,⟨⟨Z787,(R Z4660 u56 56),Z787,Z787⟩,⟨(R u27 Z1566 27),(R (R Z6081 u47 47) u111 111),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,(R Z6993 u104 104),Z2639,Z2639⟩,Z3550⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z5038 u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u108 Z1859 108),Z6534,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2886 116),(R Z7299 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u10 Z475 10),Z4088,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1236,(R Z5399 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2155 108),(R Z6723 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3138 121),(R (R Z7481 u47 47) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4464,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1422 91),(R Z5869 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,(R (R Z6869 u47 47) u111 111),Z2380,Z2380⟩,⟨Z3373,(R (R (R Z7771 u47 47) u104 104) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z811,Z4724,Z811,Z811⟩,⟨Z1614,(R Z6138 u104 104),Z1614,Z1614⟩,⟨(R u116 Z2691 116),(R (R Z7022 u47 47) u111 111),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z921 82),(R Z4810 u8 8),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6306 u94 94),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2740 101),(R (R Z7077 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3862,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1155,(R Z5111 u56 56),Z1155,Z1155⟩,⟨(R u101 Z1936 101),Z6580,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2946,(R Z7369 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z567 10),Z4188,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5604 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2261 108),Z6773,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7662 u47 47) u104 104) u111 111),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4544,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1504,Z5996,Z1504,Z1504⟩,⟨(R Z2562 u52 52),(R Z6900 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3441,(R (R (R (R Z7811 u47 47) u104 104) u111 111) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨(R u91 Z971 91),(R Z4865 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,Z6339,Z1762,Z1762⟩,⟨Z2792,(R Z7126 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R Z350 u69 69),Z3891,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1182,Z5145,Z1182,Z1182⟩,⟨(R u101 Z2000 101),(R Z6620 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2979 121),(R Z7434 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z624,Z4292,Z624,Z624⟩,⟨(R u27 Z1374 27),(R Z5734 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2285 37),Z6820,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3265,(R Z7702 u94 94),Z3265,Z3265⟩⟩,⟨⟨Z771,Z4604,Z771,Z771⟩,⟨Z1522,Z6054,Z1522,Z1522⟩,⟨Z2594,Z6972,Z2594,Z2594⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1027 82),(R Z4917 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1819,(R Z6495 u94 94),Z1819,Z1819⟩,⟨Z2836,(R (R Z7151 u104 104) u128 128),Z2836,Z2836⟩⟩,⟨⟨(R Z404 u104 104),(R Z4032 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1223 u56 56),Z5190,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2112,(R (R (R Z6685 u47 47) u111 111) u128 128),Z2112,Z2112⟩,⟨(R (R Z3077 u44 44) u52 52),Z7458,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z670 u69 69),Z4400,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1394,Z5773,Z1394,Z1394⟩,⟨(R Z2351 u38 38),(R Z6847 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3327,(R (R Z7747 u104 104) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z796,Z4676,Z796,Z796⟩,⟨(R u91 Z1580 91),Z6090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2677 116),Z6999,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3568⟩⟩,⟨⟨⟨Z190,Z3816,Z190,Z190⟩,⟨Z1110,Z5056,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z6546,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7338 u47 47) u111 111),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4107 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1242,(R Z5413 u56 56),Z1242,Z1242⟩,⟨Z2170,Z6729,Z2170,Z2170⟩,⟨(R u121 Z3150 121),(R Z7488 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z686,Z4480,Z686,Z686⟩,⟨(R u91 Z1426 91),(R Z5910 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,(R (R Z6875 u47 47) u111 111),Z2450,Z2450⟩,⟨Z3380,(R (R Z7782 u47 47) u111 111),Z3380,Z3380⟩⟩,⟨⟨Z815,(R Z4734 u8 8),Z815,Z815⟩,⟨Z1626,Z6158,Z1626,Z1626⟩,⟨(R u116 Z2695 116),(R (R Z7028 u47 47) u111 111),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 (R Z930 u81 81) 82),(R (R Z4834 u8 8) u56 56),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6311,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,Z7108,Z2753,Z2753⟩⟩,⟨⟨(R Z321 u8 8),Z3868,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1167,Z5116,Z1167,Z1167⟩,⟨(R u101 Z1940 101),(R (R Z6584 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2950 57),(R (R Z7376 u104 104) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z579 10),Z4220,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1307,Z5656,Z1307,Z1307⟩,⟨(R u108 Z2266 108),(R Z6778 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7679 u47 47) u111 111),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z729,Z4560,Z729,Z729⟩,⟨Z1509,Z6006,Z1509,Z1509⟩,⟨(R u116 Z2570 116),Z6926,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3456,(R (R Z7834 u47 47) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R Z4886 u8 8),Z989,Z989⟩,⟨Z1786,Z6343,Z1786,Z1786⟩,⟨Z2801,Z7135,Z2801,Z2801⟩⟩,⟨⟨Z382,(R Z3984 u8 8),Z382,Z382⟩,⟨(R u85 Z1187 85),(R Z5153 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6626 u104 104) u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2999,(R Z7441 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z643,Z4312,Z643,Z643⟩,⟨(R u91 Z1379 91),(R Z5747 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z6827,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3271,(R Z7720 u94 94),Z3271,Z3271⟩⟩,⟨⟨(R Z775 u111 111),Z4620,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1526,Z6062,Z1526,Z1526⟩,⟨(R Z2616 u52 52),(R (R Z6977 u47 47) u111 111),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3515⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨(R u116 Z1033 116),Z4980,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6509 u94 94),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2842,(R Z7162 u128 128),Z2842,Z2842⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4048 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5276,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2134,(R Z6710 u128 128),Z2134,Z2134⟩,⟨(R u57 Z3106 57),(R Z7465 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z674,Z4424,Z674,Z674⟩,⟨(R u27 Z1398 27),Z5788,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6853,Z2367,Z2367⟩,⟨Z3343,(R Z7758 u128 128),Z3343,Z3343⟩⟩,⟨⟨(R Z802 u8 8),Z4692,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1590 91),Z6110,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2682 116),(R (R Z7004 u47 47) u111 111),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5077,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6550 u47 47) u111 111),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2919 57),(R Z7347 u94 94),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4120,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1246,Z5454,Z1246,Z1246⟩,⟨(R u108 Z2198 108),(R Z6737 u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3167,Z7643,Z3167,Z3167⟩⟩,⟨⟨(R u10 Z690 10),Z4496,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1447,Z5958,Z1447,Z1447⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z6882 u128 128),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,⟨Z3386,(R (R Z7788 u47 47) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z819,(R Z4757 u8 8),Z819,Z819⟩,⟨Z1631,(R Z6249 u94 94),Z1631,Z1631⟩,⟨(R u116 Z2699 116),(R Z7035 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z824,(R Z4797 u8 8),Z824,Z824⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6274 u47 47) u111 111),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u37 Z2712 37),Z7062,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3839,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),Z5087,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1894 101),(R Z6565 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2934 121),(R (R Z7357 u47 47) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4152,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1251,(R Z5490 u56 56),Z1251,Z1251⟩,⟨(R u108 Z2253 108),(R (R Z6743 u47 47) u111 111),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3178,(R Z7652 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z706,Z4516,Z706,Z706⟩,⟨(R u85 Z1488 85),(R Z5985 u94 94),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u57 Z2497 57),(R Z6890 u94 94),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3415,(R Z7796 u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3690,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z936,(R Z4856 u8 8),Z936,Z936⟩,⟨(R Z1734 u38 38),(R Z6318 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7115,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z332,Z3880,Z332,Z332⟩,⟨(R Z1174 u21 21),Z5136,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1961 37),(R Z6599 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2955 57),Z7424,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z608,Z4248,Z608,Z608⟩,⟨(R u27 Z1363 27),Z5708,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2272 108),(R Z6785 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3234 u47 47),(R Z7691 u94 94),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z751,(R Z4576 u56 56),Z751,Z751⟩,⟨Z1514,Z6022,Z1514,Z1514⟩,⟨(R u116 (R u82 Z2580 82) 116),Z6937,(R u116 (R u82 Z2580 82) 116),(R u116 (R u82 Z2580 82) 116)⟩,⟨Z3469,(R Z7842 u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z113,Z3742,Z113,Z113⟩,⟨(R (R Z1013 u18 18) u52 52),(R (R Z4899 u8 8) u56 56),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1799,(R Z6461 u104 104),Z1799,Z1799⟩,⟨Z2806,Z7142,Z2806,Z2806⟩⟩,⟨⟨Z391,(R Z4004 u8 8),Z391,Z391⟩,⟨Z1194,(R Z5174 u56 56),Z1194,Z1194⟩,⟨(R u57 Z2070 57),Z6664,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7448 u47 47) u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z654,(R Z4356 u56 56),Z654,Z654⟩,⟨(R u91 Z1385 91),Z5752,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R Z6836 u94 94),Z2329,Z2329⟩,⟨Z3283,Z7735,Z3283,Z3283⟩⟩,⟨⟨Z781,Z4644,Z781,Z781⟩,⟨(R u27 Z1560 27),(R Z6072 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2626 116),(R Z6986 u94 94),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3540⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3789,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5011,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u108 Z1853 108),(R Z6521 u94 94),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2856,(R Z7171 u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z463 10),Z4076,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1233,Z5371,Z1233,Z1233⟩,⟨(R u108 Z2145 108),(R Z6720 u94 94),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3132 121),Z7477,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z679,Z4448,Z679,Z679⟩,⟨(R u27 Z1403 27),Z5850,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,(R Z6860 u104 104),Z2377,Z2377⟩,⟨Z3355,(R Z7767 u128 128),Z3355,Z3355⟩⟩,⟨⟨Z808,(R Z4712 u56 56),Z808,Z808⟩,⟨(R u91 Z1598 91),Z6130,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2688 116),(R (R (R Z7011 u47 47) u104 104) u111 111),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z828,(R Z4806 u8 8),Z828,Z828⟩,⟨Z1659,Z6303,Z1659,Z1659⟩,⟨(R u101 Z2734 101),Z7073,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3859,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1140 82),Z5095,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1899 101),(R Z6572 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2940 121),Z7364,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,(R Z4176 u56 56),Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5591,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2258 108),Z6767,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3192,Z7658,Z3192,Z3192⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4532,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1501,Z5989,Z1501,Z1501⟩,⟨Z2541,(R (R Z6896 u47 47) u111 111),Z2541,Z2541⟩,⟨Z3433,(R (R Z7807 u104 104) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3696,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u27 Z951 27),(R Z4861 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1759,(R (R Z6332 u47 47) u111 111),Z1759,Z1759⟩,⟨Z2781,(R Z7122 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R Z347 u69 69),Z3884,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1178 85),Z5141,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1974 37),(R (R (R Z6609 u47 47) u104 104) u111 111),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2976 121),(R (R Z7429 u47 47) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4276,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1367 27),Z5716,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2276,Z6791,Z2276,Z2276⟩,⟨(R Z3259 u128 128),(R (R Z7696 u94 94) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨Z1519,Z6041,Z1519,Z1519⟩,⟨Z2584,Z6943,Z2584,Z2584⟩,⟨Z3479,(R Z7852 u128 128),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 (R u82 Z1019 82) 116),Z4910,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1815,(R (R Z6474 u47 47) u111 111),Z1815,Z1815⟩,⟨(R Z2829 u56 56),(R (R (R Z7147 u47 47) u104 104) u111 111),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4016 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1203,(R Z5187 u56 56),Z1203,Z1203⟩,⟨(R u121 Z2100 121),(R (R Z6678 u47 47) u111 111),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3052,(R Z7453 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z666 u69 69),Z4384,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1391 91),(R Z5770 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R (R Z6843 u47 47) u111 111),Z2345,Z2345⟩,⟨Z3319,(R Z7742 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z789,Z4664,Z789,Z789⟩,⟨(R u27 Z1570 27),(R (R Z6082 u47 47) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2646,Z6995,Z2646,Z2646⟩,Z3551⟩⟩,⟨⟨⟨Z186,Z3811,Z186,Z186⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5040,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u116 Z1860 116),Z6536,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2889,(R (R Z7302 u47 47) u111 111),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z478 10),Z4096,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1237,Z5400,Z1237,Z1237⟩,⟨(R u108 Z2157 108),Z6725,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7482 u47 47) u111 111) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4468,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1423 91),(R Z5870 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,Z6871,Z2381,Z2381⟩,⟨Z3375,(R Z7773 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z812,Z4728,Z812,Z812⟩,⟨Z1620,Z6145,Z1620,Z1620⟩,⟨(R u116 Z2692 116),Z7024,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z924 82),(R Z4811 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6308 u94 94),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7079,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1156,Z5112,Z1156,Z1156⟩,⟨(R u101 Z1937 101),(R (R Z6581 u47 47) u111 111),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2947 57),(R Z7371 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z570,Z4196,Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5616,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2262 108),(R (R Z6774 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7664 u104 104),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨Z1505,(R Z5998 u104 104),Z1505,Z1505⟩,⟨(R (R Z2563 u18 18) u52 52),(R Z6921 u94 94),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,⟨Z3443,(R Z7815 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R Z4866 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1763,Z6340,Z1763,Z1763⟩,⟨Z2794,Z7131,Z2794,Z2794⟩⟩,⟨⟨(R Z352 u69 69),Z3934,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1183,Z5146,Z1183,Z1183⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z6622 u104 104),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u121 Z2980 121),(R Z7435 u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z639,(R Z4300 u56 56),Z639,Z639⟩,⟨(R u27 Z1375 27),Z5735,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u37 Z2294 37),Z6823,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3267,(R Z7703 u94 94),Z3267,Z3267⟩⟩,⟨⟨(R Z772 u111 111),(R Z4608 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1523,(R Z6057 u94 94),Z1523,Z1523⟩,⟨Z2606,Z6973,Z2606,Z2606⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 (R u82 Z1028 82) 116),Z4919,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1822,(R Z6497 u94 94),Z1822,Z1822⟩,⟨Z2837,(R (R Z7158 u47 47) u111 111),Z2837,Z2837⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4036 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5191,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2117,(R (R (R Z6687 u47 47) u111 111) u128 128),Z2117,Z2117⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7459,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z671,(R Z4408 u56 56),Z671,Z671⟩,⟨(R u27 Z1395 27),Z5778,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),(R Z6848 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3337,(R (R Z7754 u47 47) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R Z798 u8 8),(R Z4680 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),Z6094,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2678 116),(R Z7000 u128 128),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3569⟩⟩,⟨⟨⟨Z191,Z3817,Z191,Z191⟩,⟨Z1111,Z5062,Z1111,Z1111⟩,⟨(R u37 Z1880 37),Z6547,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2915 57),Z7340,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4108 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1243,Z5415,Z1243,Z1243⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z6730 u128 128),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨Z3155,(R Z7633 u94 94),Z3155,Z3155⟩⟩,⟨⟨Z687,Z4484,Z687,Z687⟩,⟨(R u91 Z1427 91),(R Z5911 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,(R (R Z6876 u47 47) u111 111),Z2451,Z2451⟩,⟨Z3382,Z7784,Z3382,Z3382⟩⟩,⟨⟨Z816,(R Z4741 u8 8),Z816,Z816⟩,⟨Z1627,Z6233,Z1627,Z1627⟩,⟨(R u116 Z2696 116),(R (R Z7029 u47 47) u111 111),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3663,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u82 (R Z931 u81 81) 82),(R (R Z4845 u8 8) u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1712,Z6312,Z1712,Z1712⟩,⟨Z2758,Z7109,Z2758,Z2758⟩⟩,⟨⟨(R Z322 u8 8),Z3874,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1168,Z5117,Z1168,Z1168⟩,⟨(R u101 Z1941 101),Z6590,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2951 57),(R (R Z7383 u47 47) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4228,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1329 u18 18),(R Z5659 u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2267 108),Z6781,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3211,(R (R Z7680 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z732,Z4561,Z732,Z732⟩,⟨Z1510,Z6008,Z1510,Z1510⟩,⟨(R u116 (R u82 Z2571 82) 116),(R (R Z6927 u47 47) u111 111),(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩,⟨Z3463,(R (R Z7835 u47 47) u111 111),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z995,(R Z4888 u8 8),Z995,Z995⟩,⟨Z1787,(R Z6345 u128 128),Z1787,Z1787⟩,⟨Z2802,(R Z7136 u128 128),Z2802,Z2802⟩⟩,⟨⟨Z384,(R Z3988 u8 8),Z384,Z384⟩,⟨(R u85 Z1188 85),Z5155,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6627 u104 104) u128 128),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7442 u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z645,Z4328,Z645,Z645⟩,⟨(R u91 Z1380 91),(R Z5748 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),(R Z6829 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3274,(R Z7721 u94 94),Z3274,Z3274⟩⟩,⟨⟨(R Z776 u111 111),Z4624,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1553,Z6064,Z1553,Z1553⟩,⟨(R Z2618 u52 52),Z6979,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3528⟩⟩,⟨⟨⟨Z161,Z3783,Z161,Z161⟩,⟨(R u116 Z1034 116),Z4981,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1846 108),(R (R (R Z6513 u47 47) u94 94) u111 111),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2850,(R (R Z7164 u47 47) u111 111),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z417 1),Z4052,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1229,Z5353,Z1229,Z1229⟩,⟨(R u10 Z2135 10),(R Z6711 u128 128),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z3111 57),(R Z7466 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z675,Z4428,Z675,Z675⟩,⟨(R u27 Z1399 27),Z5829,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z6854,Z2368,Z2368⟩,⟨Z3345,(R (R Z7760 u47 47) u111 111),Z3345,Z3345⟩⟩,⟨⟨(R Z803 u8 8),(R Z4696 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),Z6112,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2684 116),Z7006,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1124 85),Z5081,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1889 101),(R (R Z6551 u47 47) u111 111),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2925 57),(R (R (R Z7348 u47 47) u94 94) u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4124,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1247,Z5455,Z1247,Z1247⟩,⟨(R u108 Z2205 108),Z6738,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3169,Z7646,Z3169,Z3169⟩⟩,⟨⟨Z691,(R Z4500 u56 56),Z691,Z691⟩,⟨(R Z1469 u21 21),Z5966,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2461 u44 44),(R Z6883 u128 128),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3388,(R (R Z7789 u47 47) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z820,(R (R Z4764 u8 8) u56 56),Z820,Z820⟩,⟨Z1632,(R Z6250 u94 94),Z1632,Z1632⟩,⟨Z2700,(R Z7036 u128 128),Z2700,Z2700⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36842 ok36842)
