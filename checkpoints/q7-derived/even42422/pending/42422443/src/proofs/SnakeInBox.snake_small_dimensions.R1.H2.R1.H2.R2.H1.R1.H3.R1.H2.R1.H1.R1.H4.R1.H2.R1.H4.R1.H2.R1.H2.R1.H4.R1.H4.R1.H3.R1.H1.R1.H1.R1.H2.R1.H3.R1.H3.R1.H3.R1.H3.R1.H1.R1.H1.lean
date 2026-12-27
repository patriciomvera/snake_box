import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 1071977664975962172) (lf 57349)) (node (lf 3288670247) (lf 1035935129162006586) (lf 3288670247) (lf 3288670247)) (node (lf 1679499) (lf 9150422825756193669166) (lf 1679499) (lf 1679499)) (node (lf 139104396091565) (lf 7231790287708884205582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1646725) (lf 3506553) (lf 1646725) (lf 1646725)) (node (lf 132504104607919) (lf 1035945575126450262) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803989) (lf 639588116323221516) (lf 14832803989) (lf 14832803989)) (node (lf 7852564565) (lf 90169885884436) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957885309074) (lf 125357413072996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825541145) (lf 864783497901375528) (lf 3825541145) (lf 3825541145)) (node (lf 1567320846489067610) (lf 13154803780) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067180253) (lf 891797393312808986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581552459926) (lf 1135014319756378152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575985) (lf 9371846796239801221150) (lf 8657575985) (lf 8657575985)) (node (lf 125909316706469) (lf 6493920523659648335884) (lf 125909316706469) (lf 125909316706469)) (node (lf 9482770506747171700928) (lf 140749300564016) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1204359) (lf 3162443) (lf 1071978770259099716) (lf 1204359)) (node (lf 59927477755949) (lf 1026926277485690944) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906480269) (lf 9298167921729048674362) (lf 15906480269) (lf 15906480269)) (node (lf 132507192090855) (lf 8707601871202370748430) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 147337511018506) (lf 3211649) (lf 147337511018506) (lf 147337511018506)) (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 122055186341900) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 129752305074196) (lf 974951) (lf 974951))) (node (node (lf 7895918115861830975622) (lf 878304192522305566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466155454618) (lf 900815593455288366) (lf 104466155454618) (lf 104466155454618)) (node (lf 9298167940976408625308) (lf 135802839924796) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14093889002893577470014) (lf 11006345252) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 15235063971) (lf 131952939196460) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 9150485872852442087464) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 999889286625263628) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260685) (lf 13288210502) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 9445804931310846591046) (lf 4630814725)) (node (lf 61026184060943) (lf 1026930675532202056) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791076936) (lf 9371909869724328706120) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363505) (lf 8781442890692871716878) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1450127) (lf 1026904287253135384) (lf 1450127) (lf 1450127)) (node (lf 828761849185206420) (lf 1117019160754192486) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711852233) (lf 135799216144398) (lf 16711852233) (lf 16711852233)) (node (lf 8389615723) (lf 891794095449096212) (lf 8389615723) (lf 8389615723))) (node (node (lf 120407194837147) (lf 1116979578335592478) (lf 120407194837147) (lf 120407194837147)) (node (lf 11658900736126696767540) (lf 1008916278163537992) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1843297) (lf 1062958375723958342) (lf 1843297) (lf 1843297)) (node (lf 70927023841377) (lf 882795691481989156) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905424130211) (lf 1116988374428614702) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768226848834) (lf 7379508371979579588652) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778593321) (lf 999895883695128588) (lf 6778593321) (lf 6778593321)) (node (lf 3277083) (lf 15973728366) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1171591) (lf 3244397) (lf 1171591) (lf 1171591)) (node (lf 26941189365801) (lf 1026937276360065108) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995624981) (lf 9372062992111659581512) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056439) (lf 9445624756539425865742) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 94568470110252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466519) (lf 1144052853146370172) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 16577151002) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607277) (lf 8707601877799440515098) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 990878240020267148) (lf 900827139132686376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 131956831649894) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 122060556099676) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969569) (lf 122056797192228) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8412526040113757855876) (lf 1035935128759353396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 9150485875051465343020) (lf 5436416071) (lf 5436416071)) (node (lf 16846282987) (lf 990868890010124300) (lf 16846282987) (lf 16846282987)) (node (lf 3326257) (lf 122057602498608) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 8707755023276515573828) (lf 90119)) (node (lf 10920724719606218145828) (lf 1116999922454822970) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695883) (lf 9371846805035894243374) (lf 1695883) (lf 1695883)) (node (lf 130307497500845) (lf 8707529813608332689422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1646761) (lf 3375485) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 1117010368419266646) (lf 132503030833321) (lf 132503030833321)) (node (lf 134705007206597) (lf 806225706555179020) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114405) (lf 738671708118220820) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 16107724956) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1035920283741765672) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 1466448) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 891797393983979546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362330137) (lf 878300894926897196) (lf 4362330137) (lf 4362330137)) (node (lf 106115624272048) (lf 8412490009113151242280) (lf 106115624272048) (lf 106115624272048)) (node (lf 134705543946405) (lf 8117234002149041668108) (lf 134705543946405) (lf 134705543946405)) (node (lf 9482761497348356702400) (lf 14764703804) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335435) (lf 3244369) (lf 122059078893638) (lf 1335435)) (node (lf 59926403915789) (lf 131954281373760) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747535) (lf 9371846814931498893376) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 107761669537806) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13758734477) (lf 756688309610414104) (lf 13758734477) (lf 13758734477)) (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 1153019920293822476) (lf 14430150857) (lf 14430150857)) (node (lf 2023655) (lf 7305703368091958116372) (lf 2023655) (lf 2023655))) (node (node (lf 10268893333) (lf 900827138461597726) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 864790094971142196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862863) (lf 135802840023108) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358985919) (lf 120957285662756) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 55528357437477) (lf 1144008872681259052) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910847266882) (lf 8486529186987256873000) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720846502) (lf 107761535320076) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 130855172161606) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3342685) (lf 1153042459476590672) (lf 1613957)) (node (lf 11142328850567594819598) (lf 131954818244680) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184724396580936) (lf 9371954905720602493000) (lf 184724396580936) (lf 184724396580936)) (node (lf 1153054011731837104) (lf 122055320633358) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 131951597019160) (lf 1812111379) (lf 1812111379)) (node (lf 1098977826827436180) (lf 1144040758518464614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101141145) (lf 1071955127135223822) (lf 15101141145) (lf 15101141145)) (node (lf 8523833403) (lf 1071938082557263892) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043492070650799079562) (lf 1144021518340046878) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 1117002669220626504) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 120952453726259) (lf 8657838161) (lf 8657838161)) (node (lf 70927023611969) (lf 1062939679261163556) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 95119098552453) (lf 1144021519413788718) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 9297996777246626889772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621351947657871400) (lf 7305793435686459179020) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3277089) (lf 7305793455477668479024) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 11215908654132681343016) (lf 131955624009812) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327135043605) (lf 1080990369439334496) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859795) (lf 1071934784022380558) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645284720644) (lf 102265051504698) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1368215) (lf 810733705034629144) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 135800021450778) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492541) (lf 107762474844186) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080595983) (lf 963877533915988008) (lf 2080595983) (lf 2080595983)) (node (lf 17114325179) (lf 1135043456009207928) (lf 17114325179) (lf 17114325179)) (node (lf 7315693667) (lf 6051171644292049518604) (lf 7315693667) (lf 7315693667)) (node (lf 141304358772929) (lf 8781641061171104284708) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6912598055) (lf 1135006071473012788) (lf 6912598055) (lf 6912598055)) (node (lf 1646791) (lf 8412724198492798189612) (lf 1646791) (lf 1646791)) (node (lf 68726792429613) (lf 1152998479011381260) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522869) (lf 8707854091473201627184) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 122058944675908) (lf 286739)) (node (lf 11879653541) (lf 900825487919087680) (lf 11879653541) (lf 11879653541)) (node (lf 1794187) (lf 8265006135112823734324) (lf 1794187) (lf 1794187)) (node (lf 8855504637150434525356) (lf 999883789201260558) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 122891) (lf 3539325) (lf 122891) (lf 122891)) (node (lf 12953460905) (lf 1144031966183538774) (lf 12953460905) (lf 12953460905)) (node (lf 1761367) (lf 16577036300) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 8781388850795878055956) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893331) (lf 138551552606332) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 837764099160358956) (lf 12953526425) (lf 12953526425)) (node (lf 123709890863261) (lf 1818803) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606910172) (lf 8781541976481743814682) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 158333969612824) (lf 900827139401121836) (lf 158333969612824) (lf 158333969612824)) (node (lf 1153027620231119024) (lf 7379535391378320605224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 7305604284502109274124) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3416479) (lf 17180917820) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3391829) (lf 999920076843614278) (lf 1597603)) (node (lf 130303739076749) (lf 1135012668542779456) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 9298167925027583557696) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017742) (lf 14899331086) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9961593097067773902854) (lf 864774700667502616) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339638464533) (lf 131956697751652) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950551) (lf 806234502782550030) (lf 16711950551) (lf 16711950551)) (node (lf 8658034745) (lf 8781442893991406600212) (lf 8658034745) (lf 8658034745))) (node (node (lf 1253525) (lf 1008893187278503966) (lf 1253525) (lf 1253525)) (node (lf 33539064504365) (lf 900822190525055034) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612319) (lf 135804585803844) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 140748495257636) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88253503491431971867082756) (lf 900827139535339566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 1080990365681238056) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016421) (lf 14899314700) (lf 8121016421) (lf 8121016421)) (node (lf 3326223) (lf 15838576720) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 1071986461069115472) (lf 11074183301)) (node (lf 131403384938639) (lf 1135017066589290568) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 9298185943824139583560) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 999906878945787918) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 1134990678310223896) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123072213014) (lf 138554572365948) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 12013699092) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980598971) (lf 8781713109969049321492) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 878297596123529256) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 1026943870812586080) (lf 4228341807) (lf 4228341807)) (node (lf 17248821469) (lf 14899634256) (lf 17248821469) (lf 17248821469)) (node (lf 70926620958785) (lf 999906880422182948) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 99517413499013) (lf 900818890849321012) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093634) (lf 1080969475228434476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742819) (lf 8781532961585907662860) (lf 7315742819) (lf 7315742819)) (node (lf 3309861) (lf 8707746005082144538672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381414440) (lf 1135023667417153620) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12544308438262509764628) (lf 1080990369707769956) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 8781641049076476379150) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 109961632899144) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 9150395792063801491480) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 12013830180) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658419804) (lf 14899429402) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606218076311) (lf 1026927928699289640) (lf 122606218076311) (lf 122606218076311)) (node (lf 9371810785588751483038) (lf 6420241643651337650206) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7315693637) (lf 7305550241306580729868) (lf 7315693637) (lf 7315693637)) (node (lf 141304224686305) (lf 11811651632) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503532199) (lf 864793392365174842) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 9371954890327439704108) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 1062971567246245900) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506487) (lf 891820483057057852) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 999920076709396548) (lf 1204357)) (node (lf 33538393350181) (lf 963875882702389312) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480325) (lf 8265006138411358617658) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 7231862345302922264590) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 8855301943827497320616) (lf 1035951072684589152) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038163) (lf 98415686582284) (lf 14967038163) (lf 14967038163)) (node (lf 16443416757) (lf 108861583835156) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 878294296917508126) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 1026915283510263852) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265136760400524181660) (lf 17181892736) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023825007) (lf 1153006175592775706) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1335331) (lf 1026915282369413164) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9298023796645367906344) (lf 581699) (lf 581699)) (node (lf 6913024071) (lf 90169349013516) (lf 6913024071) (lf 6913024071)) (node (lf 3383707) (lf 14899773508) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 1062971571138560070) (lf 2483134469)) (node (lf 129753983254668) (lf 954873085252239432) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040845519) (lf 1117024661869101120) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 7305703364793423233038) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13892837519) (lf 963853892469833752) (lf 13892837519) (lf 13892837519)) (node (lf 93091568025198314593337364) (lf 1135032463510175844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868569) (lf 882803942785318926) (lf 16711868569) (lf 16711868569)) (node (lf 17249018041) (lf 882786896194338836) (lf 17249018041) (lf 17249018041))) (node (node (lf 10404368998033136959498) (lf 1035914785042776094) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723839311925) (lf 131954281513024) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 990900781685899334) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099733975230) (lf 8117360116132747804708) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414894044026257412) (lf 1035923581135798318) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 7084333445201925619756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016361) (lf 7231916387398939181068) (lf 8121016361) (lf 8121016361)) (node (lf 3408153) (lf 129757136912476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3441003) (lf 1071978771869712476) (lf 1543626759)) (node (lf 1071953480082833550) (lf 963886881576763476) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 9371981927318366765128) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 8117459183229922230286) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 86871888715806) (lf 14161240211) (lf 14161240211)) (node (lf 1515671) (lf 1135043454868357240) (lf 1515671) (lf 1515671)) (node (lf 1117015867118911640) (lf 990890334245060628) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846250171) (lf 7305649328194964455450) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321998758028) (lf 878304193193394216) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523341871) (lf 1144037461124431968) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 135805524607056) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002353) (lf 8117459195324550135844) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113757855906) (lf 1008913530995081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 8265042159511796252716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 999907978323214348) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 999907980739133488) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11342651527) (lf 3375481) (lf 11342651527) (lf 11342651527)) (node (lf 106114751783081) (lf 1008923977362178134) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785989) (lf 1117024664419237990) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131061) (lf 8781713106670514438158) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136316053) (lf 117660831678550) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 774706007795662878) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605909) (lf 135804585541668) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 7305703371390492999706) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606218043535) (lf 131954482937896) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567473) (lf 7822284265248361283614) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930162274341) (lf 8781289767206029213708) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956250817) (lf 120958090969136) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15503581351) (lf 1008913531397734458) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 1080990365949673516) (lf 1695949) (lf 1695949)) (node (lf 139104396091621) (lf 6051198666989325418510) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 122059078811708) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3309885) (lf 891820483728162884) (lf 90117)) (node (lf 3288670245) (lf 131953878720570) (lf 3288670245) (lf 3288670245)) (node (lf 1695939) (lf 8265006131814288850990) (lf 1695939) (lf 1695939)) (node (lf 132507057627309) (lf 666610815545278478) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11342651525) (lf 3539321) (lf 11342651525) (lf 11342651525)) (node (lf 16174686383) (lf 131955757768790) (lf 16174686383) (lf 16174686383)) (node (lf 16443416773) (lf 806222408020246540) (lf 16443416773) (lf 16443416773)) (node (lf 7852564533) (lf 6493992585651732906004) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 126454307315814) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 900812294920405032) (lf 8120639529) (lf 8120639529)) (node (lf 1567320846287716436) (lf 13289021510) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719085) (lf 7305793443383040573466) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459918) (lf 1144006673658003496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96718788228421268288241712) (lf 7084324435803647606824) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134706081079493) (lf 666609714691473420) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482770506747171569856) (lf 13153894460) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1335431) (lf 3195211) (lf 1153043563551916100) (lf 1335431)) (node (lf 59926672416781) (lf 1026927930309902400) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 9150611983537613340730) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735787) (lf 9445471634152094990350) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1206988890263601156) (lf 3309953) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417811) (lf 1135030260728823904) (lf 417811) (lf 417811)) (node (lf 14430036119) (lf 122057804316684) (lf 14430036119) (lf 14430036119)) (node (lf 974935) (lf 130851816718356) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 864777999202385950) (lf 1253401) (lf 1253401)) (node (lf 137451705688242) (lf 1116988375569465390) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862875) (lf 891820490371940420) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093889002893308969022) (lf 107763145932836) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1017911383462019235) (lf 131954482970668) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 9298059825442386935848) (lf 1859779) (lf 1859779)) (node (lf 131407143526567) (lf 8707601870102859120652) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293453) (lf 120959567364166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3178845) (lf 122060555386960) (lf 1155205)) (node (lf 11142112670088899641358) (lf 1026930679290298440) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1513262256791076936) (lf 8486511190180933402696) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419347121) (lf 882783596854083598) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1450125) (lf 1026927927625547800) (lf 1450125) (lf 1450125)) (node (lf 1098979476296319140) (lf 1117019164512288870) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295834777) (lf 990890333842407438) (lf 14295834777) (lf 14295834777)) (node (lf 8389615707) (lf 8707754996888236507156) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008776339) (lf 1116999920575774750) (lf 102815008776339) (lf 102815008776339)) (node (lf 11658900736126696767532) (lf 1026930676673052744) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 70925010313297) (lf 1112518863621029958) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 891802890870947876) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517413499043) (lf 1116999921649516590) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 9297969755648862617644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120770601) (lf 8707655913298387664908) (lf 8120770601) (lf 8120770601)) (node (lf 3293467) (lf 130857722298476) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3260781) (lf 1237127) (lf 1237127)) (node (lf 35737416622125) (lf 1035944471856726100) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 9372081006510169096264) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 990869989521752078) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645284720658) (lf 107213927710764) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1564839) (lf 1144052856904466556) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 882803943590625306) (lf 14967087323) (lf 14967087323)) (node (lf 70926889607261) (lf 9445471640749164757018) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 120956816359564) (lf 954855489308098600) (lf 120956816359564) (lf 120956816359564)) (node (lf 17114341567) (lf 1117019161895043174) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 135804586000476) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969537) (lf 1153011673150914596) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1368103) (lf 131953476067380) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9371846803936382615596) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 122055186579468) (lf 1941613) (lf 1941613)) (node (lf 3375413) (lf 1062946276331094064) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 8781541999571487998020) (lf 155655)) (node (lf 97318121824421) (lf 1135009370007896122) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 1080987067548958766) (lf 1794243) (lf 1794243)) (node (lf 139104127393965) (lf 8781316789903305113614) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13490266265) (lf 3391869) (lf 13490266265) (lf 13490266265)) (node (lf 12953460909) (lf 1135024763170685014) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 806229005090111500) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114389) (lf 8117306064141126238228) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080579607) (lf 136349911965816) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 131952670900264) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 974928) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 8117459189826991996954) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509813785) (lf 878304193461829676) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231119024) (lf 9150359772062875484200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008066820260036) (lf 999880490532110348) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162371) (lf 1818684) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3293521) (lf 1062958370958999622) (lf 1597579)) (node (lf 59927477723149) (lf 131954483134528) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465167) (lf 8412724209487914467392) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735727) (lf 108861181181966) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046286980775231620) (lf 878294296514854936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466515) (lf 1035953267949748324) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 806225706689396750) (lf 16711868629) (lf 16711868629)) (node (lf 2023639) (lf 792714903646765076) (lf 2023639) (lf 2023639))) (node (node (lf 10268893333) (lf 954849991749959710) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 900818891990171700) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025097375) (lf 990899676335603763) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358887647) (lf 14899511332) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894308389) (lf 1144021519279570988) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953868501719538221060) (lf 1080989266169593896) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108012517094375590) (lf 108861046964236) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244303) (lf 140750776959046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 129757271130192) (lf 10000375941)) (node (lf 131403519221927) (lf 131954818703432) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 8486529204579442917448) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541424) (lf 1071934784022216718) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1812127763) (lf 131954482806808) (lf 1812127763) (lf 1812127763)) (node (lf 516153) (lf 1144040762276560998) (lf 516153) (lf 516153)) (node (lf 16711950489) (lf 1071934784626606094) (lf 16711950489) (lf 16711950489)) (node (lf 17114833147) (lf 999920073488171028) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043618172539944263818) (lf 774711504212951080) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592303) (lf 1135017067730141256) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 120958292295760) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590881) (lf 7305793448880598712356) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125905692598437) (lf 878304193998700596) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 7379562415175108132908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843262521384) (lf 882782498147827724) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3326241) (lf 882802289357127728) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (node (lf 1369121227842879528) (lf 1117009265149542484) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308438262509879364) (lf 1117024664016584800) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859763) (lf 1152999578523009038) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190675) (lf 107214867234874) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 864776900563173400) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 990890334647713818) (lf 14967070931) (lf 14967070931)) (node (lf 70926889361469) (lf 108861986488346) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2080563215) (lf 1008898684836642856) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 1144050655263965304) (lf 12819226783) (lf 12819226783)) (node (lf 6778806341) (lf 78074720927756) (lf 6778806341) (lf 6778806341)) (node (lf 141304224751857) (lf 1062971568856858660) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11342766243) (lf 1135014320561684532) (lf 11342766243) (lf 11342766243)) (node (lf 1646789) (lf 8486511174787770613804) (lf 1646789) (lf 1646789)) (node (lf 1639378441399517284) (lf 999920072951300108) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359031) (lf 8781641067768174051376) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 1062957271447371844) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 900827140743299136) (lf 12416524453) (lf 12416524453)) (node (lf 1925259) (lf 8265042163909842763828) (lf 1925259) (lf 1925259)) (node (lf 9298240007368015970476) (lf 8707556835206096961550) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 132504104607913) (lf 1026943869671735392) (lf 132504104607913) (lf 132504104607913)) (node (lf 1540295949585891350) (lf 882803942651101196) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980549813) (lf 96766955749396) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671562903) (lf 139648446849150) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 864785696924631084) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 15839158380) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 990876586591518746) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 158336117096472) (lf 954870334929666092) (lf 158336117096472) (lf 158336117096472)) (node (lf 140750441873584) (lf 8412553059507934543912) (lf 140750441873584) (lf 140750441873584)) (node (lf 9003074083391570215076) (lf 693631313797922828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3449251) (lf 108864805060676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 8707854103567829532742) (lf 7158066364012550996100)) (node (lf 96768634421388) (lf 1135014321366990912) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966972615) (lf 1080989267780206656) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017710) (lf 129751902421006) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9961593105863866925062) (lf 878307490654584856) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538661720085) (lf 1117018061242564708) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255833) (lf 12013649934) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 882786895388966932) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393365) (lf 1008913529518686238) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 1135009371148746810) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 1112519962998456388) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 792723698397610020) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044227608610) (lf 954870335063883822) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 9150620980841263448104) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040457) (lf 129751768203276) (lf 6913040457) (lf 6913040457)) (node (lf 3195157) (lf 15972810832) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 1153051255569743952) (lf 13221666949)) (node (lf 131404458745999) (lf 1135017070347386952) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 9371972920119112007752) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 8707745986390446866446) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1135014318682636312) (lf 14161191059) (lf 14161191059)) (node (lf 1515699) (lf 138554572824700) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 882803943187972116) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816747) (lf 90170288537626) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506572230805) (lf 810740301231980584) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 131956428996704) (lf 4228341791) (lf 4228341791)) (node (lf 140752589668572) (lf 16577708112) (lf 140752589668572) (lf 140752589668572)) (node (lf 14167680482238421467232) (lf 8707745998485074772004) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 125906229502117) (lf 900827139937992756) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 9150449846254446313516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 9445615748240659480588) (lf 8255283307) (lf 8255283307)) (node (lf 3375401) (lf 8781532981377116962864) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 97318524526761) (lf 1144030862913814612) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832804051) (lf 9150621013826612281444) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 9445723835731228196878) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516339658901) (lf 109964250284104) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 9298023787849274884120) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 882803944261713956) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 129752707727386) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014032031887) (lf 1035920282600914984) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 6641602572536254922782) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 639588118269378572) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686273) (lf 107763951239216) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11745419427) (lf 878307492936286266) (lf 11745419427) (lf 11745419427)) (node (lf 647179) (lf 8486529189186280128556) (lf 647179) (lf 647179)) (node (lf 1639378441399468076) (lf 1071978766501003276) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3522871) (lf 990899676335603772) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8707854102468317904964) (lf 1335429)) (node (lf 26941055082509) (lf 963877535526600768) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 8412616119798322495546) (lf 13758931085) (lf 13758931085)) (node (lf 69826438291503) (lf 738668409583337486) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 131956428857440) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 76973800554508) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040562678857908) (lf 9932767252) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 774706006654812190) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 1116987276057837612) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 1112497971423395888) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726655) (lf 1071978767440527386) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 2617548835) (lf 1026927928967725100) (lf 2617548835) (lf 2617548835)) (node (lf 811075) (lf 8412616109902717845544) (lf 811075) (lf 811075)) (node (lf 6913024039) (lf 7231862344203410636812) (lf 6913024039) (lf 6913024039)) (node (lf 3178765) (lf 129755526299716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 1071978770393317446) (lf 4630618117)) (node (lf 1062946280693858444) (lf 963880284506996808) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972559) (lf 1135039060378615872) (lf 14966972559) (lf 14966972559)) (node (lf 9372022478413690945710) (lf 792711605111881742) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842271574514024582) (lf 963877532842246168) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93091568007182266614972436) (lf 1144039659006836836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101239497) (lf 891811142040076302) (lf 15101239497) (lf 15101239497)) (node (lf 1153058410315284664) (lf 8117450179329202356244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426501148682) (lf 1035935127282958366) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 68723839311917) (lf 1116998271174115392) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 1112510067527876678) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881518900173848766) (lf 999895885305741348) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274414894044227608580) (lf 1035935128356700206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670172895966150788) (lf 8264925065921484406828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912811049) (lf 7305703363693911605260) (lf 6912811049) (lf 6912811049)) (node (lf 3490073) (lf 130856648556636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3539307) (lf 1153043565162528860) (lf 4764852231)) (node (lf 1071961176731410574) (lf 1008922874092453972) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 1117024662405972040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 999907978457432078) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 107212988186654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023609) (lf 1135043458626453624) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 122057804382228) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 738675006653104154) (lf 16846119099) (lf 16846119099))) (node (node (lf 990878240020267148) (lf 864783496760524840) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341855) (lf 1035953269090599012) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 140746078945331) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002337) (lf 999907979933827108) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412490009117514285188) (lf 1026919680415924276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8412616112101741101100) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 8707754992490189996044) (lf 15906726115) (lf 15906726115)) (node (lf 3178801) (lf 8707755012281399296048) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490135175) (lf 3408249) (lf 13490135175) (lf 13490135175)) (node (lf 11879702697) (lf 1026938372113596502) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 1135043461646352504) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566565) (lf 9445795893325266255886) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136348821) (lf 123155772432480) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543145) (lf 783713207050420254) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 12013928496) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 999895884634652698) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365592719) (lf 1116985075893731368) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575997) (lf 8412580075608140677150) (lf 8657575997) (lf 8657575997)) (node (lf 107598678076771388835266596) (lf 9445372553860781031436) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141303956119745) (lf 14899609648) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15503515783) (lf 1026922978950807610) (lf 15503515783) (lf 15503515783)) (node (lf 1679555) (lf 9298276000423524368428) (lf 1679555) (lf 1679555)) (node (lf 132507057823949) (lf 81373390077966) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473723) (lf 1062958370958917692) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8117459212916736180292) (lf 155653)) (node (lf 3825541157) (lf 131954483085370) (lf 3825541157) (lf 3825541157)) (node (lf 1794255) (lf 1080969475362652206) (lf 1794255) (lf 1794255)) (node (lf 139104127590605) (lf 8117234003248553295886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1384601) (lf 3187075) (lf 1384601) (lf 1384601)) (node (lf 106114751766697) (lf 131955758227542) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 639588120886624268) (lf 14295802005) (lf 14295802005)) (node (lf 7852433461) (lf 738671706776043540) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 126456924700774) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639513) (lf 1008898685977493544) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846489067604) (lf 16577511494) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 141304224719069) (lf 882790194729222170) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581552427150) (lf 1144021519011135528) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744817) (lf 7379472340983537303592) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079461) (lf 7231790286609372577804) (lf 134706081079461) (lf 134706081079461)) (node (lf 9482770506746634698944) (lf 13288128572) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1597575) (lf 3178833) (lf 8781713136357328388164) (lf 1597575)) (node (lf 33538124849165) (lf 1035933476740448320) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 96766553096206) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11611119757) (lf 107212853936152) (lf 11611119757) (lf 11611119757)) (node (lf 1482931) (lf 1135030264486920288) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 135804585345036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 140747421515796) (lf 2040055) (lf 2040055))) (node (node (lf 3825410069) (lf 878307491057238046) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078618) (lf 1135002774078980142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195679) (lf 1112497972765573188) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358985967) (lf 108862657576996) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351717) (lf 1116999921515298860) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9371846801737359360040) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 96766418878476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 14899789894) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3195229) (lf 1062970465587003472) (lf 1220741)) (node (lf 11142328850567662002214) (lf 1035937874786959432) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184723389923400) (lf 1080987069293789256) (lf 184723389923400) (lf 184723389923400)) (node (lf 140753663541484) (lf 891790796243042318) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11812323468) (lf 1035911486507892760) (lf 11812323468) (lf 11812323468)) (node (lf 1098979476296319124) (lf 1135033559263707238) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711852185) (lf 1062927584633184270) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 990873288056635412) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073901723) (lf 1134993976845107230) (lf 120409073901723) (lf 120409073901723)) (node (lf 11658900736126696718380) (lf 1035937875927810120) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6510321745) (lf 1112519963132674118) (lf 6510321745) (lf 6510321745)) (node (lf 70927023808609) (lf 90165322678308) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125906229436579) (lf 1135002772938129454) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 7084387488397454164012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843396968520) (lf 882782497342455820) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3178785) (lf 882802288551755824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3309933) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 1035944475614822484) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 1080987070233313366) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056403) (lf 122055320797198) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 98966516621364) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564823) (lf 711654513232298008) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 891811142845382682) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019293) (lf 96767358402586) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302559) (lf 954870334661230632) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 136355549249656) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 129757271711852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358904033) (lf 999920074561912868) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3154452519) (lf 131954483036212) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 1080980470344876076) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478821) (lf 1062926485121794060) (lf 68726792478821) (lf 68726792478821)) (node (lf 3391797) (lf 1071953475720052784) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 9445624786226239815748) (lf 286727)) (node (lf 11342766245) (lf 1135014320964337722) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 8264979113515059462196) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167116) (lf 84671925010446) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 900812294652477572) (lf 3416479) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 132504104607917) (lf 1135024766928781398) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206549) (lf 9395658764) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114357) (lf 999889287162134548) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 136352529350776) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 1116985077034582056) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 2023504) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975724) (lf 999907979262738458) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6510092319) (lf 864785695783780396) (lf 6510092319) (lf 6510092319)) (node (lf 140750441922744) (lf 8264925063722461151272) (lf 140750441922744) (lf 140750441922744)) (node (lf 1099008066820260004) (lf 6051225687487578062860) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3252619) (lf 15838576700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1071965570347958342) (lf 1335443)) (node (lf 130304007577765) (lf 1116998270033264704) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 1080987068756918336) (lf 7449731143) (lf 7449731143)) (node (lf 132507191861423) (lf 9530114062) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1171471) (lf 878297595049787416) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1035953271707844708) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 693632411363393550) (lf 14430150809) (lf 14430150809)) (node (lf 2039929) (lf 8117360107336654782484) (lf 2039929) (lf 2039929))) (node (node (lf 1253527) (lf 954870333990141982) (lf 1253527) (lf 1253527)) (node (lf 35738222026797) (lf 1135006072613863476) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 990899682174271556) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 129753378816036) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894341157) (lf 878300895061114926) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 9150611973642008690728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720617126) (lf 9395896332) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260687) (lf 14764703824) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 130856782774352) (lf 11074117765)) (node (lf 131404458762415) (lf 1117002668079775816) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 1080989268317077576) (lf 6107619411) (lf 6107619411)) (node (lf 140753663525040) (lf 7305793436785970806798) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5570256915) (lf 1116976279800709144) (lf 5570256915) (lf 5570256915)) (node (lf 466967) (lf 136355549110392) (lf 466967) (lf 466967)) (node (lf 16711753881) (lf 1153019920428040206) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 1062971567783116820) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 878296496611885096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592287) (lf 1144024266984898632) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 120954265763920) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590849) (lf 882795692287361060) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229469349) (lf 864790093830291508) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 8265006130714777223212) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 999906878811570188) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 8117450194722365145136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 1369129474381430828) (lf 1117009268907638868) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509879316) (lf 1135039062526099552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1728691) (lf 999920073085517838) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 105563586388032) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023575) (lf 1008892088639291416) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 122057804431386) (lf 16846151899) (lf 16846151899)) (node (lf 68727329366109) (lf 10335420442) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4228112399) (lf 1008913530189774888) (lf 4228112399) (lf 4228112399)) (node (lf 17114325167) (lf 1144052854287220860) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 639588116927201292) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304224751841) (lf 1071978768111616036) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745435815) (lf 1144013270727770164) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 1080987067414741036) (lf 647235) (lf 647235)) (node (lf 1639370194860933164) (lf 8707854071681992327180) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3408183) (lf 1062971569662165040) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1071964470836330564) (lf 1106053)) (node (lf 828759099802173604) (lf 954868683447631936) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8634058124478226382986) (lf 9371846808334429126708) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298226494919463764140) (lf 90169483231246) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 16174686377) (lf 1026943873429831776) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419007622332438) (lf 891811141905858572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547861) (lf 9932603412) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 139651064234110) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 900814493943660588) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 16577822828) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609204256988) (lf 122056126103578) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 158336117375006) (lf 963877534184423468) (lf 158336117375006) (lf 158336117375006)) (node (lf 1597507) (lf 9150422822457658785832) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 999883789067042828) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3514795) (lf 13153992772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8781641079862801956934) (lf 1089541)) (node (lf 1062946280693858444) (lf 1144019867797536832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 9150611986836148224064) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 130851414065166) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9961593105864873598986) (lf 900827138058944536) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 64324987297813) (lf 1117018065000661092) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711868617) (lf 16577052686) (lf 16711868617) (lf 16711868617)) (node (lf 17249018101) (lf 891794094777925652) (lf 17249018101) (lf 17249018101))) (node (node (lf 1515673) (lf 1026907585788018718) (lf 1515673) (lf 1515673)) (node (lf 68723570860077) (lf 900825489059938368) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 108863664291910) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106334) (lf 7231916400593078714404) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274378863047984037892) (lf 1008913530592428078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 1117024660258488360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040425) (lf 130851279847436) (lf 6913040425) (lf 6913040425)) (node (lf 3227925) (lf 17180917840) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 1153052355081388112) (lf 13221798021)) (node (lf 855780697969049742) (lf 1144024265844047944) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698602707) (lf 1080990367828721736) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 8781532962685419290638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1143997877564981272) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 139654083993726) (lf 1564857) (lf 1564857)) (node (lf 1117010369560772760) (lf 98416223453204) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816731) (lf 738675005310926874) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230797) (lf 878300894658461736) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 1117015863360159840) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 129749620490291) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421270592) (lf 8781532974780047196196) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 125906229436549) (lf 954870335466537012) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 9298023798844391161900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960547) (lf 891789697402585100) (lf 7449960547) (lf 7449960547)) (node (lf 3408175) (lf 891809488611885104) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 106114751783085) (lf 1144030866671910996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 1117024664285020260) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 1062971567380463630) (lf 8121131109) (lf 8121131109))) (node (node (lf 117108525703317) (lf 116558702665812) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 1080973871932833816) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 891811143516471332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 130852219371546) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076303) (lf 1035935127954047016) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592317) (lf 8412490003615593103390) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 999877191997177868) (lf 7852564549) (lf 7852564549)) (node (lf 141304224555201) (lf 108863462883376) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15503515811) (lf 900827140340645946) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 9150611975841031946284) (lf 876635) (lf 876635)) (node (lf 139104396091627) (lf 1153043559793819660) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 1153029265336860732) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8781641078763290329156) (lf 1597573)) (node (lf 59926672416805) (lf 1008911878976176192) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 9150485882748046737466) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538450182222) (lf 8117306060842591354894) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 147335430619140) (lf 3506559) (lf 147335430619140) (lf 147335430619140)) (node (lf 434227) (lf 131956429316192) (lf 434227) (lf 434227)) (node (lf 14430134423) (lf 135799081926668) (lf 14430134423) (lf 14430134423)) (node (lf 991351) (lf 120956211920916) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 878296495940796446) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751533025091634) (lf 1144008873822109740) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811278492) (lf 1112510066051481648) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14093889002893577470062) (lf 8781713113267584204826) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 6644080675) (lf 1035922481624170540) (lf 6644080675) (lf 6644080675)) (node (lf 1614019) (lf 8486403086197690269736) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 7305649320498383061004) (lf 7449927751) (lf 7449927751)) (node (lf 3195149) (lf 130855037943876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 1153043563686133830) (lf 2483200005)) (node (lf 1433647) (lf 1008916277022687304) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1144046259633373248) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363565) (lf 999895883829346318) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171597) (lf 1008889888743620632) (lf 1171597) (lf 1171597)) (node (lf 101716973625493) (lf 1144039662764933220) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 1112497969141694478) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 999906879348441108) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426299748362) (lf 131951999672350) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723570810925) (lf 1135012669683630144) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 122059079704646) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2105473) (lf 8707655926492527198244) (lf 2105473) (lf 2105473))) (node (node (lf 95119098552483) (lf 131953073414190) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 6862999537914772619308) (lf 1630279) (lf 1630279)) (node (lf 8121000009) (lf 792710505600253964) (lf 8121000009) (lf 8121000009)) (node (lf 3162395) (lf 140752253354076) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 1071986468585324652) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 1008922877850550356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1144046260170244168) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 8707754993589701623822) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 92369446854696) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 1144050654123114616) (lf 1564851) (lf 1564851)) (node (lf 6241869907) (lf 806234503587856410) (lf 6241869907) (lf 6241869907)) (node (lf 9372081034554964132026) (lf 8117306067439661121562) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120956816408724) (lf 878307491728326696) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953575611) (lf 131956697432164) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 140746079264848) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002305) (lf 8781541981979301953572) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526037914533249156) (lf 1026927929504596020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 8486403088396713525292) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 8781541968785162420236) (lf 16846266603) (lf 16846266603)) (node (lf 3211569) (lf 8781541988576371720240) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 132503030849705) (lf 1026938375871692886) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804037) (lf 1144050660901109880) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 6051225691885624573972) (lf 8389566549) (lf 8389566549))) (node (node (lf 6641530511650192507012) (lf 123158389817440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 864778000343236638) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 1466428) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768237) (lf 8781442897289941483546) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 855771350710796430) (lf 1116999921246863400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362543153) (lf 1080969474288910366) (lf 4362543153) (lf 4362543153)) (node (lf 130307497681093) (lf 6051198665889813790732) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303419248833) (lf 129754184122416) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8486285992611741450374) (lf 1026927929907249210) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794253) (lf 9372062976718496792620) (lf 1794253) (lf 1794253)) (node (lf 132507057823917) (lf 6493920524759159963662) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178813) (lf 1071965570347876412) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 999907982081310788) (lf 286725)) (node (lf 3825606697) (lf 1116994971498381370) (lf 3825606697) (lf 3825606697)) (node (lf 1925327) (lf 8265042160611307880494) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 999880490666328078) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1646745) (lf 3219847) (lf 1646745) (lf 1646745)) (node (lf 11879686313) (lf 1117010364661170262) (lf 11879686313) (lf 11879686313)) (node (lf 16443416725) (lf 1112467182681440268) (lf 16443416725) (lf 16443416725)) (node (lf 16980582645) (lf 7231862348601457147924) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957885309060) (lf 16107405451) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 1026913084487008296) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218715) (lf 655411) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 999906879751094298) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140077751713934) (lf 810742500255236140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 8264916056523206393896) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497435301) (lf 666609716033650700) (lf 130307497435301) (lf 130307497435301)) (node (lf 9482770504547611443392) (lf 655420) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1204363) (lf 3211601) (lf 990900775847329862) (lf 1204363)) (node (lf 59927477723173) (lf 1035935129564659776) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465223) (lf 1080973874617188416) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 9529950222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758603405) (lf 878288798956634136) (lf 13758603405) (lf 13758603405)) (node (lf 1532083) (lf 1144037459983581280) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 1112519959240359948) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 7231916391796985692180) (lf 2089207) (lf 2089207))) (node (node (lf 1261038683667218452) (lf 900806796221415454) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 137451504287898) (lf 837768497206870068) (lf 137451504287898) (lf 137451504287898)) (node (lf 140202833862871) (lf 107764152664132) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985951) (lf 11006509092) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 29140078370853) (lf 1135014320024813612) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 1080987067146305576) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 9395732492) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162383) (lf 129755660517446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3277149) (lf 1071977664975962192) (lf 1351813)) (node (lf 91277957943850287122137102) (lf 1035937878545055816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184724396580942) (lf 9150593976835685220424) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990128) (lf 990869989521588238) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1204243) (lf 1035935126880305176) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1135033563021803622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950537) (lf 1062927585371848718) (lf 16711950537) (lf 16711950537)) (node (lf 8523833435) (lf 122055723450388) (lf 8523833435) (lf 8523833435))) (node (node (lf 6862900449933387776138) (lf 1144001176099864606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 131954818383944) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 1153030368271532102) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808577) (lf 990882084149493796) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 99517413531813) (lf 1135014320159031342) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 7379535393577343860780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361843396968488) (lf 891789696731414540) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3211553) (lf 1062946276330930224) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3342701) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 131955623551060) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 9150621006130030886998) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 1062927584633421838) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645083369476) (lf 107214464581684) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2023615) (lf 774704908015599640) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 1112497969947000858) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 10335256602) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080595991) (lf 963862688562855976) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 138554572505212) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 5460875833932270125068) (lf 1876069) (lf 1876069)) (node (lf 141304358904001) (lf 8707854084876131860516) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 9298113870836938735660) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 1071933684510752780) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506485) (lf 999920075367219248) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 990899676335702084) (lf 548871)) (node (lf 101716705222821) (lf 1144021520219095098) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 1080966177230372916) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167084) (lf 693632413309550606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 16174686381) (lf 1144031962425442390) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 12013633548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 8707601874500905631764) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838725143) (lf 138548935221372) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 810742501396086828) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218701) (lf 14765416540) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 8707755000186771390490) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6510092313) (lf 878307491996762156) (lf 6510092313) (lf 6510092313)) (node (lf 140750441922736) (lf 7084360464600666636328) (lf 140750441922736) (lf 140750441922736)) (node (lf 1062975421309026468) (lf 84671790792716) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3318163) (lf 15972810812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1153030364848586822) (lf 1597587)) (node (lf 130304007577741) (lf 1116999922857476160) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 9150593972437638709312) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 120955809267726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961448981879698046982) (lf 878304192119652376) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538930286613) (lf 131956697292900) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101255881) (lf 806229005224329230) (lf 15101255881) (lf 15101255881)) (node (lf 8658034805) (lf 999895884231999508) (lf 8658034805) (lf 8658034805))) (node (node (lf 12416393365) (lf 963857191004717086) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 864793393506025530) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 122058945486916) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358756543) (lf 130852890460196) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894275589) (lf 878307492130979886) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940565910645915652) (lf 9298185926231953539112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 120955675049996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293455) (lf 1818704) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 140752387571792) (lf 13221601413)) (node (lf 131403519221903) (lf 1117002671837872200) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 882783597659455502) (lf 1007733) (lf 1007733))) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 10134659219) (lf 10134659219)) (node (lf 516119) (lf 136355549569144) (lf 516119) (lf 516119)) (node (lf 1117015867253227720) (lf 806234503185203220) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599003) (lf 1071978767037874196) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618172539877081226) (lf 783718703467708456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523358271) (lf 1135023664799907924) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 135804450734160) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 8117450188125295378468) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905424130181) (lf 878307492533633076) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023044231) (lf 8486367059599694495788) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 8707745985290935238668) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 999906881227489328) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474381430824) (lf 1135023663659057236) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308434414017740820) (lf 1144046261780856928) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 8707854072781503954958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525670547) (lf 107215269888064) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361316282518) (lf 1080950782188306456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 1062947928685772826) (lf 14967070875) (lf 14967070875)) (node (lf 68726792364093) (lf 120956614574106) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87421577519247) (lf 1026913083346157608) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 6346436652957855711262) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 7231763265011608305676) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751809) (lf 1153043561404432420) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11342766215) (lf 1144021519816441908) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 9150593961442522431532) (lf 745551) (lf 745551)) (node (lf 1639378441399517228) (lf 8781641047976964751372) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3424567) (lf 1071978768916922416) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1153029265336959044) (lf 1138821)) (node (lf 1417261) (lf 954870336271843392) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 9298167918430513791028) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007367613317292) (lf 6493992582353198022670) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171595) (lf 3408255) (lf 1171595) (lf 1171595)) (node (lf 16174817457) (lf 1035951068926492768) (lf 16174817457) (lf 16174817457)) (node (lf 1540295949585793046) (lf 1112497969007476748) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 756691608145297438) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 1008900885000749100) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 16577839214) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 1062934181703188506) (lf 2089087) (lf 2089087))) (node (node (lf 158336117375000) (lf 1008900883859898412) (lf 158336117375000) (lf 158336117375000)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8781343810401557757964) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 120959433146436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 9445723866517553774662) (lf 1409392645)) (node (lf 129754184654988) (lf 1144021520621748288) (lf 129754184654988) (lf 129754184654988)) (node (lf 13893165199) (lf 1080990367291850816) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762365821102) (lf 7231916388498450808846) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11745353871) (lf 954870333587488792) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 1135032459752079460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430052505) (lf 1112485874513608718) (lf 14430052505) (lf 14430052505)) (node (lf 16712114361) (lf 7305793440084505690132) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269787) (lf 1026927928028200990) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 1008911880117026880) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 135802974240838) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106302) (lf 7305703376888051138596) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414891845003001860) (lf 1026927929101942830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 9298275998224501112872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016393) (lf 140746884644876) (lf 8121016393) (lf 8121016393)) (node (lf 3375385) (lf 14899970140) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3391851) (lf 1062971572614955100) (lf 1105927)) (node (lf 1071961176731410598) (lf 1144024269602144328) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 9150620998433449492552) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 9445615749340171108366) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 1144021517937393688) (lf 14161207443) (lf 14161207443)) (node (lf 1515687) (lf 139654084452478) (lf 1515687) (lf 1515687)) (node (lf 1117015867253129368) (lf 135799618797588) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816699) (lf 7231862351899992031258) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506572181645) (lf 837761898996252712) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 1135030261869674592) (lf 4228243487) (lf 4228243487)) (node (lf 106993846205060452603936802) (lf 129750358917200) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304359002361) (lf 891802891542118436) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6641602578041397330052) (lf 1008905281906409524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 9371810775139363586092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355992209000642732130) (lf 8117459182130410602508) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3440943) (lf 8117459201921619902512) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 11879702701) (lf 1008923973604081750) (lf 11879702701) (lf 11879702701)) (node (lf 14295916693) (lf 9298276031209849946212) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 1071978766635221006) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516071190661) (lf 116561320050772) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 9371846792941266337816) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 122057804513316) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 140747824168986) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122608365592731) (lf 131952670761000) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575921) (lf 7379562407478526738462) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 8707502790911056789516) (lf 6778560549) (lf 6778560549)) (node (lf 141303956250849) (lf 11811815472) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 11745419399) (lf 954870335869190202) (lf 11745419399) (lf 11745419399)) (node (lf 12175328519692063621130) (lf 9298185928430976794668) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127639781) (lf 9445804899425009385484) (lf 139104127639781) (lf 139104127639781)) (node (lf 3391803) (lf 990900775847247932) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 9445723865418042146884) (lf 1138823)) (node (lf 33538393350157) (lf 1008913531800387648) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738445) (lf 9371846811632964010042) (lf 14832738445) (lf 14832738445)) (node (lf 13503516619794991923246) (lf 999889286759481358) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1206988890263601156) (lf 3178881) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 483379) (lf 1117015862219309152) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 990890333708189708) (lf 14967038151) (lf 14967038151)) (node (lf 1040503) (lf 14899380244) (lf 1040503) (lf 1040503))) (node (node (lf 14429642887) (lf 837756401438113822) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 864786796436258862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 107764152565820) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747966) (lf 96768029491236) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11208532131) (lf 1035935128222482476) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 1080973873006575656) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 738667310071709708) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 140750642741316) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 8781713137456840015942) (lf 4630683653)) (node (lf 34637904994319) (lf 1008916280780783688) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 9371900862525073948744) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 8707655914397899292686) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879440525) (lf 1008913529116033048) (lf 11879440525) (lf 11879440525)) (node (lf 134702322458773) (lf 131956831969382) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101239449) (lf 98415820800014) (lf 15101239449) (lf 15101239449)) (node (lf 8523849851) (lf 8707745989688981749780) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008792731) (lf 131954482855966) (lf 102815008792731) (lf 102815008792731)) (node (lf 11658630518499585720364) (lf 1144019868938387520) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 9371950412022486253726) (lf 135804585820230) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841401) (lf 8781442902787499622436) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 99517145063587) (lf 131954482987054) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 7084360466799689891884) (lf 56630687899719) (lf 56630687899719)) (node (lf 8120999977) (lf 8117360102938608271372) (lf 8120999977) (lf 8120999977)) (node (lf 3195163) (lf 15839510636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 1153052361389768814) (lf 4765048839)) (node (lf 1450033) (lf 1026937272601968724) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 9298276015816687157320) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007219) (lf 8781541969884674048014) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 107213659275304) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466535) (lf 1144050657881211000) (lf 1466535) (lf 1466535)) (node (lf 8255152219) (lf 12013748250) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 999889287564787738) (lf 2072701) (lf 2072701))) (node (node (lf 120956816408716) (lf 900812293779554344) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953575599) (lf 1117018062383415396) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 140754065293392) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969585) (lf 990882084149657636) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8412526040113556504708) (lf 1035926879670681652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 1080973873275011116) (lf 4899528773) (lf 4899528773)) (node (lf 16040943843) (lf 9445624755439914237964) (lf 16040943843) (lf 16040943843)) (node (lf 3309873) (lf 990888681219424304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 12953460911) (lf 1035945571368353878) (lf 12953460911) (lf 12953460911)) (node (lf 16443482325) (lf 1144052859924365436) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 84672327663636) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822122132367603810436) (lf 125354795688036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 1008893188419354654) (lf 8120705081) (lf 8120705081)) (node (lf 1567305453124927572) (lf 2023484) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 141304224768221) (lf 882790193923850266) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999886538786652302) (lf 1134999474403246120) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575993) (lf 1080973872335487006) (lf 8657575993) (lf 8657575993)) (node (lf 130307497681061) (lf 81373255860236) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770506747171700960) (lf 130853695766576) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1384489) (lf 1035930178205564986) (lf 1384489) (lf 1384489)) (node (lf 1925325) (lf 9372080991117006307372) (lf 1925325) (lf 1925325)) (node (lf 139104396091597) (lf 666610814203101198) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195197) (lf 1153030364848504892) (lf 3195197) (lf 3195197)))))))
set_option maxRecDepth 524288 in
private def p34574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8e2d68acd0b5a2a7c34c82a5065200a400b86e3060e273456e874115b2274616182c509021c542fc860103b527361b1830711730a5c1c546e3892228b444d90eb0c4a2b0437188cd098616ec52646e3831e2a7a2d6c329081200ac00f86a511721244371898713d2130434584bd07a6274435d89d705ae0c4c2dd89cd13be1d242d689e30c4a27b24f4c9870dc622e424886a5065210442048099012e29444eb89e90d121aec16a82d90626273453d874921e627b24f4c98713ae124401580270822116c35284130052276c4f486bb05a60b5418989cd14f61d244f189ed0d9619bc39b86250ac927a635286590d0e29ec4f4874113c627b41b187370c4a16d44ef4a51930e1244204802b003e131c1e989d10b76277c50a85c113b52856352868921de0b5c35d49878d4a1a3418686ba8dc7007c00b91010dc524ae31f85a68dc700a415680170d4a24ac35d868903ba1a2c34386710cb20ca445c8a150dc6261c5378a5f0e82299c53983630e6e18942da8a62930f0ca445c86a512561aec33886890d0e1a2c01482ad002e07743718a150cb20bd42488a51156e1d045578abb06c61ce485c88c114b6261c146839094a3124435285c114ee1334528874114aa0d8c87c4a7783560bd452d8a7706c61cdc46485b50c4a231252dc29d0d46043406f82bb21fe1f8a371c4010822145c015801707760bd4156829d0d46009c52d8a931546112c0d585c1147a133408188bd01be0aec7458e870fc61b8c2b5886e942b0bd414e8a15220e296c5498aa303560ce415b87e50f221ee42e08a3d099a438c08680df024d441e50a874f156e063c87184cd0b822942882c88d0f71285620084110a2e00ac00b83bb055a009c50a8a1d144228c40d584fb1e9e0e9c50884cd0206438c06f8e8a90df1e644378654950743543db492b917212442088a830982131c18b831305b20b5419482f50d4a102404c8097220e24ac87188bd0e922354879c6cb21e61ce2495c2f51256043435180df2209441e3518a151162037c0869105824e1edc87fc799106e41f2877c5590b55439631285aca12722343f2508d85b20b5404c809702f92a3e36b873892570b6416a8099012e06240be892a92f71e643f582d091731a9400f801712f61aec18b90ff0d4a25ec35d831706262a3c25a88b8951f1a944bd86bb15070c5c00f8017011929ee4f4874f139925ee00b801f12f612d425c808c94ef23543a088d0943300a400f87370e7218ac31284a121dd25ee34486870cb21a941948a7b1516441453b874f0e8228645418a8f06c616d439b862514fd22e650c88b9031e29da194c97b0d4a44144b5832912b6439434386bb062e063c454495385a242343db4329a20a25ac4bb86a5013200a400f83130d76196432f86710d121a1c345868d12de25fc4b189530e820a744c183630e721cdc194862b0c4a255c4b981fd0d8a1a842aa82ef021212844b3844b212641f2882c01f002e4402881c1f90c4e16b2880c4cb21ff131c04650fd8d0e1aea87dc3630d9643e685c8738a1ef199c17750f58d9619ba85cc4110812026404b802b0052007c00b8537217205f2879c17d0a6d43c609082eea1df07f417750ed81320254013801702be03fa3ddc7950f75061e2998186a1d72a7c2088409145a226c3a786a721d541e61539078a1d72b6436587350e6e0dbc29b50e9854e1a9c36b866e930f261c0d481a713b5261e4cc81ab130d439e15282c2858f0a9416350e592fe256c3a7896aa1c722f4468874f11614386098808ca1bf3c7c7be82291b4943761a890db8d8a0c7614f831ca1b31d3c56c50d7812e025406250d5912a20da12dc6cb0e6d096612c82e304b5434e0cf81fca1a313a40a450cf854e0c8c33082ee85830a9416047158e2a196438850cd854e1b441934b8f85fe0be45c74c7d854e0c822cac6910e25163e35481f50ac216a21c9c58f0cb616521c7c39305aa0e3a63dcc3918f61d0c63e50cb8d2a162a5f8cbcd0e8e2fc2864c76906c61ce2863c387070a0bba862c49f07a5215640b85c90f1f1e3c42a50c390c2430643b8812892f1a8c24b5073809e41ca85fc7d710fe1fba85ec39f07a9226e56e8a9f0e9228b2436c89b0fb321b43ec50bb83e216b285cc113022214dc2088032a16f16dc2e18972948b257c2dc8a44933b26742dc894aa16b00e410d809f04d642ce3ce88870fb91e3604f879f0f1a204c1d650b18ae217b2857c307071942b6050850121571e84854c869108d429e1cb857900820eb2852c1f503e618d2851c5d908291f4642587d0a14313ac337509f848202ca84ec4ef0829426e0ff81b5807206d404f50998dde17c204fc08f013d02ce04880b2a12f0c441c850958926424e32a883921232234438481b910a206a847c2d10fc6423644a87eaa117016c059475b86de1b2c3ad50898f361e9e44287a6a10f22143de508590ca212c3d141b5836a420e3cf87cf90ee1f3a840c5730bd941fe27d867d0de941f622584928eb71a9c296875b0e7141ee35481f105dd41e61b490778dae0c9283ac43d0175073e0e081cf006541ce20d83b6a0e307e42d7506f98f216d45da506d8b66316a835c1f10b5141a6252811509b1419e0528162a0cb0a1c831c0a50475319e35086a318cd30061a4834b18014186179832b070507260de81c900652bc617982fd15e1) (ReplayFast.packedGroup 6 0x1fb43f887910f2a21c441f90b712be12ec257896312ce112c32a85990929007e182869d003e1e643f582d103ce07944dc401f804e007c41785c30b72291425d84af14c6048453f844b08da0bbc06f830713bd25161048a0315a20a7c4bb83030d3a025c04a88c9127a042c1a9899d018a079414582d113421fb419a87910fee0c72468c20911a22b443a68a2891a3061c51288d1146206245058944944b08243a6895b0d4e441c2e185b90cc62844512862507d2169a4bfc97f0b722b124cec097012a267449589bc933b025c13f899c9517061c00f8017011a026404b80950976031414b90ed221928662e18a489417026404b852d02fd27b63538027003e1cdc39c8a1921e614b487849c581320a9c83b49a9860e0e2a497c10d021624ba4cec255132f0b5c1c54329812a0a3419482369163026404a871182be241a194c0950052005c14685fd03ba08ca0c3c209012a00a400b83291162061c4cb894b0e2216b48758363051a08dc119838b0bfa0c1c0ee4711932e252c3658a9b0c021c424a5caa3121e2a6a0c3c8b1065208243a5874521fe252c0c3892313da43ea4a5c97f129625dc487c6010e29061e87f836304121d2c194869d01320c0c4ce90eb11a243e44e281e5030e26a448787b70f321fac168835118fa282a487c099012a049c06e815b121d26a604c829b053e0c845054187821a042c5458187128926761948099012a26744d4910d82c2241a885c6910e1d267687f83630d4e1b2c39b862511620ca410487150c02267287fc2090ea21d1445883290b5a26345148a350c021b2c38848b1841222c485c90ff154f28d43a88aa6a1ff082445885ad06521ab4885896b1536170c2df90ff147a2a4c26983b30dc52026404887d90fe21f2885c2090b5a1b2c3a88a292213256c883c6a70b7216fc5128a21220318942ac85a905c61cda87fc6a70b8616e42df8a3d152e2a4c31285590796169a551d0fb154e1cfc55150fb8e961d1457050f9812e0a047a250f38052007c312862b03f943ae54d874b15a122c610483291161287647d87451225278e2dc89de9163026404a88b10e961d144f1897f130626a40b088dc93c7085c458874b0e8a24c44f4891306c6243c35387150d9617e439b86250b7216fc55549a9804e005c365870f0d221a4c08149318826100456a8ad10e2a1b2c30888bd8d1e1c3a458c931071d0ca610486ad004e005c4f184d30652040c458838f060e0e341b188bd12630a5c54d48bd8e8a0a5c56a48b1a17222c485c88bd143a2a9c0c381891261248e3a28ad5051a26a2194c9e308021044194851891631d444588a35030e062c49150e38f762202164c2a50591278e104848108fa11fc4f150b98e8a1d1c50e4f458c5609624e0c099054e270256ec6cb0e1927b604a8ad513da26a2543c2a5060e0b124f6c601046d278e2088401013202540ac851d13c62a1c4f68ac1871e241c14688e0950f026404a815911f527b63a28751146a263451486cb0c021c324f1c0990802104404a81590a3a00a400b821713c60a9416482c503b60c1c47d87450ea228d451486cb0bf21c324f1c0990802104404a81590a3a23ec10b8029002e075c04c809502b21d143a88ac113da278c47649ed8e022a1a4f1c38f0132433404a81590e1a278c0d385491e8a0cc447449e393c627b431f86a706c61cda560c099012a056446e4a878b7e0e4c47f4a51a12621ea2d6c5ad15461d3450e45ad8e961d445184209813202541048a510b5a2a1c5608ad989020562560c099012a009c00b810302b129be53787e4950f16b453dc099012a04c40ac418386c205f20bfc17f05ca060a53bc28f0c9916b62d6890a94d71a9c87d4a5b86c60e32526c1930f3a221c3e346e38d1e17e42c586630e15061e1b78186841308242d6890b0653026404a8158841316b448586e3149a0824535832901ba03cc466830114a213dc52d84af0a262a1c56c844b021a29ce33e846d106229be3c887b9024d296e54f8941031e28b24a0ca9f060e0e341b0894094a316b44f4890a940f1a4c38749e9813202540af480b8f2e202a4e8c13101fd24ae14b80c48dc716b41048329080200ac00b83db076a1b8c466830b12562a7c2e08acd15661a5c4e88ad90e9e1d045168add052e275e1b18390925716b419482090dc623341ed8017003e100401583b5081212cc1e990d70b7617045668ac115661aa42ac86971256162a4e8c5bb159a2b042fc87d38ab2162a371c01707b6007c091808c841316b419484090056007c37184bb094e29341e985bb15821f4c10449c186ba0c823e9c6a90b822acc87782e3215d08262d683290dc6129c54384bb149a102400f802b07a612fc46685bb15821aa4351810d0d3228b44e88add0e860d3c5668ad92206142c4e081e504ca082438585f90b822aca104c6a90602198c36885ab140e0b5c14f82d10fd61e643db87d3024e082406e81a5058d27462d68329094e12ec5268409003e00ac1e985bb15821aa44e889d70c4a1cdc33185a693af16b456649d18d520b8c8728acc8dc71a6415285ad06522a7c3718a870d5612a42278a4d13a228b444d874f15b21b2c33785bb0b822b042ac8ab293a316b43718a87095a23345668a9f139a2b643a08add06c6061c4a0c18b1281061e04c8097023a061a4e6c3070d320a94014801713a1)) (q (ReplayFast.packedGroup 6 0x1362501c0b704a6189c1778b7f026a062c57a49f18dbe17ba4f6c4191f32280c20c8427085615041ff83fd07f227b44f8863d0e5614ec31b80b7093e3932501c41d083215142a4901e93ff212c3ef49f1884e10a424f900a93db107420c84290a820ff41fc85350e56151480e49e9905a212422183ef09fd24be01d892e93c7014c20b848b0769277e0478037013927362a28448814700dc05190850bd9271642588648a7b106c05545398a7a101429c49bd880e103c29b49b98c52188c20a47398d4e0da454743218d4e1ce2161c2a7058a0b0c19080510386034401949a180920fac1dc496b854a03cc18582c4929f0a9c4b545ad929e16b486c8a9e933b20444134983807625fe04f8977888625ce3d28805105925ae1b3832092cf221c42f43298e7a0ca24b1c099012e0d8408e817c92bf1a2c46841838822026420480970a7614d4250818292b70d8c3b3839092af069c78f431f853e0c7a44ac2d905aa05f2449c8951125253e2d68a2c9297032409c49479256027a4a2c09d000a04e2408c8871021250609c90870f3524be497809c9263120428c492f875624ae3d288051031248e40e88770f55247e04b80c4922f037c15c47f5912a1fd2489c1ed04aa0b5410a490786d60952194c01f06520a5486b4903852a0312458c1f10b550ca619488b10a26241a47dc35f03da09e412a48cd8d4a43f244dc49f0a6d1e4e144864c8d7711cc33743298d76261c00f86bb054a0c2434982c50f261b2c194870f090223523c9c89b0f251e66332870e8f27007c35d82a506121a4c16181cd038e0b1420984110802184438a870d09021b2c28c879301e6261c3cc894111991aee00f86bb11eb1a9418a90fc91b30db431a479995362b343a88a288d771aec00f8a9b159a1d443c9879914511aee00f889b05261aec47d88ed0ea2242a35dc6bb01320254013801702b204c408148d581121362149c30f06c60a4c1c5489b803e226c464c293071d226e47a889a8d77026404a86bb0a2a057a3c9ca9b0e8a2b5235dc691003e1e4c464890b0d4e1aea464c01f1192226c468c6a50d770c5435d48c9803e0c3c48588378d4a1aea3c9c793143a007c3ccc30f06c60a441c5479391f61d44476432988221004152869306160b1438780f301f21462104c8d1106d007e10483290ea21d144648799003e1e4c46c88d51306170c2dc85bf14aa2b2455d85590d1e17e41f5858a91b325dc56a8a19096e29aa3c9c90311e90ca64648799041200a400b896b12262a6c3c985b90b7e2a5c54985590d1e17e42c6832903ad1e4e3cc8209003e23244b58913122e2a6c1888411080200a400b82a50d261fac4e680f3071e0b0c28c88d90f26076a48bca6b096e170c51e491384121e644b588c911ea1b2c54d86a70b7216fc54b91011525240e51486cb221123d685c8aa691b3085c491894a91ab0d8c46248c984121e642d68aa306c6007c462c31107191e6600f8a7b0f311fa61b489c48f2f1e5c3f442b9853a0ae23ccc01f099208243cc88dc8f2b1a9c3658734853721ec084c88d1061007e104801f02120a6c570874d146a061c56a4791a1c6049a14dc20902121d1c39f8ad11462061e14b838e82130a6c08488c51191042610483050536061c01380170f22235408480dd01fa03fc0938307094e0e341b0892e8213061c14d8209060a1e4446a8099012e1fac3ca81270212042c0c188d88f2b061c14d88d5003e1e5484687e586c20e323cac4110812239406f88f50a16129c29f85528f23082414d81870f721e443f2879508ba009c00b88d501fe1fac33b830511ca0a7406f88dd0576069c560479585361e544628a6691ab144c4f448c5812e025449547eb854a0c1c34982c48f2b1e5410481870a1627a425d87998b8623c23cac187013202544b1850b02be2372385c6a921dd0a6e00f818704120a6c38590ed09761e543a389830b8629523cac95b0976170c508470b8536026404a815b11da025404c815b0e8e244a14dc099012e152c289817f11da1d1c46a8189128d007e0c382090d4e007c365829b0e16152c2898a0b219224f43ca88ec8e1708240c3801f05361c2c296879905361b7c38b8097012a28a4062828b12611e6649e879583122322385c6cb0d4e432439c836d12ee1e54347870b0c0e0a6451489bd04ca3dea3cac5bf155d1e4e2fc8714846b0a3c11a429b8536282c36586a70f2a152c28987350c4a1e4c3f58799031223b2454c5b912051e5614d8a0b0f2a1e4e3c988a88f2b1e5446287330aa5231617186a70b8616e42df86450bf2290455583e921c91e5614d8a0b0d961a9c4e287370e7218943158527118a0c1449787930f2a0a7c4f88189123d1e4e4ad8189122d0a6e50586cb0d4e1a7404b809506c6432487c89c50e6e149c30c8625118a0c14497829b12ae253c4b9829f06a207a416887ef0f261f5c122893984be031214dc6a72192149c87c8363138a1cdc31288c5125e0c143ca829b053a27b418389e28f2b1a742dc89b913fe29fc0f2835105a21fc43ca883f20fa170c53184bb1489234644a8878803f1a9c0c3820911a20d8c54589c509ee152c50590c90e76199c35e894521f21894879897f0ce6007c462c8a90fd716e4462401f803e245c3ccc5b91271007e00f89570b7227fa00fc10b060a1a7414f8353003e253c4b981e905a2) (ReplayFast.packedGroup 6 0x2a60548f84a173211441350b790be221c413505b812e29ac0bd905a8f67221c3d9448985ca0e2223cc39d0a2e122423c9076a16b1e143bf831307111ed643b87b4907721fc41d432383da095a066c2a7064502a67d080a9019a3e9c3778fa295371cac54d40cd819a3e92856c5510a393c2e41687cb900a1f2a066c0cd083e10a421580a90dbe10942718f0b1cba397c3748e610a9a4236535872b0a3a145c29a8155023a05f41b08a54a0ef3ffc20a505b89c6153439585170a6a1aac22784ab08fe1e0c1c482d31ffe10541d1866f18fa1b727ffc5e10bbe19ba785c0bd019b02a41f983f1019a3c2c7d18a251f4d2a8e04b8aa29e17376c3778dd69ce30ddc0ca4a9f80760fc4738809e94ab12ac3c140cd819a295454f8f0b20713fee18383889e170fc46ec88a10f46212c43285ed0ace3fec739c39d00920fac1db4a559f4203347398a9f1bb610ac72e80a90dbe018452a4e7381521ba421480cd153e1b7c12f8425018a018452a84e31bbe37742a68a6b0a3a145c56cc17515b129561bb809709c6109445087a30f3a212c44387df0f8e09b411e80bb02ca05d40ca854114aa2b6428b4a7f83ba0af417740cd882e033454f905a819b105c54f83f307e20334785902a819b097c06280cd00c20ff42008a9f01521b7c21283f314fe376c1bb80a114aa1e8c3ce884b110e1f7c3e3826d032a08f40b280ba94ff10a412f80c5019a105c54f8e7320ee05940ba8a7f153e3ffa83bca9f04be10945358377071e08dc58940cd882e2a7c066905b9ff640e2785cdd51e16400a7fdc3f307e237648038f0b9ce20282539d0290a2310a481d40cd84be03140308417080213dc54f80a9084a0fcc1f783ed0a2240ac6ed900906ee02843d1879b0f3a212c44288870fbe1ef43e3826d04e208f405d816502ea06440ca81591e1e0c0421f80dd027224bc06580cd14e520c688288308a23097c0628417153e3c2c739851100c2105c54f8ffb02ca05d453f8fff87e242c47c94ffb87fa100454f825f084a29ac29d80bb06ee0e3c7fcc62b046e2f42785c4291f4139ce1f88ddd20162284738c7a3109621948584e578cb6198c3894e458e5618da6b1c6910cdd2dfe368832295eb1054570c3a30cdd2b56277853a8fff221c3ff4ad186220e22564c30f07152b1615e8102958304bc177494b87e60fbc4a54a7f87e6219453f884b1b221e8c05040a981523e82555c45d0a052a9e4348800953f088410f8dda943b20143d240a9815210ac71548a187e60282054c0a902ca22841f88a1d1ff23fec0ba85ef1e02251405e8dc6928b0fcc1f789449517138c20f81570a9a24c250ec8a107e62874545886510961e8c05e80a11bb11f2643487c8943b02a40ba80bd14392a3e3ee826c943b0ddc054816511420fcc1f88a1d151e17bc53f8d91144a3c2a547cddb206615145474a1d87e60fc454f8d91143a3c3a54fc3f307e20fbc53f85ef1bb625040508ec30f461e6c3ce80451096221444388030f7a1f1c1a2813903220ab406381230902040a53fc3f307de25146d54845910e2112054c42b0852228421283f1015229fc72f8e5d1cb6398453585ef1cb22a7c4314a7f88522284054842507e229fc7fc8fff1ff63ff42f78a6b10c63fdc54fc869108e0fbc54f4a7f914202f453f4a9f8a8a140254dc54f0a7529fe04b842506ee2a9c1f8885f0bde2a7a535c4e30e56153429d48a19f0a08847d340a987e202a42f7842b14fe39141bc842b1cb6218c434884710be221c450842507de15243aa871714d6140472c4a6b89c629aa549c099152529fe1f880a90bde217c44387dd084a29fa549c0d121a129fe04b8061017608f41c0826c815310ac72e8ffb06f210945558a9b012e40e439e825f071e15245498a1f179a40cc05484e314fd2aae04b8425153e2a9e44387dd04da08f4551c06101752a7e6ed83f30f3a028254dd0390a822a4c2a59032952f0344277814895272a3c6ed842b017a3972547c3f307de42b2545c3f120723fe411085ee94ff14ec61689b90c9129ee4ff882a94d7152c29d4a678d561a9c29f4a55887e0fcc1f685410a3a146c1ea845d125d291635586a70a6928a6109808c90ab21541d643d588560f5452285451452105c53385491ce601b41fd83f914a9299e51484170a8a0f54531c54920b528a62a48a4507aa10ac1fd83f91cae28a48114a5587ca4312522c54507aa109c52a854920190f561ea8a450a8a295620b84271f4529161ea84271f2525064ef80c912811f0643487c09483190431b49ed8e5614ea1eac3d5085210ac2a0854513d928f6024808c946b019c1f390bc9463095431d4a2d840642d24f6c3fd07f60fe424f85350e5627b4514c06d07d243124f6ce55082e39c24a2c85d10ca221442587bd0f4625121eac9ed07aa3e62512c6ef045628762f79085014128461fd840114170aac1548032940742142f743d5884e10fc214842b07e60fc42a28417083615041fd840107f2415c6f590591ac635848188e6d07ca01b41e983d50936128c2d085a5140641d450586410c4a3f9c0248223142202340ff8a1d09b2121476589df0f46212c43287df0bde09c436f83730f0528761ff83fd0ed61ae435a82ef0cde0d9c36e4a11826212b476589a10ace028a505c4171ac2358c82c83ff07f218dc392872d0cde0bbc35a8483026a))) (q (q (ReplayFast.packedGroup 6 0xf061cc83c0878b0e641e2485b8b6241b209cc093027102d604880b4856f0a7415b42bb853a0aea057c091015d02c604880b087870e641e148598692418204ec08f0139028604780a090af0a9c5bf484d94e614462138510904710e4535480590fe208a3f6c87f0fd91ec640287b08aaf221c2ab43f7910e0fda3e6c8870f9920fe426883e906721344194249911a09223f8c88d0fe1214e446888a8fef22343fb484b9096228a401c84b1005213e43b8852903b21dc40e47ef910a1fba009c8850025195643a8654904721cc32a45d790b6175a410c8590bad1fc642b85d68aaf213c2ab43f790460fda3f7c82107ed0b463f882d08fdb1fbc168478b8fda0b42009c78b00253fe6217809121153fd602483b693430e744d0453d812a14f2458c6a91161096e353825a9e271aa488142938ece0a4a735c09921a12e3e1818b8e9cd31aa485d414b8132052a0a3c099028d053604c814c829f02640a743d9873e0f621e8c39f07a1399e04b90748177025c05d47358d4e1cd2578c2ff15e10c9e15383268e6f1a9c39b41498132052222dc3a108b502ae04a80aa876b0e741da473b8d4e1cea06dc2ab01b50b1615282c48b571aa42d54e658d5241c22d7c6a90b5d169e35485a69cc71aa483545a98d5216a21ebc39f07ad0f4e1cf83d28acb0e8c2b243bb873a0eea1dcc39d07710ede1ce83b683470aa40d144a58d5612924f1c39d13c5380e3b588f4803f1cf400f4c678d3a319a6f2c39d20e535ce21a84149517139c545489b8866226a435c84b10d5357620b839d08fa0eea6adc24f0c6935460248417073a11f41f583b49a9b01440ed478d807608a42bc878c9a93018c03282ee8b8b16742e24cc185a21fbc43f87d7048932fe1d690c30bd9326e1ee803b088a209c3ce809c95f30f842224ae784523c8256cc6ef0a012a7e2a7878683c30b4432a90910fd907660f0801b03b12a5e1c48307062203f2547c16f05dd2a2e272866e94e729cc216904c901b040c0ae47f385a220343f947bf910e1efa4f6c02d0205251618783889263088c6d3479d910e1e72450c3a1082921c67f986e71fe921a604c8a9690cb287c51b8745145d211e42388691029217e36a832090271bbc2f748018e5a094c31b4325854e0d9c19247e18cc617842d5863a8fbf151c28047bd854e0c923d2c4810a2d11e63378fff074610521f9c37704d90fb640287e0878f113c337413b8a9624c2054c0a9084e04ec7c3424990e2195209dc13b015210bc21380bd1c59064601181da82770644054842707e60fc409d90431bc62894825413b832202a4217842707e60fc409d8d731cc62894733413b8152109c2178377085a10941e380a9084e06442178377085a0fc41f78221049205940ba815f02761bbc2f7885d10be218c4328885110e21a442587bd0f8e200442387a315560fb209dcd4d1a92378409d8f12849302a4213819104420ddc12f82370492153c1c7871517aa1ba437790488493097c213842d08f21094551823704a608841bb87a502be13bc4f682488f4b2c4c57c8b170712062c1888ae688f30fcc1f89047144a379a0c8c0a9084e3ebc2a580a9032211e4213842f1c5911e605e842f084e0fc43d284791ae6399c73582230dd2280c45047a5884e0fc46f1904f2096088c3748a030f4911e6216842f084e1094271837704920f1e6aa8d571bca087c45087a310961f7c136823d154605940ba813b1e2d09261bb842d085e109c1f88221078e05940ba84790dd217bc42e885f10c62194442888710d2212c3de87dd10021e8c450827104da326c6c981e5085a10bc1f983ef06860d1414f82f506a204e4065824888f337a46ae8d5b02763c621e3c22106ee097c2168427084a0fc4551853b047a0f1c37485ef10be221c54743c7871e3fe482a41918152109c1e38fb082770ddc1f983ef043e22843d1879b0f3a212c44288870fbe1ef43e3826d04e204e409d819103ca0d44065830104930b4485f8248878f02a4216842f084e10941f88221078e17bc42e8863110a21a43de880108f2025420f80bd198232fc7328e6909c629ac1bb81651516380c4a583431c1e0c6c0aa814d0a3a00bc06c870520ed1e9621388a11bc511e6054822107e20f1c2f7886510961e8c21388a11b590fb61f983ef1142364c4a58139068a06446c380c7055a048c08043c7815210b42178427084a1b7c1e3841f07da399473484e321190fb605e83c78dbe0884054842f084e0f1c23c8e651ae6138c28b847d07d911e605483c70dbe08842168427084a0fcc1f883ef012e1e948268de31aa2354c1bb88a10f46212c43287df0bda09b42b3823d1546059454f857320223d841ce847900aa13a41dd8f150916250476347a584be1094271851d0a2e204c3d28de69027416c0ba8a6a8f4b10941bb88a10f46212c3ef826d047a2b6455143c7844210bc2138417078e35cc1f6ca9f1c9d0f1e20b8221084e0f1c6f18a9f20210f1e20b8221085a109c21283f307e20fbc1f683c71bce372c535816502ea364c1ef857121622174430888510ee1ef44098139000a0eb21e3c41707fa10b421384251f661cac535853502ca05d42488221084e0fcc1f883ef07da43647828377114225143d187a50f3617b44258805110a1f7c40f87bd04e204e42da85c100160f1a86cc221153d432601d85710f19) (ReplayFast.packedGroup 6 0x487625583d28a43016c1e2451b8a360ff429052158f3a1e9c90a809c864b1b441924a039406027a90dc05b0785430e27090c2908f0eac42384fea43325cc223521787ba477290ac0010161484e4ce83aaa29300ec04e508b872e00ec233809d0f361e7c3d087ef218242a484583ae9cd700842748155029a39ac8a4851ca4230fa404684b907a529be53782ba8c2f261c0eb460f8c1e0ffc30b520f8c4e07e42d4520d83da0852367c4ef029507ce0198a0b03e60bba366c6cd0d9e10528b1c05307ca458a905c0b703091c7e1ac871ea4130f742215207873a105c20a51d1807215cc8e84c578d920c7a627c6bf0e3d312e33e82fd0672245a12dc75906da18ac12d4ba18c4a1cea5cec69312d50c9609f83249737312c5d08b9d0b622e6a625cc4f0b7e16e46254c4f98ae16d46275205885611148f180b2a407176430952018d960c828ffc4e3087210528fec0390452027a8fdc429088947e62b981b4a3ef478c7fc51f5a3aa47728ecc55123b126f64de853506de1cda8cbd19716fd47ce2748518a3e3103c28c454d8a9a479a8f7c04b02ae02aa8f6c47f226147ae27791e982a22dfa8f3c439218944be30b86110d9a44ba8f2c2291f19427684e8824a3c71ec441651e18fde20928efc169016147762a28442a3b71cac29c51d98e0e145a8ebc81d105147564b9809ca3a742e428251d18bda421404f51cf910a47364b9809ea39713841fb47db8f4e1f6a514c12f145141de1cf9076997f0e5c2b88cbea3931e9c8d751c7804202328e2c4ef0309470e0e98100a383176431b40b9880a02e45bf51ab8d2e46aa8dfc213041a07248dec0cf05dd45c611e9170a377033436c8414a3731b443de51b7883643228dac03301da077a8d9c5590cdd46c627684eb232146be02d842f016146b625183d28277138c0ab813aa357074c87351a9890a463a83bc43520ed469e12080b4a34b05348a48148a347019c1cf83e910e9427e218909ea34309047fc87ab103a411a8cfc6e70a8e141212bc2e904ad46762af83d8a337147428c86910d9a19ba8ccc6d706d21cda8cbc3670299442601f9108a32b13cc2789190a327177c87751918afa160c337518f87ca0ed28c6c1f50ac2068a8c5c54b0a2d462626d84fea2f3173c2f650f380920e7420c8ff5076a15f4879917921dd461e09a812d05dd2bd6380913115e9461622d866ea3070c2c162518192c216fc527517f84a2094c177517d89c6152c28c517b82f205ec177517989e610528bbc15322eb03440a65173882a053436c80cca2e3059405d516f838a00ca562c5510a2d04ce0998ac4a2db01a403582eea28f10648a34a8f82e62a3a8b5d131082945a6225849308da042441c5167883243228b2c05322c7106424283b48f8313840b487c10271458601181dca2bf3ffc83e515d826645628a0c39f22811eb63e487ac928304c44a050e1808a43828adc047011a0844062515982520bba8abc07105dd27460688045090227428aac04513a1454e24c845aa28b0f7c8a2515180b610bc0b490898162422404e514f883a1c24246851ea29b176483ec09920f9452e28f814d22930d9c42b51478b0e43e28a2c03b0ae244ce899809ca123159c8485143884208c402680aaa28317646b9492b9256413a89fc21b013d44f607e869901fd44ee18490e697f316745fc5139885a16741e051378076086c2bb9135813e44ce49583aca2631774897c5db0cdd448e20e9122a25b03f407f869921cd44ae0eb81db0b0a0b12894c3c5047a165c31a51278b7a2c32892c39d08321052891c6110c2a1c1c32550d1885a4342890c49b08b5443e20c910ea23f034c22d4d4d805a076a491cd4d0589041e1e289231ff1040608380190201446e20e85850afe446a2fbc4190afa160c1d98a8b0a3e17dc20a511d89e219ba450c7090e022a2c450866ea2372a2c28e85190e021aea87cc5d9045a43e26aec4671119208602a85871ab920164028820a2330f7c88651178e0619ba88ac41d22271c1c306511188320f9c887c5871fe944362bb83aca213119c1d551078f521e74050510580aa161c1dd51038ab216a2880c7570e1d411e2169046a1ff0fe42038610a1fb08f413550fb890a0eea281c6df0a0543e631f8610a1e717742ed90ef88ea120c337413d89c204f2875c81921cb287404e50d18aee0f7c86850e39036203a86cc4a3024143461d6859d101e206c1e250c98092121483850c58e5614d2861c0c9027142fe36d8324a177045c08d8032a13b1e9c05847c18f821eb405850918dbe17c2846c6e70be5422e2f28502a0fb10e484e5075876a41ce34a858ca0e30fac1da506d807a06ec073856708ba0eea835c067006541a60cf8032a0c317bc82dc3f50a0141562c085890cdd413e23383aea08f16741e24b7f81a2052257cc41700a6122c1dd4a73886a0f4a535c43700da02ea4a0c0d101fd24c636b8369019924be1208ff89147002c0584855872e21523f0c6610fc12236047892e9117024c4a040a3811e028a443c6ab20d122162138af890ff08844984877872e43223c6c3970f19200621e880090eb10cc86243ab872e0eaa1d7c397075d0ea61cb83a8875b0e5c1d644938d46124a439c6a320f91ace34e86b2892b1a8c24a47218d3e1c82391c69f0e451c7634f871c8e3f1a7c38f43c987320f2209ec0930279)) (q (ReplayFast.packedGroup 6 0x54c4e85313842e159c30a531187c60eb44ce91faa61f0f8c8fd530d8d2e162a985c3e3261345243ce9308928301144a05309904e266209ec2a3053e04f246cc8d90c614bc602392f09cc71564731530787d24382495c03b1256277a982c543088d4c061cb888ca5ef151427f453d809e14f2549c15315254b861f38ff4a447488c8ee518b89c6462a8f9c57723430f7c899518f80b646828a5d187011944161118973a57625cc05050fb8b3a2152866c433082942fe07580328a0f141c20a5069844621da724c41515c30e845704c57883e055c06884e9229647a255dc2310c292ade1f78442956721144b384ff07ea17b2557c52d0641297e02990fa9443106488249fb8092463a4edc41f23e505160a290be933310ac8ee463987c2411a319c639080e18ca4b7c421015523fe068814691830e7c0389068900f1a6407c91828f4b0cec2f486f288270cf40d682b683070264209873d0f4a2adc0c190cd13f64c044cc832d066228844ed88ff0ede201c96b8b9d1566226452f88c110fa258e182925e900f02643d28ab7219a4b844fd4183a1ae060c51080990f4a2adc86689fb0692097c4b788070fea258c55d86c98d920c724b1c7a5156e104c3ac8aae926b120416241838f4a2adc20980970eea1d7455d92f713f60d5497089630306225c49a87f718ae05a472452f7813243324b7c0990f4a2adc86689fb08261cf41a4838305f60bfc4b78ab31c062aba970c7a5156e104c39e875d15763cc61aa92e08f4b23fc36f84130822100404c809502be05642a887a488273cc41948ab7003e104c200930513f64c1c510874d155e2acc86b89870512185497b5307a60e2aec798801f05262aba983cf3106522adc00f8743155e2324510530586522adc3f489c115761d0c51053038fea436a798cf3113324c0686b828f155d3cc604a8db71e624bce7c0821f1f213cc610b930125e63cc2980c0951b6e08947c852ff8cfe0ae297ec679056d4bee18392f98d26439a97bc9db012a00a400b899903be0cc48f2cf2123ca369a97ac0f302b1455e33c9156a5e700a400b92f18422076a977c74325db1afc39052eb86ca18da974c6b30dea214c43d5083a10606e2973c70125514b961ed808c92c7026404b817f082210244b187750eba14d25e2c63f17890b1e1848697039a0b1a971c56722654b863648720a5bf0c3416252dd861a1a3487352db885e44a2553caa70f414b662098401045a184a96bc69901f62a1a96ac31313af1d8c4eb52d384da42cc04f52d18e2e124429a52cf84e242cc05052cd8d122342965c8852436209205ac0b50fb609b2964c6eb0ea947de8fb8884a58f08641f952c582aa02aa961c21f014144fe01c913e8197032c0858138a583086494d52bf8fb609aa95ec66f1ffe0e8c8ff52bb8a8a111a95cc40d0c754ade18582c09453011c5145285893e4a1295ac05b208d42e685c8500a567147c25d851ca3c34784220405980b205ac05841918d1a25aa00ac01503214ac6011858f21791f1e03390bc8f8b15642d340af82d206543e387c50f7e1e9c05a80af07de002c09c52af86120b02956c20d033e075a955c0cf0252040a954c5850afe19ba953d21913bd0f5622283d508914a9602483b8a5470be415d4353853e0d4c3f952a1887a01b42d090bca53f10a4223521b885e486a94ec3e3248e494a894c05b0f4e206c89480b2a5370ddc138522b8086106c838521b90361e9c02d921b0162124491552998446027a94bc3f1045217b2872d08f1895212628090e510914a5606c845a90eb0e7c43a50aba1560282949c4e323b310748ec529188523a8a947c10f10e511c627d867d08e14a3635f871ca2af0be4359406f80de455a945c41b07694a2601b809d12e649028f9c15523e54a1e2a48448a50b138c219853495930a445645283809e0eea940c13109b149fe2df8bd2803700b400d810293db01444f681dea4fb029411b527b889611b293cc361118925de4bb809c9ae70e7c6b95277852a19320f0c55503c149d6036843707a549ce00a9160a4e3294415d526f82ca399a936c28b071d49ae028810324d300b40ee5267885e486a932c3e30889498e2158442a4c3089404f525f8cee1aca92ec52d06de1cea710d25d1c3215c4710525d8aee15cc7294bc9833e102c208804700ca00ca02ad05500aa0eea588cb11161e0cac5894bc5845a480a5e1cd8f04563bca5decbbd17aa2f0c1958bc8977b2ef45e28333177d2ef619783391779496e110821d1e41496601d809ea4af1e744138444a4ab080c15981baa4a715c41f183aca4a318f49015133807644ca927c1190065493620784051f8f1aa4353863a9e6708ac1148f329e7b3d247e382251e793d2610f821b1e9119563cb8654a49710ac05a524988561112923c99d088948e6222803f242548d691c9234a48b103c1fe863d0c192d862dc8b60a48700ec4a3c9470755490621384449c7310ac71c523f8d521a9c318523d80a203f291dc26d0fb63fe28dec051020203fc15291bca47348e45da85c118e948e62e185bd175548de6a4808ca46b2e7c62685bf18b548ce25283cb09b148c622e922ca45f173c21487eea45b11242f683db0ace0ee2520c72b148148ae0b28536a453138409c522793be42ae85584fea44b485c1ee9223904e2044884522189c2140290fc4a320f5) (q (ReplayFast.packedGroup 6 0x164434b8695003543de687892b19a1298e2a28a6296b3151c8214b57966e2d5c3a18b58997b198487b4bf1997a3e1a5f7cbf117dd316e62d8c550b722e7aa13c37b0685434602d90d0a84b1e744139248a84711cc22d420f89c6226a105c20f04160bbaa07d40f275600ec04e879d104e49247d848a382d2228c914535da6ba3e1a904c427241107ce0f981f705dd508674a82251d01507e971860ea83b127422d541b80ce0fa404688d109b132f62a48f90997732ec65e866ea833103c28f5417885239daa0ac6eb0a09504e0b49228a82304c407e533ba6760eb2a07d3ab1c655036108930780ce4c1a9d5c87704563e1c060803b275608ac9248e26a8170d8c31b540986ce0522894c42f087244a253fc24b14fd4dce1559372a80f0a9415481d694ff0934177406980a24e7c011806914fd501636f8344a7b70a949ed51e78a9e479aa01c8930e4104ce0688132a7070f8c9c154018a2a1c4a9ffc4f508294e9e37493a6a7fb261c0ee53fb8d2e460a9fcc06707ad4fde2e785eaa7eb08ac71353f38d4a1a9c3c353f188564d429f7c03b27db10ac94e5213a426111235dc47f0d751f7e37387de928f00ec28b845d128d4fae34f86a10c394d269aa8d3a933b26749a4526f847a49ba9acc4ef26b141ee109907aa79b173c8584397a79a0e5c7bb53e986ba215a099c05102654f9e5478a6a872f4f341cb93e5a3463eba9efc3a3034200ca9b9c2a502050e5e1cb93df279a4dca8edc54f23b54dce111937310ed40b61ef902c96bb16fc5ae53e3894a133a9f0c4e9029d4f7e7d893cd87c64f329eec68f0b2547368e69240a7b70c1c17753d38f3e43049ca53cda79a4f4c9ecd1a31ef54f4e1cb906927a54f5e3ce809ca7a74f349e8d1a31f7d4f361cb93cd27a24f4c7ba53d580764a729e9c03b27454f460478fdb279f109c64d53cd872e41a47d38397084e00ec93288270f3a027c10f8f8ca797056c58a53c9890e0afc08153c7857a04029e2c2210dde17ca9e1c59d0b914f0640382c50d26146a9dfd0b70be54ef61af838aa7771a9426b53b982ca2a4a9dbc5cf085a1fba84ac46508be42529dac77d071d4ec61b1873aa48f11dc9d850a7a48e429a4f8c45d083e055427480ab13e2147a9d9c82713994af637f870525794ec60699152a74b47bc9d289f1842e27c29d7c22125354eb60d08564a757209c4089252a753209c4089394a74f173c2f7506184421bbc83053a5883e055c28f517582a245d29d1c427253943164378878872f02f41cb412f825e43121cbc3971b59095e1728256a7430354019539f854a0aa40ee539d884e3f629cdc5451fcd4e662b88ab0a55f071c9575397807e4a721cbc0bd072d2a7e3958a9ea72b0104886536f910a26746ae536b842608341774397872e36ca5c6c26704c62e32862c2bd24790fce11083f2872f0e5c6d2487f810e134a361c7c518a9045e08b936e872f4e541cb8dab110a20ac4ff823d10fe09b41bb8da6872f4e549b583970a8215242a28dab084e221494e88250002206c82383c3092236bc6db8db11b6a10ec27190c4872f15c49ca936b072e1124413882512ce204440d925307520004001803f1b56109c82383c3078a1a8c22585970b324e5c2f583f70cfa1b0c27c927b105e323443753978b9a36d421e863b0c6a19343958db094a329448ab5395817a4e2a9c9c5330f054df6023821326f94e4601681d6a71f05ec9c6c25314d54e2e8d18db0a7134e1c535836106de1e0a9c3c36d06be1e0a9aac43726a94e161f183df1a6d204e1108812a6db0f8c9b644ff89c213fa9c1c3df1a694dde00880e693b74ddc2a886ff0e0a1aec4ed4c578902315a962c41f25894e06129817b1ccd4dfe0aa84e90a3d4df615e81d6a6f7259c3ee537981a2054407f5377883e05549b1c55126c54cc62779330a6eb0f8c9b9c3df1f414dc61b08388a6df0d9c0a18180a6db0f7c6ea536b87c64da605e8daca6cf054447f4be597da129c5f25365870209c29b1c51d0a3611fc545517789d245da9b0c54706f606529afc09700c2011c505516f83aa45ba6a6c0191a994d761128f26a6b7058c998815ea6b305d47338021029d4d5e1fe840f0c254d5635486ab00da0f629a9c42920b14d468e68444a69f14b429984d2a69b01a40bc84a10257033c0958120a6971aa41ec532187f24c829a4c42908814d1e2a285491f794d162a28fb6a6870aac153814ca683045c089923ca67f0f742224aa787ba490219fc09f154e0cfa88ec4f322394cf621492baa6772674224533987fa103c30a5337a432027299ac01d0062075a999c43b01754cc6068814ea65f0fe42038614a65b1a5c873532b8cb2198c2c853298d5604741775327860e1f92992c57726214c8e3478590a4ab00f492a4a6f85ee29ba3d2c67b0f4939ae20f8e6aa42f109c90b521180ce48428e8c22923a1434602090d0944b023c51244138cf6104a905c22b01413cce1118f3295cf08ac573511986d6482a6aec0412231155e1cb8d5c87370e6c2ab504f807e413a955c04525554bf617c92fca55b011c95652ef869e4bba290c42f0a414a8e33c92a2a2a713ac8a9413b883e04ea8d4c053235147be20f91eea517013c945528388364a0a990c4070c254c7e1f1931da62a1112491c92303b14c6e1ef9046a633209c98bc79d22914c564ce83ac93a3) (ReplayFast.packedGroup 6 0x2060528afa809f013c67e407f95d6062c59b404f809e344c03f806105c2005c027825f00ae08840548081014a19b443a866b196521d63d38825088a0f84681466b816205a466f408185ba0b4c1c4839d012a199c32f82a7054a14f45de8081280251ca1cac7db07e5013e027801704be0b74169838905be33c467e821906ee08541018b83014a2c02027c04f0462327a00bccfb29060e5400b43ab904e2212170c0951905005e00b8cb280ff02541ce804f141500d6242928a802f0eac01a801680fb209c90a8824802f0b741708017026e05f41d58169085602843cd879d0f4e421c41380b1235e228c005813909b601f4221940f0a8201fc691889b1a5d01fe4468d511a7101f61d58017014210ac0b4879b0f4e02c402b91af0f3a209c16e82e1026e05f448d8049123601fc335865f1236011c2c983db054a01f45ba8b7316de06ac43a407d923601f4147828b15de24f4223487599ea21d467b493d831e2df248dc2a90556246c147893d127e00ca48dc91d1236282a00bcc93002e016c1d5842b01421e6c3d380b10756005c6518c9300b6521c6478c8b0f3a35444138c9499470f74a074c9599d60f844cc4c8f885602843cd879d0f4e209c0588165191e4aec6b04c93875600d668982170452501c67840178756005c3cd8c8b0132027405080350072085c835940719e9322e67791fd19ba501c10b80a0802f10ac3d380171a06322c0588165191e3252645c0011916323c6a88ce327da33ba647c2a705564f82645c2dd05c2468c0c240178f4e10ac15382ab002e02c40b28c8b02ca323c6b083ab0856324c64ad1a319d9324e033816501220a9c1558099029e512ca3d84db09de521c8458cda991f0a9c1558cef28ee359200bc3ab191e005c8d18d64802f015c00b944b0132337a00bc3ab0856005c6718d2d013251eca2a8cd2802f0aa41528c93192a15e465180170132337410881dc994741ac02391a319ed32560c1947b21ed324e335865f0b15323e02b8ce51a820264a258d2327064eaa645cce528ee34f2644c165029e13bc68841b9807a06e2641c04320d5249e21592ba8757030ca3f4395a90633ec16f82dd05a60b84a448395191e0eac659488d80ce512c1f38926875705a4446821701421e6c3d391af07552236a038cf1007245441d5cd03234634421cad48919f6520c1ca8c890756337c336c2dd05c20a9c1558147238a4d0a1d5c0dd02c50e5667d94832912322416e82e1054e0aac66f809909d2053c0b28185072a0eac680866d190633244ef84290f3a209ca249459199919b616e82df05a60b84647842b13be1e6c3d380b100ae512a1d5c3ab2346340a1d5ccb307ba00fc8d787a90f4e1e7440883aa872b0aac15384e9029e059404c841d0bb2520421c907d240e0e546458c930c7e1074336888d190644cc2bb856721f232c2446c03f0bb24b6c3cd880f075720944ef83ab24c611742a491d9195119b633586670cbe19b465d8c95085622344bb845d1a8d324e9c18c8b9972324c6918cab13bd32261538c8919a245dc66f4c899912322c66883e307b6328c8b28c929947517c6719487013251ec6518d23195747243cd4ca387b6028404e82170072501c8b28cf2991732aca2f8caf197132266878cb31912322c696916719b1322e2158999104e20943ce87a7013a028400080350072085c0588165290e327c6458cce993f0aa4152858703bd322e1538cdd266233da644c42b054e322c6448c9f192602644cc944b104a015c3d380b1194605949984caf8cd6199c32f866d195632bc6618c83008a0264a16906b1975343e16f82dd05a60b846478cb32612343aa44c0c319f5521e15382ab02ca05a467194771a5d358615382ab19d651dc6b054858f3e43041f19394a80f0844a035483818233ea6a3c41d0a82152428b87071a8d520620e9140a8ff0b7c16e82d305c2323aa3ec72b0a9e1e124bbc03712ed41ae15482ab073e41aa9d1c155274551ee1cf82a905560114835547980c2512aa3bc4ef029d51d659e8333165d51cea25928b00c20312a38c04502624dca040c0770102282a064c0c90f814e8e2749342a45f00fc9d1400fa10a45e2004c009001e48ba9d3c22b274d51be2a28dea8abf157c2d4546d8d2e19baa35c3e32755508e24d9422a8d3161c52f54678dd60dec3aa54659cd21f142c781da95eb025c57a546381a2057aa30c491223d517e1ed9164a8bb161c20c8a5e95eb10ec271854b148a138c20e8481248e462c3848af4a8470364a1153c186164f024dec17501751266203854b093226f2a1ad4350f3d26762a2899d2211515e3219456a8b71b7c282545988fa4762a2bc7070c1d51562a292a6a8a705d4998545189c21f7aa13c6e9284d513e37393f6a89b1bbc282544b873a0124505526180724982a24c549088d411e92091d7208d4f0e1f093c2a88b5114791544787c24a22a22c2291b51510e4c481ab133551067c182251e4506e615981b8a1070acc841809ea16f42dc8bc543f8b9250f64278828a8770f8c1ef8f56a8730f8c1ef902a991f324464782eea86f0e8c1fd840d0c264c8c3085407808e501a992c041264943ee2bb90faa86b43041d75433885237ca5f9cbf3171216e45fa512d822644b23ccc65d0f3150c635584d2a85f142430a517d883a45f2a16d319242d50ae24091d8a853))))) (q (q (q (ReplayFast.packedGroup 6 0x19ba639c39d0bf2162a5dac6a706c64f6a5b1c39f0b552d2662d8c790b762ed2586cb49161a16ec5b143b18bf60ec42114c71886a18dc20791211ffd216e42d8cbd18a92ece07981628db31b645674bad82c64f840ac4ba9960616fc5a44b9b97522e6a4e0c2c50cba036a0f5c30b256e4cb496e80f303d6060c148890b0b7e23720f5c30b21ce196c95b92dd265a07ac14889c097532ea42d985c10b7a2eca5d4cba90b6e16ec5d64ba99752170c6394c4d989a31c42db8c74997b16f463c49c1997a16ac1cf8297246a0f348c681ee83d70c2c873865b256e03cc07580f725f64b749968143138207ac1058cbd852e09d25d5cb630b6a2c32105c1f5041527061488031004a27040fe828104e927061cf82e30b4e270432088c4938310341fd860d051602ac56786d913fa266c55c833523c91b662df897882870c2c1ae81432752439a13acbab20de31d2105c1fb03dd050e1ae830b054a03343308d49028507de3779222828707dc4e0830b06ba033465e838927a6483463e81430cb20b1407b88c1054a198410586d90cc624c446290cf03de07f420182750c6e169a13ac28d0c821f1449141f786160d740668cbd0cb20b1415283890cc2082c36c866310ae433c4e0827503ee0a0449181ef073a0fec9ffc6130b154f4e9d4896aa76f08ac3778c8ea41b4edc1ae920d16fe31f2906c405081648329e4c35d01994ede185835d058a4ea632c80cca707173c5124b4f8dde119c5a75343896e42f425250cf833e433a85fd16f265907be07b90be83d707bc0f5425d83da02dc12e53338fee1f5295fc3e1110a475c93352818bc21052924c45d245548b63138a6aa41b0ff490651a780b60f848d38638820f016c2178106924f10ac0b480b10f4e209449352239f063e1c91193ab1b4d488e1f083e31fe133b60e38cec83d707ac019521d8aba00ca8f8d29308ba4c0289ac4852501428e01d91349863025c21e90a2982f1c1c28d472f8a8a474c8ee400f801e02820ddc72f06d614ea0d9c3ff23e1001e0dd8007036519a660b832b186117c642289670be1158e01881a30cd2198c2b193fea42b044c2968180975748545d585b1176148562df85b918e1483663e80cd01a213cc875516b873a46c48b551bb89de47a48ba81772375481e2158cb9133147262a08e49a35e478c90445f58e0217d43848e48a38b176421c9124a36b18dc31881f90b5546ce20c89fa8bef10142fb43558fea0d528d3d1d72491226e277889aa16f42dc94f519ba7a649828cbc47f231533be1298e6699db0c2497c46fb83da33b237bc6f70c9e1bea63fc30d126931ee1b08184987b33bc63d8c7f187945de73193f8a2e701241f38067011933be38b8cee9913086c6445161873a50da88cc051279115962bf856499170c4c6454b2f81a2465a364c685165d0d561aa86c8a1ef13c4a11412b80c604aa879c113223143ae04c91728bef0e742fb50cd80a246d2856c40f23351b4e3698414a117209c22450858f4e324a839c4ef02ea2a6a82dc03b22a13d268d18f8a9e7b03440a884ef02ca0522799c05b0e5610e4083c6370c6208f42cb81069e170e649db4a41887229026b2d0ab0f461e7422e89c5104e48b26b0c3e31f0d351e1f192229973209c65c88249a8310ac69ec3e32752499269cc04107c615dc99d4d2f82d22bfa689c42128d115960d085a10ac902fe05f83969a2319a42c64d0f84621842681c8d904a934061c08f9099fb16048774cfb8862469a67bc42b253a00049024cf584463d2230fc2231ee910b62ce85cf085a187a679c62b06da1cda678cf331e7909f613e832299df31ec63f8cee84bb0dac12e4c7f8e8e31fa677c73f187531fe3a68c7e99db0dac9944ceb84f20c3c9de4ce5807650d404f43af807643ac1d74ce38ae215dc6d14cdfa57e02ca66ec27d2419293652689de99b71c1c8564cd9894a134a669c56725053346941853d0c0e147a667c0491fea0ed434a855b0b19333621c863b0c6a1cac3264cc9a6b61b3a661c4ef01320e7c8664cb98f7e1e9c4514cb3813243ca409c5cf102532c627584ed081e10e4395863d24a218443188703236532be2a292bb104e21144b39060995342140504c9fa5c241cc4fd4c9580c24cca2b0c1f50ac216aa649c169235d323e05087a30f42271485485f1a0b617c2645c779106d2cbe17b80df05752c465888b2f164e0cb45944b2f866e0cc45974c89844a3dc22edc219177915962ed85649907130490e4bbf8eae18c25bec3df231d2dd61ce841723fd14a602391610119148e294852308292dce20e870724a12a6e21c8a9a96df115c08c80da966f005c6934229807208a48e883f126a12bee036843721792bbe11685908553176420e91fe809f03041cb4017802e097c154804f072e3404575c09728f1013e00b804f127124f605680c4923f018473348479e1606520a0c14102bd0aa600b8cfd009e097c154823305ba0b4c1c480c5002e0ddc15382a526be273c4f983331466180451542a9802e013c423825f05ba0b4c1c482a9054a0aac67e8377123e263c5df80c500c24d7c0198cf1008a0acc6684847809e005ca3f821f19f919ae2a2803f2446119c1f78846809f0b840278d011a0619ac05e8cb28cd7109c02d866b12371e9c412933e8cd70a9c15580b1191219aa446c427244921d63d3882524c9) (ReplayFast.packedGroup 6 0x4eca5dac3e1208d2ece10e8f70976346bc8f18884975f02dc7a24bab9bca33f4945407180e2169485e4ba987c641a25d1c56722292e56250817c97270f7c9d54b918a8611225c5c4390c7a3912287c29d069a423c5b345078a1e141a5c4c3050ce64ba2104c677251e08243594b85862620da5b5c677089609225b3c67f06720ada327c44b01be11ba236c64f0ca211b244ec35b251e4bb441f889c96bf1a3496f4b5b827e253a08fc11f249d2d56142838e96a304340934a83821a112c06f84951506049a5a7c67d05721f9c3cb8833112211b432886f4968b10a49824b4388ba334a577caef0c192c864088d5c961332641708d34960f1e7c86092528c73016c31c4b05802e3422581c5b7156914ce299836f023a0c8433284a495ab0d5c085897a9217160c8b547378c6a1cda46ec39d07461642454c03f2675226e5a98b6716c9201e36e8ae085030d7c14083908fd70a5c4ad431d86a20c7228dcdaf1ef2086c79444b786c60c821e7c05b263503de02380f68777437c10e8d988763013c06241eb872e3f420eac16900f9051ea228f9a828733d486f40f7841a4792053c04312dd01ce06280730175022e5b780db08a6133a041c3fb081a185203dc419077501e6229848e80430c2c07b802105c60e2202ac35b25d900861858bb10042015497a80eb25f60b9c5da80f70286201c18587eb00f2075420083fb07fa0ffc041807b217e12da03dc30b100e050c5da92fb05ce0084075805525ea1fac07b807903aa10041fd83fd07fe020c045807b1685022e185880702862ed497d82e7004203ac02a92f50fd603dc03c81d508020fec1fe83ff0106488c34b932d2356022c264851b0762226a045cb0303d62c8458a82611ee1020e15283db014e051c34b90bf0e1615641e74079861608540418079011607340df86210fa616f4486890b00651f4e48081830065188647888f300650756010805525ea075405384b7810e2d0a208c3cb17562d7a1e5c3cb160e16c458443cb8b7216fc5ad41d58042015497a87eb100e2b5407592fb05ce2ed40a1830b0fa60f2c208807b06161a5c99681d5100e0a9485f93df0816103425b8c748823242c45488dc879b100c95c43cb8d2e0a94385855922060e7c1e683cb0c4242fc2088c748fa70c2c34b932d03aa46ac07b87eb0042015497a8807076a051c3e9910324a20e3a56ac02100aa4bd407592fb05ce488c403830b15aa1a5c44d932c95ab48d43f58bb501ee13243bf838e8fd704c43f5489b976a0a940e68b610e16156444d49c18cee19f45b44055804203ac07b8143100e025402a841f15aa2e744b580f3071e19743468697256e15448c58ac5010a102c58289c10386021c7c58b45169e16f42df8ba317220cd45c24b4f969e170460e8c5f066a2f825a7cb8b172a0cd45db4b45968a2d3c2e18bf518ee0cd46114b4f98a2306c19a8bda968b2ebc5c9833517112c362df8ba4960b019c03d93e295ab015407b8807071e2b543b993b50a352b5602a80f7071e2b542a88b5295ab015404a8807061615049e0851b21ce47bc9d492f880ab01543498b9d06164be48a187150ee61dbc72b8085004203ac97d82e724462ed440382a516c216ac44dcc710b511b3e3a5874116d514f60538b42828f2d14586405582620152053c0a70b82449a053cb5f0b862c1a02ac30b100e008402a853d01ee4adc16291430cb61a3434b8087010a48d436793b523462c1202ac0f302b9008697d836101ee050c403802107fe103c0a5814f173a25ac079838f0d2e4adc562808520ce3532010d2fb06c2488c07b814300aa0fe41fe814b029e008405d80a70189015697d836124462ed407b880700aa2e744b580f3071e196c3468697256e2d3c3bf81471766021444d8abb0c8e3e2c21c8ad49137051c4d08b551136419c30a8fb7175229ac5a88e3d1d5e3f3c7f0842b1a8d2d463778a6b16a208847038e5108ce2f9a5d4ca6b1cea2d447f64b55810e1b3a5a8cfbf1f5e10ac6574b4f81ee01544b586970d1a0e3c3be84c9010a48d2367c5ab1735051e274851680ab03dc62693b5010e050c97d8361029610140a38021061623fc16286970d1a196c40380d909e60b9c15292b700aa13a43f586cf01ee2d449a18085160a0e3c92285a8960b3e2c5828b4397522d0a582cb05169e40641f19042969f15147639011169e412a5a8c30b058a1a3440384ce960b2d545a885bf16093136911814325f60d840a58405028e008418588ff058a1a5c346865b0fd62ed407b8637071e1dfc26484b307a616bc42dc85b189914f694191ab0a794ea60e1807303dd4bee18580f70711488e07b830b06be0e224e0c1ef0066011c95b40eb861603ac4e0520d8e8a2db25b3c74b16cd47960cf81daa1cf0fec2058518a19f0ffca0c506fa7f20f4c21a858e98f31a94353877e90e331e44388f8c98f31bac374901a98b708ac7cd43cf879e31d207bc0f706162ec63468131058928661ce858a83d72d2c5988335162903de1858291052e03dc1628697010e48d207bcbb1052e09fc14881eb057e021c07980f7100e48d450c8b490ab2162c1ce83b504160fe41ff8bb50c6e16a25d8c28b052e0c2c09882c50fd61a5c3074b499692316c2db85c3176128664858a1911b92d865b28b6116152d165a285b70b862c225a2cb030b722d1263ac45b0dba)) (q (ReplayFast.packedGroup 6 0x228436588bca847508c5635469934a16dc4cf545f873a0e7c7a683e11e9551160609444a8b326944cf85b9129951161ce839f1c523e747ca91a71f2550de3a18a2ea86b25743a6897ca8472b0c3a68a26a8332b1c2dd8980a82b2b1ca03cadb0b722602a00c961149e4f8e2dc8a46a7c3284c527874d14a54f6e56b8acf0e8e28aa9e9c5470a92403a9e0cad3159e1d3451553bb93b21d244f74f9f95ae1d0c569496b873e3eac4b58db7073a3e7c04793cf1f693a967528933031e24929dac8b112b94ece0f885aea7430f8c80653478d2607724b5c96b1f694cfe34c82c8997f0f7c65f52b3939e0ccc4f952258b6a291a910c169176125ae4b580c31f013ef67de832d065e269a7dec98f066a28ca198cfbd131e0cc44e74fbd865a0cac4c44ea58316062450f4921924227e40c588ae9a3334644c5833d141934661988333134d25ae1ce8f9f2742097c4b5864c94631aa417382eb0d4e28c24b5c25f1f220e3c1bb88ef1a324ecc213933f104a206c4138811108a097c1c78f9106ee0f7420683fb014a263c7528a330c2a4ed419e856701ba273c98e83a9130e1a5c4b580010cfa28bc459879107853a9636f8ea502a23ef49a392211ded3a962138fbd244a3a9268cd3b327420f7412f838f1f220ddc00b840b07f600ac20192b3014a055c9da8d190be94ed64c78427267e209440d83dd081a0fec5198615067a159c4e7931d130e0b1c0008a2f12ba16e41e252b386ee284c20583fb003a02ac30092b2a7670e7c7d553a98a8a42fa9d0c25f1f220e3c1bb8a2a836300440d84c9b885e023c64d5303904e498a97dc68f0b154a0621d809709da4a02485c41912154bb61108f7683a3070c0e880328f23043418287910d652ccea3a832b06722cca667c3ff199d4b9e04c84e9290149e68608829241148762a19414a0c74b3430b4c8b80ce318e1f4915a98c3120420e924725ce462a62ec2ab01b24aa262cc2d7058a4ab2629c1f90e1618c2604c6a91811310627592a8987f13b49544c29a552307e35d915287770eec72a4c158d4a133a604c6a516912f8e6698419076d2b361d1921c94934b740814183830629242de8acc974b019c0fd85aa970309345204b558d961a1c3ab870c859f224c86a92ed059e21ca140c773060e0a025a6c35f04fe2b42586c6d10e252bde344858a921f271c3a689c290634df4016812e80c7026403193a088df112c5a8883108dd2246339874b0d651be61af8b0c88db1dbc5c24413855e322c62e4317827e1ef2157c68d182a1a2c61f868718c61ad435b82af062e30a42368333183e0d741c643178d1a30541578af705ee1a2c61f80df0d0e318c19c8c4b0fc6435462c84b1189213ec3a78b4e855f132c624831717020abc0c68c28855f1a2c61f868d182a0c5c5c0868718c61ad42658c4909f612e46208671169a45a49478839212620fc29c86a3053a1a24629890f18120d5c157841305a22f8c0f28b5517490abe1578f8a862f1ad418b927918510c5e3458c3f062e1a1c631868d182a1a2462982f316ce06ac0428ba4862f12e4620844b0d0e318c2658c4909f619c43f387971066224423586b50d12314c3468c150d0e318c93c8c2906720c5c2b886f688db1a3460a868918a6318c33e8af701be0bdc15c87e30fce1e5c86a8833112231642588c4909f611c423685710df1316657b8c41021a21ca5a6c10b021e2bdc25c8c40921f0d7c1898b850cb61a244878ba5161b09e41c8490f98a616d462e920f18b10c5e18b84cb119a31243a78c628617144c1854347816e0312185c771121d03ce6308347182a418c18592fb17c646ac6298b4d01e64abc58652fba0c631841a38c15185231243a8930325f61e0c7c853038676318c97dcb9d1699418e6248c29031e2bda1a3cc61189230a43a89157185231245a68883101631840c78af727521d4417f9063260606341c1885918122e041a38c1f02264eca831cc6105fe19e49d4887b21260adc0d2818f15ee097c0428ba525f6069c62e8c5317c617f483153b3827e02dc0be53a986720cac5a68c63183e0c940c68b80a68714542ca4285861e0a141c5531b861e0a141c4530386960e0a97dc5bf18c14bd63448c8aa5bf0fac51e5257a4ae028295bd2b726061f8a1ecc06f07b14b3e3458b84a5731a8c168883f092d45b68b680baa56f0bdc97f5299a11e4bfa927c2970626256a922c1e515a9488e43e9156a4332b0c4ba916b8b7e2ab2893c76724d9445644a937083f318c40fc8636a2070fac6b750fb88320ed286fc5610b560e8c01950bf885632e4223448d8a8e505223cc47b091a11e285ec377259d427610d8da897fb3dcc1ddc2411f39050e1dd81431b650eee0a183ba97f72fec5fe495f89a2257c26b50698d564eea823c5d9083a10f491f8ae1151630c27bccc6b18da1d346164f4587d216843e34ec7a43244fa72bc6250f05391690c92989a8f080c87d43d18d561aa41e84cfd84364d4267ac63f24052ffe16c82d503092fee5fd8bd50e7e2f4a5fdc7470e862fea5fecbff17ae1d345fe4cd3a362471263bc307061e077263ac001176931c6265808c98bf1bf43818ae098a30fd42f54c4d8d260b12611c42b0162478c4cc4ab7902a43048548829156e13f2117c22f12dd3076000909c983713bc0a44bf587d60e74667907c97cf173c8e84bb78f3a) (q (ReplayFast.packedGroup 6 0x170c55a4913873e0e8c13981af0cbe0abc35b86af0b4e189c2fe85ab0c4a25ac1ce88512916517c5fd485185c6265a357c96b1586508c56386b10d5e170c39f874b148e2b2c54c8363099212ec25788c714ca2a04237839101be0c1c4f046b7855e197c0d7827312d61adc5619423158e25d439f830f12b62b2a35bc3a3073e1adc2d3473787460e7c55688b112e11ade1d1839f116218944be89810e7e2612157c65f04e625ac1d1839f0d6e169c45885ab241e189450a82d705c6233441b82af072228cc4ae8a23146e17043a08a13098e287a157c987003a00c40ee896b073a1cdc1578ab9138e099479a81ab13d50abe4b5874f0e862aa455e84c70b820aba39bc9810e86261237cc39d073e3f147f88f411f0e080c1f0940112c11ade4c3865f035e0e74018801d13c21adc30085f911ea1a1c0ed899f12ea11b40d39483144d1ade4c381af13c225ac563867f0d6e2b2c3a08a99099612f425888c714ca523c54046b7835e2b1c32f8273081a0fec35b8a2725ea449c30a46b7930e27844b5839d003a00bc3a78a99099612f4463810314ca037c1c08ea68cbf06bc13983a3073e2afc45885ab05ae0b8c32f86d90df20e4451541af835e1adc4288913035e361435b885115de165c139839d15622b3c515830f0e6e2cdc6ad473792d610341fd839d0806184c56981cb0e7e4cac10a8ad705c607b439b4d85881a100c91f947a9ab710341ce8403073e51cc6758c5315ae51d44df4aef95de2b3a428c65f062628aa35bc1af12d63614352898705a6197c42886b71ab64f4c55889790c0e16ec5698a4b0e9e131c54e53d38b6a25e26c2c1af0df2244e2d88ace8df31be45674851862a197a37cc37312d60e741d086ad0e8e4f045588ad70c0e1a9c3659161166e4aa22bdc6a70d962b820d7c6f9122606bc04188f51b09155651785b1144506be48986f90b2e09cc4b58601035e16c455c874d0c96524c51141af92261be46c2947f122606bc0e386010df225ac1ce839f0aaa2ae44ee874f06722a547f88f87098e0f84521455592262344338947f035e071c30081a50df2178c2d985550af621443cb808927a6274c5b3c2f316cd51fe2cb8913035e09cc3259493038e069437c8a2f144616cc2aa947ea92733ac14983cca8ff09cc2f1840d08062344338868b0af621443cb947f25aa33ac31d547f939e284c50b86c9099a22ca9e9cab90b66294a0d7c9130df206bc6c2c089160736145818a429b0b16cca3f41af84e6244c37c840d07f6380c30a8315042a0b8c66e88d10d1619643388e03130e165c4b583fb003a0094201802f073e192c1e6832123160224a4a81af13ba361452488c32922524c29980ba9b0b0e7426593d3152906be1ce85b313a606bc45a84cb27a628fa0d7c217073a0074017839f0246037c5248e871d6e3ae4a4981af084e4d4405e8d84a92b28e42d98a60a9270e741cf82f701be3adc75c8e0108de4afaa48c9dd14c2230c53e948f85ee51a2489c6f912261804a4785b50b7216ec55c8ab51486261c26089dd14c20bd433f84b5099a29f4a3488c2a91f00c400e89710b6616c44b0897d0982261c0ee948d92aa50064b2898108160fec1ce801d005e131c266851712da292445584fb01be3aea489c6f904e60e74018801d0106076c489940112e216c44be8987119a255418981ad12ba520e19b8f40a8030e742da85b9156a261c46689dd0626069c51182671e69244e4cd85b512991be62fe85970df2185ca2c85f904e60e8c1ce801d005e192c4898591265619c434b8695280216e4a1b89e714da021c0d388cf0206520606f8e86a803165c4b5898112fa50d44aa89650e7e1d2c2db86b1130a25b4a0083630642149c0438969115651a606f846ea86f16e42dd8a4e922717f42cb86f90c2e51642fc827312d60e7448983cd286e50d4a45945f84c23dcaa1bd33504e60c1c4ad53bd89f623f2489c6f90bfa4cd430b85f904e625ac3158913060e4ef2489d4350b722b6ca1b8ade8df317e42fe859712d6103420192cd2902244ca3b945f0df218eaa2fc597011251a4149945f27c11be64b58089291a16dc1098adb15be1d0c37c8a2ea8ef0e741cf8f92a8d351a44c84913873a0e7c4898f92a8bf16dc1f094831f0d244e1399481259a17e42fe859712d6244ca3b83e10112293c529874d0526284a489c40d073a100c31d891319ba02f41878bfb01125234a2f83e1213a3f2aa46ca4f14a61cfc52b4d33873a0e7c692859d1a65522e48789aea9130e741cf8fd30b3a3f22a43d483134950d6a1a8980a9072b6c19d8a2ea9030e741cf8f930b3a3e7230bc3a3073a00c400e8617288b1a242c8427384e65112a3fc5b1149d51ee1cf83a30b4e0e746928d330b3a2afa831c031003a418aa3cd2cd03ad51d630d8f9ca25f2b3c55f8aef8b7225e2139c2730806103431f923f07f60e8c1ce839f130e0b4c32f82d7062a1adc2d58ae11ab618c43658aee9ab70fec1d1839d07424cd42c8912e8cbf10341fd88cd106e1a2430642d385a6197c41b4273880618fca3a8597081a18c44988d5b0c6a48fc1fd839d159e28142d885b9156225e413988fb19ea268c5159473065a347aa3acb0528e951de1ce8f94a8eb100c206863f247e25ac1d1839f157e22c42d586d905ae0b8c0fc8ab128e60e349e05473881a0fec1d1802b0806) (ReplayFast.packedGroup 6 0x2ff450c81af12d620d4333870c906b1a1c352839d15c22d5436893bb03563d0419589f90e92283a2b6cbfd0ace15b441a9473106a294c1d1839f11622a3241ac50b08160fec26084c70a2d15b65fe8a190a16096c4b5840b07f615b441a8c7f1b0a145c2da85c1122613045234c7f835e0e747cd8bfd0bd2096c2638c7f046a264263fc5c117f920d633d874f09ee279454e84b1035614345428b6714d2112ca4e87e68adb2ff433d8a1912d61d3c28584f704b615b44f28a9d096214345428a69089611ac41a87971896132c465456d97fa19ec50c896b0e9e142c27b825b035e0e747cd86e118fe25544b6829d0a1a12c44b289690d46112c235882f106a21bc3cb856d16cd31fe0d7927697fb2864285825b035e25ac1d1839d003a00bc1cf8c7f17fa41947218ab913ba25c43a78a951162143426384b1155a132c5308a4314fa230c0818ebea0cb0e741c98ab90e9a2ad263fc3a3073a144c63f93dd1dff2a543a88ab498ff390c54a874916aa2af25feca190a1613dc12d81af12d62ff455c89dd0e9a1d3c33f8ab1156a2a5428684b114c229f4225846b046a20d40d4879716cd2ff60d7839d072528660d7839d14320e4ca3a83a3073e288ca4b8bfd146631fc4ae88b11c0615545134c7fa8ea288c50c947517fa28cc12d850b0a26287c63f89cf035629ba63fd475035e25ac34992dd0e1a28bc3658745146d2ff60d7839d1f3651d42f4898f17fa28bca4c8a1904b606bc8324bfda8ea06bc1ce94971f3617a44c7896b0dd228645fe8eff12b92ff61ce8f4125ba06ac4e74a19a8ea286451181af073a526c5198f9b0bd2263c5fe8a2f18fe071ca4cc5bf12b931fe51183a3006200741cf81dd116252625fed49b1432142c20583fb006200745fe85170d1631fc46881dc97fb0e744b59475293628cc0d78f9b0dd2142c12d801d005e143450b89870996273c459810317f95276419846aa9372864285825b28ea144c50f8a2b28ea288c018801d293628bc47a93fca93751d44b58745146e244ca4cc5b1144d286628581af07460e7497d9475035e25ac519839d1f361ba420583fb0746432c28b854b1f15142ea3a81af1432142c38a8a32a92f51d45154a198a162862a49c3bf157d28660d787151431356e10e8d5a94df0e747914a199432096ca3a896b278229bca00828f073a0e42a40cab90b62508aa00c96b15b61d1c571839d28ea4f044d390792802243c13182111ee550061b6862b04f941e60d783a3073a00c400e81db261a075a537c96b15b61d1c57181af073a51d49e08a6f0c93269c324890f04c6051c6adc0c31ee5164e34b85928c9306bc31582830c9129be4b59475278206bc11ac0a5046929269e0838106f60a3c7b84a199ab6286483192dd20c627ac5378a4911a13afe06f83bf1d6d29260d78e4315720e7400e802f0d1629c4a0088d320f2292406f85731d7d50061d1839f099a22c45298a8d8b662b1a537c9eb035e390c55c8683073a26040d58f4f14de25ac2658547154929be1ce83a111a641e4255868b091e2a3406e810d14dd41e6469839d003a00bc5388a492901390e1d1839d1c85418e0d783a3073a2bdc018801d130e07745698eff8512500250cc031003a2864831898703bd28660d783a3073a4b7450c8e438d12164a50ccd5b1572269c50c89ea9ab706bc38a4a19873a06b479148718746286212dc25b035e21c438a891090e3096c285c1af12d60e74438425ba8ea23bc4b5840b073a0094201802f2926142c48687510e8e23f448a89090d4e096c3ad86cb160a02ec0a488db15c241e434988eb11ce0cac77f81691c85142ea3a88ef292606bc4b5850b11fa1d245aa89148a1751d447794930d0e1a941ce801d005e142c26580ff11ee229459b8ae116be1b444738d5b11d5524e4b5840b07f61474488851f0e9a12f4486548f959e2b5c39f8ad2a9071d145675347806200743479346a8ff1034201940b86be502a3f2c15102a60e343f2835d26b5266e4a685bf133551ee296873892270e8c1cf8912a8eb49b40c381af071e0e744d180c31b52316e62d8f82a8e7260452985c11571517e4d18ab10bd22b4a36cc6d91561510e1d1839f05ae0c3c2d5912ea80306bc32653b5803a00bc081839d136e26b445689b303565202732c3a3073e189c73241a9a886069c0d489dc9f8b36145718749154936163a7874315510abe1578adb0ea22a926adc32b17fb037c75946af95be1d0c56d465f92d60abc3a6874324ba2b7a1ddcbfd1c510e461bd83811f890abe3a6874f15410a06467874d116509ce4ba839d004a100c1af836306c225444c283cd0176186c1dd41af84e60e8c1cf81af0cbe0abc1c886010bf2214435782810b7e16f466eca4711622582428c3a3073a00c400e839f15862ad44d285a71162189c4be81db138606a41308f348503197c1c881af04e60e8c1cf86af0b7e0a0442889138c4a169a428c08912e90a062fc860112d6244c3a386b710a225d414083cd0c950a061878031003a0a040ef8cdc90a30e8c1cf88510b55244e1d1839f159622c44c246b787460e7c9da8a268d5f17e44b583a3073e2ab42d385ab0c4a0b5c1718abd07161d1c5114391855e197c0d7827312d60e8c1cf86b70d5e169c2d5862512260e442df8ab90e7e2af21c8c2e305ae25ac56d8adf0e860e4451749978b82)))) (q (q (ReplayFast.packedGroup 6 0x79c0f294231cca522a144cadb12d64f841d1839f11620a062db9422848f01cc0f08adb12d60dcc9e08ae31226508c2dc80892869078603981e106fe2b4a0f0c073157206bc0f08aa5098e294c1d384bd14e10786039808314a613340c788d281072ae40d783db074e29c434588d128e501ce4b5874f00e6020c0f08fc5051233cc32c88d1063907860418073035e12f4140831f098e39941a584b10c5633cc92e86590d7a1b5c26588d103c2091c1a685e912ca299445b8a590a1e27da2f4c3a712e22ab44618a7d13fa143e17d81e7021a0efc14f92b883c3258451c8a43116a28ec4fa8a4705f6079c33e810d0d46112c14f834903c10c7e14081af0cce0c7a140c96b07460e841cf92cd0d122854265837f1f3e29a44bc88cb157e12c4874867d05f61a840f38a85140a043414f8349065e25ec3f18917130e2792041c07312d606bc0418281097a143c2f48f9f098e0dfc1a545e9835e1034201839f24ba131c2f48a1506fe18d22f4c5e9149625845218625244917a633386250bd20e9c2ddc9710b762ab22f4d49514c9143e0d792cd098e0d2c341865911a10d2e52b8abd074e29d2140c96b0e9e06bc1d1839f1f8a26d4299834b14f21a8c14092cd130e23444588a9513b21a2c54c829d05e629740f483a7147e133445f810d21c90a064b58289063a3f12041c07312d61d3c0418fc5051226d44998281063b0c7454a837f855e185a18ec96d122616d454c4281869625ac3a781af07460e7c966898711a222c454a89d90d162a6414e82f314ba1a840f483a7147e133432f88be810701cc0d783a3073e0dfc263831d042e185c04184bd0502261c45884cb0d5e17a4a1c89b11252291c4e988b50d4207a417981ad0216143a357ca61136e24dc55689dd11860d2c35081e9053a0bcc32fcc4b0216423a140c28100e5185e966861686ff01cc49f84cb0312232a18fc4c714950c7603981af00620074012802f098e0c7447188f3055e1f4c1d384bd11ed0c760398025080602ec14092cd12060a5405280830c990abe2fe856c8503131c13ec01d004a31c2123c937074e24b20f1c3a3073e3372039c96b0e9a24340398a09126208d2039c24712d60dcc3a686c5065e09f4140837f12d60c7c1578373046a197c039896b06e64f04141864a80e70c7c14f8943069a0dcc9e083a308060e7ca458073134a098c18e87f90ff61f6435781e303d216bca1146af8fda05ac121431f92860d3411a83732782100c30c86250c56508ca4581e900e62694131831d26660912039c28f014a01ca13ec29f06e625ac3a682af046a197c1238943069a4f0417e810b063e1fb413e86250c56508c0f4948a84fb078c4b593c107460e7c2d7942303d2079ca45943506da09f232fc96b27820e8c1cf86a10d46508c54486250b5e149c171873a863f25ac3a6824712860cbc1a687f921b5091e4b58235055e0dcc9e0874d073e0dbc32f947b0a5a14cc5d086190c562824544942318ce522c600829f0d8a0cbc0f486e112d60dcc9e082af046a14b41b78ba1284607a43578113026e061418f80ad0ff602143ec943504ca091a370c8cf05fa04343c587f721b91abe1b792148d070dbc557466795620e9c534450d873a0e8434c848e8a173f1451b8a330e82287a1c8c70d14550b4e169857a85132b4c3a78a9c84b727e443242358d5e1d343a38ae2835f0e442868235034a2864a3a81af12d60e8c1ce825b0b16196434793c11f360a244f38adb0d5e1ba43708b6719e61f8c48787f5063a24c45044289835e0e744b5850d28ea096c1d1858b0d1e4f0450c82350e9a29dca00425b8722143411a8a190a16096ca3a896b074600c400e839f03ba22c4144874d29021d441d1839f1162144c5468efe85130e4411a8031003a077c0ee850d1432142c12d896b073a199c2898aa105122d52333c235003a0e4401881dd0a1a077ca3a81af12d61e4c9e0464987460e74986439192d61434a3a81af04b6142c50c86670c924f0411a839d072241e2324c1af073a25ac286825b0a1628643338f9b046a07340e394010e9a2ad42f489a487230a3c1c8450d846a06bc018801d0a1a4ff42b6c3a3073a2bda286c98712d6192450c81ff106a4b3411a81a50a1613dc12d856d20c61d3c2864649846a28644b5839d130e0a242b6450d93ca2a74558868316ce143425887e714d22a14419844b08d515b6018801d28f2077a11ac23525ba08d450c850b04b651d40d7896b073a15b43a687470cce4f04524864915c5199e333896a8adb08d450c850b04b606bc4b5856d0ccf144c3498add13f115b64b581af073a3e6c56d86e91f0508d612d9475035e25ac1ce8bfd0ada199c9e08f9b1b0a2b6c2f48235134936162b68bfd0ace199c12d850b12d62864157850d0d3651d49e083a307421d343a389eb15c643a4506832b073a3d040d581ad13020a244d346678ada2864285825b12d6144c3338c7f953a2d563a88ace8ccf25ac50c856d04b6142c2898bfd073a2d543a889e718fe06ac0d68667134a0a26144839098ff0e741bd8f4096ab2a845aa85bf12d92d561d1839f11622a362d88a9893f327e45548747154127e63a8874915bd199e4b6875112f915b650c850b04b606bc4b5856d0a261a1c3338b5511a225b43a48984906b23d44bc470d95ae1d2454e46678ada1a1c12d850b0a26) (ReplayFast.packedGroup 6 0x256ea418a9c92b31a1c2bd495781ea1a4449f494d8d2215ea49fc39d07421454247493387460e8489786d90d5224b434790f4925b0e8c1cf88650b4d245e56b861b157d243e17582df18bd240e55a85b9155919fe4b685b515290ade4ae8981073a25f433d82ff0b621acc4b8887b0726192484981a512aa19fc15b48f3938e399456348c992fa16c44b8459383a6164a45cc40d07f618348d586128fd719e43f5467f8cfe2602432c40d003a00ac0128403005e0e7c0fc90df0c61164e1d1839d0b2521061af8ffa907f0e8c1d082a528d91fb645989cf145e286c3f68a16906b263c19c89888d5f1abc95948338d4a1a9c3c04807959e2a1446589e50fda29a23fdcacf157e16c455847f987462d8a3fbcf77048238b23fac3a3073e4eca3f6c0df0f211fae17c927122ad1f8e0d6873d154229b44f384fb05e60ce45a7411d87420e7c08e84a48cf70e8c1ce86710ce619ec2c58ab48f270c14359474f860a0bf4517474ba0160f8480a474196061cdc52385bd15851c3630d871e8dc301cc1d0839f023a12942a7939280e701cc0d68a32810706b40418ae28d9310341fd83a3073a199c34481cb27fd1abe19c832f13951a761978a008d070d2419783828cff255419c895c8ccf0e8c1ce9444892f139424b406b807a01aa332c08f279d142e1b1850a859f1d04167465f85062eba17bc2f7122d19562108aba8b77019c83745b387d644d22cdc5b3197915763a08054822310d47a240eb822203aa107c54b041d149e025937884bb09ec12e446d8d0e11b2038c43500e106b636f81ac8a1f10bc799449987fa32c224bc665093101ae112908280d301ac034441787d632ca209c3ff21590d4e20b8cd086a310a4a24434d87c626721a5c55d28510c761f1902c85eb4e8c4ed42d184324952146c3a3073e22c2144c28913850786455895912a225544b2835101be4ada0d6c1e1030e020c56b81e106c60e340d6944303c10a062db8974848f14b42a941ad8502131c12341a9835225c44aa81ad1299091e14084bd03c2020c0d7839f051a091c209834b14ea27bc9668a150962132c4c28acb1522235c17a850e851b0784140831313ae0a4413e428183c20c4c041828114b62b5a140c1e10106102c1fd801d080600bc140828d055a493c5548413099a130446b84b50a2e29d408180df0a6a13ec765428d83c20c4c1468083130e27ba140c1e106260f6c14087eb06fe2c1435281e1010606bc206840b069627bc345834c851b1fac0f0428187b607841bf8083035e0a0422e83a706960a4c48985ba850307840418b85055a0f6c1bf8313035e00c400e839f0d160d2c4ad8293051a07744b281a9287507860418073146e0a04515837f1226288c51385b300e60a044b581e1143e28ac32a88b30cbe273c20583fb003a00bc50984c1142e145c08184fb01be152476241e1850201cc51584bd142e07840d7428180e628bc4b58083146e197c4e7867f27820be43a58a1f05a21ce44f98333063a0a049f0431d895e154c50d84f7099212ec4598a1701be245c93d88330fcd0b46039896b145e1d2c50f865f139e0be433f829d010628dc293852d1436249408782d113e61b14199859b11660c749f0849710e60d4a24bc073145e0be441c9093122e0d4e25d8a16863b01cc517829d05f20b444f9810f0d3a25ac24b884106a60c742db86b6892f043c0d783df092d0b460878073145e1a744b593c1010628dc1d183a10dae43a48cc8cf30c4a522ca11835703d20b4441f85b110e6288c34a8a168b3701cc0418a3712d628bc3a58a1f0a4e286c2968925021e197c4e782f90d3a4f0414e84bf142e21cc41c884116d60d4c489859b2845197e4c3807312d64f040418a370cbe1a5c48985552845197e35382a515c24f045178913284615541ce932b039a16e4a1a428192260a0232ac37f144606bc2628a17074e1334509433591c60cd447546178bfa17a60e58392851326944f38031003a25f40eb826112ad020e041807312d60a2439f8a2f0e2e061ca47450b881a102c173835d100d0a262858289158e020ca03450b80e628cc4b580830e2e2324a474289810601cc519896b0e2e523c1d1839f0b560b8c16b88b8846b16fc55c40838e2e08d40418247854a142a041c96b0106091c25e8a69035e0e7c4f284b1098e132c5428a4b1196199c17b8a150a1e2afa123cad30e822a72041c71712d6102c1fd801d080600bc1238083099a131c26088d3096a2a944c38a710a2e14d44f5810301be151c765408386fe091c0418a52848f0dfc58282350e2e25ac3a08247152a142c265837f13ba131c25e8a6111860bdc52184b114fa0a2439b850f877e2a0a144c01d004a07fc04642478d7e25ac3a0869f035e19ec14484cd098e130445f84b5130e297453c824713b10a264b58741046a0a2428785e9259e29722f4c4bd07460e7c2e08965116216cc532450f947e12f451c42898d7e25ac3a0869f035e0e9c1448a3e8a171a94206840b0d1a0d3657086dd063f0d748574289835e0e9c33d84cb130e12c445a89d31476091e225829d0aee15ac32a86c8846b1c5c03981af12d6142c25e8a2b142e07861bf84c714460e9c5094073835e25ac1b980730e2e1d0c28582351f3e131c25e837f14a629c41d38ab880e701cc0f08adb12d60dcc12393e10512170ca1a431da782)) (q (ReplayFast.packedGroup 6 0x220484987bb0356079c06f88d7119e22cc34fc74712d61dc449941e794ea22dc50b896514b226cc34f834f0e9e04344b5897b0ee2079c4968a648357144c0d5874f024e1d640868a588357233c45592a3035626ac46147598d0a1d3c17b8b511436419c19b8994857700bc00e81030a260e8c1ce89b70d0a1d643a780df13261ee484982bb034a419c99181a88eb3235c4678759116526de53689b322ad264e4c98a2f1166286c17c8b5093272bc43f38b5111ae1d6446747e795222a243acc74722ad0bae48e84c913260bac36884bb11ee239c47788a50d0a1d6417982f701be1f9c3dd8b51095e23e2405c3311f0d0bae48e82eb099212ec017801d01fa23dc47388a5002e037c66a42eb932601544cb82eb101625aa4d9ca7514da1d1c50b49ad806200740ee833103523a12175c0550ee221944cb89ad05d62b843478771123a022436c49ad87460e7c2d78771132e267448e49ab8d1e0e8c1ce8031003a162c2c886072255269e354899d811244ba4cbc6a50d0e2b824c9c40b005e264c9f4814c93271dd493689930eea49b41c7829705224cd48b049938a8224741ed83fb003a02ac1d88291266a256c0d480c107620e7ca078d9f1b3a35a46c681691c910cc619889f313ae272a4adc3a3073a4f724a6c9cf12aa09944d648eb91ce1d6619588ea85a7119c8848543156d015635386cb0c4224741ed840b07f600740178089010e0b4c5828ae1129a01549a3810312b61d644898979035251644db89890e1224c44c58993015605740a7836f269e48024c9c51b08ce50846be498b8186058c2084989873e013c32680c3281e368c6ce8d7d245e367a4bcc60114ed256e48e808905a62c1402a86d892b3437c89742d38d0e1d5c169495383ce254a4abc40b08061c9c29a494998be08e241ac031003a44aa341c83514661a0c4e74835906a27ac19b89a6906b0cec41a4929873a0a3c14a86430726192499a491d8042241e1cf9374916b26ac4d38995123a22744c942dd85ba142a32fc649073a00c400e865e841328bc50b8a1b124a2e3c104489192ca285c13289b28d5b102c01786ad0291221e2db8ace90b31a3c4ed480b922a24343a388ee9013256c56b47498a76129233ac6750f211cde4c4878712d51bee1d1839f132e2c0c3a08737116216f44be46b79552235c0c589488c430e8c1d089d88b6f0e8c1cf85c30b6e18844bc46ad816e241a341c2ad067a20d232fc1d7072518864588abe8af71a9c1ce883f0dae4cac0e9898a86ab02941d84317831e233a13ec0a50351078e0fe918680ab1a3c2bd402184fa28fc0108a131496078c02a8a4f0ea225ac1aa875914a6284c52782ff0ea200c400e8025005e0634310892906de2244441880b0d0627d436b831686ab284c51f8055149e1d444b582ff00620074012802f0f0606340c78621125222d45ce832513a626744fa880910b1015650982cd00aa295a166cb050ebe256403941e384fa00845258191142628fc163818d125202144b0826503c50b1e51f82c71425078e32f89b08323284c51f8a570e9225ac02a8a4f0f0606440f182c7831e22d20f1ca3f14ae00c400e8025005e0b1c0f18a38858f0bfc3a48031003a0094017925f10f218840c68929064a0d544fa4191947e295c02a8a4f05fe1d24582840b0742100c1cf8191058e28e492f887921aa0b345ce89d3065627d4192853b1252221c9478a3a859b00c400e8025005e1882163c031003a009401781e392ae18820c8c3a3006200741d08025005e136434890690cde1b444fa832b13a624fc31040558e9225ac018801d004a00bc3b58a5300aa0ce4197862113a627d40c888b503162d6c49440558e9225ac3b58a5325de225c42986bf20fe28e40c784c51169008613e802100aa078c1b1875d212e2c142bd86910d0e13620f1c02104fa28fc52b8a4b0ee625ac3a2846d149d03e605583b080ab0a5c525402194a606b401087671495008652981ad04fa00844b080f900aa291a07cca53035a03e452b8a3f14a61afc0d6873d149e1dfc1818e65112226c443c8359280503e63bc892c80ab50dc3bc8a4a8043294c52b86bf035a1cf413e8a3f03fe0c3c5258b050ef2078c527867300aa008443c88930e1a15744d886fb125100868ab879313a622d408a802080ab293c33981ad0e7a28ec02a889910fa20ec44891570f260b3458189d3116a21cc16380f91471015635f81ad0e7a1c3402a928d136224a430c825c84fb09f452543838396184a13ec6ad12c209f452783030d6e1cf43be87710eca284c5298a57069e19cc35988831016460452189f907051ade356896104fa293c0d68a530d6e16fc52146ad8d5a293c3bb8e03035a294a356c1ff03c61ab44fe81ad14a61adc58149fd8e7a1df43b887651426294c52b82ff0ce61acc43c889325dd27e635b8a53035a1df45098265136239949f1438387060cec19c899113a617f42c949f78bc6432a35bcb050ee21a3c4b5857b14ae1d1c0c38a128aab28bc2aa8a230b7e1ada4edc3a318e5276615286930cdd275e19b898a93ab1a94a1849c78d961a1c88049b794da29942d88a60936b0f341ce839f028e4dd4a078ce3157a2ab44db861b1b6926764ab8677a2ae1acc33b89d486930d3c1a48a0e931f0bfc104493f81f624fa4c4cc7f145525c635286a704b525b616d82e70711) (q (ReplayFast.packedGroup 6 0x78418380830efe0a5c20583a108060e7c1a4c38905ca0d84144c53b19b1078632c80550106102c1fd851705a61dfc14b808907b60e741d08403005e0e7c34d84d3061602f40f08393266a0d549e4814d222a14ec25282d90911078602a869b0cb20a5c044873d073e17f431e87c504b24f2414481e113c216e44aa41e180aa34640f08f7122ae220c3cb820325f90c961cf8f871d0a4dbc75a430b8ace01541d881630bfa229447b891111ce238c89980df067a360a12bc53b04ae12920f0c1e113010b4e02a80830d6a0f6c02a80830ef2022414182d306260b741c442d380aa10341fd8031003a0a2c06180c10c2615b40ef945f0352503c6d1428381061de45af831300620074017937302061a3445c92dd10e2142c1c482910516248a12dc3a3073e1fec45886d88377037c3f5418b91b623f40c588a483570e8c1ce92fa81f3063c46340558dbe102c1fd8031003a00ac201802f123a0f6c02a81ab037603e44b5825b072225c4701837f09820aec582898712f2077404381a90662040c4c485f51e8e3e1c1698e8481f306ec07c81ab00aa24741ed82830e6e4fcc15d830b0e0e1bf462f8621002e3e1c6a58331098251c40528cd50aae3262185c1ab00aa06ec1418737123a022434380f907b600c400e804f061621c40ed8325281e49f2192c089003a00c40ed80a5273236ca185c1ab00aa06ec14187370576247404480f912b64b74185833103523c82185c0a504710aee15386d1132d0a0e48e81ab01f20c2c42c876b011201540278355050624740448859003a00c407c81ab0616102c2018055079a14ec1aa81db0a6a12a4192876b010e013c1a48b0503760f6c1fd83a1005600bc06182bb0c8e040c19881a9257a26b47c3866b1e8d0a0e00e803103b60e8c1cf83b1050619042d3850c86ab0a3c1aa4595920616fc2da8ac28a1b26d4a2c43cd923a06ac185876b1f1624740438859037603e40d5801d074200ac012802f073e0f3426984a505b20ba486f804f123a01541ed840d0806143411e863b0c8e030ca078db08a1b247404480f907b600c400e850d03b64be40d48f6b1ec233dc70f450d842e02942868de310ee412a286c39f0a1a00ec33293f11cb514366f88cf71ae90f36348893f26861b44198828f24f90d2635586612686134a185c089160a102c018801d0806317c30085f905b629140ed92f9035233e20ddc20903761dcc0c34209811224720ddc0f90356015448e8031003a2c140dd838f12da1dbc62f83b1014a08241c4830703ae256c36c41bb835601540dd896b08da20220ddcb0501860e1c1c2840300aa09fc0d5840b006200940dd853b0a6a4ca449681fc837703043b7840d04fe4fa420180550c6e03e448e840b074600bc1cf830b029e31ec17481ba86171dbc0af86ff0e0a269c570420981121cdc1d1839f05c651fc0ddc5af225d03e6484830b00aa100c1cf8b0501f21a1c3b58997106e191432682d705061f8207cc30b035601541fd801d037625ac12d926d052e03e20ddc30b0356015448e840b003a00bc39e8349010e013c0dd86930c42276c36886ff029a082406e829f81fe12a414f420988160e84201839f0a1a313426982d9112a1d220ddc349160a06ac1d181bb21ce1bfc35d41bb923a021c3b981ab0816100c10483cd06d60d940dd8f8b11d601fc49243cd84120b8c48e808700aa02243b98319005e007407e830b005600941cf89ab21be0f344c58646841324740d5805501121dcc017830b009e1cf420584030412165429d84a1234a05f21bac72306ea0d644d74595923a01540d584a9010e00bc205811d029224345c7867710f2224c35b8f3123722482104c91d010e06ac02a830b009e1dcc39e80890816100c29a802f1f1608240bf814d0da216542694209805e007407e840b0292082433886590d221fb43de88ea84130e741d08b0d091e23ac1044349923a195c4ed81ab0cc20b6c185871321ce24d42058403148a0224018801d073e07746a98d3f26de33e2185c91d07460e7c48480890bf20c2c1a4863d0b4e10421a4c30b121206ac02a896b030e096a185c91d12120224300801d006217e40ed83fb160a0f6c36f840b0056100c01786a50ed6265c2fa846d0982261c4b586d1010e03fc0d4880b066226b41698f4685d72c1462f429f914a243447c8675120106ae017830b03562474263829f0d2612ec264801d01fe0bac67687710592074c36c430b85d606ac14f82a50a26419c052830b05b60af44a4430b923a06ac263829f05d61dc467691ab0db10bae0d5891d098e0a7c25d84c900aa0074017896b05d6313407f830b24da4f6a175c96b03562474263829f00aa0c1c4bc93da853f24740d5829f121200bc264801d097603fc349803113b602240ed82c885771a4c16492f902a2225214fc1ab053e1dc43b682a5123a0224499429f83561a4c289891d099201542058031003a00ac0128403005e0e7c4b58a070aa61c5436884c7095e14fc99393db0bf202240ed82bb05924be406e82d705e2437c633855506920bac4678a0915122b0c5a8829f021a254a175c7470b7e2af215dc98512fa1d1c4ae41e7945e099c4be41ab923a022417585130992015400e802f098e12ec2578103160a06ac3ba838f0186058a0d5c1ab139e27bc34f89e683570c64017801d02060a7415d887910f6) (ReplayFast.packedGroup 6 0x22407d810d14c229b42df8964821b020c3a7891d01120e7c043805500e61d9425d84af0aa2074c0b2854101f61cf420683fb006200740868a2f156a2b7c544890d052e2d4406e846720ce18540ed804f0ae2078481942978d7e0d3c1d1839f0f6e1ee44498853189e1e9430c89a50b4e0a3c0528ac3068e1c344e1410d81f6020c2aa891d011212bc07d810d12d216fc53e410d923a021c25d829710f6424c625887921aa19f402a808300e6022407d873d089604343c8849501ba119c16085f512010b0648e8089010e015404180730eca12ec257855103a605942a7854101f610341fd8031003a419c30a81db009e2ffc0f082c113b907861ce8e210ae2392482241d381f6074c0f0818906490a5e02a808300e61cf44b1829714e10c9602a808300e61cf450b8a1b1466227451b41e1926e250c2df891883a7015404180730e7a22dc46788b31176263c45341ad888a307490940ffa3be3b7a07dc055010601cc39e83a3073a03ec3338591123a19c434a869701fe1e2426484af100d03fe01783a3073a03ec2c886950d2e007448e808702060154041807308160fec1c98ac50bfa24a41ed839101f624741ed856700aa020c039839d07260e8c2c88695010e1a5c017801d020617f4341863d08160fec5628f87064a058c01f80bd263a10a42158e4a81f701540418073074203ec48e81ad03a62c1449480ff0a9e021c4ea87830e561c9c954864683a706b448e8055010601cc07d840b07f62b1400e802f0f12132404481e103a6040c16ed0671211078620683fb0c26197a07fc1ad123a01540418073073e022407f81e1014a197c31e87c505ba3e2a0f0c91d07b6159c899839f011201540418073035a078431e85fd0f8a369c16ed45901060154a4382dd0b72257419d898083c30154041807312520ec20c5ca6d09f62b6a07fc91d010e06b407d818b095e03fc02a808300e61cf447b89c111f2243445284670f2103fe02a808300e603ec48e83db035a0e74043818b0a8200bc00e80ff08160fec562856707464b8c0f080ab2286164c7c4858b11de196447580cd28120c9a0f0cde1115236220c5c055010601cc3c181e1031509f601f931c835b01542058083035a0b3403986b5073e2474438863d0f8a022415784c7096a100c29a84cd0d720f6c07d83fb158a1cf441a827d017a149c0bf88b51f160b7418b859d073e40c47868e5b275240a218bd04d20b239dc9038f1a85bb020c02a8ac70676289a13ec5672266102c20185351b6106b648e84cd00aa020c03986b90d6a21c407d840b07f62b14206801d005e184c8d582310206058c48440fb873a0e8c86585e30d2a11742b38055010601cc39e8031003a0e841cf891d0986022425d84c10f061e2458286a7122643a431e85fd15c2075c35e8727109a06b407d848f09ee09f416e857b13e622bc504833b17110b7602a808300e61cf47de86f7111e21f414b8aa1062e28ba14bc055010601cc39e86730f261acc17f88b284fb0154a0a41ad80aa24741ed80830752430441484451f0e0cd47de8a0c810701541d1839d00620074041850d052e247404481ad0d2a432c2c882dd0bfa3fec0eb41ad8a1a0f2c0d6891d01120f6c3b3838d010611742058031003a100c25485350c8a4b5c98081dd06aa378c13e8f6086ab00c428683cb035a2474044801d0106191496b81dd08ba0f6c1c6840b0ece100c1cf84a90a6a0d547ad85af084e195c9098481007e3a321aac08308ba0f2c0d6850d123a0f6c322930125ae0e342058767080612a429a808903524c941aa80a50c7a37ca32bc3cb035a143448e838d08161d9c2018083095214d47db4645879606b42868779123a0224018801d004a00bc48687d30beb16fc46f45af879606b42868779123a020c25484c307b61cf41c6866b0a8a2a8453c88bf0adb19cc3c8450d923a143412d8083071a247402a83cb035a14343bf8363073e15b4145931b07120b5c385912e8adb10341fd83a3073a184c865453b851649f2286c4c101050f2e041805507962b6c244c4c112390f2e02a8083123a0f2c0448981091208d414b83a3073a00c41d090cb0bfa1a542c882dd091e4df41c444898106102c1c6805507f6147496b891d079602244c083a3073a11fc2df8ab90b1617f499a859087970154569438d810612ec48e434991ee229406f88e683c3134c9a7811c8107020c0f0838d0ece0d221c6c083071a07841e5829105160f3632f825a871b0d8c189876307190f2e0418363003a00ac012802f073e4b541c482d7061e25621bfc911277a23da1a4c2970c99078602a81e1061710341fd82970516184a0f0c91d0112020c96a805503c21d9c48981ad2829078604192d506c60e8c1cf912f0b560b5c1c4408380aa020c0f0877b0efa247404482d3925a44ba144c01d005e3fec08141e1923a021c02a840b07f6145c169834903c20b74041877f052e022458283db081a100c1cf8a8712da0e2457082d905ae1b741bf8391061602f414486ad0fc2191c2fe83ca8513020c3bf829708160e84201839f222a0a221e5c01d00560094017839f21be1042185c01d00560094017839f0616243486f83ca8723015420683fb003a02ac1d8830b0c290dfe20583a108060e7c0ae813f05110d26041877f052e102c00e83a1080600bc1cf8103060e0d220f0c05505a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe741d190cb005e192400e8087020609ec2c5867107260694044873d056e16e456d8a2f13ce29b446782fb16ce062406f909312861f8c237887b0dc21d943f3427b804206bc20583fb073a0e7c56285e30c8e103420183730efa1d9c31d823d20ce0dfc7e69005201e09b453d888484e7074c2f1818b13462bbc1ce85e884bb102c1fd85170512419a12bc98104ca28ca104c98504ca28da0c5c18b03a5051e0ed814683cf089c5d9414780420e740a38d5b14dd074e2cb80fb0b2a0224464418b842e00840d7840d08160fec1d1839d041207fc0e9825704ba184c92889292912079c130877d13862a849c382730b221a5434b91d90316279c0d38f4e84e710341fd82170c2600840d789291ff64cd212ec20903fe216457742578b72082211ac021035e0e7468f8d2118bd08262cb80fb004206bc39e83a3073a074c0f68b0501122164494863d130225f4a448d33010e19cc4558793060a21ec84988530412164434a869712ca255406f833d25fd08262f18217004206bc39e83a1266a4aa435e86f3067625741398ffa83db2bbc0f1c08901f5074e10b81ab81f6022432f41918d6a2b8207dc0fb004206bc0e981ed03561de43bb8190835703ec1d1839f035622c40ff874110b203ec0e98a4f004206bc4fe81d3149e06ac0ff80fb07460e7c4588741073a185c0f189d305f22644529833d0ce607b452b86bf004206bc39e86b310f6214c04286f313ee13620f6c1d301f606ac01081af0ece1d9404282c683a7074c1f0802128ed078e34b81cd11b906ae07d801d004a07b40d586fb011a438409a89ab0412244c0f14209835608242e1943715850826140897c83c70e74010839f035e03ec0d586fb0e7a102c1fd83a31cca1f1430c863d0cbe19248658ac503c506ae07d8021035e1cf41cf8961149e50dc2df8a471486399448987c51362295c30c863d06b206ac3248a5313a6313c911889883db03ec01081af0ef20b343bb8191004206bc07d87770ef20b340e9840b073a00740128403073e0f8404684b90a6a401a0f1c1e312fa25544c2898112a2455c35f887911261c7a0f1c5c320ce24320e9c39d00423e5208ec3bb1ff104364be89c304ca28ba07dca4b110e0b0407d8a4b004206bc206840b003a009401786a50d6a1ae426584b10ec21db4570892d10ca1b740468209046a07b412e836521e103ee07d8021035e095c160810d059e1ad4570811d0e52142c3c2411d87460e7c07d825708060b040868021035e0b3c35a8ae103c2169c5258209073a0074012827b046a1c9c0f184d1011a047436481d301760a1c1dd89be850f00841ce839f050e0844061945f028e2fe480441e38062009404281e284f703ec12b82c1021a00840d782cf0d6a2b840f0827b0f0a2d3413f801d004a0c8c046427b81f6095c1608021035e0b3c35a8ae103c2007401282dd230e023413d832285bb0fec16080fb04ae00840d782cf0d6a2b8439383a3074243a43b1839f021a07842d38a4b08162b1400e8025005e07b404690e1283243cc0a78b5f00420e74357815d06fe3fca167c88714950b065258021073a0e7c69183e11a4d095e3558c14821b292c0868ae1132e1a3c37d410d874200840d783a318be100c52580fb08160e7400e8025073e1964365858b10ca24b408684d1011a082411a825d04f6095a11ac917137d0826010839d073e1d2a086c085027d03ee5258209073e00841ce80fb1a4604341d1801d004a12f425f86fb011a1a5486581d315c108261cf8021073a03ec2db8d23021a06bc567868b09562b844ab900681f70e8c1cf80fb098a021410481e10b4e2d22104c10d00420e7407d8b37098a082457040fb87c203ea0e9c021035e10341fd83a3073a1bf4309860d0396164207dc01d004a02341fd810d004206bc20683a3073a349c0e9848715c203ec86585910dfa0e0a07dc39d0042349c08681d3090e2b8400e8025011a07843fa80fb156212ac2cd41e1804207840d741d383a60074012808d021a0e740108d27052e06bc11a86c90d2a1e24285830f05220e2211ac39d0042349c14b840d07f6183411a9012852f00840d7839d07421a4424786ff15c108d62f18021073a349c0d783fb0746517c11a900f26c614ec3c484ab051a03ea11ad45f09ee0b720e9c021035e0e741d084bd0aa2074c24782098d2a1bea0e9c021073a06bc59b810d090e2b840e981e18e4a21920e9c4a7097a009487087f503a616dc54441d3877e16dc561410d80420e741cf8d2514960f8469440fba9262a12041c021073a2cda010c209004101ce213920900ab475c1e2402181f60434483802100aa131c36c405580aa020c039810d106603ec1d1839f0f121e1435a813f0b56169c16f872515c104fe55893d3157d043608684890106074c09f81e1031e23ba0f0c055010601cc086877711fa04fe02a840d0816020c08682cd160a1a94039891d0d6a2b8436e8777080612d429a83fb0a2e074c752813f02fe02f40af41d380aa020c039810d0eee0b3407d873d123a133425a84c111a622fc46b88c3117622dc33e84fb059e1afc44485710de1043607d891d0112021c0e9808301f6155448e8089021a020c02a80730f06244c07d818f0cfe2a62086c91d010e022407d810d03a7233c46185bf1155043648e8055011203ec0868981046a2b6a086c91d0976) (ReplayFast.packedGroup 6 0x131c2668104804b03ec0448025027d041620683fb020a184c341887128be3e32082c147005e0074081840b07f6145c833403189220dcc04180fb004200c400e81050112130408682af051e0774084948c828f00bc00e810308160fec28b8021073a0822084c0fb01060e741cf84c1004206bc043808906e60e8c018801d021a0abc08481dd0b2e483c2d393b50c7a09940e98f9a821b020c010839d0d064cd47a086670351042607d80830982008404380890062007415781dd292216d456389e106721be2082c08301f61304266802111962794a348a6881f3009404180fb004206bc35a88710057022409f402581061a9401081af074600740158025005e0e7c49690df0b4e0b7c3928190810703ec0848147020a00840d7818b0f0212bc1cf80f907f61034086860d0976020c35487c50e4a2b8433884c90e7a20fc403418b81f2043401081af07460e7c31e85a6821303e40a38105004206bc3c489130f0503e6082818b01f6289c0848a99010e03e2084c18b1586041451382ff028e2b1c339810d0bc603ec01081af0e7a132446381090eca15442578acb0d662a0435f887b0f22214c48280dd0de60cec0f1410983162b0c0828a2705fe051c5638673021a178c01081af0e7a10341fd860d10661e04359887b10a6042441f86bd0dae1a74379410983162b0c0828a2705fe00840d7873d028e2b1c33980fb0992231c2578a810d6621ec08489e10c9e12ec5324147820a04340c58235028e289c0d582a5054e27841958a00835706ac0868021035e102c1ce840318be291469841ab8316051c01081af0ee22afa0a3c10d004206bc48787f8820b043401081af073e04143b9890f028e0a3438586d8828f00840d781050ee6051c148912e828f00840d78105021a25b4175410581f600840d781470ece26740a383fb081a043401081af0ece06ec30983630ed21a9c18580fb08160e8c1ce801d00560094017839f0b4e437c39282df15c209ec28b81ab06fe041475d8087069106ae568825c828f03ec043810d004206bc1d1839f028e169c31e892c828f06ac0a380dd021a178c0c58021035e1cf45618ac71596231c4f086730d7e1e4c43d890510a61bcc378833d09ee078e833899e83570e7c086830b031600840d7873d07460c1c0dd863d0efa169c5618ac71596231c54c86730f2621e4449855d26e224ea0a3c10d031600840d7873d07460e7c0a381bb0c7a1df42d381ab15862b1c4638a65153219cc3c9829b08e106ee18388b8828f051c0d5c10d031603ec01081af0e7a0e8c1cf84bb09521dfc31e85a715862b1c463856d1501051e086818b01f600840d7840d07f60e8c00e802f073e040c0a3860d011218f42d39218828f008407d81af0112051c3be82d2828f04340c58021035e102c1fd839d073e1dfc28b863d1d763ae43e285451531043607d8021035e102c1fd83a3073a00740158025005e0e7c0dd81470b4e437c32082e3010e06ac0f188590b26432c0818ac5021a1df412e820986920dfc75d410d873a06ec07d814703c60e4c0d283a3219606ac2c98859031602240108f9b073e06bc2d3864103a6021c30c89131cca1cf4086894d1122455c3f5887901be224c46982091159078e0d5818b037603ec0448021073a3e6c1cf8147035e0e8c2d3864103a6021c00e802f0c32244c73286a9160a1cf40f18773021a08ec93e80fd129a0a5c8ab834910f23acc4498375122908ee0dd8147004206bc1d181e3035603ec1cf8087003a00bc012802b21be0b5c2d386410e7a313406e927d053d078e0c581bb01f60224010839d1f360e7c0a381af0746169c32081d303c608ec12b88f2847704340c581bb01f60224010839d1f360e7c0a381af0746169c32081d30c32244c732873d0cf608ec44c887d0d660bfc2aa423b804206bc39e8209139226bc1a78c4e841300840d7873d04121afc38f410d831606ec07d808900420e747cd839f028e06bc1d185a70c82074c732810c83c70e7c0dd8147003a00bc012802b21be0b8c16b8021035e0e8c2d38641071106ae0dd8147003a00bc01280fb00560e7c86f818b011200841ce8f9b035e0e8c2d3864103a6078c0d5899b10a1078e010839d1f3603ec044801d042e08740d591e51e45074e07d83db00420e741cf8fc91f96109c2228827104a1e7440d85211c6e02f46dc920b1ee1051e010839d037603ec0c583db073e051c4cf828f03a63f247e58427088a209440d8521078a38dc00080bd239a36e20e9c18b1586074c0dd81e3120a00840d7876715961df454c8ac70ce6051c4cf828f01f602244ba83030e7a0e8c1ce8031003a0294043823b0d6621e4449855d12760d849b8825d219631da0f1c18b03a606ec0a3899f051e03ec0448975144e09944dd81e30c56191a0f1c18b144e00840d7878301f61324463899f051e24140528347031224ea0e9c1bb03162b0c07d808912ea21648b5414781f60224010839d1f3600c400e82170356051a0ddc1bb03c60f320ddc1d3037507b60608fc8837703ec0438089004206bc39e83a3073a1b641c990cb159e27944658a69034a06ea0e9c59304b5062e0c58021073a09cc7cd418b83a6062c2cb80fb03da02242fe9458820b03ec00e802f020a130c07e427b881a0fec34886950c1909ce2cb818b04e6074c07d8859004206bc49485e30356)) (q (ReplayFast.packedGroup 6 0x8f448f465fa35e05947b98f7b1dca223427791e91d25179605e8e25017a109c6578e2682cf109c8ee88251036209c40887bf108a15141cc813d09c2024c27f85010ba2174c2f283ad000200141e283c324521a840b390948caf043c84a464f884e111441287a71f6e324c8d78f3d1ddd192627791e68bc313b42f0834e8c8b17c45a1944c8c433bf48f58fee87bb0f7473c4617a28637ec0a88e0c8bef3a8c0a88ef48beb013c6e745f18dde314456c45e98842106c80d45c3908a024c27085cd0a021b7c32a42e785da0b9c0be8a668b6f152c29b45af812e0aa402745a7a5a218722cdc5491be90a2604a828888f317340ab91ef09162be48678217212106ce21c84e3148a107c04a838d0bc2055c23c81b28b2b11e49d245938bb2444a2c5d08510b915ee4128aa68af33cb41548f2a8adb055c24583528abb478c649446f88de3e041bd8f708aab0e043aa454d8a92417a29dc709232d14d61a78527892e44c2291c5491edd143e1fa87de8a1b153c7c0450b844e1bbc2f841bb9e46016c493888d1da606ec74045078af211ea27dce1901823cd2265c2550c65038e413882d108a1ecc3e5850501c60ce40cb43dd8a8a40941ee888d1c92481c768816520ba47ac78e44bd8a8a3d4c1ee888d1c92481c0b284bc89931cf4374838f0e2a30ea262c42707ba429a0dcc03d043206e2261ce871dae47ac7a844bd9d1e3b848f58f6a89531a8435183c0872b24bc1208394892b0ddc0cb44898032471a23dc3dd242e010498a44719ed23ce415b8e1c88df0ddc680446b8f5a4d82225c439247e1056850834e823b047472a41d1802e4d340e8440d8a02136c270834f08723842205c7b7024d024e04991ca88070f8c88643fb8832190c3618ff4852f0a5c520433597be419c5a341d1a2fe0cd200ec01d03a1018e00e8062879b007494043cb803a141a1e3c01d217507ce00e81f2823f007408f43bf803a46ea0f7c01d03dd082e00e820a8757007461843a7803a45321d1c01d0a450aa600e82a8874300748b7439f803a4d7a1cec01d14150e4600e86cc871b00748ff4383803a43321bfc01d237d0dd600e915e86e7007483e4355803a26e20e7c01d039d0d3e00e8414839300740e44033803a00ca1a4c43b12150d1e1f5910e866b005c8bd891e86630c8c0504325a57e11eca3043238f3a0eaa185c57726390c261f58cce860f158431d4305a1de48aa15bc42b056d0c0e4428573277d0bf6120920485f717342f642eb86f22f3216fc5cd19990b764988632850f08c42c3828685a704c429342cf99a60a1a166c59719990b0e2ec82c2858f15c49df9264858718f428742c197be02945a342bb968a1bac2a190b8856f246c49742818ae6080c14042af8db60c9a152c0411a8d0a8e22c92a88543152c90d429f8e56314a14dd17b22d90a5e2078a9a851f138c2a6428da3de122c0ab91c315f10a264f1848b02ae2be42fb8352850f4a0c22e842128b61852141c2b305922caa140c5f3000e0ce4138427b8cba13d2009c2a10546004a0f8c1f10e1509ce3da937684bb1c1c20e941f042e251c899840f1745096e83a8ff484af1a64543423b96ee2dec1d38b7880ff01fc0c6818915d908d604c84f320ed082634a83c683f7138444541f582ae47bc04a84e901d106e615993770371078e95383ef244d078622e92a482270f8c5c840e9803a0344025917502922cbc0c28bff0226046c89e82c301f9038e074800501c5074e09d8f2a837703440a88f2703a606ec4e88f2883a7059460d8f2a8377151402d8c231c920f6c01a8f22835f016c21787c1000a454205cc01d02a613a406891a5165e2a4c20f804b21d6147405c852b17fe44b40c241ab9aa23c8a0d4d1d506a1064618481cd2659062e55180c4828f00740fa81fb006504fe447888910fa224c35982cb0e41043600e885f0da60c82084c573287e221202ac42700aa2212082c68909064a9207dd2350e162d2207cd1071925019603281fc8107461c96f4031885e01648d78ff902da3302017ce570f1100965d892bf23ee043c012402b87ce49d2012c357198100865f58be90b6a2e1a00ec021035e03ec0418031003a19c404186a501f600840d7839d166e2b840128ab110e21bf42608ad30cfa29a2012c01d010603ec34084c114d100760418021035e009400e876f0ed628aa00ec025010603ec01081af081a102c1fd801d005e00ac08281090ef61d8c26085170506040c0a390670c2603e2084c0251466041404186a501f600840d7840b07f60e8c1ce83a1073e130426386b5096a145c50b8a1f0f0a286c22584fb21d21a8c23590051a5a34ac4f9882f15c21b1443781e10b32169c5134105810603ec01081af08160fec1ce8403098e1de43af8a1f1466130425a8517142e14d427d90188057020c26680fa804b03ec01282fb05fa022404180fb099a22aa012c02506e600840d780830ed604143ab80fb125a00aa082c0830d0e0aec3528021035e21c437e82350c0e18841984025810603ec01081af004a00c6263875f010603ec25a840b080614d4010839d1f31009601282a501061a943468ae101f600840d784c7096a255c0f08021073a40841d1839f0b4e00841ce8abf0b3a401a012c3730062009407d80890219009604180fb004a022414784b5021225a2012c373010603ec01286890982) (ReplayFast.packedGroup 6 0x47744138845056d0a360d880ab1ee506c605581b1051a3b4c15c80bd1c190ae644288251036209c4b3918f23ee14847798ef5047a165c778821d05be4202146c885104e2114117c2b908160e642138885104e024c2e688251036463c8fb85211f3a08f41668f98836308bc055828d05b63b4c0218421110a209c3e687b3040606c477342cf817a38342a28017110a209c4228095231e3bd46708ef10bb20b3a16dc885104e211415cc545056f492427f428d878222120d8c03d04320acc0d88219056641b2117c28d02cf000c11741579442161c22e85030ca902ae0ab80ab0195055e446815702ce0a220abc00302ae223415b80bd1c1205748a142b7911a0a3600192071cfd055e1468003084e055c01f82b7051a109c98e8577017a387215bc28d084e4dbc76e855d24c90a36001842723ba223441388111aba39f490380bd1bf1074e213939703a50a260018e7e845f02f46fd41d380063a720abcd3d1d1502fe3f985d680070f8406180bf000604ec7bd40bf8006315c05f412b8b9a0e3205fc0bf000604ac0e980bd02ae38a20e9c427088a20ac3c789ff104e1f3400180bf025647bc10b80dd017a38a457c8567057238520d9c0bd1c6504ae05f8003012a109c02d812b240a11141208827104a259c3d38c931dd23bc477a847916e9055e4f18087051904ae095800302763efa05fc12b000602fc0ab841f012a06cc27481f501a22a4c1df91a50a5614720d9c003025602fc0d9813b1c6106ce001841f002e04ac04a82b703662a9c413882512ce1e9c6498ce11dea3bc41c684390bc2138c2e685948367000c7798fc31f7e05a48e481b28257117c095800302ae012c11780171ee6055c8a189e309162be4144808702020b6c996412b817a000c0e9800308be005c0958e29196a0a22095c00302ae450c101845f0172005c8f78217084e016c8c78cdf047a04ac2b68289249a345a095cf8302563ba2232c05b176a3cec1548f3e88bf000c9b781d382ae450c0e9400387c2000a206c0c11c5101ce2a286448007000c03991b708150be62b982b984064a6c00385cb04e219e417c82b907022942205c0bd1c510f760448ba687833c8c1b4c82b13fe080c9608f8280e701cc32742ff93fe4b02095d2c10fb6324a039c00300e60bfc02d8bb5078222145d892bf23ee015441381650922165c422896702560da42a292070c8a3e2c1ee81511dcd0f764348ee686d308f400b92071dd24d9c0a880d118362dfc0978bc9204234c4202840f05de0da431d43c180b6308c903816507810bfe0398003018646dc17f43c18782054477943c19de621a47df42ff80b62ed406e8f9b110a2ec495f91f700aa209c4158165021e0d5c351823d0b2e167c42289670f9a27fc3c78545240e130c2b985f105fe0eb610e8f7285ff15cc2f985ed0b9a0bfc7e98ccd1f9d0bfe1018271000e172c17f829d253104f62ec863f228e4b6c21c8f0680e7016c5da84210006109c061854523ba1a046119207105620940b289ff10961e9c40d8ff90a4208f42cb80731ee218842ec813d08720b0c31d846f1f021c5c964413da1923f3a074c3a71ef501ce02d8bb504064b047c58f8f08420e9c7734003800601cc0278e2f0006193a039c00300e6032e05e8e2e80e71084061800326de01cc8a181510157109c93288250f4e324c7774073815a109c2388f6524ca0e9c41290851db9000e06180730bca109c001807323ba20b43e588251036209c3df88450a8a013c1cc8e3f198a331c05581511c263e34270809309fe12540658e710a021b04232845f1cea05943758e7b0a9e03a473c85d5227103a6412881b0c321cac29c84910782166440240ab80e6000c0278e3f198e331421391dd105a1f2c41388450a8a02ac1fe8f8d1c7e39c40b291e91c2613842808e750dd639ec54d854f0c8e2d4a055c42723ba20b43e5882b13fe151402580dd01563e3410b83771ce24a6c1368197021608041038ad5081501ce061805b176a000c213854523ba308c9038073104e20940b2859712ce1e9c7fc823d01d20ff41ff91e91de2333477a40e9874a197c02d8bb5009e0e9421380e907ba32bc7c740e9884e03a40a88ef3195e3b9a074cff9047a012c055821701d204f42e6840f216247a4779413d8c76333449893671de103a604a8405087203a47784003884e030c8ee88270f7e20446ae86810d1202f48a18151027a2094422881b0a8a03741cc80030c2e138404985c309fe14043608567075a00040028bb500aa0f0c9148ccb0cad000e21391dd104e1efc09e8231105a1f2c412881b102221142a28421012a0e642ec840d0dbe494432a846f0ace065c0ca83ad0752042c000800309f201541e191e10d4216643609094827b04f46564689884e477441388111aba1a04341c0bd1c291a0621391dd104a206c3d3882b1096151406e92071ff218e4290823d0b2e1a0c8a181510bee3bc477385d908720b0c31d86811ded1a0e21391dd104a206c29085970f4e3fe411e92071056212c2a284211e5e1764795843905860e9c31d8ee31daa1a0638b94668cff477441287a71846481402c816d10e609143ec883c8cfb4f1c8de429f88720a7a32bc5990cad17562ea90948cf70b0c38785e188721782276c4ed069d19de21d89bc84c30984601467582c60e3c338c46f1669199e49893308cc3))) (q (q (ReplayFast.packedGroup 6 0x209c4b381b11f763edc11093af199a16d417d403d81860f84071803d0006109c0498137016202f48ee866b104a206c05986171c1102ce00192b51d42450c21081370bee0e9c74f40b18126038c058842723ba20943d3840b084e02b402d8f9b0166108409283ba81c702c4001842707c22214413884512ce055c335811d01c5055e2138f73195e3e0a08ec545195e17c42b88ea68163030c0db83e1007a024c0588347036502c61f084270a8a110c41287a7104e2114001805b0162059408e8587144208c488782870112103c2ee8d4d03b2053c34c80cd05aa0b1208ec3e1084e1514221882510364ad47e183e1084e15142218825103614842cb87a700b602cc11e92b5002e106c04a8fbf02ae345408e41b781862214413884512ce01cc0d880bd110a209c422896700e6389a0d8c41b110a209440d87a707c2005c2f18095084e016c0598521256a3e2c11e85971f1e33fc117411d8bc206c2071c0031d2900f61f080e3007a032a071c0c301c6109c08e91dd104e20446ae8f73104e20446ae8368823b000c21391dd104e20447919109056d038e06180e3007a02f421391dd104e21142a28003023a3dc46fe82b324560fac241845d05921234609850d1c79047621391dd105627fc10192c11c4d0426282833d01cd03962b98545110a20ac3c789ff104e1f344b38289043a080c84683032102042413880070b962acc37686e50ba21a841be829d08c2431435940e38d0600f6072803d01c6047406180ad036e4dbc7e6918f203906de2388f4e823b039401e80e3023a04ac9b785e920360e9c80c411d81ca00f4071812b1ece3d9421083a681c7030c21391dd104a1e9c413881100b62ed4056800301c606dc6ae811c836f3d544468e9081c7109c8ee88271022016c5da812b01c635740db8421024b0e9c7cc40e3884e477441388110256000c25e8421074e05b48848f50807b030c01e812501c6016c5da8feb110a080c41589ff25824002092c12b01ca00f420d8fb901d30e9c7db40e3807a106c072812b1ece3d941d38f69231e030c79c403d81ca04ac21391dd104a206c29085970d42167c061882b037627fc02d8bb50006038c75180e91ee2492401e40e980b62ed410192c11f1d038e41588250f4e3fe40dd823d13fe106c16780e9060900f6412809100b60e6401e80130f4e1514071812500610c167f6830919990b3e20d820325823e341d38f8a8377016c5da8f2f08363cb41d38f2a82db3a4474783a71d19039602d8003084e22145d88bb5104e209490292bf00aa05b40b589670f661f3411e85970b3e0b3c0dd83ad098a407480c8ebb060a097c07243ad9d164e5c7a741bb8186016c02a8597240a08f4442882712ce2ed40dd85071f323e74182c5e3199a17341d69080859f016c02a859f257e221441387cd0f662ec40b5816d240a20945da85e30256000c20d82cf060a117c1e08f6888bf097c0728e9c87832fd47b2430584be016c02a859f110a209c3e687b312ce21145d8816b02da4afc9028825176a000c0398f2101ca3a52167c41b00b62ed41678fbb00b601542cf8885104e1f343d98967176205ac0b692bf240a20945da812b00063ca4182821d01ca3ab2182d0810b9a0dcc7db42cf883622144138967108a016c5da812b00e615147b883051e5e08742b982ce860b3e2c1b98f2124b6173484042cfa4922aca15ccf3f060a3f4a0dbc885104e20447968d5d1f3504ae061812a81cb1a8c3d3805b01220e6401e85730026091401887d7024a0ac4102883b036e004443980e4825704ac77282cf24420ae41468003084e03046fd93971aa238a2167c12b057248842f1828d1aa238941cb8f728573030c1468d5102560ae47e8845f03d50ae600b812b051a107c04a82cf046202f415c8465078238da232c427007e117c65b8e3d055214ec72093112426159c22e91232526149a22fcc930f4e15ea15cc12b051a000c04a8dfd00b62ed415c42cf82560b3c7b943c199261eac7e7881d055218e47e942cf82560a3404a82cf05be3c7c182d3251efd0be670b93251c810b7e04a80bd055238f2167cc9308ca2c843d442b99d620aa475741eb83d638fa095c12b1aa20a32144c427088a20ac3c789ff104e1f3410e82f88257109c15c812b272e3ba421393972442102a095c4270572111441287a7104e259c14682890006324c167841f012a088409580bd1c0104ae2f1804f279a42c4703812b1c150b3e05e8dfe85730ae477980bd059e38348c78ef4859f0a3404a82a91de10ae61468d5124420ae416680bd059d0b6e2ec942f07550b3e719828d009a02541188e29077a097c213803f263a484c2b3845d059e448ca32840f23b211bc1c7864b186e167471a42cf855238c2166c0bd1c2a4dbc71442b9a442059a15bce8126de3a5a146c0931dde024c05e92211c5d02ae41292868127030c0558093056e3b92117c5e1199a06c62ef83048127024c0d88545110a209440d87a71056212c77980bd1c1a016c8c78c231ff214849338ef502ca3bc411e8597092210e4666840f0a7e1c5c3958ef70dce15520d8c093110a209c42280ab045d055e7e18ccd1f7d024e0d880ab0462024c1678ee8812706c444288270156109c1cc8093240e102a049c4e1108a024c2e68156836306c41468ee4856f109c15b8f72851b109c14682b78a8a) (ReplayFast.packedGroup 6 0x7a62a28da71ce20ddc0b28197123e042c6d98c91191a08f4128834704da09bc6d482170402081c33581e11afe1edc0e8897b10620d6c0af946720e636da0f0c195032e042c09341d3800636c20ddc41d0c7a164a0dbc003084e11144138811221236a20d9c3971b5106c600c9268834f1774276410f807e362a073c6e70ea616c428785ea8063051c86f4009801200c40018d988013043c00480e7036e069c0d884f700be15f402483eb21f61064864863f00b6005c1f091f700aa08f42cb8633066a1a9c10b90ef0d9633d20d8c0e7015a000c06241a781ce016c5da8031027f000c6da40e7821e13dc004801700620f84001842701ce04fc1d284190092069c0608c87220635d48648be3074e056c47841a7809210641f590fb08ba15142218827108a03148c483aa827f043c0188003027e03046b7857708f504fe073810f001200c41f08003084e15148ee81b1105637346dc89ff040604fc6e9863d0a9e0f7462240e7836e01240878009002e00c41f08003077a0fac02f90fb0ace1f1423a81a70b3a47ec073882b01820fec3c78d7b0a8606ca0d3cd79194e37cc04b834881cf002402483eb21f6117402f85670832432401883e1000616745da91fb18aa00040058827105617f43d9878f17ba4f0c0d3820301ce36020dbc03100064dbc6d441b387d60f842ce8bb52786310c02b81ff097e4b7a0d8d2791ab905b66a88da8827f42749b2410f8062000c4428827102235746d48d511b5d017e20c8e728013002402f40e9887214fc207863a81cb000c6d9405f800600c46d94025877a18642ce864718aa39a45cf4009801204fc074805b07c248140728573110a209c02f8825103614842cf8bb106ae09143eb883b10fa4afc08786a3012220ac3c787cd108a109c1cc85450cfe124c32984dd004a0fdc27e82050dce179c2e59157000d017e4428825103620ac435882712ce0f84213859d256a173c5da93f7289e10b430e805f0dca0d64390886d048504fe00480e50062000c6d240e587c20392074c031000603046b540098062000c0048ded26de05b2004c0e90062000c2628009027e36bc2b98885104a206c415878f098a097c01883e1000606c48fb92bf1762148411e86a3021e05941ab859f048a1f5c41d84930ca6009410285cb0d6235446e682971ba506c66a880c11add04fe0d88dee80132214415878f10d6209c4b388250ae60f84213859d0b9e2ed48bc93f70b8a187400482270ce61b1c39f813f0de906c66a88dd081d300c400181b101d236fc6a88db8836300c4001936f036205b46f641b184060f844428573043a0c0c413882b12ce1f344ff878f050217b400382710b96174c33c82f30e9a4ba20b6cd511b9d059e2cb82dd029d055e0b68e7c806306cc0ab81b1006204941f0842707d601240b38217037610648b290fb08ba06dc67a86df0e5d06ee0188f2d15ce059e0b381b2836f3a4401b91f4836700c40ab8d511e5106c60ab81b1110a209c3ce89df07d600c467891651d0106c60b381570662000c6a8851a82cf109c4b941578cca00c4791408f8aa2305a018c42707c2055c092803102ce06c404783e1045200e4001842723ea03041f580491cde459487d8e050906058c1418e4682cf109c1f08157024a00c40b381b1811e109c1f08157045200e409281b1002e435c8fa8d1d1fd23fac1f5804917c63f9a0d8c08f0362109c1f08039000647d428d41b1884e0f840ab8039013e25fc3cf90c11aba15147e64157807233f2047cd51011d04ae1b78cee811f06c4095825f024a00c61f0805b007208a40478427073222148fb92bf00aa20940f486a30b321e9c009803100b20b2c0ab41b18256059e01c83e1084e0c2c2064157848a1f5c3ea883b0926194422687f10fdd04ae6a8812b043619947b9412b8072473a092c3e123f62ed4413800127ad0476377944d0126323a074c003098a370a05fc007036a0ac40cd819d017d038e37e87808197151499b40b38bb22e2a058d2a71d1d024e2b381e0807b088c9a8400381860f8401e8003084e04ac0aa80b10196038c02180bd1bfa39040498e37016607ac8a182f8816747ec2e780b281c7032c058803d0006109c05e8dfd012638dc9cb82df03d5032e058803d02560554274841f084e024c0719143017a059c0748e531f1a48e41bb845d0196154428c40e98162024c05e8167084e4e5c71440e381260b34058c03d0256055402d80b12286047407480e3176a0ae208ec03d02560554058914301d2038c8c78f2f26de3e72074c0e3016204ac01e841f074e05548a185e3007a02547cc936f0af1038e058812b007a0554274847d06a502c60588f7d0162463c7e1803d0256055420f80b11a2a3e341bb80951f7e0e342ef82f501970e3c3268b38816300f4095815509d22ec40b2814b12624afc2488003084e02c474f93971aa23e62059c827007e484c4b389f08163152c29c40939aa200f6061803d01960f8401e805b012602c45da8fea8163463c7dd409387c20a340498421007a03a2049c3e1012600f47dc40938186024c01e81d28127024c01e80ca81272214412881b007a178c1468f9700b62ec490292bf256a14840b2823d0922165c0498feb1ee23f9c2778ccd087214fc39586231f0211bc2644093910a209440d85210b2e00f42f1805b240a08f495a882b13fe)) (q (ReplayFast.packedGroup 6 0x3b6c06487c11d12031c14142898746154a143c6d50d4e4aa42c284eb08a21154190855305aa20dc43f84ce8507011403b8087069600ca140c0990e2109f604c80d1006509ee6818634848b046c42f4243872209ec387422f8c7a025411881d3179a10e42a94229813246541a7422793fe4d920f7c0b7006218d20d9c63d030e06ca034c1a100a2025c03493df03ba07bc07680f10cf9081e028810328c619f2102c801087a48fc028809700d208140e182bd003a07bc07680d3019e03c433e866f22fe168c869420583ba07a42b08bbe83d73fec1c4831303d307742b0827483c3076415e838917a1074e5ea8bcb0dc617fc1c88a07011207620e8c563006606de22c80da836711bc5e5416797c216c45ee4125818204920a9c2191e4d04fe0018dac821b10f404b862b021a0dbc0c5413d87560f346204125800638b208ec09519a6017a08dc2e30e162362055c4210bb2450c31e92510dfa48fc30892a909e2057202ec00326d238b202ac5dd0d75000e055800300b9003624292a48007016c001800d084e0f845d891a7257e47dc02a9257092208f42cb822b02ca05a47c58f8f036e3b9a073d20b0f3a209c3d090a9045615148ee83db0239017602e80c10006003421383e127ea495a055c003001a109c1f0944724ae08ac74a405d80ba3dc4001800d0646482a02ec003084e00341f0822324ad002686991868007000c092800c8007005c02e80091f86000c6a880aa80070f8402e801700123ee4073805d002e0024060800d0006109c8fa91dd0002209c412879d0f4e206c05083c50786165c2488e331ff246bc0d7823d02ca3e345e181b71f7d039e1f0801700ba002400692891d4102ae02e800d0182005c0048ca31f3500260048347018202ac08d80e70019046e00686651ca9039e64d8f9c81570024060800d0156107487c8567023604f464d8f9901ce138c21c82e718c104f600480ab0c7e107487c856702362f14380800d1936002409e81531d7904f6a23800c8237030400683e1226638a2055c00d0236326c09f863f0bb20f8409e901908720b0c96d80ab203d04f600681af00b618fc00485d91332308c41281650f4e206c09e92db1ff214840688405047a059a09fc11b001a326c31f85d9027e3aec1f089df0f3644a480c413f8c7e17641f08545001a326c213899912ee20948948ebc8237030471780c1001a50b4714405d80ba046c7be805d02363e34006821f0661046e1a3800881d3087c92b40e78bb210741b980e681cb39c41bb81650cc209a202ec3e100ba3dcc1f09241104e1e7400680a1043e3e0a02ec00d26324902006c0e5234e00346a8805d03a50396072813e80bb00342a5805d00060f8400684e301ca109c442882b104a21ac40d80e91ade35e463a929c81d3178c213843b01d2013c6e840e98b3a173c2d3913880bb000c1f080e5001a13dc00b842701d235dc6b78d79261e2ed4412805d103644e408d8001263a484c2ba916882374c3c415884b083a3204642803f24724c7422e846908c615ac949918b1af61b7c43985491ada20e41bd82490e321d52074c54b09c6025c2fa843b083a14ec522834f2262125c239929281cb046c07480e5001a000c21381b31be22ec40b281691b9a36549cb8a931b1506ce07483e108720034271854b259503a60018d6b0182000c6b580e90237354400640e9800606cc072c3e101d2003420e80170012000c21380e50c7e43e45e285850afe1c040a98ca502362a2c95483251b15054e2bf85d908720aa491f80271851046e2b3858704fa3732074c00d083a005c0048003084e0f84072863f228e08b487c8bc516e6159c2c2857f0e02411c6438d6f1af64aa454592870a92209c412933b1022206c000803f07520f0c6b3845d28c1039e2ec841d013213a40a98a9301a20d3c1d58b2f030a046c9a0801d0742469499740e5800600346d8841d09c60eac062400d81ca003402d8003176a36d2072c0031b5e00341f0842723ba209440d926709221e9c7fc823d0a4220ac425882712ce211402d8c230a8a000c0728db10b2e059407487170e5636cc0738db681cb000c6d7800d00b60f840018427240e4774611882502ca1e9c40d8ff924ce148411e84910b2e03946d88d8f036f199c074415b89de4712072c00907c2000c6bf8347036d00962ec863d0c6100360018d6b000636bc06080031b4a0f8421391dd105621ac4138967108a15140e9843b01820184001800d03a2013c32380e520c200946d483eb168e056c0ba80bb047a10b46da40258182191c02783e1084e477441388450a8a018404b8009000604c46e283eb090a4b7c9528c4503fe073c2a7802501a237dca288d9683a30f8421391dd105a1f2c41589ff0a8a10ec030800900060d1c0e88e7106ee059405d823d04de081c0f483e1084e477441687cb0a8a065c08588251036209c422800303c21edc86a820525ee21cc0f5420589ba124c0f5d1391b6907a63358da883a3000c6d3400d884e0f848ee8825103612a441687cb1056212c4ff8827108a151406081d30012000c0f485e3009e32346d483eb03a207ac6db87df09be00320f5c54f20e6056c5a0400d8952259c1fa84dd040207ac2cc8569078a00341cd42018dda15bc2f541eb8c32092444b86750e7a153c395871d189107461f5806121c228a41068c9103a1) (q (ReplayFast.packedGroup 6 0x41c11685d900ba10745b98bc51bd20ca41c68de2820f000c0a980ed228e017420e90f90ace46847ca40ed80ba03b404c85d9083a06ca076c05d00063e1c0768d931db6089401c81530c7e176404f879b020e0304707410790361e9c217805b024a46bc7fc843909c6059411e86350b2e0f2424885b681db01740018107023a36b42ec841d071a025c0a9863f00062c141de935d01da000c0ce879b210a06d20ced259013e00e47a6411d8bb21074083838d09c610e40018f8702a618fc6d6935d02b2067447088e504ee0a2c8e088ed0fd20cac4744107800636b40a98003023a000c0838f6083670e340d9415382a601720cec41d05921a64384851e82a710740a980030bb206cc1c680951b59054e0a9805d000635447ca41538136054c062419b883a0eac27381bb0c7a15fc2c2904682a7017400185af1f5d04fe2f0844a820f00e48a8405d80ba07aa076c41914be176421c923f18a61cc4923919080bb01748b38106815f000c74d405d820e02bc02e813f03a6451c31f8b0500b610bc001815301da00e404e879b0f4e3fe411e80490832176400183bd035e0494674843901664b6c31a8f1907b63fd45f181f1003d054e0838419074e06ca09fc153027d03b60768e8882a7000c0618dac820f041c09f805d00063e5431f85d900060f7c8a491330f36159c2bb92db07f210e487c8f60824b000c6498f14820f04fc02e80030186372c1ef863f1f0e378c2ec8125113e000c21c82c3020e37a438b854728cd049600192db0872378a02ec125000602bc02e8eab22ce067202ec19d083202bc0018e3b0756136c02e83bd0336151c7c0863d02a5074e0018f7683370124913845d0335067602e813f033a03040dac0031c9e47cc70d419d845a18fc02e85d900060ef406082111c9e0f7c899856721fe183c97885610c6205164e38274827f000c0578f76823b030471640bf87be155a057c0031f5a02bc05f80031a1a342408e81b281db032476d40bf81da04fc0a280af0c3202fa0cdc3eb21f502fe20c805b085e02442f180030732074c6838d0d1a163424793804907d6017c8648203007244fc87d85670afa3a6c3d1879b0f3e11740da90ef0fa21e9c3da80110d7a42247fc80e1047e042c00382b1056a06d40ce819b017e1e2c3f784dd049105161a380af81da02bc09f80031f0e087c050879b10363e541ef90a30a4216d485e40af80060784057814501da17640018f9500063c9c9ca880f25b610e47d74145815e05120f5c0031f59051600181e1046210842ec86110b0a480c04a80ed0cf606ca057c0ed04be000c0f080ae81db0514076800303c30f7c7ca415380920fac02f90fb08ea054a076c0ed028b051400183bd00920fac02f90fb08ea38b40a9c4190bb210f41d58aeb247e314c36a91b1232a13d2076c00300ba03b47ca91371e4d03b61a380031f5a000c716800300ba054c1418f95028a176403080471002025c02e8003248644cc22e85671f0e07ac098825f217a0ddc0ff926b057a0e240f08b3901da00720f5c0031f0e026c12f83bd02c642f41bb8b3903fe07aa141c05d00063ed421e854700c2054c05087a30f4227fc3e48227870209b48b8819482a7087c7c34145828a017400183df050638b41ed863d0006054c0e9843d0bb2025c89284db22ca18f4582804921f611741138d4f17c6410a113c227040644fc3d189ff26ca3ed2113cf63044e3a220a9c3df0006405c7a6821b0406054c89f4283828a0f6c001910f1f29089e2a39226828b051402e809b04be03141a3800303a6106421e805f0bfa43241f58b05044e343420b422781364f2a0e9c21b1e4d0516143863d00ba000c11382891c5a18f404d825f000610f403083ab0506074c10b86011f0e0e3c23780a10f4627fc1368271047a16fc05d814502822ccc59d89871651074e21e80970c7a097c2ec80030c2a1b7c7c3838f08de087c0e94227844e3c9a144c60308020a1c31e805d0136097c00183bd050638b40308f87071e11bc10f8bcb162602240b18383170615842da8bce850f159c02e8003050744cc7ca4227843644dc89f8203202e054e11387a281df18ac2988c94815f06cc05780ef0c7a108404a85d9000610e41d385e102a608f431d85970a42207c77687b11925054e0018f8700b610bc7fc87af0f5627fc40e852102a6085c118826d050e337a0a9c4210c2a0e3c387846f0d0e09bc2dc85b5186902be0d984210bfa029c31e86e3160a02542ec800308720e9c2f0834f09d602bc954815d1f0e0e3c237832702a62f2c5de80ed050502be6748d4f1abe49342a38381047a02ba077c0ef03650a1e1bc82031ec506ce0018fae81df025421083550a5e17641d1863d0c4a1b54001842f00b603bc0d9828705124ce489380a50ce10a2688584d1099e04d44664287812a10841aa852f0bb20e8c36a863d000602240438287224e02942378b0104063c9a143c4210bb2185488589c709a506ce3538b05084202541188655275a281c0ec8289011223d4042895f09b2113c6b140ef812a10841aa86d50c7a2c1402185fd0dc6029c14380ef0e720c8425b82d5265a3e1c0a98bbc81df176431e8289160a0d5414385fd0daa0e9c39984eb0a5e03bc7c38153036503be3718077010e0a3407784d325ea261c3de85db1f0d03be34a8591091e03bc566428d9ebe) (ReplayFast.packedGroup 6 0x10d42d286270535049630888bd26ad03fe025815112dd01f688e9140804b0514012407b80f64f9402e8fa100f701f405e807b00fa025c07f812507c605d41548199229206cc3ce85232115066604b82a91b4105d603d80ff00fa04941f18137016605b68d18f64826f468c6d041258356005c04b81251e9e05b47b24125812e468c09285451ea210644fd845d090a078c7464125802e366c0b68da081ff017403d8f2481672edc8a4407b80fa02f40598125016601f403d80ff026e44fc3d189ff043601841f48a730946126c03881112346030421e8097145a080c11e936514d6060416a836f042a47040d193070c7a036c8118049006504de03d807d0166030421e80970bb20fa48d18fcf083227ec8928d5122ca117426d8fe71d5e151491340b380f6468c0ba807d00f602cc09b417580f6468c03e80ff00f605d46f58d511b9905d627b8061018210f404b85d91b52106402489fb07ce28d4892802b00e2114427a84ad22ca320c25384a3072245cc10a830f03d505b602481d0816701042bb83e3040621542cb83e915f501ee059807b024b52148a440b380f601f402e8dd90b5e04946eb407b80fa05b402e80c11b56025c01c807b227e1e8c4ff821b00c24e0400b843d012e01742ec8a2d04064d9411e891f1f8e02cc0bc900d03a6017a03dc2a9002e3f2468d8fd700922f8c6698545013a0f6c03d8a1d08ba27a20b6c05d1f49056e6a88fd682af35446eb40ff80fa017407f8157234603040f080410806206450e809f1b55055e07f807d01da01041f184031032430450e882902ae44dc4e68dea82af027409bc0c11b8103fe03e80c100ba03fc0ba891f047a468c2ec8373083237245168fc881ff01f421e85d9026e03fc7cc413780ba005c21e85d9026e3764516823d1f8e105c8034137802e030421e8fc91a36105a03ec15b234601f47d740ff8132019c20c944b02da449203ec07d012a030c0cc80ff026e0aa471e8e1f0082100c101881705fe3e2a09bc15b033203fc8d18e1f1cda04962a28d3881ff056c09292e700fa0254154817f0856066406183e31a7a499441287a701fe000498e92130ace11740dd846f071e04dc0b48ede826f0fa411d41258332056c09291a307c610ac69e8f65240e3b7a092c42b033201f421083a71a7a3d940cc842b00fa030c0ad85d9084202546b984db074e0a54932882d0f9634f409b83e3086a019c2f186190a8a19ac7c581571ce2054413e812502ca23fc8c68f6f1262009214acfe707c619ac4cc8827108a204497b939508ba0b4c741422587d21f1a0ccc15b00fa02541128199055235447284199802e06648d18e50844b01f411280951aa20aa47cc422582b601f400b8199044a468c78393a9203108960ad807d002e0664215842101860e9c7c590191ea23f3c10192c114f64aea0ccc5d9084202546b98043086a05b40cc81d1886a0f9c1e88be28333176421080951ae6010c21a806707ce29cc0388035094607420b6d2e107ce0f448ca407d833201f40b6822507c6452489981b30f3a15dc41392871c45089603e815b234635d20b6c15b234601f41128e5080fb056c8d1829502da056c0cc92e707c610ac1418edf02d201f40d9852324c50a569c5815a82db056c8d1815b086a06640b68225052a0f6c3e385a10562510405042b1886a0f4421592e7083a005c3cd879d0f4e421c4139449056205a48ef902300161c1c9b1813902b2136ca1542b1a5ce3c1a14acf51284a00e404e42259aa206620b6c16d0333056c8d1822503320a5401d91490f3e43042018e1e852b06646ba422582b6468c0cc82251c5106660ad91a303320a546f583e31f16466c7b2429583324c2c14a427d808a09f214ac3e31332209c40893951b4106660ad91a303324064112c15b07d210d41e88071002e106420b82950052158a0ccc01702b610d4033854503320fa453983d11ea210644fd91a9082e129c0b1817f1a5e3b7a0ccc15b05623e2c11281991f310ac62a2801702b610d403383e914e637341f483d1083227ec8d48417094e058c0bf8d2f1b29066603383e914e610644fd92e1052a12b42b38199213645ca14ac06707d229cc24d84a3086a0f4400b8419009227ec8d48417095a036c8b98033018a0a5400b84350bb248fc388841904524b8214ec54920790a5e69d93a919cd056e02e815b1f4109ce6a88fa282b70174792805d1c5601740ad842b04e634f47c9428d8a8a42fc781427387d6017c8b28d510ace3dd47c28fa31d320b4421587d110564aea0adc05d1f420174715805d1e4a056c21580c300ba36ac7c28eeb24c205a43cd807d0f4e51249258fa5051a3eaa0adc05d018636ac7c2803924c21e7c3ce90c1104e100c0ad8f9307b6012402f916521f6159c74c845d00d5056e04c899902b63544139415b813240c40ad900483c307846d5428d847a02ca145c03b08560f8c143931326390a261f18982850f00ec1f193f085070f8c215803b061509de4ff90fc84e70aa4803423f8e1618ca0f5c02f086a17646fa85ad03a235ca0f0c21b1ee9074e20c85d90452334c0c041b580920fac23a90fa836706ec5b98567042e428a0cec5d9087212641a741539a92035c019406b8566498403582730f3d049637590b90a86110208ec60b020f0e4450340ed883a13a41d5405d82a6030c001815301da))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc20e8067028222846b984e709ca4aa40dd8615055e085c32a8a8b22220fa435d8a73003a07fc0e3869b09623e2c15c81c91f0207346f4846f0389073685e859a839315242378de3038b3ddc7ca82712166496200ec5d900361074306843507d21f1c313861500f61954033804725ce4844870801d0d3506fe00d841d00f610d42ec863f21f248fc03d8585083a159421a85d9178a2c1438088a115164aa435d8027224101f603e854916b106ae72881691e0d067621a806702820fa4038914a833330b45f68267174d062e16a82d7008e019c5088401086a05041f481d2830f13ac61f417f886a01c41e8806e82e72d4c5b28751167104962a18fb6815731bc6368743185901be03791ad05dd01f65318fb4803701ec2b284350bb2006c04a8421228608c48a0806705c2050403e83a7033a13ac2f0815d024a4aa43378655057e1a44066808513d901f600d807b05c2450c2108095228201341188565086a176403e80ab02ba154c0df84f30b0a049432a80cd0d221a1c0a4c08511a901f603d80bd05c2108404a9141046210d407f82af02fe052403e920324a205cc0c383e9086a019c0a087c700e228a4313837122b2074203ec43500ce05048a0839100fa4aa40e281c908aa021c53941498462108404a85d90caa066430841298c56062a071c2b5184d03565e58bc106562f1a00dc1ab003605240f1407d886a019c0a0804720d600cc1519140803704a4033807b008e006c03e81cd27f6035206cc0d918ba1c94071407d825201ec023801b0b0a06ac2b281e30bf606fc0b0807c83c710d4033814100f6006c0d585d9018a025c1cf816f07d201c40e9d18703a310d40338141008e023453981c1023e4daa094c12903560524094843500f606ac2ec940b0712084c9834129825201ec00d81cd260d072602381e2825301ec09480670036057c13e81c1260d04a600d81ab025201f603d85650b0a10d403381410bf62c1403e85fd018a0eac09e82af03472c447c54129803606ac03d81a3255a20c409482a7002e070e5888f86825301ec094843500ce05042ec82ef02de03120dfc43500ce050404c906b00f9068e03d81cb260d052631e838e828b00649c8407d813201f2083cb1d16361d1458b40cd8c0217fc08381d88037033400d8067010e29cc25c808502c614f2066c5d9019a068c2ff860100f60524023801b042631340ef80291ae6022421a87c70c7a2c140d581bf0486051406241bf834610d403d81490426019c04487c70c4e05041068b0503564f9c06241a3829206ac0628067011229cc21a87c700f6084c2ec839f02de487a066c01b02c603320c5cc2504c6301a07acb6f0065007603d81c3018a062c04b83c700390336066863d03560e3c00d81a316be033431e84350356052495780890f8e189c31280f517f607240df8f7106762da43a38b6c83932cfc59e873f167506fe1318b230e9a2c9207acf9101ea2c6458d85bd03a106de2a18deb1cda0a1c80c41a380f6033431e8b05035610d41c780c50346052410980890f8e189c31281450316154c4a781831f0e3e442a48b5683470314582843500ce050403d8149042602241068a8f245a1f1a0a4c07b008e019c06a40cd8c1e019c03d8047003606ac0b180c502921764066816f886a08ec9c6414b92624bac63e4149838e03561f4808c819b01ec307804700ce183450883fd080210d40a08565019a0fa4033852924ea2dbc0e440cd829624c406686370c62196405b81490362035483d414b829605340b7936b036103c60788b56803b025c301801d036e0eaa0c1cb33164e2cb41978b2882e710d4312822481eb4bcc6db40f18d9e48345b4405182e633ba00dc0f500f6060c31e801b03560afc0289307037e019c0628085012e4e3c019855301e2506a07ac43500ce050400d807b057a2c140d580f5086a03140c5809722fe033c0e941418d564d2a07ac07b057a2c14983820d0112068a00dc1ab00360ac400d81ab01ea057c0b980c481eb006c0d58183260e01ec028863d06ce0e3c0628085271e48f42a9802d03be18047c58b3305722ca40c78ae8803717640d5807b00a20a540338b050556057c04c80d104fa230400d80f502824c1c86c936a8283060c582807b0bb206ac02882950556057c04c80d1118205046b9860303b2084c1f481a2852b10d49aa8a3081c7038c88b87808307019c0d585d9086a060c11d8294830701ec02884350bb248fc0339307041a084c0448a7309460bbc83594710956060a15cc2b90cd2308215cc2b906720ccc60c42b9981a0cbc60842b783f2095431b42b5866e0cb460742ab80a20ad4106821302520bbc15594108253019c09442b580a24e7c0ee802d033e03f409791588563019c14accef018908ee1b7836b0c6d07ae34890f48253033c2518129268204820a4d11d0291078e0698477020507866378c6b0e8e30b20d9cb0b16ba2d920d5c07b03c216140d98435018206ac2ec863f247e08b45828c59230e322a0f0c1b3018218fc03d822d0c1e084400a81d90d26460c63141d380a223040e941ab80f608b410881aa83a70bbc03784a322ba04820e8cb4b162a0cec59a41b3a81a01ea0d5c63f049a06aa00dc01b25562b020d5d1c106c60a620d1d32900de29ca0ccc63d0485033649892eb019905d62ec863d100242d20a2d38f26aa) (ReplayFast.packedGroup 6 0x18c00f8987119a06c493982d501b504f62ec807b01aa03bc07bc0e3018903c606a805e81df108468740eb808e176487f86111a9a005420080f7006209ea071c0d500ba006c031801f00f6176431f822d21f20a6487f8d4d002a100412680dba40218c4023803081ab01ec02e801b00c6007c2ec85f90c0a15fc2c280d5027e10e46298731247e4aa40138c1f0e1d035602e801b00c6007c30285f900f6011c06d80eb01c623d40e080ef018a02548a18075011202140e780d5037e144c26b40ef838223d4023858707b606ec19480c5228601d404281cf037e135c289855281c7006c02e8063003e17e430280eb01b601ec30385850bb2038c07780c52286144c7ec827d033103be387855300fa1b2c0f081991f0103ae2ec843d0756091462940e3919a285416b82d52402073206dc05d0036018c00f85f900f6011c30385d9018603041088299049a092c900870b18a6101420480db00ee021c42b80e301d61c0469f80ef0a262d82077c57f0d764aa488d84d3093a115c0c283a102062eb2075c55300fa078481e40e3808e181c2c280630d4a261c46680e317fe1c049ad81a281c7261c26084b5028a0ac206dc6070bf2084406080c3008e018c604918722b6008c0eb898701f503562a9807d188902de07180d480c7005c69a401f803601ec2ec82710872007c05b863d0e56502c6298063056e153c0ba40b780f602dc5e2838f003d02de00f807b016e018c1c740b7803e0e3c03d840104e2006c0cd87330d4e1cc49548153003e16142fd86090afe011c21c85d904fe18d42b08ba50062075c0698a8680c718fc116860e803f09c400f863d28f9007e13880b700c24e0404b82a900f6018c2ec801f0caa006c02e834701b603ac1d38615079a1ef40e3815f0306098a075c3fd1a0a08341098061270210e49b5829b22f61284315853e81b7017400d8271016e01ec2ec801f0caa018c04b82a9068e07240309381027a0e9c1e683ab0f7a13ac077815f01b603ac20880f11e26149464a40eb899a03aa06dc047011a438429e8135025a036c3528bc905dd04f602e801b04e202dc03d85d9003e1954031863f012e0aa41a381c900c24e0402384390c0603dc0ec8987027a0f6c0238061012e3534018834703c6074c131837917e649fc5c1413d811a05047e3918681d70f6c4c384c124d60abc15e40b780f6007c2ec8655059e018e03d85d9003e195402382710872006c02e923f0c1a183c2008419083a02dc030938101d606f40e3936b06fe018c0b180890296060c0e2816081d7017400d827100f6176400f86550c1a107405b841903920ff420080eb027a30f449882750c5e32549ac852d02be226a09ec061008e10e44c384b5098e06c40f7853681d709c4030938100f617643068401087248fc023808d230e067c0fc825103ba00cc498935901d502de03d85d9003e1954307822d018901968178e61201a0a1c6ef401f84e2006c03d805d00ca007c09e80612702025c2c2857f0872176491f8c53027e1cc430492a902a6082c04b8061270210e42ec923f18a61cc49548153248e15fc2c2813f0c120b2c1548087016e0e84229934f052e325205bc097028a0c6405b401f80f6161c00d806504e201742ec82bf0bf6061c13381d10112007a15fc2710872006c03d85d9247e314c08d873125520b34138807b0afe16141658587003601742ec82c30c120afc09f42c380f609c421c85d9247e006c6298731255215fc2c282cb00ca082c0629203083a10e42ec923f18a61cc495492470afe16141658299052f18bc151420b930e13040a2915280cb09c400d807b00ba0a5c032813d8bf6341409e406584e20a5c0309381012e01ec2c2857f008e10e400d85d9247e314c09f87310c124aa40a9808d230e0b5c0cf92ad04a20194105912a852f09c416185fb05a2061e1d3807b0b0a15fc21c801b00ba176404a82a9069e1784275818719760a5c69b42d185860b3e31f80c484cf01ec2c285870afe09c421c801b00ba17641a785e109d6099c0c342c380f616142bf82710872006c2ec923f18a6046c39892a905960b0c166c1cb02a6100490142cb8bb20254210813e8587031403d82710872176491f801b18a61cc4954811b008e08b45e292d905321074125862f248e461c8ad802305460a540eb42bf803e07420b0c161057a2cc45a5832f16690af66e38ff71fe2155c75a42b9a4e606c40ee8031033e09ea15ad06703650ac69ef9184855f05840c1423f85c60d8c1af823e8243054c14a84b5028a116a05bd23f0236011c6a483a100624ab431a82ef016e12740904153808e084c0e0815326d50aae0188561054f034c89542a382c62d8214acb5f061a034c6a483a085170f6c144d1870d7248da13ec29d1f4109c602e801b1f49099e65d8c971a4a0a2c69b42639fe23e1c6e38ff7038a02ca121cfd51b763f249ce8288836f06dc81442258bb2077c47d830683a7074c7c24079806606fc03c84d4839306ec0e441d383a63dd20f1cfd51b763f5c0598fc883a7087c6d541d1a05e377c806828b1cc107366298633087a09520e4d02f206e377c059900c838b35847f841bf88ae00720ddd3a1205d066e2ec83f90bf6314a0a0cf131735007608f84a48037468c582801d037e006c03d838f03362dcc11880c4803b06fc86b85d900f610d42b2801b25ce)) (q (ReplayFast.packedGroup 6 0x6c00a863d053e0174031801f008e181c2bf86fd0e061c1c01180cd010e01dc69f92a9016e057404284f101b21cb43c384af09760ac205bc0d308ee0e84081408580f6017400d8063003e005437e86df0e0e00842ec863d053e01348a18d3f25521c0c3038047012a008c06680770052021c2c383db0afe31640ae808509e20364212885704aa0e840a78633063205943ad932909a6117405b9027200a06b472c40b78e5e40a2014c57f0d5216ac01892a901a63162011c07b00ba006c031801f002a1bf435292a90052006c2ec80150c7a0174031801f0eda0a7c3838023188a40c42a290288047006c2ec80150c7a0174031801f0eae314c202807b0dfa1a949549143012a0a7c02386070b0e1c1c05b82e30e1618cc1b5836500462d7c07f902907c640141468e4c8047075c0a28023029e43840ae40b78d4a0a2414a92ac810b176413d40658dfa4aa40e085d90c7a0a7c023876d0eae314c204808500ea02240e781bf08a61342026c5d90036005431e829f00ba018c00f86050c0e01ec2bf86fd0e061c1c0128097087a20041d58061247e215c88e92a91f16057c22c83a1162100a602386070c7a17643ab84c1096a1ae4629840508b6447c016912a804b0314010c0c300f608b402e801b00c6007c00a87030c7a1764012875d070e008487f86312382158413c892280430054012805d003618f42ec829f1a7e005402e801b00c6007c3ae85d90c7a314c204802100f6011c1c38385045a1bf4954827f1a920aac3194025802a18f403d822d005243fc02e801b00c6007c383821125e215840124029802a18f400d85d9053e01ec02e801b00c6007c023822d002a1bf4383863d0bb2084414c824d0496215c3858d3f1f164aa4014808700ee013415180d308ee081c87683a0809b1d5c2608c53080a10240904029850203ec14a828b016d005600a802901860e3a014c05d0036018c00f801500f60194014841d002a01ec02680d50552009c21c805d0036018c00f870100f617642bf85f9247e30a206ad0f9071d033660480fb16924aa416b819f054e051a014c07b00ba006c031801f002a00a4032c38f087a025c2ec863f045a093ca0590af0c6e0a4490080d503b100a600a805d0036018c00f807b009a10e4066804701b600a410680650c0233ac14987e1140e0892014c0db008e10e401486010bfe03da014c0470bb2502c07589a901da00a40ee40db887217642fc8c530e6222f206ac5d90afe16142fc8605027d03360268439002a006c03d85d90c7e08b4a058047042209fc85786350ac2075a032c30f00ca33ac142836301e618ca032c5d921fe502c1c5404d818a005403d85d90c7e08b4108804d21fe0764a0590ae809b01ec1088047045a18fc00a805d0036018c00f823f240242bc0eb856104fe18ca010c1f104f218ca00ac0150042108421c809500ba006c031801f034e0aa4885807b009a03541189143140e077c01681d9074e0214406402181aa017c00a80d500ba006c031801f00f6008420e82a921f2074c04b832900c9008600a843901aa017400d8063003e01ec2ec8021008e03c404b806101b64e0406681070bfe0e9c1e683ab09d61ef4300820d0426018c044811d021a1a4c07181c502be2c4208ecd251a6e4d249c280b3192d043614d866f1e264eb2083c0db011203cc42d40cd8872033413a81e90ac204740ed40f7887217640ec81db0d2628c401481a1034e1052079c8b10cb6198c38740f180420312076c5d9023a0ae2071c6010cb622c40e9816717b5036e4c388f50d0e0764387860b0799008606a801b00f618fc116821125e207642b0898704e9005603d801500420224887402180f600848a1805d0036018c00f801511ea036c28a85130291036e02e801b00c6007c03d80210bb20354077903d084243e47ec85530462005447a808900fa03b406d80e281db07141bc8c2b0b7a30ba06dc12917b10086078805d0036018c00f801511ea03542ec8021083a03b404b843d07560f2c7d5850901b618040b940db80ba006c031801f00f6107487c81d3012e176421e83cb01b503b606a807b0042107487c80c481b710742ec861100f643e402e801b00c6007c7c580db1fb204341bc86a70c5218944c693ad1141036e17582428043017400d8063003e005447a80d50042036c10b8601207a03cc2a980ec81e740f47c588f5036e090c1bc8c33187216f40448c2681b7008402e801b00c6007c00a88f501b63eac0e9855300fa05045f740ed80fa05040f0407980ea022403c40e3988e30943a380f281b70314010c015042201ea00ac07b068e017403d801b00c6007c06a80db0c0207644c380ed009a353400a80950062450c2ff80e30bb2041c28485131fb20d541a7862d01ee00845f8810d053a40ba086c37917a61d145eb40f784fa03da083c07b01aa017400d8063003e036c30081d901da450c5ce8015009a02341ed86df012a038c2a9807d019a18b47ec80f7045e2e1c1328bba81ef2e341308b9681db01ec06a805d0036018c00f80db0c0207644c385ff01c6176407b8097087a04340e980cd207a0b6c1e5810681b7035402e801b00c6007c03d85d901de04f404b843d247e036c81e814103f2470431885ab04a6196c33180690e1e03b41e5815902e50506900836f06da247a06dc43d012e176403d805d0036) (q (ReplayFast.packedGroup 6 0x22541b783d902fa0ba42af405380a612148ae80d102660ee408186970b1904ce24281328307152c94240d58d5603520baca2504560fc44b9416f87a210642c1816e82e73cac8878fbe82df44c41144167802a3e9a0b0c0031f5105760018e2a82af397c00a8e5c82a747f43ce88270f4627142b992972575053e5f38f4a829710a4a2a41499772029458f41459026090443383ed07e505061ae8361266104fe2778cc8827b17cc2f7856707ea2aac1dc406b806e01aa094c4271c7104860019004823b193400a864a82270f7c15240f3800603cc6ee4111843e00dc969410d80063e8a085c0031b39041e2158d74820b10ac6b840fb8006468c6d540f587a64ac407a40f780063772079c447104e1e7400192c31ff903c6215941681df416476783e3221103b61f1825c81d70f7c88490e32569039665580a081c70f841f18fc881ab1aa41eb40b7a6aa3492055d36b033902269058ff0810b000c7d3407d8006055a037c0031b5500be0338453089e16ec019402d8cba344200cc02d003100967bd8fbf004a00bc7d78003016e3e641f182c107d23e92017cfaf004a35440559345005e02dc037407980ce12b45b781cf22e501be03383eb1bca159c915845d216e3f0453984ad17ca072c8b9402f87d637942b3841b193e04447e090b7043a3caa012cfbf004a00bc1d88dcc805f3ebc012802e80cb008c00785c101d100be5d48f98804b3ebc0248d51010a00940628d51001b00bc0448db107d62bec6a88017044600342a0807d00de173c03c80651342159c00740658056128c9aa8d51090a12b42558ecb22e600dc032407987d62bec2a2800c80cb4dac50186df271100361118d5107d601949a990591c8a42dc01b8567001a3b2a032c22312e60fbc1f880651342159c73180a3260e4a42017c02f00de2f9ca37406f8a8a4162017c02f043a3b1c6f98573216d00be1f891d1286500960628faf07d601246a88085086a1f1c2cb8111002e01bc017802501a901be03383eb14e6128c24d843507a201bc24184ad1ffe45cc0b7936a80df0fac21a83d100e227ec4d083ff031605bc037406588ba42aa017cda100f23d92012cfaf07d601246a88085086a1f1c2cb806714e6128c24d83d1022201c400b81a5199e05bc0ce817f230e07fc18a830f004a36c400b8a2d1d8e08f42a0807d0c6e48cc032802e804b15cc10e83ef07e210fc84091d110c2218c4338deb0f9e213c3e490a907da001c2e380e504d6455c11e887b14d6424c0b292f7004a064a06dc223040647e206ac049074a0694101857304b61724a1e83d4816f08847c540ab80063e92044cf6d1eca36842149104810b000c8188dd900f3151411180a112e61e8c3ce83ef07e227144139231215501d60da919100bd01a639e8c6d00f201a439f807518d501e639e808480d31cf403480aa80ef3ebc03c80770e7a02241c7846f016e1cf403c807700f611bc77880d9017a38c2044c54900ee021e39e8553011101e67d780151f82021c7cc407781863ebc00a807901aa3e2c06d854906f6021c6f9803b0006027481d87a10f92065c09183e90182019c8ad807681b70dec2a48dcd20420d440d4882d006e1f2c75e93b90329035600a8f8b01aa3f04043c0871b6103662a48169108e0d4206ac37b0a9240841a8882d0f9603040d58194819f45243ce8827261d01e60618faf01aa1cf42a9807d002a033c2148f8b06f601e406c8deb19421bac5a98c6d02c61e645a9871b06f630b439e800306a20aec413882d052209fc26d88450f962e9c60587e5243a4d840cb861b03ca0b641788313062211740858c6924664ae463240d9a66e00ec7cc40d58e7a154c03e815f16a5033e8108df320b200ec04e879d104e044a053c155014d03369aa8d44816f055459c4089871e11bc6164087807606a2042cc6f27621e54034c0691ef101ee00a8fc080f331bc9d88c2c80ef3db41418e7680eb00a45c240698e761cd416a8659106d006600c81be80cb1a9c0f540638d56082202ec41d19b5013620e853a80530fac08240258d0a0bda011c21f2179008600a8ccc803f0054891401b81320efa00ac025002a017400d8063003e008c3ae80210c7a01ec2ec843d1002314c3188561008e31dc1c44025804a01ec01085d9002a18f40324025802a006c01180210c7a08fc4a2805d00f6006c031801f002a18f437e8021004611b42ec875d18a6102411f80470c0e1c0c0668077071200a416b84ca8047008c02f80150c7a01a454f80150c7a1764012843d247e01ec026820d00ba006c0318801230e4dac00f802300d2011c38187070112018404b885b0ac200c4067807880d301ec026820d008e017400d8063003e005438187070c7a1764352876d0eae0d1c0128097087a2004030863126d6461c018856101ae047c067848f01121342026c023009a009403d80150c7a176402e801b00c6007c37e87030e0e011c13a856103b6081415a406581de0312026c02300ba006c031801f002a18f403d85d90d4a1d5c0238025087a20040fc86310ac216ac0ee806916bd009600a85d900f618f401180ef0049008e02e801b00c6007c00a86fd0e0e18f403d85d9053e013404a91430046019469f8075039e15fc31e92a901b2034c0ae40658036008c03d801500ba018c00f86a500c9008e02680bd00f601348a180950bb2) (ReplayFast.packedGroup 6 0x1b2058c00701c604a42a285710882209c42289670be23dc2052c0030cd63ad2043c00702410216213810480fb018c07d8079072e01f48d1815c80fb01e48d1813b0856000c9cb8e9880f3000c8d18075800e3e4a039c0071ee501c60aa851c80c7468c04340539b2203646ef402d800e000c7f8400b9b52001e0428007034a01cc1f3807902e5001e003807d00c201cc1f3800b14e6005404284a3012e00b4950843d146a035403880c509ee01d400b93070262121410a831524660b54029855303021cf453586270049001e062854500e60f9c0058015010a029403e806300f202c41f78ecd1ed6277c913821b040628b43d1845d047a1f449528a6b0ace059400380df14990316005807901c1029603a808500f2002c00a8fec80fb01d40738063810a01e4005801500c602f46f840638006018c03e4085a34601ce001800b00f2059a031c07900e6005c00580150c3235dc031815680fb01e4039800b0c3202140ab407980f20314052807d1aa23eda062c07500fa3dea04ed1d107e23b1a03cc079017a36c403ed1a300f900b61f38049005a00bc952407980f201f603e80c5014a0272062c0c500ea01f4001861f0249031603a800302b501f603780bd02ba01ce056807300f3021403a800b002e0314031c435146a168403383e701aa29cc024806280e701d449e8073001600540018d43002e106c1f58d5124563794819869508ea3ffc81c837327523c3a039c0ad00ea039c0058073086a28d42d080ad010a019c1f380d514e6005c024807d00c7025420d8de5251616240178063046a01e203ec0ad00ea0312039c003085601f404e80f100e6106c04a800300ea005c0058d1b07d62eac2f08fd880e7106c001842b00ea012404e854500e63fd41da856708ba1a540798caf088e3d0c41381e7156503ce22e8545000610ac03a801700163dc468d8f3708ea142ca268fff0f52210c7ec8373210e228c77c407d885601d4005801500da01f2039c00308560f6c4cc8827108a259c03980f1995e3e12039c07500e63dc2073c09b018901e601a8078810b002c21a8a350b420f9c03a80150092096c20d80c480eb02140058075002a4f42042c00b002a01d404240e1802a35447dc407581e201d406080e127ea0492070c07501c203c421580e71e9103c607880c11aa238ba078c0f11aa23e22078c0e100ea10ac6a8920b0f3a209c22391a326890386001809d1f0a05d403a409d800609ca03ac16f010d003601488d080173544001800d1f46000c00580bd001a038404e800b019a1064575809701e2109428881a700e903c6006800b018202747ee854501e50386001809d001a002c0608fdd207e029405e8ddc814b088c092409d800610a4006800b018202740528daa813b02f4005406d9b76371c6578dda80170034086800b001a0582005c06d001a02740ae84290006002c04d80a583a625ca005c42900064aec41589ff2752002c052806f01c203c4120837704da3a6410b8d1301fe3b62078cea91a263cda070cf431a263ad2052c0030149002e2148003257620943d3882b13fe209c3d988450a8a031407083471e6e3d0c120909f06ee48ac000800b04da117408440e18852000c95d882b13fe02967ba8f8504824b1a04ec06d001a000c04e814b22ce3a6204ec00d010f030c037406d801a000c7d4800300da15140068429010e3f6c72e929f048232e4413882b104a40e4787879d0f6627fc3d38cfb213e059402b8001001602746ed91eb1d860fac915845d01c2048c0c48a3d03fe09ba043c00d010e151494f882712ce211432280031f09021e036842900060034037861f12e501b6036800d0006397c81f808701863772043c00d000610ac0738ffc80db030c0068429000601bc7d380e71f0900368d18fb7002e0124043806d0a8a46cc22e91a301e200342238827108a13fc1f384191fea03140c2819b0ace444405285fd033a03fc778419d9ef63a7c41387cd0f663e2c0dc8f2a814b14145a986df014a4c820cdc3e708323fd48d98067097e129c8bb8a3c810f468c2a2800d0c8e021c012418587ce4a2c6f28067146a0f4c731819a801b06740b780c1234603c40069111019600e4795400da34600347df40b18a8a032c01c80b080d3468c6f9400d80d2468c078800d030a4e6c223882712ce03147f38fef0bc60f9c6f286470ace513c0124185830a06768d18fb6830b468c7e091a302de4e0c7c5416fa346030c6d8412581421e744138545088e0fbc1f8816e80d300342f180c1017a468c0c286471b823fbc060939b088e209c2f1802512ce4e9c7b8400d84be0034062825f001a06748d180f10bc60f9c6f286470ace009439e81250aa6111c413896727ee1b7c034419d801a097c06291a3001a03c412f85e307ce4a2c22e8647004a04947dd86e723a64c120cdc4ad1479003605e91a3001905be0248d65014101b61f292750936458c20c806d086e025c0b783b6833347bc9628b6e832b0e3c59440b982aa450c05c411186f204420c9c0151f51062e020931e81b30dec06c4187872e04a4001929d1fb506162148fee80ab190c38394570aa2184c9ab8c790a2e156c02a418380063c920bed059002a415a0b7c16f01e904ce099815509d243dc20f8433093e152c6618e6b148a46742094133883e0254219849f09c60b9c1078183069e)))) (q (q (ReplayFast.packedGroup 6 0xc06683e31fba005c28880e91ff9005e008841d012e005c00a843b009a138c8f885348017001c0678032800f001c05e80018016468c0008e30801700040ae4007a71601ba000c0ad005a026c49c802d0136000400580ad00220054003806723460fa48ad813100a6010c8a4879f218203ba021c0072346000400880151fde004420e800700a6002c8d18001002e005411680550a9a0f8c021930280a7000400880150109001e01680030002002c2158011002e0054003900b1fba0f8c01d9309045a40d420e80552082152499b4043a62e00b6001800b0022014c118805723de03fc0168043234600040568011002a0f8c18b40438002004400a83e30085015e029805704be002c0168063234601940008011085600549328827102203ba032c06707d203540088231012a011c00b8015258a03d42028407003e16142bf8c590b524fe424d81990cde073c380808d264212b48ec811c80c700440018001032500b600880010059015e0008011002a014c06180031fba468c7f74053800201a40084043a06a481c7884001815a010c07380330006002c008930f104a1e9c00080630462014c67d816502d2015c8d18fb71de20d3407f8e9e80af3e8c7d28eeb069a47ac74c40538086000c9ec8f74800300cc98788250f4e0f8c02180030016011c008801500a60bf467d8057000205a4988856700c6025411891ef258a007c2038eeb07d203d2031c0431279014e02180ad00a6000c0088017002a3dd40998f7a80a73694021c043019e014c0318043001608440018007104e1e744ef8e97260e3e4a031c003000e4cf480291a32031014e0018011002e1074005822d00aa021c02182110856001c223882703aa1e744ef8053260e274478140538006001c75b91a31d79010e03280430016030c108800300a64c1c6d540539afe0d346d740438086004400b841d001608b402a80c30422000c98389d100a6371a021c0650022005c20e800b045a0154061806f23460fa40218567021e4c42021c011045a084400a92f103b2163c4c38b9a807b02045b8402d802a001c7ce400b801600b401e8011002a0272020c0ad01cd00f66a0802d0016004400a8f6c805b002c001842b0022005400391a31eba402c020807c801700f405680e7005a4c94005842b0146010c04482410306019c8d183e91eca151495d882b105a27fc3e58f8b06ee01e4137402d801600f403a8073048201b4001842b000e401495d882b13fe4b1c016400b801602b401e80e68017002c9928f2b002200f400580a300c6090400180ad002a468c271854b1e860ddc0528ed9014e0554038805d0c0209641c78c04814b10ac0b4887519f5028e09b810a80c7002c9928088801700f400380a3014a09040058f99000610ac00391a30a9604ec0168eb706ee086496382b3016a1f740b487ff00c63c0a052c0071b72001c0088017002a02b40018fc902663f3a051c003015a004400b8015000e366c7a581331ea1022678f803d8856004400a8033007a022401d80cb01460a0c7b440a38066022414180330146022601e8011018601a600a806901ed00f60199325011200cc001842b007a00ec065816d1eb10226019932500660224051c03b0856060c8d180a30a464cda051c0110c861544076408980664c9401e40338006001c0198f92810f001c2a4900d2346408a03ec011002a0c741854075800e3c8a032c0c3001500f60618d98802300f40088fbe807b468c01e4063a80a01c201ec0031f4e004601e80631752004201ec063002200ec0278075013600f4033806523460fa48ad81311c0e2c1c4ef406580220f8c031801100ea4eac3c6807c807b018c008803b28d6061a008c007002200ce8d18f98802300440038063014a000c06280b700c2005c032900b00663adc044879d104e401c9c0934d26d643841ed80a9088900ce21e80610006088c003803713be1e8c3cd87a10f3a27fc84387c9104e401c0198e450892089c1f8900d014641cc2e08f0304d649bc4a5403380c2001c00189df200e4e043cd9087006e037402380b7012e005c2a28549010e4034839828f10463c0c5b784a102ca00cc9b5894b033e00f48c392e480cb018c0528003000e088c21480651fe1004603180a5018a0044036d1a300d9027600390208023018400180071e96053c805913f013a054c51680db23a21e6c2a48087047a00441fa9087200e4034411867702ca04e478140c584be039a044c003000e0222058c5c10045029600380a5234602c40608fce8163001c03a8e28814b01d4001800703da393203ac06327de01d40364085800e468c8104075a346018c001842b27aa01d2038c41f00e101f600384fb009e385a038c4e900e1018e031807d010a013c0618e3108564fb49328001104a1e9c8ef80a51f1610ac932882712ce21142b880b1195e3eda058cfe7273617c2052c3e30ae249944138811075211749cb841f1f16029411082c70dbe4dfc77840a59d5e07d477d408580fa02940318dc100c601f402780850422041c00193971bb24c1c6c540a584be0ec2042c06300fa013c67181070316368203ec06300d901e60ff808d0246065a036c0071f31018e031807d00f20e5c8d1810d016201b41f18545139a209c422896720c220440019253000238ac9038c2302ca000c05291eb1e0101b60018397010a) (ReplayFast.packedGroup 6 0x42c03a8081043200f2016c01101d2004c00b807310420014032806f005a01b2010c0d72839005e00980c30042178c00b806c804303cc03a803310ba1e9c0108145003500ce00d881301ce005e07480170022006c00980ad01e6030c8d18075021601c410c83772475005e00b945d0026006c037802d8186468c03a8b7d00e1005e00d80b323460d1c03880eb00dd004e001800500ca004c03791490f3601b440d91a30059004e00983eb22ca03a400b8073090a26842b380f3045632a40194017802627440208017006a00ec108930701024544038403581e60104108930713a23544065808519261ea43ce8035006d005e0a78d510026274400b80390096048c065404ba1a201c200bc01700aa416c03d403f843e01d201bd20b2292033201ad45d229201ba009c013016500ce2e7822b2131004e0028065029e004c4ef879b103600b61e78070802701bc009834700220fac009805f0092159c87d845d00d603ca009c01301d1008600280ff04823fe407391a301d9004e00d807d006e277c3d1879b0f42271443590a900da468c03884310b9e4fac10087a700b2206c048839900b6167478591af002618741e484dd09be059438b8491092614e441c854f049201a42b4803e80370194002c01b0136001449e401b802a02d4002806d0036468c1f5802d0096041c03c804300a603b40198169012a106c9458de5006a178423a848321de415402b8fff0ab2015409290c30042087413b87c2809700b400d83eb016a000c00d803509ee0424059402d800601b400d841b010e2c1404c4005802a03a4036814b009602d400d80ad2346013403c816903f6015c86483fd07fe00140168b81015d001627085470dce1f7c4248843000a421ca09404d8296012c05a81af0101012e00d806d01e6052c02684f70136005458291a3009603b4019822b013202841ff87a30f42018c40187c9005a509c09093608097006c1f5804900da03cc0a5804d09ee026c00a8b05012603ec08280ef01320ffc031871501c60dec375804b016e05940b580dd090a0344098813f1342040c18d82ad03220c7c1a08b9915e61ff418087a7024e3fe492287b6812713dc04d822b0dde028407287a30f42059440190a9027e0c6c1a1818d012501360a5801b00da03cc04d8015160a468c6a8804d01b203dc1158099014203941ff87a302ca018c401813f01aa0c6ca13406380c6192204cc3eb009202641b983b50bc2464a05bc4f702c603cc38a804b06f6059459e813f18360d7456488c5091102d600d807d9aa201ca025c46b235d006e0a7801a807f1f7c1fa813680370054582803f0082006a01fc07d007e012c923801b0136011409880cd016a032c05b8423018a06bc04280d106ea316c0fb84872232040c1c9823902721a4c5fb40b7803600fc4e88c5b01f101f6056801b26ea503a031c4a100f9012e00d80b7015a503ca1c8b9300c5006e037801500da052c001801b007e03a48d1813b01e601d403980710ae24f142c58080803700fc00d839309de03440a8814d009604ec098913d01fa04a458692dd2276032408e81b28193153c3958782803700fc0a880ad0cda10e400d83ff23d605c40bb84ef01a205440a6804b0276025409882d3025e44f40948b0d019204742a7872b14aa1922064d23f26d60bbc6a481f3028e42940fe40afa3ce2e5454d403f802a00fa03ec72b0c8210e431b81f914fe431c35c8a9e807f01bc0a7803f015e015a01fc03f029e01f4074914502a6013203ec03f029e00ec06480ed2872277c03e879b09d2055c07340c9a28a01c201fc14f029600fc07480b3029e01c402d842f00da01cc0648467010213bc2b8904f101e20543d390a9235e467c0b28a9b00d1042602d842f00e60324040403f81d202cc00180f3007e01b403881410b9a042465f415788720a820a9c5711255053e8d1806c8297030c0014141812a107c1c641398ae215cc00b41378dce17aa099c09909d20d3a03fc07f15ca2bf40c78afe8253012c068814102a22a5a092c20300a903e604280f90195024e9db8093289900f61bb803c82474544042407d81da454403e412182ca0c6c09f402789e24a5200cc0270031043e20f82c90d261a649bf403d82d200f488a8148821b08841f9937b2799000600081c2821700043fb410980024bb2083c001161104160008d5681ff000482840fb8002356207bc0011a9d03ce0008f8681e300046f340ef80023552076c001205503a60008fb081cf000482540e38002414a070c0011fc5037e0008fe481b700047ef40d98002411206ac0012091033e0008de2819b000480940cb8002400a062c001201d02de0009010816b000469440b380023a6a054c0011d9102960008d868147000466b409d80023aaa044c0011fc1021e0008d0c810b0004782408180023bb203ec0011e2d01ee0008eda80f30004784407580023dda039c0011f5901c60008fa080df00047ca406d80023eba034c0011f69019e0008e2c80cb00047d94063800240a202bc0011d8101560008f5680a700046ea404d8002409a021c0011fa900ce0008d36805b0004817401780023d32008c0011e4d002e0008dbc800f000464e40039b5a00060058011002a178c003803307c6000c00080b3206a468c0be4001801600048d1807b002100060058011002a000400380c10066)) (q (ReplayFast.packedGroup 5 0xec1bb833f0636514c036400f80020014582806f009e003c0598af500d9003e00280c1001a0024000806f009e03740ac84e9003a003c8ec8068801f1cf4007401d8012001400680dd02b2004c001800100de013c0798061252619dc034823d0221006e05f80708033002400140178226014a006c0090006004c079800d002e001402780b300460064039892b0b82155a00cc001000a0304047917d001e01a200bc00100de002400189410102005c03980f30026087c01d80050182027c3d18803026204041569155018e1e6c8438377068a1bac914816500d201b42a78c95108201fa00bc005009e45540698061012e01141ce841d012e021c036843b09c60d3c8a791308027004c002400f823a01da006c00100dd002605e80048003001405e83eb00020014007843d002e28840068d5115d601240608061076a0ee41ff85890b02002491f91b5023600749b58e6725be04d400c88370a66091c26740198e7a0a7c012400980920ed41ff83fd07720014007843d002e003457580c100c2025c08e808700120074733863b03e200c438592df21c20b8c010801909721dac8f3801a8043153c25987710037045c0c086dd00350066267808b20e6006200ecaeb00c2094c128936b01050026030812b0ebe1d94312862b26d6002426c401b804e4152000c00f002e28840068d51009227ec1f383fd07fe0ee42c4800526aa00ac21e8aeb0092030403080ab09360b549c6805106c20dbc1b3823b20aa1b7408e876b0ee208dc0af85b3058a0002007c065000a030400b80bd1342159c03a8003144203a4111800e802f3544024922b13420fac87d8073002200140608143000600e404f87a3138a03a42b385f30dde03ca006c00d05d20b6400280c100c204b410a92de801b001457580610182025c51080170c8e0fac09692df0042134426a800d0e7a153c0124017800a005c0bc801b0039008608a811905da0b9416c80490772073c91b401d87d604b425084d480370b6401484a123b620da00bc12d002e288416c8049000a0184060809713420fac01492df106e070439e811f004a1ddc2684017802e0ff40028aeb012e0bb417282d9009226841f5812d004205fc26a92370382007200bc04920e1001600280668027030403a4005802e03cc016801b00da3544009800523460e54065402d803603cc0098241021a0012009c0750186004a002c013005a00140744017802e01ca002c01700e600d40618005034a03cc01984e90172029c0878217006e037c054805d06ee0acc0ca4037815a001412c810b00ba0e3c23781488067030c01980f2806b03cc0aa80c3006702b4002825900ca) (q (ReplayFast.packedGroup 4 0x24000845d2486000a00ec04f003711f4037400d801a00042428005018202f403a80050182003c037800108ba000c921801981623392006c005018202f4006800f807e000a006c005017a000c002800b0022011c060800d01b6027405087a30f4202248d189c52152010c05f806f068e0fac07086ef027900360368005017a02843d189ff06ee058c00580110032011c000845d000a01840608b1304ae003c00681d907b60ecc921806e803300140058011234600640378073003602ca00cc0bd01820d1c11b400d88760184060800f011a2d340068ad0801f10ec0ff830f04d200741c4400b8016003c00bc4810001003e5828005017a00140058d5100de013c000847f08e6003c0439130801f00040078515000a03046a8806f009e10740d2845d046618542b383af0005003e00281a5018208cc00280c1001e3544037804f034a000499f847f08e6117458782b3014602948988ce50ace007a005c019000a0004242806f017a008406780050182002c027801501e2468c00b4021800a0304000848500de02f4007845d0aee339200ec23d0019006600280bd02c60014060800f034a08cc0d28001267e2c3c15980b2801f322410c800a801b05ec05d4001801200040028013001a03cc007816302be04c402280d102060ab400c821f00de) (ReplayFast.packedGroup 2 0x1e6002c0028001001a00740088009008e00141cf801700060f6c887806f001e001c1ed841d002a001404b806100024db421b802f01ea47b4099400f8022000c1ed910f00de004c007800108ba0062001c00f0002000c00d400f80120014060800e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34574 : (runProg 6 (evenMask 217) (s34574,get4 s34574 0) p34574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h47 h52 h56 h68 h72 h80 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R Z7721 u94 94),(R u1 Z3 1)⟩,⟨(R u52 Z996 52),Z4496,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u101 Z1893 101),Z5529,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2794,Z7043,Z2794,Z2794⟩⟩,⟨⟨(R u72 (R u68 Z180 68) 72),Z3863,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1236,Z4632,Z1236,Z1236⟩,⟨(R u108 Z2156 108),Z6029,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2954 57),(R (R Z7202 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z508,(R Z4168 u14 14),Z508,Z508⟩,⟨(R u27 Z1402 27),(R Z5077 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z6410 u21 21) u85 85),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3192,(R Z7344 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R Z773 u80 80),Z4308,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1626 16),Z5276,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2577,Z6905,Z2577,Z2577⟩,⟨Z3312,(R (R Z7577 u21 21) u85 85),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7761 u47 47),(R u65 Z25 65)⟩,⟨Z1110,Z4530,Z1110,Z1110⟩,⟨(R u101 Z1941 101),Z5691,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2833,Z7092,Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3888,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4664,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),(R Z6081 u47 47),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7224 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z560,Z4208,Z560,Z560⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5105 u14 14),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2381,(R Z6496 u94 94),Z2381,Z2381⟩,⟨(R Z3234 u47 47),(R (R (R Z7490 u21 21) u85 85) u94 94),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4354 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5379,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,(R Z6954 u47 47),Z2632,Z2632⟩,⟨Z3376,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,Z7796,(R u1 Z45 1)⟩,⟨Z1158,Z4566,Z1158,Z1158⟩,⟨(R (R Z2032 u38 38) u56 56),Z5767,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2894,Z7116,Z2894,Z2894⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z4098,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R Z1354 u94 94),Z4698,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2263 108),(R Z6140 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3110 57),(R Z7257 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z648,Z4242,Z648,Z648⟩,⟨(R Z1523 u14 14),(R Z5150 u14 14),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩,⟨Z3267,(R Z7512 u94 94),Z3267,Z3267⟩⟩,⟨⟨Z913,Z4410,Z913,Z913⟩,⟨Z1786,Z5433,Z1786,Z1786⟩,⟨(R u52 Z2663 52),(R Z6977 u47 47),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3446,(R (R (R Z7625 u21 21) u47 47) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3813,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1202,Z4600,Z1202,Z1202⟩,⟨Z2124,Z5787,Z2124,Z2124⟩,⟨(R u121 Z2935 121),Z7144,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4130 u14 14),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1385 91),Z4730,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),(R (R Z6244 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3160,Z7317,Z3160,Z3160⟩⟩,⟨⟨(R Z722 u94 94),Z4276,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1585 91),(R (R Z5183 u14 14) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R Z6654 u47 47),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3296,(R (R Z7541 u47 47) u104 104),Z3296,Z3296⟩⟩,⟨⟨Z935,Z4452,Z935,Z935⟩,⟨(R u52 Z1824 52),Z5470,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2740 101),(R Z7010 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3551,(R (R Z7662 u47 47) u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z7738,(R u1 Z8 1)⟩,⟨(R Z1010 u4 4),Z4504,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1897 101),Z5550,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2798,Z7050,Z2798,Z2798⟩⟩,⟨⟨(R u72 (R u68 Z186 68) 72),Z3873,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1240,Z4640,Z1240,Z1240⟩,⟨Z2160,Z6034,Z2160,Z2160⟩,⟨(R u121 Z2974 121),(R Z7207 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z512,(R (R Z4176 u14 14) u56 56),Z512,Z512⟩,⟨(R u91 Z1422 91),(R Z5083 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2365,Z2365⟩,⟨Z3201,(R Z7362 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z783 16),Z4320,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5321,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2587,Z6911,Z2587,Z2587⟩,⟨Z3316,(R (R (R Z7582 u21 21) u85 85) u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R (R Z7771 u47 47) u104 104),(R u65 Z29 65)⟩,⟨Z1114,(R Z4538 u56 56),Z1114,Z1114⟩,⟨(R u37 Z1961 37),Z5716,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,(R (R Z7097 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z289 72),Z4058,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4672,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),Z6098,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7229,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4216,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1499 u85 85),(R Z5116 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2416,(R Z6540 u104 104),Z2416,Z2416⟩,⟨Z3241,(R (R Z7495 u21 21) u85 85),Z3241,Z3241⟩⟩,⟨⟨Z896,Z4366,Z896,Z896⟩,⟨(R Z1733 u38 38),Z5403,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2642 u116 116),(R (R Z6961 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3384,(R (R Z7603 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3749,(R Z7807 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1174 u21 21),(R Z4574 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5773,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),(R (R Z7123 u47 47) u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4106 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1358 u94 94),Z4706,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2267 108),Z6162,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3118 57),(R Z7270 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z666,Z4252,Z666,Z666⟩,⟨(R u27 Z1554 27),(R Z5154 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2455 16),(R Z6605 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3274,(R Z7519 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z921,Z4420,Z921,Z921⟩,⟨Z1791,Z5452,Z1791,Z1791⟩,⟨(R (R u52 Z2670 52) u56 56),Z6992,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3472,Z7643,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1222 u8 8),(R Z4608 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2137,(R Z5843 u56 56),Z2137,Z2137⟩,⟨(R u121 Z2942 121),(R Z7150 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4142 u14 14),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1390 91),(R Z4908 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R Z6264 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3173,(R (R Z7322 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z726 16),Z4284,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1592 91),(R Z5190 u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2542 52),Z6887,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3300,Z7555,Z3300,Z3300⟩⟩,⟨⟨(R u27 Z954 27),Z4462,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5488,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2771,(R Z7015 u104 104),Z2771,Z2771⟩,⟨Z3570,Z7675,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R (R Z7743 u47 47) u104 104),(R u1 Z15 1)⟩,⟨(R u68 Z1027 68),Z4514,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1902 101),Z5601,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2802,(R Z7063 u47 47),Z2802,Z2802⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3879,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u72 Z1244 72),Z4648,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2170,(R (R Z6052 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2978 121),Z7213,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4184 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),(R Z5090 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2370,(R (R (R Z6430 u21 21) u47 47) u85 85),Z2370,Z2370⟩,⟨(R Z3208 u94 94),Z7368,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4332,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1657 u80 80),Z5353,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2591 u116 116),Z6923,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3331,(R (R (R Z7587 u21 21) u85 85) u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R Z7782 u47 47),(R u65 Z33 65)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨(R u37 Z1974 37),Z5736,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2853,(R (R (R Z7102 u21 21) u47 47) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R Z322 u8 8),Z4078,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1321,(R Z4680 u56 56),Z1321,Z1321⟩,⟨(R u108 Z2255 108),Z6114,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u52 Z3070 52),Z7236,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4226,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1505,(R Z5128 u14 14),Z1505,Z1505⟩,⟨Z2424,(R Z6552 u47 47),Z2424,Z2424⟩,⟨Z3251,(R (R Z7500 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z904,Z4384,Z904,Z904⟩,⟨Z1750,(R Z5408 u56 56),Z1750,Z1750⟩,⟨(R u52 Z2649 52),(R (R (R Z6966 u21 21) u47 47) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3390,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R Z7815 u104 104),(R u65 Z69 65)⟩,⟨Z1193,Z4582,Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z5777,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),(R Z7132 u47 47),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1377 27),(R Z4714 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),(R (R Z6182 u21 21) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3138 121),Z7290,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z702,Z4260,Z702,Z702⟩,⟨(R u27 Z1564 27),(R Z5172 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2473 108),(R (R Z6610 u47 47) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3283,(R Z7526 u47 47),Z3283,Z3283⟩⟩,⟨⟨Z926,Z4430,Z926,Z926⟩,⟨Z1812,(R Z5460 u56 56),Z1812,Z1812⟩,⟨(R u37 Z2706 37),Z6999,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3495,Z7649,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4616,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2143 u44 44),(R Z5853 u56 56),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2946,Z7161,Z2946,Z2946⟩⟩,⟨⟨Z495,(R Z4150 u14 14),Z495,Z495⟩,⟨Z1394,Z4988,Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R (R Z6350 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3179,(R (R (R Z7327 u21 21) u47 47) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z763,Z4292,Z763,Z763⟩,⟨Z1603,Z5208,Z1603,Z1603⟩,⟨(R u52 Z2553 52),Z6892,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3304,(R (R (R Z7567 u21 21) u85 85) u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z971 91),Z4470,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z5493,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),(R Z7028 u47 47),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3578,(R Z7688 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7754 u47 47),(R u65 Z21 65)⟩,⟨Z1106,Z4522,Z1106,Z1106⟩,⟨(R u101 Z1937 101),Z5656,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2806,Z7085,Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3883,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1249,Z4656,Z1249,Z1249⟩,⟨(R u108 Z2197 108),(R Z6070 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2982 121),(R (R Z7218 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,(R Z5096 u14 14),Z1446,Z1446⟩,⟨Z2377,(R (R Z6448 u21 21) u85 85),Z2377,Z2377⟩,⟨Z3213,(R Z7376 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z830,Z4346,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5371,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2597 52),(R (R Z6946 u21 21) u85 85),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3341,(R (R (R Z7592 u21 21) u47 47) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7788 u47 47),(R u1 Z41 1)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4556,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u101 Z1998 101),(R Z5747 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2857,Z7109,Z2857,Z2857⟩⟩,⟨⟨(R u72 Z335 72),Z4090,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1330,Z4688,Z1330,Z1330⟩,⟨(R u108 Z2259 108),Z6130,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u108 Z3097 108),(R Z7249 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z640 u14 14),Z4234,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1513,(R (R Z5144 u14 14) u56 56),Z1513,Z1513⟩,⟨Z2431,Z6578,Z2431,Z2431⟩,⟨Z3260,Z7506,Z3260,Z3260⟩⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨Z1762,Z5420,Z1762,Z1762⟩,⟨(R u52 Z2656 52),Z6972,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3433,(R (R Z7620 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3805,(R Z7835 u47 47),(R u1 Z99 1)⟩,⟨(R Z1197 u85 85),Z4592,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2109 121),Z5782,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),Z7139,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4122 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z4722,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2275 108),Z6210,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3149 121),Z7311,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4268,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u27 Z1571 27),(R Z5177 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R Z6620 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3292,Z7533,Z3292,Z3292⟩⟩,⟨⟨Z931,Z4444,Z931,Z931⟩,⟨Z1817,Z5466,Z1817,Z1817⟩,⟨(R u101 Z2729 101),(R Z7004 u47 47),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3540,(R Z7655 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3858,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1232,Z4624,Z1232,Z1232⟩,⟨Z2148,(R Z5863 u56 56),Z2148,Z2148⟩,⟨(R u57 Z2950 57),Z7170,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z501,(R Z4160 u14 14),Z501,Z501⟩,⟨(R u27 Z1398 27),(R Z5058 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2335,(R Z6384 u47 47),Z2335,Z2335⟩,⟨Z3183,Z7334,Z3183,Z3183⟩⟩,⟨⟨Z768,(R Z4300 u56 56),Z768,Z768⟩,⟨Z1621,Z5259,Z1621,Z1621⟩,⟨Z2560,Z6899,Z2560,Z2560⟩,⟨Z3308,(R (R Z7572 u21 21) u85 85),Z3308,Z3308⟩⟩,⟨⟨(R u91 Z980 91),Z4488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),(R Z5499 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2790,Z7039,Z2790,Z2790⟩,⟨Z3593,(R (R Z7700 u47 47) u94 94),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3603,(R Z7733 u104 104),(R u1 Z4 1)⟩,⟨(R u52 Z1002 52),(R Z4498 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1894 101),Z5535,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2795,(R Z7045 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u68 Z181 68),Z3864,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u72 Z1237 72),(R Z4634 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2157 108),Z6030,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2955 57),Z7203,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z509,(R Z4170 u14 14),Z509,Z509⟩,⟨(R u27 Z1403 27),(R Z5078 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6414 u21 21) u85 85),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3195,Z7353,Z3195,Z3195⟩⟩,⟨⟨(R Z774 u80 80),Z4310,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1628,Z5316,Z1628,Z1628⟩,⟨Z2584,(R Z6906 u94 94),Z2584,Z2584⟩,⟨Z3313,(R (R (R Z7578 u21 21) u85 85) u94 94),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7762 u47 47),(R u65 Z26 65)⟩,⟨Z1111,Z4532,Z1111,Z1111⟩,⟨(R Z1957 u104 104),Z5695,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2834,Z7094,Z2834,Z2834⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3891,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4666,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2205 108),(R Z6082 u47 47),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7225 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z565,Z4210,Z565,Z565⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5112 u14 14),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2411,Z6534,Z2411,Z2411⟩,⟨(R Z3236 u47 47),(R (R Z7491 u21 21) u85 85),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4356 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5380,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2633,Z6956,Z2633,Z2633⟩,⟨Z3378,(R (R Z7599 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3742,(R (R Z7803 u47 47) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1169 u21 21),Z4568,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5769,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2900,(R Z7118 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4100,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R Z1355 u94 94),Z4700,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2264 108),Z6146,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3111 57),Z7262,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z656,Z4244,Z656,Z656⟩,⟨(R Z1524 u14 14),(R Z5151 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2449,Z6592,Z2449,Z2449⟩,⟨Z3268,(R Z7513 u94 94),Z3268,Z3268⟩⟩,⟨⟨Z914,Z4412,Z914,Z914⟩,⟨Z1787,Z5441,Z1787,Z1787⟩,⟨(R u52 Z2667 52),Z6979,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3447,(R (R Z7630 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3814,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1203,Z4602,Z1203,Z1203⟩,⟨Z2126,Z5788,Z2126,Z2126⟩,⟨(R u121 Z2939 121),(R Z7146 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4132 u14 14),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1387 91),Z4732,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z6254,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3161,Z7319,Z3161,Z3161⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4278,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u91 Z1586 91),(R Z5184 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2532 121),(R Z6656 u47 47),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3297,(R Z7545 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z936,(R Z4454 u56 56),Z936,Z936⟩,⟨(R u52 Z1830 52),Z5472,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2753,(R (R Z7011 u47 47) u104 104),Z2753,Z2753⟩,⟨Z3563,(R Z7664 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,Z7739,(R u1 Z9 1)⟩,⟨Z1016,Z4506,Z1016,Z1016⟩,⟨(R u101 Z1898 101),(R Z5568 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2799,Z7051,Z2799,Z2799⟩⟩,⟨⟨(R u68 Z187 68),Z3874,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u72 Z1241 72),Z4642,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2161,Z6038,Z2161,Z2161⟩,⟨(R u121 Z2975 121),Z7209,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4178 u14 14),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R (R Z5084 u14 14) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2367,Z2367⟩,⟨Z3205,Z7364,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z784 16),Z4324,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1654 u94 94),Z5324,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2588 u116 116),(R Z6912 u47 47),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3317,(R (R (R (R Z7583 u21 21) u47 47) u85 85) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R Z7773 u104 104),(R u65 Z30 65)⟩,⟨Z1115,(R Z4540 u56 56),Z1115,Z1115⟩,⟨(R u37 Z1962 37),Z5732,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2841,(R (R Z7098 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z298,Z4060,Z298,Z298⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4674,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),Z6102,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7230 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4218,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1501,(R Z5117 u14 14),Z1501,Z1501⟩,⟨Z2417,Z6545,Z2417,Z2417⟩,⟨Z3245,(R (R (R Z7496 u21 21) u47 47) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z898,Z4368,Z898,Z898⟩,⟨(R Z1734 u38 38),(R Z5404 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2644 u116 116),(R (R Z6962 u21 21) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3385,(R (R Z7604 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R (R Z7809 u47 47) u104 104),(R u65 Z66 65)⟩,⟨Z1181,(R Z4576 u56 56),Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z5774,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7126 u94 94),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4108 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1363 27),Z4708,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2268 108),Z6163,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3132 121),(R Z7278 u47 47),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z668,Z4254,Z668,Z668⟩,⟨(R u27 Z1558 27),(R Z5155 u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2462 108),(R Z6606 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3276,Z7522,Z3276,Z3276⟩⟩,⟨⟨Z922,Z4424,Z922,Z922⟩,⟨Z1799,Z5454,Z1799,Z1799⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6993 u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3475,(R Z7644 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4610,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2138 u44 44),(R Z5847 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7151 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z488,(R Z4144 u14 14),Z488,Z488⟩,⟨(R u91 Z1391 91),(R Z4910 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z6270,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3174,(R (R Z7323 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z729 16),Z4286,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1596 91),(R Z5191 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2544 52),(R (R Z6888 u21 21) u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3301,(R Z7558 u47 47),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z964 91),Z4464,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5489,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7022 u47 47),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7745 u104 104),(R u1 Z18 1)⟩,⟨(R u68 Z1029 68),Z4516,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1903 101),Z5610,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2803,Z7065,Z2803,Z2803⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3880,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1245,Z4650,Z1245,Z1245⟩,⟨(R (R Z2193 u44 44) u47 47),Z6062,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 Z2979 121),(R (R Z7215 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4186 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),(R Z5091 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,(R (R Z6438 u21 21) u85 85),Z2371,Z2371⟩,⟨(R Z3209 u94 94),(R Z7371 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4336,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5357,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2592,(R Z6924 u104 104),Z2592,Z2592⟩,⟨Z3333,(R (R Z7588 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z7784,(R u65 Z34 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4548,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u101 Z1995 101),(R Z5739 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2854,(R (R Z7104 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R Z323 u8 8),Z4080,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1324,Z4682,Z1324,Z1324⟩,⟨(R u108 Z2256 108),(R (R Z6118 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3075 u44 44),(R Z7238 u94 94),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4228,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1507,(R Z5136 u14 14),Z1507,Z1507⟩,⟨Z2427,Z6564,Z2427,Z2427⟩,⟨Z3257,(R Z7501 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z905,Z4388,Z905,Z905⟩,⟨Z1752,Z5409,Z1752,Z1752⟩,⟨(R u52 Z2650 52),(R (R Z6968 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3413,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R Z7816 u104 104),(R u65 Z70 65)⟩,⟨Z1194,Z4584,Z1194,Z1194⟩,⟨(R u121 Z2100 121),Z5778,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2928 57),Z7134,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1378 91),(R Z4716 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),Z6194,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3142 121),(R (R Z7307 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z704,Z4262,Z704,Z704⟩,⟨(R u27 Z1565 27),(R (R Z5174 u14 14) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6612 u47 47) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R Z3285 u56 56),Z7528,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z927,Z4432,Z927,Z927⟩,⟨Z1813,Z5461,Z1813,Z1813⟩,⟨(R u37 Z2708 37),Z7000,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3508,Z7650,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3837,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1228,Z4618,Z1228,Z1228⟩,⟨(R u108 Z2144 108),Z5854,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2947 57),Z7162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z497,(R Z4152 u14 14),Z497,Z497⟩,⟨(R u27 Z1395 27),Z5010,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z6362,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,(R (R Z7329 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z764,Z4294,Z764,Z764⟩,⟨Z1606,Z5209,Z1606,Z1606⟩,⟨(R u52 Z2554 52),(R Z6893 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3305,(R (R Z7568 u21 21) u85 85),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z973 91),Z4472,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1881 37),Z5494,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7029 u47 47),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3579,(R Z7691 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7756,(R u65 Z22 65)⟩,⟨Z1107,Z4524,Z1107,Z1107⟩,⟨(R u101 Z1938 101),Z5666,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2824,(R Z7087 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1254,(R Z4658 u56 56),Z1254,Z1254⟩,⟨(R u108 Z2198 108),(R Z6071 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2998,(R (R (R Z7219 u21 21) u85 85) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z555 91),Z4194,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,(R Z5099 u14 14),Z1447,Z1447⟩,⟨Z2378,Z6460,Z2378,Z2378⟩,⟨Z3220,(R Z7390 u47 47),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z833 1),Z4348,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5376,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2598 52),Z6949,(R u52 Z2598 52),(R u52 Z2598 52)⟩,⟨Z3372,(R (R Z7594 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7789 u47 47),(R u1 Z42 1)⟩,⟨(R Z1147 u94 94),Z4560,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u101 Z1999 101),(R Z5748 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2858,(R Z7110 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z352,Z4092,Z352,Z352⟩,⟨Z1331,Z4690,Z1331,Z1331⟩,⟨(R u108 Z2260 108),Z6134,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3100 u116 116),Z7251,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z642 u14 14),Z4236,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1515,(R Z5145 u14 14),Z1515,Z1515⟩,⟨Z2432,Z6580,Z2432,Z2432⟩,⟨Z3262,(R Z7507 u47 47),Z3262,Z3262⟩⟩,⟨⟨Z909,Z4404,Z909,Z909⟩,⟨Z1763,Z5424,Z1763,Z1763⟩,⟨(R u52 Z2657 52),Z6973,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3437,(R (R Z7621 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3809,(R Z7836 u47 47),(R u1 Z101 1)⟩,⟨(R Z1198 u85 85),Z4594,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,(R Z5783 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2932 121),(R Z7140 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z455,(R Z4124 u14 14),Z455,Z455⟩,⟨(R u91 Z1382 91),Z4724,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,(R Z6214 u47 47),Z2276,Z2276⟩,⟨(R u121 Z3150 121),(R Z7312 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4270,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1572 27),(R Z5178 u14 14),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),(R Z6625 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3293,(R Z7534 u47 47),Z3293,Z3293⟩⟩,⟨⟨Z932,Z4446,Z932,Z932⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z7006,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3545,Z7657,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3859,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u72 Z1233 72),Z4626,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2150,(R Z5869 u56 56),Z2150,Z2150⟩,⟨(R u57 Z2951 57),Z7171,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z504,(R Z4162 u14 14),Z504,Z504⟩,⟨(R u27 Z1399 27),(R Z5059 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R (R Z6402 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3184,(R Z7338 u47 47),Z3184,Z3184⟩⟩,⟨⟨Z770,Z4302,Z770,Z770⟩,⟨(R u16 Z1622 16),Z5262,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2566,Z6900,Z2566,Z2566⟩,⟨Z3309,(R (R (R Z7573 u21 21) u47 47) u85 85),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z982 91),Z4490,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1890 101),Z5506,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2791,(R (R Z7040 u21 21) u85 85),Z2791,Z2791⟩,⟨Z3594,(R Z7702 u94 94),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7735,(R u1 Z5 1)⟩,⟨(R u52 Z1004 52),(R Z4500 u56 56),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1895 101),(R Z5538 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2796,Z7047,Z2796,Z2796⟩⟩,⟨⟨(R u72 (R u68 Z184 68) 72),Z3866,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1238,(R Z4636 u56 56),Z1238,Z1238⟩,⟨(R u108 Z2158 108),Z6031,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2956 57),(R Z7204 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z510,(R Z4172 u14 14),Z510,Z510⟩,⟨(R u27 Z1404 27),(R Z5081 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z6416 u21 21) u85 85),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3196,(R Z7354 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z775 u80 80),Z4312,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1641,Z5317,Z1641,Z1641⟩,⟨Z2585,Z6907,Z2585,Z2585⟩,⟨Z3314,(R (R (R Z7579 u21 21) u85 85) u94 94),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z7766,(R u65 Z27 65)⟩,⟨Z1112,Z4534,Z1112,Z1112⟩,⟨Z1958,Z5710,Z1958,Z1958⟩,⟨Z2837,(R (R Z7095 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u72 Z287 72),(R Z4052 u14 14),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4668,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,(R Z6084 u47 47),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7226 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4212,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1496 u94 94),(R Z5113 u14 14),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,Z6536,Z2412,Z2412⟩,⟨Z3239,(R (R Z7492 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z883,Z4360,Z883,Z883⟩,⟨Z1712,Z5381,Z1712,Z1712⟩,⟨Z2639,(R (R Z6959 u21 21) u85 85),Z2639,Z2639⟩,⟨Z3380,(R (R (R Z7600 u21 21) u47 47) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3743,(R Z7805 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1170 u21 21),Z4570,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5770 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7119 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4102,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R Z1356 u94 94),Z4702,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2265 108),Z6157,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3112 57),(R Z7266 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z660,Z4246,Z660,Z660⟩,⟨(R Z1526 u14 14),(R Z5152 u14 14),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u16 Z2450 16),Z6596,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3270,(R (R Z7514 u94 94) u104 104),Z3270,Z3270⟩⟩,⟨⟨Z918,Z4414,Z918,Z918⟩,⟨Z1788,Z5443,Z1788,Z1788⟩,⟨(R (R u52 Z2668 52) u56 56),(R Z6982 u94 94),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3469,(R Z7633 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3816,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1206,Z4604,Z1206,Z1206⟩,⟨Z2134,(R Z5819 u56 56),Z2134,Z2134⟩,⟨(R u121 Z2940 121),(R (R Z7147 u47 47) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z483,(R Z4138 u14 14),Z483,Z483⟩,⟨(R u91 Z1388 91),(R Z4904 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6258,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3166,(R (R Z7320 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z724,Z4280,Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z5187 u14 14) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R Z6678 u47 47),Z2537,Z2537⟩,⟨Z3298,(R Z7552 u47 47),Z3298,Z3298⟩⟩,⟨⟨(R u27 Z941 27),(R Z4456 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1846 108),(R Z5477 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2758,(R Z7013 u104 104),Z2758,Z2758⟩,⟨Z3564,(R Z7665 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,Z7740,(R u1 Z10 1)⟩,⟨(R u68 Z1018 68),Z4508,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1899 101),Z5591,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2800,(R (R Z7055 u21 21) u85 85),Z2800,Z2800⟩⟩,⟨⟨(R u68 Z191 68),Z3875,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1242,Z4644,Z1242,Z1242⟩,⟨Z2162,(R (R Z6049 u21 21) u85 85),Z2162,Z2162⟩,⟨(R u121 Z2976 121),(R Z7210 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4180 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R Z5085 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2368,Z2368⟩,⟨(R Z3206 u94 94),(R Z7365 u47 47),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u16 Z787 16),Z4326,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5333,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2589 u116 116),Z6918,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3322,(R (R (R Z7585 u21 21) u85 85) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7774 u104 104),(R u65 Z31 65)⟩,⟨Z1134,Z4542,Z1134,Z1134⟩,⟨(R u37 Z1970 37),(R Z5734 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2842,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2842,Z2842⟩⟩,⟨⟨Z300,Z4068,Z300,Z300⟩,⟨Z1307,Z4676,Z1307,Z1307⟩,⟨(R u108 Z2253 108),Z6105,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3052,Z7232,Z3052,Z3052⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4220,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1502,(R Z5125 u14 14),Z1502,Z1502⟩,⟨Z2418,Z6546,Z2418,Z2418⟩,⟨Z3246,(R (R Z7498 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z901,Z4372,Z901,Z901⟩,⟨(R Z1735 u38 38),Z5405,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2645 u116 116),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3386,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z7810 u47 47) u104 104),(R u65 Z67 65)⟩,⟨Z1183,Z4578,Z1183,Z1183⟩,⟨(R u57 Z2076 57),(R Z5775 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7128,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4110,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1365 27),(R Z4710 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2269 108),Z6166,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3136 121),(R Z7284 u47 47),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z669,Z4256,Z669,Z669⟩,⟨(R u27 Z1559 27),(R Z5156 u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,(R Z6607 u104 104),Z2464,Z2464⟩,⟨Z3277,(R Z7523 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z924,Z4426,Z924,Z924⟩,⟨Z1801,Z5457,Z1801,Z1801⟩,⟨Z2700,(R Z6996 u47 47),Z2700,Z2700⟩,⟨Z3489,Z7646,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4612,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),(R Z5848 u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2944 121),(R Z7158 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z491,(R Z4146 u14 14),Z491,Z491⟩,⟨(R u91 Z1392 91),(R Z4914 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z6274 u47 47),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3175,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z732 16),Z4288,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1597 91),(R Z5192 u14 14),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,(R Z6890 u94 94),Z2548,Z2548⟩,⟨Z3302,(R Z7559 u47 47),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z967 91),Z4466,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),(R Z5490 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7024,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3574,(R Z7679 u47 47),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7746 u104 104),(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),Z4518,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1904 101),Z5616,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2804,(R (R Z7082 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3881,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u72 Z1246 72),Z4652,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R Z2194 u44 44),Z6066,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7216 u21 21) u85 85) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4188 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R Z5092 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,(R (R Z6440 u21 21) u85 85),Z2374,Z2374⟩,⟨(R Z3210 u94 94),(R (R Z7372 u47 47) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4340,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1659,Z5360,Z1659,Z1659⟩,⟨(R Z2593 u116 116),(R Z6927 u47 47),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3337,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7785,Z35⟩,⟨(R Z1144 u85 85),Z4550,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1996 101),Z5740,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2855,(R (R Z7105 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R Z324 u8 8),Z4084,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1327,Z4684,Z1327,Z1327⟩,⟨(R u108 Z2257 108),(R (R Z6120 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3090 108),(R Z7239 u94 94),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4230,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1509,(R Z5138 u14 14),Z1509,Z1509⟩,⟨Z2429,(R Z6570 u104 104),Z2429,Z2429⟩,⟨Z3258,Z7502,Z3258,Z3258⟩⟩,⟨⟨Z906,Z4396,Z906,Z906⟩,⟨Z1760,(R Z5412 u56 56),Z1760,Z1760⟩,⟨(R u52 Z2651 52),(R (R Z6969 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3415,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R Z7817 u104 104),(R u65 Z71 65)⟩,⟨(R Z1195 u85 85),Z4586,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5779 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z7135,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4118,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R Z4718 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2273 108),(R Z6202 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3143 121),(R Z7309 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z706,Z4264,Z706,Z706⟩,⟨(R u27 Z1566 27),(R Z5175 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R Z6617 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3288 u56 56),Z7529,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z929,Z4436,Z929,Z929⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R u37 Z2712 37),(R Z7001 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3538,(R Z7652 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3841,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1229,Z4620,Z1229,Z1229⟩,⟨(R u108 Z2145 108),(R Z5857 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2948 57),(R Z7164 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z498,(R Z4154 u14 14),Z498,Z498⟩,⟨(R u27 Z1396 27),(R Z5017 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z6366,Z2325,Z2325⟩,⟨Z3181,(R (R Z7330 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z765,Z4296,Z765,Z765⟩,⟨(R u16 Z1609 16),Z5216,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u52 Z2555 52),(R Z6896 u47 47),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3306,(R (R Z7569 u21 21) u85 85),Z3306,Z3306⟩⟩,⟨⟨(R u91 Z977 91),Z4476,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z5496,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2781,(R Z7030 u47 47),Z2781,Z2781⟩,⟨Z3589,(R Z7696 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7757,(R u65 Z23 65)⟩,⟨Z1108,Z4526,Z1108,Z1108⟩,⟨(R u101 Z1939 101),Z5669,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2827 u56 56),Z7089,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3885,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4660 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2200 108),(R Z6072 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7221 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4196,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1469 u21 21),(R Z5101 u14 14),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2379,Z6472,Z2379,Z2379⟩,⟨(R Z3232 u47 47),Z7395,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨(R u1 Z840 1),Z4350,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5377,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2600 52),Z6950,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3373,(R (R Z7595 u21 21) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R Z7790 u47 47),(R u1 Z43 1)⟩,⟨Z1148,Z4562,Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R Z5749 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2887,(R Z7113 u47 47),Z2887,Z2887⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4094,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1347,Z4692,Z1347,Z1347⟩,⟨(R u108 Z2261 108),Z6136,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3105,(R Z7252 u47 47),Z3105,Z3105⟩⟩,⟨⟨(R Z643 u14 14),(R Z4238 u56 56),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1518,(R Z5146 u14 14),Z1518,Z1518⟩,⟨Z2433,(R Z6582 u47 47),Z2433,Z2433⟩,⟨Z3264,Z7509,Z3264,Z3264⟩⟩,⟨⟨Z910,(R Z4406 u56 56),Z910,Z910⟩,⟨Z1765,Z5431,Z1765,Z1765⟩,⟨(R u52 Z2661 52),(R Z6974 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3441,(R (R Z7622 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R Z7846 u47 47),(R u1 Z103 1)⟩,⟨Z1199,Z4596,Z1199,Z1199⟩,⟨Z2117,(R Z5785 u56 56),Z2117,Z2117⟩,⟨(R u121 Z2933 121),Z7142,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z459,(R Z4126 u14 14),Z459,Z459⟩,⟨(R u91 Z1383 91),Z4726,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2281 37),Z6238,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3155,Z7314,Z3155,Z3155⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4272,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u91 Z1580 91),(R (R Z5179 u14 14) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),(R Z6627 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3294,Z7537,Z3294,Z3294⟩⟩,⟨⟨Z933,Z4448,Z933,Z933⟩,⟨Z1819,Z5468,Z1819,Z1819⟩,⟨(R u101 Z2734 101),Z7007,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3546,Z7658,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3860,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1234,Z4628,Z1234,Z1234⟩,⟨(R u108 Z2154 108),(R Z5870 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2952 57),Z7174,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z506,(R Z4164 u14 14),Z506,Z506⟩,⟨(R u27 Z1400 27),(R Z5062 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2350 u38 38),(R (R (R Z6406 u21 21) u85 85) u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3186,Z7341,Z3186,Z3186⟩⟩,⟨⟨(R Z771 u80 80),Z4304,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1623 16),(R Z5264 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2573,Z6903,Z2573,Z2573⟩,⟨Z3310,(R (R Z7575 u21 21) u85 85),Z3310,Z3310⟩⟩,⟨⟨Z985,Z4492,Z985,Z985⟩,⟨(R u101 Z1891 101),Z5507,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2792,Z7041,Z2792,Z2792⟩,⟨Z3598,(R Z7703 u94 94),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R Z7736 u47 47),(R u1 Z6 1)⟩,⟨(R u52 Z1007 52),Z4502,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1896 101),Z5544,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R Z7048 u47 47),Z2797,Z2797⟩⟩,⟨⟨(R u72 (R u68 Z185 68) 72),Z3868,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u72 Z1239 72),Z4638,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2159 108),Z6032,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2973 121),Z7205,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z511,(R (R Z4174 u14 14) u56 56),Z511,Z511⟩,⟨(R u91 Z1421 91),(R Z5082 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2358,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2358,Z2358⟩,⟨Z3198,(R Z7357 u47 47),Z3198,Z3198⟩⟩,⟨⟨Z776,Z4318,Z776,Z776⟩,⟨Z1650,Z5320,Z1650,Z1650⟩,⟨Z2586,(R Z6909 u104 104),Z2586,Z2586⟩,⟨Z3315,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7770 u104 104),(R u65 Z28 65)⟩,⟨Z1113,Z4536,Z1113,Z1113⟩,⟨(R u37 Z1959 37),(R Z5713 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R (R (R Z7096 u21 21) u85 85) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z288 72),Z4056,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4670,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z6096,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7228,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4214,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5115 u14 14),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2414,(R Z6538 u104 104),Z2414,Z2414⟩,⟨Z3240,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3240,Z3240⟩⟩,⟨⟨Z894,Z4364,Z894,Z894⟩,⟨Z1726,(R Z5399 u56 56),Z1726,Z1726⟩,⟨(R Z2641 u116 116),(R (R (R Z6960 u21 21) u85 85) u94 94),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3382,(R (R Z7602 u21 21) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3746,(R Z7806 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1173,Z4572,Z1173,Z1173⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5771,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7122 u94 94),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨Z1357,Z4704,Z1357,Z1357⟩,⟨(R u108 Z2266 108),Z6159,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3117 57),(R (R Z7267 u47 47) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z665,Z4250,Z665,Z665⟩,⟨Z1553,(R (R Z5153 u14 14) u56 56),Z1553,Z1553⟩,⟨(R u16 Z2451 16),Z6598,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3271,(R Z7516 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z920,Z4416,Z920,Z920⟩,⟨Z1789,Z5444,Z1789,Z1789⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z6983 u94 94),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3470,(R Z7640 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3817,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1212,(R Z4606 u56 56),Z1212,Z1212⟩,⟨Z2135,Z5829,Z2135,Z2135⟩,⟨(R u121 Z2941 121),(R Z7149 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4140 u14 14),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1389 91),(R Z4906 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z6260,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,(R (R (R Z7321 u21 21) u85 85) u94 94),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z725 16),Z4282,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1591 91),(R (R Z5188 u14 14) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z6884,Z2541,Z2541⟩,⟨Z3299,Z7554,Z3299,Z3299⟩⟩,⟨⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u68 Z1848 68),Z5479,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2762,(R Z7014 u104 104),Z2762,Z2762⟩,⟨Z3569,(R Z7673 u47 47),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R Z7742 u104 104),(R u1 Z11 1)⟩,⟨Z1026,Z4512,Z1026,Z1026⟩,⟨(R u101 Z1901 101),(R Z5594 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2801,(R Z7060 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3876,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1243 72),Z4646,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2168,(R (R Z6050 u21 21) u85 85),Z2168,Z2168⟩,⟨(R u121 Z2977 121),Z7212,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4182 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),(R Z5089 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2369,(R (R Z6426 u21 21) u85 85),Z2369,Z2369⟩,⟨(R Z3207 u94 94),Z7367,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 Z796 16),Z4328,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5341,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2590 u116 116),(R (R Z6919 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3326,(R (R (R Z7586 u21 21) u85 85) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R Z7775 u104 104),(R u65 Z32 65)⟩,⟨Z1137,Z4544,Z1137,Z1137⟩,⟨(R u37 Z1971 37),Z5735,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R (R Z7101 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R Z321 u8 8),Z4076,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1319,(R Z4678 u56 56),Z1319,Z1319⟩,⟨(R u108 Z2254 108),Z6106,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u52 Z3063 52),(R Z7233 u47 47),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u68 Z605 68),Z4222,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1504,(R Z5127 u14 14),Z1504,Z1504⟩,⟨Z2420,(R Z6550 u47 47),Z2420,Z2420⟩,⟨Z3247,(R (R Z7499 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z903,Z4380,Z903,Z903⟩,⟨(R Z1737 u38 38),Z5406,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2646,(R (R Z6965 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3388,(R (R (R (R Z7607 u21 21) u47 47) u85 85) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R (R Z7811 u47 47) u104 104),(R u65 Z68 65)⟩,⟨Z1184,Z4580,Z1184,Z1184⟩,⟨(R u121 Z2093 121),Z5776,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R Z7129 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1372 27),(R Z4712 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2270 108),Z6178,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3137 121),(R Z7285 u47 47),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z670,Z4258,Z670,Z670⟩,⟨(R u27 Z1560 27),(R Z5163 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2467 108),(R Z6608 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3280,Z7525,Z3280,Z3280⟩⟩,⟨⟨Z925,Z4428,Z925,Z925⟩,⟨Z1811,Z5459,Z1811,Z1811⟩,⟨(R u37 Z2703 37),Z6998,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3491,(R Z7647 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4614,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2141 u44 44),(R Z5849 u56 56),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2945 121),Z7160,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z492,(R Z4148 u14 14),Z492,Z492⟩,⟨(R u91 Z1393 91),(R Z4933 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z6282,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3178,(R (R Z7326 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z761,Z4290,Z761,Z761⟩,⟨(R u91 Z1598 91),Z5193,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2552 52),Z6891,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3303,(R Z7560 u47 47),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z970 91),Z4468,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z5491,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7025,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3575,(R Z7680 u47 47),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7747 u104 104),(R u65 Z20 65)⟩,⟨Z1095,Z4520,Z1095,Z1095⟩,⟨(R u101 Z1936 101),Z5636,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2805,Z7083,Z2805,Z2805⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3882,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1247 72),Z4654,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R Z2195 u44 44) u47 47),Z6068,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨(R u121 Z2981 121),(R (R Z7217 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4190,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R Z5095 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,(R (R Z6444 u21 21) u85 85),Z2376,Z2376⟩,⟨Z3211,(R Z7374 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4342,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5366,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,Z6930,Z2594,Z2594⟩,⟨Z3339,(R (R Z7591 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7786,(R u1 Z40 1)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4552,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z1997 101),(R Z5743 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2856,Z7108,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z334 72),Z4088,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1329,Z4686,Z1329,Z1329⟩,⟨(R u108 Z2258 108),Z6124,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3094 108),Z7248,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z618,Z4232,Z618,Z618⟩,⟨Z1511,(R Z5141 u14 14),Z1511,Z1511⟩,⟨Z2430,(R Z6572 u104 104),Z2430,Z2430⟩,⟨Z3259,Z7503,Z3259,Z3259⟩⟩,⟨⟨Z907,Z4400,Z907,Z907⟩,⟨Z1761,Z5415,Z1761,Z1761⟩,⟨(R u52 Z2655 52),(R (R Z6970 u21 21) u85 85),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3432,(R (R (R Z7618 u21 21) u47 47) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3803,(R Z7834 u47 47),Z88⟩,⟨(R Z1196 u85 85),Z4588,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),Z5780,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z7136,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),(R Z4720 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2274 108),(R Z6204 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3144 121),Z7310,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z715,Z4266,Z715,Z715⟩,⟨(R u27 Z1570 27),(R Z5176 u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2511,(R Z6619 u104 104),Z2511,Z2511⟩,⟨Z3291,(R Z7531 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z930,Z4442,Z930,Z930⟩,⟨Z1815,Z5463,Z1815,Z1815⟩,⟨(R Z2722 u21 21),Z7003,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3539,Z7654,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3854,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u72 Z1230 72),Z4622,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2147 108),Z5860,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2949 57),(R Z7165 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z499,(R Z4156 u14 14),Z499,Z499⟩,⟨(R u27 Z1397 27),Z5020,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,(R Z6382 u47 47),Z2329,Z2329⟩,⟨Z3182,(R (R Z7331 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z766,(R Z4298 u56 56),Z766,Z766⟩,⟨(R u16 Z1620 16),Z5258,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2557 52),Z6898,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3307,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3307,Z3307⟩⟩,⟨⟨(R u91 Z979 91),Z4480,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5497,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2784,Z7036,Z2784,Z2784⟩,⟨Z3591,(R Z7699 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z7758,(R u65 Z24 65)⟩,⟨Z1109,Z4528,Z1109,Z1109⟩,⟨(R u101 Z1940 101),Z5671,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2829 u56 56),(R Z7090 u47 47),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3887,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4662,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),Z6078,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7222 u21 21) u47 47) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4206,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,(R Z5104 u14 14),Z1470,Z1470⟩,⟨Z2380,(R Z6494 u94 94),Z2380,Z2380⟩,⟨Z3233,(R (R Z7489 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z859 65),Z4352,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5378 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2604 52),(R Z6951 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3375,(R (R Z7596 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,Z7794,(R u1 Z44 1)⟩,⟨Z1156,Z4564,Z1156,Z1156⟩,⟨Z2016,Z5760,Z2016,Z2016⟩,⟨Z2889,Z7115,Z2889,Z2889⟩⟩,⟨⟨(R u72 Z382 72),Z4096,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1353,(R Z4696 u56 56),Z1353,Z1353⟩,⟨(R u108 Z2262 108),(R Z6138 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3106 57),Z7254,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z647,(R Z4240 u56 56),Z647,Z647⟩,⟨(R Z1521 u14 14),(R Z5147 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2434,(R Z6584 u47 47),Z2434,Z2434⟩,⟨Z3265,Z7510,Z3265,Z3265⟩⟩,⟨⟨Z911,(R Z4408 u56 56),Z911,Z911⟩,⟨Z1773,Z5432,Z1773,Z1773⟩,⟨(R u52 Z2662 52),Z6976,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3443,(R (R (R Z7624 u21 21) u47 47) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z7848 u47 47),(R u1 Z104 1)⟩,⟨Z1201,Z4598,Z1201,Z1201⟩,⟨Z2122,Z5786,Z2122,Z2122⟩,⟨(R u121 Z2934 121),Z7143,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z475,(R Z4128 u14 14),Z475,Z475⟩,⟨(R u91 Z1384 91),Z4728,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2284 37),(R (R Z6242 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,(R Z7315 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4274,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u91 Z1584 91),(R Z5180 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),(R Z6628 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3295,(R Z7540 u104 104),Z3295,Z3295⟩⟩,⟨⟨Z934,Z4450,Z934,Z934⟩,⟨(R u52 Z1821 52),(R Z5469 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2738 101),Z7008,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3550,(R Z7661 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3861,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨(R u72 Z1235 72),Z4630,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2155 108),(R Z5871 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2953 57),(R (R Z7175 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z507,(R Z4166 u14 14),Z507,Z507⟩,⟨(R u27 Z1401 27),(R Z5066 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R (R Z6408 u21 21) u85 85) u94 94),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3187,(R Z7343 u94 94),Z3187,Z3187⟩⟩,⟨⟨(R Z772 u80 80),Z4306,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1625 16),(R Z5273 u56 56),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2574,(R (R Z6904 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3311,(R (R Z7576 u21 21) u85 85),Z3311,Z3311⟩⟩,⟨⟨Z989,Z4494,Z989,Z989⟩,⟨(R u101 Z1892 101),Z5508,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2793,(R Z7042 u94 94),Z2793,Z2793⟩,⟨Z3599,(R Z7704 u94 94),Z3599,Z3599⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34574 ok34574)
