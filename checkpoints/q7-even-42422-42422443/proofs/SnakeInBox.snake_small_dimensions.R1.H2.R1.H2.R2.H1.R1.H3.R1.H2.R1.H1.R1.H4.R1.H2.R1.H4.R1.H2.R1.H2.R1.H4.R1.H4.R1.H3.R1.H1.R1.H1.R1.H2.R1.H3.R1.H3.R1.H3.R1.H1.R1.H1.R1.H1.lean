import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s21303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014319756378152) (lf 57349) (lf 57349)) (node (lf 11216124835161333661736) (lf 9372026976508780085344) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1008923978503880856) (lf 8117450201319434911804) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16846250171)) (node (node (lf 10671480967) (lf 1080981571400237142) (lf 10671480967) (lf 10671480967)) (node (lf 35738222026805) (lf 9445732841830971326476) (lf 35738222026805) (lf 35738222026805)) (lf 8265145767599913156766) (lf 70926889525345)) (node (node (lf 52228882915343) (lf 9150593952646429409308) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 1441840) (lf 1581121) (lf 1581121)) (lf 7584129065) (lf 3309873)) (node (node (lf 3288670245) (lf 9298276000423524368428) (lf 3288670245) (lf 3288670245)) (node (lf 7449862223) (lf 120957285662756) (lf 7449862223) (lf 7449862223)) (lf 7584210993) (lf 3482023))) (node (node (node (lf 1335435) (lf 109964250480692) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 90169349013516) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 8781641079862801956934) (lf 14832853147) (lf 14832853147)) (lf 139105067180253)) (node (node (lf 10671562903) (lf 1080990367493259366) (lf 10671562903) (lf 10671562903)) (node (lf 33538661785629) (lf 8707556835206096961550) (lf 33538661785629) (lf 33538661785629)) (lf 17248821471) (lf 141304224751857)) (node (node (lf 4362313753) (lf 9150368779262130241576) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620096901296) (lf 120958896275516) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 68727060930667) (lf 3522875)) (node (node (lf 59927477755949) (lf 9150611980239078457396) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 8707863092075386617892) (lf 14430150867) (lf 14430150867)) (lf 1007733) (lf 3539325))) (node (node (node (lf 107763146522757) (lf 1008911878976176192) (lf 107763146522757) (lf 107763146522757)) (node (lf 1368215) (lf 8707601870102859120652) (lf 1368215) (lf 1368215)) (lf 12839492372788973043740) (lf 9335178535360133824700)) (node (node (lf 120407194837147) (lf 6862945485923151052828) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472885) (lf 8707655914397899292686) (lf 139101174472885) (lf 139101174472885)) (lf 64328208785445) (lf 3318163)) (node (node (lf 88255274414894044227608610) (lf 1144024267790204968) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027664488512300269574) (lf 130856648556636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1135039063399416036) (lf 3342663)) (node (node (lf 1062952877965025444) (lf 9371954901322555981888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16443416773) (lf 130854501072956) (lf 16443416773) (lf 16443416773)) (lf 8389566549) (lf 864776899690758172))) (node (node (node (lf 106507) (lf 126457260105830) (lf 106507) (lf 106507)) (node (lf 16711622837) (lf 8117414146134136815628) (lf 16711622837) (lf 16711622837)) (lf 105785658228184424664186958) (lf 1153061708313116862)) (node (node (lf 103914386186381) (lf 9371720694350722990108) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 107762474844186) (lf 4228341807) (lf 4228341807)) (lf 7449927751) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 9371756731943835041836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 7231970438291049119770) (lf 1794255) (lf 1794255)) (lf 140203907735759) (lf 3539287)) (node (node (lf 1071961176731410598) (lf 1144037464077221984) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101255881) (lf 130856782774366) (lf 15101255881) (lf 15101255881)) (lf 17249018101) (lf 1008913529518686238)))) (node (node (node (node (lf 286727) (lf 1035935128222482476) (lf 286727) (lf 286727)) (node (lf 12953460911) (lf 9298276037806919712880) (lf 12953460911) (lf 12953460911)) (node (lf 1117015867118911640) (lf 8191246189211708604484) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926889607261)) (node (node (lf 11879440525) (lf 1035951072684589152) (lf 11879440525) (lf 11879440525)) (node (lf 33539064504365) (lf 1163278) (lf 33539064504365) (lf 33539064504365)) (lf 6510338141) (lf 70926621089857)) (node (node (lf 122606218043535) (lf 8855473069064303984668) (lf 122606218043535) (lf 122606218043535)) (node (lf 8657575993) (lf 1802332) (lf 8657575993) (lf 8657575993)) (lf 1621357445350457384) (lf 3506485)) (node (node (lf 401449) (lf 1144024268192858158) (lf 401449) (lf 401449)) (node (lf 16040714439) (lf 140748495257636) (lf 16040714439) (lf 16040714439)) (lf 7584194609) (lf 3252619))) (node (node (node (lf 1597603) (lf 1035935128759353396) (lf 1597603) (lf 1597603)) (node (lf 103916265447589) (lf 120955675049996) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 9445732873716808532038) (lf 14698569883) (lf 14698569883)) (lf 141304224719069)) (node (node (lf 14429642899) (lf 1117024658312331376) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187765) (lf 7231862345302922264590) (lf 106115557187765) (lf 106115557187765)) (lf 6913040483) (lf 141304224686273)) (node (node (lf 1297089471254331416) (lf 8855274917277769089064) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1614019) (lf 120959433146436) (lf 1614019) (lf 1614019)) (lf 68727060930605) (lf 3440961)) (node (node (lf 59927477723149) (lf 8486511182484352008250) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 103365904662576) (lf 14430134419) (lf 14430134419)) (lf 2007267) (lf 3441023))) (node (node (node (lf 581639) (lf 1080969473014235200) (lf 581639) (lf 581639)) (node (lf 3825639465) (lf 120955675049996) (lf 3825639465) (lf 3825639465)) (lf 139103322218653) (lf 14093889002893577404510)) (node (node (lf 8043618171440365453450) (lf 8264898035527627112476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103915996946589) (lf 8191237152325639897102) (lf 103915996946589) (lf 103915996946589)) (lf 134706081079493) (lf 3211529)) (node (node (lf 125905424130211) (lf 8855446054063609479208) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489772093634) (lf 140752387571806) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1135039063399366828) (lf 3211601)) (node (node (lf 11142112670088899641358) (lf 9298276011418640646208) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232641372183) (lf 122058944790596) (lf 52232641372183) (lf 52232641372183)) (lf 16980582645) (lf 1080949681804935196))) (node (node (node (lf 1171595) (lf 136352864755832) (lf 1171595) (lf 1171595)) (node (lf 12416524441) (lf 8781532961585907662860) (lf 12416524441) (lf 12416524441)) (lf 140202833862875) (lf 70927023841393)) (node (node (lf 103364630364300) (lf 8855247889082935050268) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523341871) (lf 130852219371546) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 3162395)) (node (node (lf 3154452519) (lf 9371783753541599313964) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 8191237158922709663770) (lf 1925315) (lf 1925315)) (lf 140203773452463) (lf 3162463)) (node (node (lf 1450033) (lf 1144039663100477540) (lf 1450033) (lf 1450033)) (node (lf 14430052505) (lf 7231970450385677025328) (lf 14430052505) (lf 14430052505)) (lf 2056315) (lf 1144021518340046878)))) (node (node (node (node (lf 1204357) (lf 109964250431534) (lf 1204357) (lf 1204357)) (node (lf 11879686313) (lf 78074720927756) (lf 11879686313) (lf 11879686313)) (node (lf 6241869851) (lf 8781641078763290329156) (lf 6241869851) (lf 6241869851)) (lf 114852675792889672658419772)) (node (node (lf 1441934) (lf 1117015865977405536) (lf 1441934) (lf 1441934)) (node (lf 68723570860077) (lf 122055320911886) (lf 68723570860077) (lf 68723570860077)) (lf 794719) (lf 141304359002353)) (node (node (lf 999903581552459926) (lf 9298275991627431346204) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728441) (lf 2097280) (lf 141300197728441) (lf 141300197728441)) (lf 7449976939) (lf 3424567)) (node (node (lf 96768366002340) (lf 8412580087702768582708) (lf 96768366002340) (lf 96768366002340)) (node (lf 16040714383) (lf 8191147092427720228900) (lf 16040714383) (lf 16040714383)) (lf 8657969201) (lf 3449251))) (node (node (node (lf 303109) (lf 878307492936286266) (lf 303109) (lf 303109)) (node (lf 134152768102564) (lf 140746884644876) (lf 134152768102564) (lf 134152768102564)) (node (lf 53332555816989) (lf 9445732885811436437596) (lf 53332555816989) (lf 53332555816989)) (lf 141304224522429)) (node (node (lf 204823) (lf 1135043454868357240) (lf 204823) (lf 204823)) (node (lf 103916399665325) (lf 107761669537806) (lf 103916399665325) (lf 103916399665325)) (lf 15504007331) (lf 141303956119745)) (node (node (lf 15235063971) (lf 9150449844055423057960) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 140750642741316) (lf 1613893) (lf 1613893)) (lf 13429788193594314407980) (lf 3195205)) (node (node (lf 103915728511117) (lf 1035937878343729216) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308438262509879364) (lf 122057602613296) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1859795) (lf 878294296514854936))) (node (node (node (lf 13355835527) (lf 1135012668542779456) (lf 13355835527) (lf 13355835527)) (node (lf 4362543129) (lf 140746884644876) (lf 4362543129) (lf 4362543129)) (lf 1135030266232520860) (lf 141304358985967)) (node (node (lf 4093878299) (lf 9297915703657241051164) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697948) (lf 8191246159524894654478) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1099008066820260036) (lf 3326217)) (node (node (lf 125905692598437) (lf 8855473075661373751336) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 7231862351899992031258) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110621361578709332567834702) (lf 3342673)) (node (node (lf 97318524477583) (lf 1080980472224153684) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134471) (lf 122059079008326) (lf 14430134471) (lf 14430134471)) (lf 16980549861) (lf 1135014318951071772))) (node (node (node (lf 1206988890263601156) (lf 139651399532611) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1414197357364871227) (lf 8781541968785162420236) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 140202833862863) (lf 70927023808609)) (node (node (lf 990895282651873420) (lf 9150422815860589019164) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 103365099356196) (lf 12953575583) (lf 12953575583)) (lf 1071983720075411622) (lf 3326241)) (node (node (lf 15503532199) (lf 9298023798844391161900) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 8707854079378573721626) (lf 1695823) (lf 1695823)) (lf 9372026984762365821102) (lf 3514795)) (node (node (lf 62126769446959) (lf 1117024662405972080) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101239449) (lf 8707746005082144538672) (lf 15101239449) (lf 15101239449)) (lf 8523833403) (lf 878304193193394216)))) (node (node (node (node (lf 1204359) (lf 1080971124630487086) (lf 1204359) (lf 1204359)) (node (lf 132504104607913) (lf 8190993956846249820172) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255135771) (lf 8781713136357328388164) (lf 8255135771) (lf 8255135771)) (lf 114852675792886373586534460)) (node (node (lf 2080579607) (lf 1144037463741677664) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311925) (lf 6051225688587089690638) (lf 68723839311925) (lf 68723839311925)) (lf 8657838173) (lf 141304358969569)) (node (node (lf 6509813789) (lf 1144024267119116318) (lf 6509813789) (lf 6509813789)) (node (lf 9445602264933595545776) (lf 129754184122416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16846266603) (lf 3359035)) (node (node (lf 33538393350181) (lf 1144024268595511348) (lf 33538393350181) (lf 33538393350181)) (node (lf 184725470445646) (lf 8191246171619522560036) (lf 184725470445646) (lf 184725470445646)) (lf 141303419347121) (lf 3391869))) (node (node (node (lf 4630814725) (lf 1144021520219095098) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 9445426597056309575692) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 8781713150650979549278) (lf 68725718556701) (lf 68725718556701)) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 1144052856904466556) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021037) (lf 129751902421006) (lf 139100906021037) (lf 139100906021037)) (lf 6778806341) (lf 9482770506747171569856)) (node (node (lf 29140078370853) (lf 1026930677478359080) (lf 29140078370853) (lf 29140078370853)) (node (lf 954873085387358340) (lf 130855172161606) (lf 954873085387358340) (lf 954873085387358340)) (lf 139104396091621) (lf 3342661)) (node (node (lf 130304812884133) (lf 8412724209487914467392) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916741) (lf 107764756545596) (lf 14295916741) (lf 14295916741)) (lf 8121131109) (lf 1080971123154092056))) (node (node (node (lf 145137145528324) (lf 116561655914580) (lf 145137145528324) (lf 145137145528324)) (node (lf 8120639513) (lf 8781442889593360089100) (lf 8120639513) (lf 8120639513)) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 4093878285) (lf 7084324429206577840156) (lf 4093878285) (lf 4093878285)) (node (lf 4362592315) (lf 8191345238716696985614) (lf 4362592315) (lf 4362592315)) (lf 9003074083391570215076) (lf 3260685)) (node (node (lf 125906229436549) (lf 6862999537914772619308) (lf 125906229436549) (lf 125906229436549)) (node (lf 876623) (lf 129752707727386) (lf 876623) (lf 876623)) (lf 132507192090855) (lf 3359063)) (node (node (lf 131403519221903) (lf 1035951073020133472) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101255893) (lf 129757136912476) (lf 15101255893) (lf 15101255893)) (lf 16443547829) (lf 878297595452440606))) (node (node (node (lf 774704907278172292) (lf 1080980471888609364) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1126004373065261210) (lf 8781641047976964751372) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 122610245099679) (lf 70927023611969)) (node (node (lf 6375596059) (lf 1080973872201596956) (lf 6375596059) (lf 6375596059)) (node (lf 17114325179) (lf 122056797306916) (lf 17114325179) (lf 17114325179)) (lf 8121098343) (lf 3408175)) (node (node (lf 15503581351) (lf 1080973873275338796) (lf 15503581351) (lf 15503581351)) (node (lf 647183) (lf 96768029491236) (lf 647183) (lf 647183)) (lf 7584211053) (lf 3244397)) (node (node (lf 62126769446953) (lf 8855446078252865290324) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101141145) (lf 8707854091473201627184) (lf 15101141145) (lf 15101141145)) (lf 16980598971) (lf 1026927928699289640))))) (node (node (node (node (node (lf 155653) (lf 1144021519011135528) (lf 155653) (lf 155653)) (node (lf 11879702701) (lf 9298276029010826690656) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867253227672) (lf 8117459208518689669180) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16846119099)) (node (node (lf 11745222791) (lf 1117010368419266646) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026797) (lf 8781713105571002810380) (lf 35738222026797) (lf 35738222026797)) (lf 9371954918371161129118) (lf 70926889525313)) (node (node (lf 87421577519247) (lf 9298167905236374257692) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362575921) (lf 1540156) (lf 4362575921) (lf 4362575921)) (lf 8120999977) (lf 3375413)) (node (node (lf 3288670245) (lf 9372062976718496792620) (lf 3288670245) (lf 3288670245)) (node (lf 6375989263) (lf 122056797306916) (lf 6375989263) (lf 6375989263)) (lf 8657969261) (lf 3391859))) (node (node (node (lf 1597579) (lf 954870335466537012) (lf 1597579) (lf 1597579)) (node (lf 11363716799950966136868) (lf 1146892) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14967070931) (lf 9445723866517553774662) (lf 14967070931) (lf 14967070931)) (lf 139105067180221)) (node (node (lf 10268893319) (lf 1117019164512288870) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810925) (lf 90169483231246) (lf 68723570810925) (lf 68723570810925)) (lf 17248821469) (lf 141304224751841)) (node (node (lf 6509797401) (lf 900818892795314216) (lf 6509797401) (lf 6509797401)) (node (lf 1597507) (lf 129754989428796) (lf 1597507) (lf 1597507)) (lf 68726792478765) (lf 3350935)) (node (node (lf 59926672416781) (lf 9371972909123995729972) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 8781650068370359042084) (lf 14698586323) (lf 14698586323)) (lf 1007699) (lf 3359103))) (node (node (node (lf 1105927) (lf 1008913531800387648) (lf 1105927) (lf 1105927)) (node (lf 104465954029718) (lf 103363488743436) (lf 104465954029718) (lf 104465954029718)) (lf 12839492374438441811996) (lf 9445872510601273245884)) (node (node (lf 6862900449933387776138) (lf 7084306414808068325404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557073053) (lf 7305757407988951777294) (lf 106115557073053) (lf 106115557073053)) (lf 130307497681093) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 8265096200508301541416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 140752253354076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080994218402152620) (lf 3162443)) (node (node (lf 1062946280693858444) (lf 9150666030031676768320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007206597) (lf 140750105870396) (lf 134705007206597) (lf 134705007206597)) (lf 8389566517) (lf 109961632899100))) (node (node (node (lf 122891) (lf 126457260564582) (lf 122891) (lf 122891)) (node (lf 12953526441) (lf 8117450174931155845132) (lf 12953526441) (lf 12953526441)) (lf 105784551419033653416149022) (lf 1148555359906676926)) (node (node (lf 121506572230797) (lf 6862999529118679597084) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 108861986488346) (lf 4228341791) (lf 4228341791)) (lf 6912794663) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 7084387488397454164012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 7305757414586021543962) (lf 1925327) (lf 1925327)) (lf 140203907735727) (lf 3195229)) (node (node (lf 1071953480082833550) (lf 1035953272043389028) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711950551) (lf 140752387571806) (lf 16711950551) (lf 16711950551)) (lf 16712114361) (lf 1026927928028200990)))) (node (node (node (node (lf 548883) (lf 1080971124496269356) (lf 548883) (lf 548883)) (node (lf 132504104607919) (lf 9372063014101892137072) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 9445624786226239815748) (lf 1794139) (lf 1794139)) (lf 70926889492573)) (node (node (lf 1163404) (lf 1080987065200279648) (lf 1163404) (lf 1163404)) (node (lf 33539064504349) (lf 107761669537806) (lf 33539064504349) (lf 33539064504349)) (lf 70925010329693) (lf 70926620958785)) (node (node (lf 122608365592719) (lf 9150620974244193681436) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575985) (lf 1818718) (lf 8657575985) (lf 8657575985)) (lf 1621361843396968488) (lf 3522869)) (node (node (lf 97318121824421) (lf 7084387492795500675124) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165199) (lf 7231916400593078714404) (lf 13893165199) (lf 13893165199)) (lf 1056881) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 1080971125033140276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103366442524836) (lf 122055186694156) (lf 103366442524836) (lf 103366442524836)) (node (lf 16846119067) (lf 9445795924111591833670) (lf 16846119067) (lf 16846119067)) (lf 141304224719037)) (node (node (lf 14429708439) (lf 1117024662070427760) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187757) (lf 8191093037137563779086) (lf 106115557187757) (lf 106115557187757)) (lf 7181475939) (lf 141304224555201)) (node (node (lf 1297089473536049180) (lf 900825489865179176) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1630403) (lf 122058944790596) (lf 1630403) (lf 1630403)) (lf 68726792429613) (lf 3522881)) (node (node (lf 103915728511141) (lf 8855446063959214129210) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 107763951239216) (lf 14698569875) (lf 14698569875)) (lf 2007251) (lf 3473791))) (node (node (node (lf 4764852231) (lf 1080971125838446656) (lf 4764852231) (lf 4764852231)) (node (lf 3825639449) (lf 122055186694156) (lf 3825639449) (lf 3825639449)) (lf 139103053717661) (lf 14093889002893577404478)) (node (node (lf 8043618172539877081226) (lf 8486258964412544385052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100905971885) (lf 8707745986390446866446) (lf 139100905971885) (lf 139100905971885)) (lf 134706081079461) (lf 3227913)) (node (node (lf 125905692565667) (lf 9150593959243499175976) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 130857722298476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 3244369)) (node (node (lf 11142328850567662002214) (lf 9372062987713613070400) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1540282755446358038) (lf 129755526299716) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16712114405) (lf 1080971123422527516))) (node (node (node (lf 1269899) (lf 136352865214584) (lf 1269899) (lf 1269899)) (node (lf 16711622825) (lf 9445615748240659480588) (lf 16711622825) (lf 16711622825)) (lf 123710025195679) (lf 70927023841377)) (node (node (lf 120956816408716) (lf 9297969746852769595420) (lf 120956816408716) (lf 120956816408716)) (node (lf 8523341855) (lf 140747824168986) (lf 8523341855) (lf 8523341855)) (lf 130857387704518) (lf 3195163)) (node (node (lf 6912548903) (lf 900825490133614636) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 9445615755937240875034) (lf 1925339) (lf 1925339)) (lf 9372026984762366017742) (lf 3211615)) (node (node (lf 26941189365801) (lf 1080990367828803686) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868569) (lf 7305793455477668479024) (lf 16711868569) (lf 16711868569)) (lf 8523849851) (lf 878296496611885096)))) (node (node (node (node (lf 1335429) (lf 1008913530592428078) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 7231763265011608305676) (lf 12953460909) (lf 12953460909)) (node (lf 8255168603) (lf 9445723865418042146884) (lf 8255168603) (lf 8255168603)) (lf 114852675792889672658288700)) (node (node (lf 1441932) (lf 1135030260728823904) (lf 1441932) (lf 1441932)) (node (lf 68723570860061) (lf 129751902421006) (lf 68723570860061) (lf 68723570860061)) (lf 8657838175) (lf 141304359002337)) (node (node (lf 999903581552459918) (lf 9372062967922403770396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728433) (lf 107763951239216) (lf 141300197728433) (lf 141300197728433)) (lf 8255299691) (lf 3473719)) (node (node (lf 101166882300070) (lf 1008916279774150708) (lf 101166882300070) (lf 101166882300070)) (node (lf 184725470445646) (lf 7305757420083579682852) (lf 184725470445646) (lf 184725470445646)) (lf 141303419363565) (lf 3539321))) (node (node (node (lf 565253) (lf 109964250529850) (lf 565253) (lf 565253)) (node (lf 134153036538020) (lf 6936669403027247153164) (lf 134153036538020) (lf 134153036538020)) (node (lf 68725987057749) (lf 8781713149551467921500) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069)) (node (node (lf 466969) (lf 1135043458626453624) (lf 466969) (lf 466969)) (node (lf 103916399665309) (lf 108861181181966) (lf 103916399665309) (lf 103916399665309)) (lf 15772442787) (lf 141303419248833)) (node (node (lf 15235080355) (lf 9371810772940340330536) (lf 15235080355) (lf 15235080355)) (node (lf 1459212463387459588) (lf 120959567364166) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 13429788193594314358828) (lf 3227973)) (node (node (lf 130304812916909) (lf 1080973874617516096) (lf 130304812916909) (lf 130304812916909)) (node (lf 1531287651155091538) (lf 129754184122416) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 137455329886418) (lf 109964250251288))) (node (node (node (lf 13355901063) (lf 1135014321366990912) (lf 13355901063) (lf 13355901063)) (node (lf 8120705081) (lf 7305703363693911605260) (lf 8120705081) (lf 8120705081)) (lf 1135028616763703452) (lf 141304358887647)) (node (node (lf 6241361947) (lf 9371702679952213475356) (lf 6241361947) (lf 6241361947)) (node (lf 9298010295745849426076) (lf 8707754993589701623822) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1099008066820260004) (lf 3178765)) (node (node (lf 125906229469349) (lf 9298239969427482083368) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 108861986488346) (lf 13490512069) (lf 13490512069)) (lf 110620845065368920025317422) (lf 3375445)) (node (node (lf 131403519221927) (lf 1144030867007455316) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038151) (lf 129755660517446) (lf 14967038151) (lf 14967038151)) (lf 16980549845) (lf 1144021518205829148))) (node (node (node (lf 9887652997285959254020) (lf 139651400097918) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11585104751533025091610) (lf 9445624755439914237964) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 123710025097375) (lf 70927023808577)) (node (node (lf 120958896808076) (lf 9297996768450533867548) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114341567) (lf 107763145932836) (lf 17114341567) (lf 17114341567)) (lf 7584145509) (lf 3195173)) (node (node (lf 11745419427) (lf 9371810775139363586092) (lf 11745419427) (lf 11745419427)) (node (lf 647239) (lf 9445723842328297963546) (lf 647239) (lf 647239)) (lf 9372026984762097385646) (lf 3211625)) (node (node (lf 35737416605737) (lf 1144046260170244208) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711852233) (lf 8117459201921619902512) (lf 16711852233) (lf 16711852233)) (lf 17114833147) (lf 878307491728326696)))) (node (node (node (node (lf 1335431) (lf 1116999921649516590) (lf 1335431) (lf 1335431)) (node (lf 16174686377) (lf 8707502790911056789516) (lf 16174686377) (lf 16174686377)) (node (lf 14967087323) (lf 9445795923012080205892) (lf 14967087323) (lf 14967087323)) (lf 141304224768237)) (node (node (lf 5838675991) (lf 1035953271707844708) (lf 5838675991) (lf 5838675991)) (node (lf 35738221912093) (lf 6936669404126758780942) (lf 35738221912093) (lf 35738221912093)) (lf 1056865) (lf 141304358969537)) (node (node (lf 4362330137) (lf 8855446048566051340318) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231151800) (lf 130853695766576) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943843) (lf 3391803)) (node (node (lf 26941055082509) (lf 8486511179185817124916) (lf 26941055082509) (lf 26941055082509)) (node (lf 22549495904) (lf 9445624768634053771300) (lf 22549495904) (lf 22549495904)) (lf 132507124990128) (lf 3416479))) (node (node (node (lf 11074117765) (lf 109964250579008) (lf 11074117765) (lf 11074117765)) (node (lf 1515671) (lf 90169349013516) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 9445804944504986124382) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513900345131196)) (node (node (lf 85232590831888008332066826) (lf 1144024266716463128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021021) (lf 7231916388498450808846) (lf 139100906021021) (lf 139100906021021)) (lf 7315693637) (lf 9482770506746634698944)) (node (node (lf 55528357437477) (lf 1035937876733116456) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026930679425286276) (lf 140750776959046) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507057823917) (lf 3162439)) (node (node (lf 130303739076749) (lf 8855446067257749012544) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785989) (lf 108864268189756) (lf 121510330785989) (lf 121510330785989)) (lf 8121131093) (lf 1116999920173121560))) (node (node (node (lf 145138219270148) (lf 117661167542358) (lf 145138219270148) (lf 145138219270148)) (node (lf 12953526453) (lf 9445525676248111906828) (lf 12953526453) (lf 12953526453)) (lf 53332690001951) (lf 1153061709118554334)) (node (node (lf 6241361933) (lf 8264916049926136627228) (lf 6241361933) (lf 6241361933)) (node (lf 4362592303) (lf 8781641049076476379150) (lf 4362592303) (lf 4362592303)) (lf 1099008066820014244) (lf 3293453)) (node (node (lf 6641602578041397330052) (lf 7084360466799689891884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 130852219371546) (lf 876635) (lf 876635)) (lf 140203907735787) (lf 3408215)) (node (node (lf 131403384938639) (lf 1080987069293920352) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150857) (lf 130856648556636) (lf 14430150857) (lf 14430150857)) (lf 16443416757) (lf 878300893987373086))) (node (node (node (lf 1171471) (lf 1117009268907638868) (lf 1171471) (lf 1171471)) (node (lf 137451571470490) (lf 9445723834631716569100) (lf 137451571470490) (lf 137451571470490)) (lf 140202699612319) (lf 70926889590897)) (node (node (lf 2080563215) (lf 1117002669220626460) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 129753378816036) (lf 12819226783) (lf 12819226783)) (lf 7584145449) (lf 3440943)) (node (node (lf 15503515783) (lf 1144024268058640428) (lf 15503515783) (lf 15503515783)) (node (lf 6375989319) (lf 103365099356196) (lf 6375989319) (lf 6375989319)) (lf 7584211053) (lf 3309933)) (node (node (lf 11216124826914795126824) (lf 8855446079352376918102) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711950489) (lf 8781641067768174051376) (lf 16711950489) (lf 16711950489)) (lf 17114816747) (lf 1035935127954047016))))) (node (node (node (node (node (lf 286725) (lf 109964250415148) (lf 286725) (lf 286725)) (node (lf 106114751783081) (lf 9372063005305799114848) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117010369560772760) (lf 8781641074365243818044) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9372081034554964132026)) (node (node (lf 11745353871) (lf 1135024766928781398) (lf 11745353871) (lf 11745353871)) (node (lf 35738222026781) (lf 9445804899425009385484) (lf 35738222026781) (lf 35738222026781)) (lf 9371950412022486253726) (lf 70926889394241)) (node (node (lf 105014032031887) (lf 9371954881531346681884) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567473) (lf 1605700) (lf 70922862567473) (lf 70922862567473)) (lf 8121098281) (lf 3391797)) (node (node (lf 3825541157) (lf 9372080991117006307372) (lf 3825541157) (lf 3825541157)) (node (lf 7449731087) (lf 129753378816036) (lf 7449731087) (lf 7449731087)) (lf 925805) (lf 3506547))) (node (node (node (lf 1335443) (lf 1008913530995081268) (lf 1335443) (lf 1335443)) (node (lf 1387172460931514421) (lf 103363488743436) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16846151899) (lf 8707863110767084290118) (lf 16846151899) (lf 16846151899)) (lf 139105067049149)) (node (node (lf 14429659287) (lf 1135033563021803622) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 6493992582353198022670) (lf 68723570810909) (lf 68723570810909)) (lf 140752589668572) (lf 141304224751809)) (node (node (lf 6510092317) (lf 8855247895680004816936) (lf 6510092317) (lf 6510092317)) (node (lf 565315) (lf 130854501072956) (lf 565315) (lf 565315)) (lf 68727060930661) (lf 3375425)) (node (node (lf 33538124849165) (lf 1035937877941076026) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 9445732855025110859812) (lf 14295916691) (lf 14295916691)) (lf 1666398940121808978) (lf 3383707))) (node (node (node (lf 122887) (lf 1026927930309902400) (lf 122887) (lf 122887)) (node (lf 1515577) (lf 107761535320076) (lf 1515577) (lf 1515577)) (lf 139103053766869) (lf 2089087)) (node (node (lf 8043492070650799079562) (lf 900812294920142876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472877) (lf 8117414147233648443406) (lf 139101174472877) (lf 139101174472877)) (lf 130307497681061) (lf 3383707)) (node (node (lf 88255274414891845003001860) (lf 8855392010868080934952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 129757271130206) (lf 127008023060679) (lf 127008023060679)) (lf 1135039063399415980) (lf 3195211)) (node (node (lf 1062952877763625100) (lf 9298239982621621616704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364932) (lf 108864805060676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852564565) (lf 109964250284060))) (node (node (node (lf 221195) (lf 131954818244720) (lf 221195) (lf 221195)) (node (lf 12953526425) (lf 8191237151226128269324) (lf 12953526425) (lf 12953526425)) (lf 105785658228184424664121374) (lf 2105473)) (node (node (lf 121508719730843) (lf 7084360458003596869660) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341883) (lf 120956614574106) (lf 8523341883) (lf 8523341883)) (lf 131407143526599) (lf 3260687)) (node (node (lf 8412526040113757855876) (lf 900822191598682156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695883) (lf 8117414153830718210074) (lf 1695883) (lf 1695883)) (lf 140203773485287) (lf 3277149)) (node (node (lf 1071961176731410574) (lf 1080989268317175908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101255833) (lf 130857722298476) (lf 15101255833) (lf 15101255833)) (lf 17249018041) (lf 1080971123556745246)))) (node (node (node (node (lf 1106053) (lf 1116999921515298860) (lf 1106053) (lf 1106053)) (node (lf 16174686383) (lf 9372081028500401651824) (lf 16174686383) (lf 16174686383)) (node (lf 6376104027) (lf 8191345268403510935620) (lf 6376104027) (lf 6376104027)) (lf 70926889492541)) (node (node (lf 11812323468) (lf 1080987068958376032) (lf 11812323468) (lf 11812323468)) (node (lf 68723570860085) (lf 108861181181966) (lf 68723570860085) (lf 68723570860085)) (lf 6510338141) (lf 70926084087873)) (node (node (lf 855771350710796430) (lf 9150666010240467468316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 96718788228421268288241712) (lf 1933420) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1621361844068057128) (lf 3359031)) (node (node (lf 101716705222821) (lf 8855274923874838855732) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040845519) (lf 7305703376888051138596) (lf 16040845519) (lf 16040845519)) (lf 8657969201) (lf 3408249))) (node (node (node (lf 1089541) (lf 1116999922052169780) (lf 1089541) (lf 1089541)) (node (lf 1098981675520925860) (lf 129751768203276) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9224371956933029675162) (lf 8707863122861712195676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224653533)) (node (node (lf 14429642887) (lf 1135039060579942512) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 9445471634152094990350) (lf 106115557187741) (lf 106115557187741)) (lf 15504023779) (lf 141303956250849)) (node (node (lf 1297089473536032792) (lf 8265006128515753967656) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1728707) (lf 129755526299716) (lf 1728707) (lf 1728707)) (lf 13429788193594314408036) (lf 3547567)) (node (node (lf 97318390243469) (lf 9150593969139103825978) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043744303020015894674) (lf 108863462883376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056419) (lf 3539327))) (node (node (node (lf 10134610055) (lf 1116998270033264704) (lf 10134610055) (lf 10134610055)) (node (lf 8120639541) (lf 129751768203276) (lf 8120639541) (lf 8120639541)) (lf 1135030266232520916) (lf 14093889002893577273406)) (node (node (lf 1286173) (lf 8855193845887406506012) (lf 1286173) (lf 1286173)) (node (lf 139100905971869) (lf 9445615749340171108366) (lf 139100905971869) (lf 139100905971869)) (lf 130307497435301) (lf 3260681)) (node (node (lf 125906229436579) (lf 9298167911833444024360) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 140753327095916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826572574767) (lf 3260753)) (node (node (lf 91277957943850287122137102) (lf 9372081002112122585152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540278906820018198) (lf 130855037943876) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16712114389) (lf 1116978478823964700))) (node (node (node (lf 1155085) (lf 138551888470140) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 8117459182130410602508) (lf 16711622809) (lf 16711622809)) (lf 140202833862871) (lf 70927023841345)) (node (node (lf 120958896808090) (lf 7084387479601361141788) (lf 120958896808090) (lf 120958896808090)) (node (lf 12953575611) (lf 1343524) (lf 12953575611) (lf 12953575611)) (lf 130857387704486) (lf 3277083)) (node (node (lf 6912598055) (lf 8265006130714777223212) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 8191246166121964421146) (lf 1794187) (lf 1794187)) (lf 9372026984762366017710) (lf 3277151)) (node (node (lf 35737416622125) (lf 1117019164847833190) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101239497) (lf 8117450194722365145136) (lf 15101239497) (lf 15101239497)) (lf 8389615723) (lf 878297596123529256)))) (node (node (node (node (lf 1597573) (lf 1026927929101942830) (lf 1597573) (lf 1597573)) (node (lf 16174686381) (lf 7305550241306580729868) (lf 16174686381) (lf 16174686381)) (node (lf 6376087579) (lf 8707863109667572662340) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672121417788)) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977645) (lf 130851414065166) (lf 35738221977645) (lf 35738221977645)) (lf 8657838173) (lf 141304359002305)) (node (node (lf 999903581552427150) (lf 8264916051025648255006) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197695665) (lf 120958090969136) (lf 141300197695665) (lf 141300197695665)) (lf 16040960235) (lf 3506487)) (node (node (lf 101166882300068) (lf 1035937877538422836) (lf 101166882300068) (lf 101166882300068)) (node (lf 22549364814) (lf 8191237164420267802660) (lf 22549364814) (lf 22549364814)) (lf 132507192107185) (lf 3187075))) (node (node (node (lf 2483134469) (lf 1080971125435793466) (lf 2483134469) (lf 2483134469)) (node (lf 1396149973103722518) (lf 7231817308207136849932) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 53332555767837) (lf 9445795936206219739228) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527037)) (node (node (lf 12349284502) (lf 1144050654123114616) (lf 12349284502) (lf 12349284502)) (node (lf 139100906021045) (lf 120955809267726) (lf 139100906021045) (lf 139100906021045)) (lf 8634112179769926238370) (lf 9482770506747171700960)) (node (node (lf 124255955353763) (lf 954873083440300072) (lf 124255955353763) (lf 124255955353763)) (node (lf 1459221259480481796) (lf 122059079008326) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 139104396091627) (lf 3260741)) (node (node (lf 130304007577741) (lf 1117002671636545600) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287651155091524) (lf 130853695766576) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 2007157) (lf 1008913529116033048))) (node (node (node (lf 13356032135) (lf 1144019867797536832) (lf 13356032135) (lf 13356032135)) (node (lf 3825541145) (lf 8117360102938608271372) (lf 3825541145) (lf 3825541145)) (lf 1135030266232471708) (lf 141304358887615)) (node (node (lf 33537051025421) (lf 6641602571436743295004) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808193998979228) (lf 8781541969884674048014) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1062975421309026468) (lf 3195149)) (node (node (lf 125905424130181) (lf 9298275998224501112872) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490503876) (lf 120956614574106) (lf 13490503876) (lf 13490503876)) (lf 110621361578709332567638062) (lf 3391829)) (node (node (lf 105015240155279) (lf 1144031966519083094) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430036119) (lf 140750776959046) (lf 14430036119) (lf 14430036119)) (lf 16980549813) (lf 878294296917508126))) (node (node (node (lf 11610988677) (lf 1008922877850550356) (lf 11610988677) (lf 11610988677)) (node (lf 104466222637210) (lf 8191345237617185357836) (lf 104466222637210) (lf 104466222637210)) (lf 140202833862815) (lf 70927023743073)) (node (node (lf 1302559) (lf 1026930676673052700) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 108862657576996) (lf 12819325103) (lf 12819325103)) (lf 8121016421) (lf 3227941)) (node (node (lf 15503515811) (lf 1008916279237279788) (lf 15503515811) (lf 15503515811)) (node (lf 778319) (lf 8707863086577828479002) (lf 778319) (lf 778319)) (lf 9372022478413690945710) (lf 3309929)) (node (node (lf 62125695672361) (lf 1144050658216755320) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711852185) (lf 8191246178216592326704) (lf 16711852185) (lf 16711852185)) (lf 16980599019) (lf 109964250382376)))) (node (node (node (node (lf 1597575) (lf 1135014320159031342) (lf 1597575) (lf 1597575)) (node (lf 16174817457) (lf 9445372553860781031436) (lf 16174817457) (lf 16174817457)) (node (lf 14832853203) (lf 8191345269503022563398) (lf 14832853203) (lf 14832853203)) (lf 141304224768221)) (node (node (lf 5838725143) (lf 1080989267981631588) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311917) (lf 7231817309306648477710) (lf 68723839311917) (lf 68723839311917)) (lf 15101321437) (lf 141304358904033)) (node (node (lf 6509813785) (lf 900814494748737576) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151792) (lf 107764756545596) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16846282987) (lf 3440955)) (node (node (lf 59926672416805) (lf 8855446060660679245876) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 8191345250811324891172) (lf 1728595) (lf 1728595)) (lf 140753663541424) (lf 3441021))) (node (node (node (lf 13221601413) (lf 954870336271843392) (lf 13221601413) (lf 13221601413)) (node (lf 1564839) (lf 6493992581253686394892) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 9445804952201567518828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513900345000124)) (node (node (lf 85232590957989897477251082) (lf 8855446045267516456984) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557138605) (lf 7305703364793423233038) (lf 106115557138605) (lf 106115557138605)) (lf 7315693605) (lf 9482770504547611443392)) (node (node (lf 55528894308389) (lf 1080973873006903336) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276495052932) (lf 122060555403356) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104396091565) (lf 3211591)) (node (node (lf 130304812884109) (lf 9150593972437638709312) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804037) (lf 122058407919676) (lf 14832804037) (lf 14832804037)) (lf 8121131061) (lf 1135014318682636312))) (node (node (node (lf 145138219417606) (lf 123158725681248) (lf 145138219417606) (lf 145138219417606)) (node (lf 12416622761) (lf 7231970430594467725324) (lf 12416622761) (lf 12416622761)) (lf 69825498701855) (lf 1153061709118554302)) (node (node (lf 6241624093) (lf 8855211860285916020764) (lf 6241624093) (lf 6241624093)) (node (lf 4362592287) (lf 90170288537626) (lf 4362592287) (lf 4362592287)) (lf 1892455) (lf 3326221)) (node (node (lf 8412526040113757855906) (lf 900818893063749676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12175328519692063621130) (lf 140747824168986) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203907735783) (lf 3424599)) (node (node (lf 131404458745999) (lf 1117015866312949856) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868629) (lf 140752253354076) (lf 16711868629) (lf 16711868629)) (lf 2039929) (lf 878307491057238046))) (node (node (node (lf 9961593097067773902854) (lf 1144030866671910996) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 137451705688218) (lf 8707863078881247084556) (lf 137451705688218) (lf 137451705688218)) (lf 140202699579551) (lf 70926889590881)) (node (node (lf 4228112399) (lf 1144024266984898588) (lf 4228112399) (lf 4228112399)) (node (lf 17114325167) (lf 130852890460196) (lf 17114325167) (lf 17114325167)) (lf 8121016361) (lf 3457327)) (node (node (lf 8486285992611741450374) (lf 9150666019036560490540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 107763145932836) (lf 7449731143) (lf 7449731143)) (lf 925807) (lf 3285391)) (node (node (lf 11216124835161333678124) (lf 9150666047623862812768) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711753881) (lf 8781713125362212110384) (lf 16711753881) (lf 16711753881)) (lf 17114816731) (lf 1080971124227833896))))) (node (node (node (node (node (lf 155655) (lf 1008913530458210348) (lf 155655) (lf 155655)) (node (lf 11879702697) (lf 9372081019704308629600) (lf 11879702697) (lf 11879702697)) (node (lf 1117015867253129368) (lf 8117459212916736180292) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2072701)) (node (node (lf 7600842271574514024582) (lf 1026943873429831776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723839311931) (lf 90169483231246) (lf 68723839311931) (lf 68723839311931)) (lf 1843297) (lf 70926621089889)) (node (node (lf 122606218076303) (lf 8855464061865049227292) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575997) (lf 1622086) (lf 8657575997) (lf 8657575997)) (lf 1621361844068073572) (lf 3424565)) (node (node (lf 335909) (lf 9150422825756193669166) (lf 335909) (lf 335909)) (node (lf 14966972615) (lf 130852890460196) (lf 14966972615) (lf 14966972615)) (lf 8657969261) (lf 3539315))) (node (node (node (lf 1597587) (lf 1026927929504596020) (lf 1597587) (lf 1597587)) (node (lf 1387172460663054372) (lf 107761535320076) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 14967070875) (lf 8781650087062056714310) (lf 14967070875) (lf 14967070875)) (lf 141304224719085)) (node (node (lf 10671546515) (lf 1144040762276560998) (lf 10671546515) (lf 10671546515)) (node (lf 68723570745373) (lf 6936714440123032567822) (lf 68723570745373) (lf 68723570745373)) (lf 1859683) (lf 141304224686305)) (node (node (lf 6510092313) (lf 8264979106917989695528) (lf 6510092313) (lf 6510092313)) (node (lf 581699) (lf 108864805060676) (lf 581699) (lf 581699)) (lf 62129722662957) (lf 3408193)) (node (node (lf 59926403915789) (lf 1144024268998164538) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 9445795905419894161444) (lf 14698602707) (lf 14698602707)) (lf 2056437) (lf 3408255))) (node (node (node (lf 319495) (lf 1035935129564659776) (lf 319495) (lf 319495)) (node (lf 4362543157) (lf 108861046964236) (lf 4362543157) (lf 4362543157)) (lf 139103053766813) (lf 70927023726687)) (node (node (lf 8043618172539944263818) (lf 7822176177757792567324) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472861) (lf 8117450176030667472910) (lf 139101174472861) (lf 139101174472861)) (lf 125909316706469) (lf 3178761)) (node (node (lf 88255274414894044227608580) (lf 9298113868637915480104) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007083520135) (lf 130856782774366) (lf 127007083520135) (lf 127007083520135)) (lf 1135037413930598572) (lf 3178833)) (node (node (lf 1433647) (lf 9372026958916594040896) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 120959433146436) (lf 1761367) (lf 1761367)) (lf 7852433461) (lf 1008913529384468508))) (node (node (node (lf 1155211) (lf 131954818703472) (lf 1155211) (lf 1155211)) (node (lf 16711688377) (lf 8707745985290935238668) (lf 16711688377) (lf 16711688377)) (lf 105785658228184424395685918) (lf 70927023841401)) (node (node (lf 121508719730829) (lf 8264952078723155656732) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 129752707727386) (lf 4228243487) (lf 4228243487)) (lf 127008828350631) (lf 3326223)) (node (node (lf 1368103) (lf 8264979109117012951084) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 8117450182627737239578) (lf 1794243) (lf 1794243)) (lf 140203773452495) (lf 3342685)) (node (node (lf 8781505959783715618958) (lf 1117018065336205412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711868617) (lf 140753327095916) (lf 16711868617) (lf 16711868617)) (lf 140754200461496) (lf 1116999920575774750)))) (node (node (node (node (lf 1138821) (lf 878307492130979886) (lf 1138821) (lf 1138821)) (node (lf 106114751766697) (lf 9372081032898448162936) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 8707854102468317904964) (lf 6241869907) (lf 6241869907)) (lf 68726792364093)) (node (node (lf 11812323468) (lf 1117015862219309152) (lf 11812323468) (lf 11812323468)) (node (lf 33539064438813) (lf 120955809267726) (lf 33539064438813) (lf 33539064438813)) (lf 8657838175) (lf 141304359002361)) (node (node (lf 999886538786652302) (lf 9298239962830412316700) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744817) (lf 1949806) (lf 141300197744817) (lf 141300197744817)) (lf 1925227) (lf 3408183)) (node (node (lf 828759099802173604) (lf 9297996781644673400884) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966972559) (lf 8117360116132747804708) (lf 14966972559) (lf 14966972559)) (lf 925745) (lf 3424633))) (node (node (node (lf 106501) (lf 1144021519816441908) (lf 106501) (lf 106501)) (node (lf 134153036562613) (lf 130851279847436) (lf 134153036562613) (lf 134153036562613)) (node (lf 1810525) (lf 8781650099156684619868) (lf 1810525) (lf 1810525)) (lf 141304224653501)) (node (node (lf 1253401) (lf 1144046259834699888) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 103363622961166) (lf 139101174472891) (lf 139101174472891)) (lf 15772475619) (lf 141303956250817)) (node (node (lf 11208532131) (lf 8855301938875533361192) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 130855037943876) (lf 1859779) (lf 1859779)) (lf 13429734148749317144620) (lf 3178821)) (node (node (lf 130304007577765) (lf 1008916280579457088) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 120958090969136) (lf 1744981) (lf 1744981)) (lf 2056403) (lf 136352529055755))) (node (node (node (lf 11208351879) (lf 1116999922857476160) (lf 11208351879) (lf 11208351879)) (node (lf 4362543145) (lf 130851279847436) (lf 4362543145) (lf 4362543145)) (lf 1008927827197329564) (lf 14093884496544365527102)) (node (node (lf 1946378253) (lf 9150341751067296202780) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808194401697964) (lf 8117459183229922230286) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 134705543946405) (lf 3293449)) (node (node (lf 99517413531813) (lf 9371954888128416448552) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 90170288537626) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826438291503) (lf 3293521)) (node (node (lf 11142328850567594819598) (lf 1035944475950366804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967038163) (lf 120959567364166) (lf 14967038163) (lf 14967038163)) (lf 16712114357) (lf 1116999920441557020))) (node (node (node (lf 1206980094170578948) (lf 139651399532555) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9150449853405299277976) (lf 8191246158425383026700) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 123710025162911) (lf 70927023808625)) (node (node (lf 990895282651873420) (lf 8264979100320919928860) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 96768029491236) (lf 12953575599) (lf 12953575599)) (lf 127008761233574) (lf 3277089)) (node (node (lf 11745435815) (lf 9150449846254446313516) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173398139018) (lf 8191345245313766752282) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 8855513644349823500462) (lf 3318163)) (node (node (lf 35737416622121) (lf 1144040762612105318) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950549) (lf 8191237171017337569328) (lf 16711950549) (lf 16711950549)) (lf 8389615675) (lf 878300894658461736)))) (node (node (node (node (lf 1138823) (lf 1035935128356700206) (lf 1138823) (lf 1138823)) (node (lf 12953460905) (lf 8117206980551277395980) (lf 12953460905) (lf 12953460905)) (node (lf 6107586587) (lf 9445732872617296904260) (lf 6107586587) (lf 6107586587)) (lf 114852565098911132447113276)) (node (node (lf 115459056910483) (lf 1144037459983581280) (lf 115459056910483) (lf 115459056910483)) (node (lf 35738221977629) (lf 140747018862606) (lf 35738221977629) (lf 35738221977629)) (lf 794717) (lf 141304358969585)) (node (node (lf 2080612377) (lf 8265006123018195828766) (lf 2080612377) (lf 2080612377)) (node (lf 869299194305118384) (lf 122057602613296) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906726115) (lf 3522871)) (node (node (lf 1417261) (lf 1080973873812209716) (lf 1417261) (lf 1417261)) (node (lf 22549495886) (lf 8117459195324550135844) (lf 22549495886) (lf 22549495886)) (lf 141303419363505) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1116999922454822970) (lf 4630618117) (lf 4630618117)) (node (lf 1564857) (lf 8117261023746805940236) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 9445804943405474496604) (lf 68725987057693) (lf 68725987057693)) (lf 139104664395965)) (node (node (lf 1269787) (lf 1144050657881211000) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 122055320911886) (lf 103916399599773) (lf 103916399599773)) (lf 1876069) (lf 9482770506747171700928)) (node (node (lf 1351717) (lf 1008916278968844328) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 129755660517446) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 139104127639781) (lf 3293509)) (node (node (lf 103915460010125) (lf 1144024269400817728) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804051) (lf 140749300564016) (lf 14832804051) (lf 14832804051)) (lf 8389599349) (lf 1026927927625547800))) (node (node (node (lf 891803995751956615) (lf 1144021520621748288) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8120639529) (lf 8191147079233580695564) (lf 8120639529) (lf 8120639529)) (lf 1826911) (lf 140204578824415)) (node (node (lf 51129237069837) (lf 6862963500321660567580) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 9445624756539425865742) (lf 1564735) (lf 1564735)) (lf 1099004218327990436) (lf 3244301)) (node (node (lf 125906229502117) (lf 9372080988917983051816) (lf 125906229502117) (lf 125906229502117)) (node (lf 745551) (lf 122056126218266) (lf 745551) (lf 745551)) (lf 110621361578709332299202606) (lf 3490133)) (node (node (lf 131404458762415) (lf 1026943873765376096) (lf 131404458762415) (lf 131404458762415)) (node (lf 999917328870719638) (lf 122060555403356) (lf 999917328870719638) (lf 999917328870719638)) (lf 16443547861) (lf 878296495940796446))) (node (node (node (lf 11611119757) (lf 1026937276360065108) (lf 11611119757) (lf 11611119757)) (node (lf 137451705696443) (lf 8707854071681992327180) (lf 137451705696443) (lf 137451705696443)) (lf 140202699612375) (lf 70927023743041)) (node (node (lf 2080595983) (lf 1035937875927810076) (lf 2080595983) (lf 2080595983)) (node (lf 12819325087) (lf 120957285662756) (lf 12819325087) (lf 12819325087)) (lf 6913040425) (lf 3309861)) (node (node (lf 11745419399) (lf 1035937877001551916) (lf 11745419399) (lf 11745419399)) (node (lf 909391) (lf 9445795899922336022554) (lf 909391) (lf 909391)) (lf 1974385) (lf 3195245)) (node (node (lf 62126769446957) (lf 1144052857240010876) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950537) (lf 8191345257408394657840) (lf 16711950537) (lf 16711950537)) (lf 16980599003) (lf 1008913530189774888)))) (node (node (node (node (lf 1204363) (lf 878307492533633076) (lf 1204363) (lf 1204363)) (node (lf 8855301943827497320616) (lf 84671790792716) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 8707854103567829532742) (lf 16846135515) (lf 16846135515)) (lf 141304224768189)) (node (node (lf 10268893331) (lf 1117018065000661092) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 7305604285601620901902) (lf 68723839311901) (lf 68723839311901)) (lf 141302345490653) (lf 141304358904001)) (node (node (lf 6510092319) (lf 8855211866882985787432) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231119024) (lf 108864268189756) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1941613) (lf 3473723)) (node (node (lf 33538393350157) (lf 9150593965840568942644) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 8707854084876131860516) (lf 5839167571) (lf 5839167571)) (lf 140753663525040) (lf 3506557))) (node (node (node (lf 13221798021) (lf 963877535526600768) (lf 13221798021) (lf 13221798021)) (node (lf 1564823) (lf 8191093036038052151308) (lf 1564823) (lf 1564823)) (lf 12839492374438441861148) (lf 9445872513899808129212)) (node (node (lf 102815008792731) (lf 6346436651858344083484) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138589) (lf 8117360104038119899150) (lf 106115557138589) (lf 106115557138589)) (lf 6778560549) (lf 9482761497348356702400)) (node (node (lf 55528894341157) (lf 1117002670025932840) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 129757136912476) (lf 1630279) (lf 1630279)) (lf 139104127590573) (lf 3227975)) (node (node (lf 846773498580074636) (lf 9298167925027583557696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443482325) (lf 129754989428796) (lf 16443482325) (lf 16443482325)) (lf 8389566565) (lf 1144021517937393688))) (node (node (node (lf 145138219417604) (lf 125357748936804) (lf 145138219417604) (lf 145138219417604)) (node (lf 12416622745) (lf 7305757406889440149516) (lf 12416622745) (lf 12416622745)) (lf 69825364418591) (lf 1153061709118423230)) (node (node (lf 51131384569869) (lf 9150359765465805717532) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 1261594) (lf 8523358271) (lf 8523358271)) (lf 6913024071) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 8264952087519248678956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 7305703371390492999706) (lf 1695939) (lf 1695939)) (lf 132507192058031) (lf 3490135)) (node (node (lf 855780697969049742) (lf 1135030264822464608) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430150809) (lf 129757271130206) (lf 14430150809) (lf 14430150809)) (lf 1693423836756607032) (lf 109964250300446))) (node (node (node (lf 9961593105863866925062) (lf 1008923977362178134) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548349) (lf 8781650055176219508748) (lf 1548349) (lf 1548349)) (lf 9371954918371161194702) (lf 70926889590849)) (node (node (lf 6375596047) (lf 8855446047466539712540) (lf 6375596047) (lf 6375596047)) (node (lf 17114325151) (lf 140748495257636) (lf 17114325151) (lf 17114325151)) (lf 8121098341) (lf 3211569)) (node (node (lf 1384489) (lf 9298239971626505338924) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 108862657576996) (lf 5302181903) (lf 5302181903)) (lf 8657969263) (lf 3309935)) (node (node (lf 11216124835161333678120) (lf 9298240000213807661152) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1117015867253227720) (lf 7305793462074738245692) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 17114816699) (lf 1116999921246863400))))))
set_option maxRecDepth 524288 in
private def p21303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a064c06b0191032e03580ca86a30cac1a8434986560d22624c0691891021e0348086818b01ac06243ad865a0eb203cc06700f10ce61948338869f0cac1a7434b86560d2a25ac32f09690cde1948336867b0ca419e433b86520cea691c3291a45349e350888a916b0ca445a477d875e113a3b6c77d0ed9349639886c89a4700fc1e184cf067934861c4836e8e2f107c38b4c9d870e32723bfc1d102f91dbe3b7877e9a3f0ca41de833c8aab191c2aa4d1d872207642b74d1b80c2346a3bcc7790a5d346e0178d1a8da31c8c3684d1b872e1d2436a806e9a33069c5bd4c5d86520ef401f833882cb0124376415d846a169462e870e80270594009815c8207040c1214717883a16ca377c2350e5a1c5a375c7970dd51b3636686ee9a2f0dcc37f858917a528ce68b8a3301a6298268bc0cf01b62d9268ac6c90dab1e5c36a4d1382a20642688c32d06dd343e194803f0675255e2fe865e8dd300bc374495592aa253433889569a1719540ee85709a0f0bdc13c4a3781b2034406e8a3687430e842d946ff86e61bfa3c1c7830b491bee00d815e839f08d437d81ce8d9b1df436646ff8dfe2eea3bbc43d00bf1d8c3a4405d8eee1e5c3a4400180be000402e4cff865233fc2264d0385fe197a67fc3c3077634323aec7910eb91bfe37f8cff17a6183c5e74cf38ca633ca67fccff1a05340625184508de31c8c3784cff99ce0ddc1bc86ff0c0e0dc420d8cff15a62b543068ad7093e33c43298451089a11fc07180ab021a0bc46804cff86ee339c37f860719fe042c0838d0700ce0dc459c8d0b16753436684836e9a17106c24f8653089a11fc1d083bf1a120dbc19785b304ea1812684c51d0a3616ca67fc6ff19fe341e3068bd299ff0dc467f837716713416181812a9a070dd45e84d0187ba1ae267fccf117a9309e1bb8375184d33f6329857099f717e413b4cf9865e16ca67bc265062d122e245843e8dbb1c8c36e4cf5877a113a677c77d0ddd1d8e3cb876299d30c0c67446ff963e0d646778b370a620c0c3bb87970dfe33a2679c4a1090533c620d8653093e120a677cbbb03422f4a676c0dd087d33ae24d839a99d306241004ce783d2024a672c02f00e1338e1cd8ce184021c043a74cdf806612fc0c387758eea0cd2374c06f0da61b543ca87970dd21b2405d800700b5337624d8c308ddb00bc02d462b8efa1bb230fc61f0c5616ca0fdc18303f5336e2cd8cd9831224f266bc5e10b651c063b7870099ab194c35a4cb7806e32da669c01f002201e2668c49707351dee3b7877a8ac30d8c1b584808ab715842ad836e8e1b0be438648b1857217e431d488f84d6064a428c25f045d213642688511162223a667c7310e91333601b8ccb80e20e54664c6dd0e461d42663c2f704e91b2e3c486ca998b1e5c3bb4cc385e61a7c18f4cc182722de265fc0b904e51e9611d823702191e8e3d287a299233244186484d90a2213265ec23f063d32ee65a807099731b84398c7970e6132de0378333196b1b74391873899671da43ca87468e571cac39687a08e0f1e4438347198f4a1c62658c0d715c132be10d808e995b05c42774cab813a0e7c1e64c9d87a61202643c269016922a61db85b2911709ac647484985fa15ba420c841111622a434588489083321c64e868710813276344868b11151e0611e823703251c2e385878090ab09ac2f3470b993a2152361c6c30e151f262f9865a8eab1e6c3aa47c18f821a243e44ca9857e329e10e831c994b0b0412d8ca38baa08ba44bc5ff04f9215642a868b112d1ca6394878f8f221e3a650c21d063d327e2e8863c993b19c4339884083c7158c0f148938e0a1e32428c851112619fc42048518cfa1a2c428411385fe0432087c10f047e044a64dc5d50c793266361872a992f172c64982390bcd32562e782610bcd324e25684ee99231c9c382c79b0e091c362ff865e8d8b1b143868234991f17242f34c8d8be616ca645c06900ce022a644c5d90461321e426868d111d32162ff85b299070b84640c5ef04e122c634288b098ff01a4505c067011d1d663d2875883cb17cc32e41e383c608f40f2417d825e05f2321c421018918fe32185a70c7d24ce2fc827a89b716b426944d582ea12c4276432189aa16a426d431d864208dc18e4931926624b433889309413270450086891409270e4e18a090cda282a63ec269032531ee18a830f048531e61e9834a98ef31c425d87758e6e1424360c6c10ee931be6378c710ef31de4399c7890e650c6611e8318916b00f419d47ab839a08d437dc6fb0f221c421a6c32b06991e0645a888f0cf2213237ec7ab032b1e0437e4191832208e40ca4c7582f231ce25684ec83f700d40cd807103f61b543cb86fe98e30c9425d8033066931be25d852e98db096c18d47658efa1d92635c031030e016a634c51506dd1bde3b786f698cf108c2d94c65884e0dba37ac0350dea01c6030807098c70604630c04900b501fe031807e98bf099418f4c5d8f361e0a39dc7950e75316e11a87030f4a1c3262cc04b00fd1b7e3ca86de98af1e543744c558ef61dbc36d46f582861b5c3c486f498a710cc2e0861298a30b641418270989f0e7c1e54c4d82e2090a625c2f90bfe09e2624c391010d311e0a48155005515a62b48c4582f213c2621c4f313e131061eb80a50811261e16c82db130d30fe12382810619) (ReplayFast.packedGroup 6 0x13ec4f64cbb806e32ec1994e79808a016a6fcc7011bf139de73b8e7913ca140c4f84e798a0214144f34e77927a24fc27f89389ceb163c3c84d39808a34e4369446781ea0f1c233448181ea1202739c0d7082202ea738c3dd069539be36b86d50e661d241998395075e121c22a4e6d80960d0a735c41b1cd30f4c70a4d078bf2341a733c0371c31399632384648683012c1a04e6399920e62730c0490681397e66783329cbb00dc03742b9801a006421080e30192190c03c845105ee0ae467d4e5b992a056a72cc55f1caf05e42764e5582de063a729c427018d05ce0158173048517d62fa85f706dd3946174864a98ab003400d8162897b00d425e8c549c9f0afc18d4e4d8b82094414c82249c9715743304e49859a2142683c0bf1a0d31be6388c6f0e660d643a583969c8f16243c84e4586f20e5c373807e9c8714542a24e418be6197a245c40d091538fe20d8e3d871a0dba71dc3590a5d38e61bb857d072d38de0248e3586fa15f470287909c6706b403c4e3185fe198a6fbc4a31bed38be1b18e2d8ac211fc17f865c9c57012401983250d921cf43a4805906820e540588491024601bc3cb86d707961ccc2e283349c53113c04a83e10759389e1b585429c4b10842274e2386d6113a710c49f1c29387e1db83bf1b01387670d8cc91c11386e0178e1981b601ba70bcdfb072938561c68d3a9c2734e43634d7f8a92150c2fa8d7e8e4703d439143c38a32145c1e183bb0b65384624b8e0f81ee0de470583948dcf1b9c3a84e0d8e2a1d1a705c7470dbe31e2704c4970729381e2c28dfd806236643c88dfb8da21d426f7cdef06851e561b98dfd0f2937de316844c9b070dcc0178df71b0637ea702c73f0e95380e664806e9bf70124364873d1bf5380602f84429bff0e3c2404dfd809201bc36986d70e761b2c6fdc34309f605926fcc74f072d31562978c5500e137de0178df58f2237ce66480709be310441ae4def89ee31826f6c49f08a134361958d0c9bd7109c08a4de98a2a15c265cccb9066937562ec8dd49bcf0cd439b87390dee1b440a1800900b53796303854684f317e413c4de385c21eaa6f0c6d100b5377e39883349bbb12b42d94ddb884a108c6e34dd980960dfc03e4dd78e6231c266ac59719a937560ab822c9a1b0e246864d9d819236740624dd3895e0d426e8c3d309da0d426e7c451089e174c2fa85b29b9b106c1e9849d06a2159423f4dcb8bfe0be432e46cd8d9a04a26e4c42b0852371e26184c90b653716363873b06f9352e6a58da30dce1d9a6e1c0f718f137061de8353067136fe0ba84b1026936f624e844c9b7712dc37a4db98ba2134a6c2cd8500e536de3fa850310d536d60ed81dd048536ce084810b0485352e2468d4a9b630dbc064860104ed36be36486d5196d36b60d78092829b05340154dab830e000220cc0f9082a02ea027c4a308990136026804f0485040e0828102882f105c20c83b30e871d5c3a147559b020dba1e5c39f07960ecc3aa875a881f1bbc3b083cb189e103c21e462b882203dc31580ba9b5302cc37787609b4f06540e54d8f8656363a6d2c0550485368e1c180ff00f936861e783ac9b3f1454632c06b18c9367617b8cfa9b3713346a84d99830e31826cbc04500b1365601b84bb1b2736140374d91837600ec03c4d8f8a2a34826c6c19b00e1362e01b819b1b1312fc6c3c0711b0b32d419a4d838daa01c26c0c5191aff145c2d94d7d82b6057c265822e9af70d0c0e384dd0add35e638b85b30a320dba6bbc35d0ed535d6194836e9ae70f441d64d7182fe016a6b7c02502bd343e2668d0e9adb339468a86ec9ad7002437a4d25805e061c6a38d250dd935a621485b29acf1504688c6330c421c5c68885b29acb0bd467d4d518a2a06bc6a84d1f807e133468f4d6386760ce41b784c309920e8c21285b29ac3189c2d94d5f8c5a15026aec03f099a0cf26adcd4d066d356635f86bd0be6198a6abc2f90bfe198a678c68f0c790df61be8cf09aab0d8c2a144418c0e11026a9c5151aa316542a14d4f8a32145c6a6c3b9078216ca6a5c40d0879352636e806e9a8f12fc19a413b82760cd26a2c4c90a8e174c19e4d438b32151c6a0c5d30c7934fe2a3844b067934f61a988b49a77194c23f4d398dbe01f2315c62b0dca01f269bc03d1a3d34d62eb83c498cb0e346324d33838e01fa698c5d709a534be1e983489a5b349419a4d2b8a02016a694c71b0e4d346e1c58051038e021a3d6c7210f59131e26384cf0b65342e2e584ad09a533c62708342996f00bc0374c79808a01f2621c389069530fe022807e984f0e2c02880868f3717fc17c82768f33011436986df00fd1dd619287748f2f018465b479586e6346a3c8c373072d1e261c88d0a8f0f0e1c63c4333864a0cca19ac325066902f603280bc86870c9c1a1478589ea310a05dc065017501f6031807c86830c9c1a0477185b230fa037c06100dd01ce03080728e5b0dcc6134723871a33c2390c72d0e411c463c887108dcf1c8c373435d8f2e0d72379c7970de51d7e3b8875e8eaf1dc43ab47838f361e0a3b4c79b0f311c6e3cd871a8e7f1e2439f47158f2a1c523a2c7950ed116963c385a48e871e142d2435d8e8a0d7238ac74306b908d638a82348e271c4c11a47118e2208d2387c70f046931661bf806318b1190e0358642818f01ac06340c380d6)) (q (ReplayFast.packedGroup 6 0x67625d85890072067473f83590ef1224e4498ecc9a3703d468d4f91804a056a068c0d11a09042e085864383ba309a21ec41101a610f200cc01901c602043214f8b9f16128c30e862911523892749c0e509463a4a0bec103010a05f27c7c0f9082a118a7c6c71b0e1d031e21080c69f17038c2518f8a9eeb01947ba4f8b88a211541df87169dfb0d8477e4f89819e036c572414d82b205326b7c0111add35c60218d7109a93e1e1b585448a6b152429a8546996b0364590407380e632d41994c2f86ee0dd46174f85891e2f5a7c1c0371be737cc1cb4f8188ea11f42014f7f83663c3a7bec54106d611327bdc3731ef301246f74f778b320e3c0ec851519f93d3e7a78f289eeb105438a437d80920df2114c18d04513dce21f835707293dc624b849117ad33762488cdc9edf123c1ca4f6d871e041c10180869ed7036c6c94f03838e3c0a6b4c42b1ad13bb62488eec9ed301b40494f67999e0e6a7b2c36b0a8d3d8e73386d51ec31d246684e639cc601ba114c22900253d7e2d385ad09ad3d76055824285ab0b3c05f82d49eb718bc7204f1b897e3d2a2aac3810aa93bae19a8ccf1e71256e30385488c57034c31548518b8e21421c1c3831dd5235e46b895a9deb0dcc7044795805e1e5225ec1a7097937461c38dd09b9b0e1c6e64d198b1e3bd20d4c1a91a31393e12d8e4e9cab09ac72a4e6d85be3c6a1bfc37f1cd93a2e1c48e8a9b43108c6d047798ef20cd27acc03d06713a2612f8e889c9317547244f5786c615127aac4b71e953d4e7a78396845f08bc0094f51884212a27a7cccf06693d3631c8f3e9e970cd46678e389e9310342314cb399661192424c8490ad539fe2c28e7e9e8f0de479e477d89021df472e4797864a1e5a7a2c03d00f13d0e20f8dc69d33012474c4f4186e63b6a6dec41b1b793cfe21080e508a53cf62c283969e770e1c1b74d2b9a560e5a79cc37509120e52794c3751e513cde206843e99f30cb467c4de5887e143c6f24f358376151a799c00902853cc602887869e5f0ddc2bd83969e5b11d432f4ebb887a0dd43b28eba9e57061c0188ef89c170de47058e089e5312441ca4f2786f238226f0cde10e7115e628885790a5d3c962c287908f5b0e1c1c684ea8ae70b942f882710f5a192a2b6c57306c615b251bc5ef0c2514962df85ef0a4a1842519ca3714653c8e22d8ece90a310d475f45db8bb62142790c5f104e13c7e38c8c809e3b170c112422d8baa08b2766c5bd1d990bd603582f49e3719b478cc5eb0c9934e61bc8d39196d3c5e3d1864a9b5f00bc0228daf00b5258e2ca8962846309742ec815304613c5625b8d929af7163c1cb426184c208ba3e6c37f1af51f063e087cc9e27197c2b54f118b3218bc2a2453180ba14c217ac2f504e93c3e31c85449e1b172c42a4f0b85860c72784c0e7036d3c1e07180789b1b00d46c64ef586f201140c48ef48c6f18dc2d94f0583323b8a750c3831d413c0e0c481fe836f00ec0db4f018b6634241978e3e9def125c1cc41b7836e01e22abc0491dee1e422a8c0510e9e155c3b7835b0aa134be1c38d2e9d8f0f4c7634eff80960df202fc05f087d3bf622983ed08a1383670683929c27173c42849b59c26016237dc6791369135600686fa8037006c26a834c9b3300c46cc4efb895a13aa77cc379008a0e5c77bcdfb00b53bd61cb8dfb0dd937163c88dfb02c91eae16d87aa98c301246e28c609de703746824ef1899613142d9455787161d3c3a3876f0e8a119423080f5078e021c1a881c709ba155a777c4891ddb0dd41cc4e2b86e638aa377c2e30ddd3bae07f89589dd30e4402884e5069937be01987490e8e1d2c398873b0d9637bc19a4ee786ee15ec1cc4ee58b1e0e6a1a0c37f06813a4626584c50e2d39fe73f8e909af7012c36f873b1af601fa771c30304013b8620880d301753b7e0198332890300dc19943418e761b7c025834100fa0f1c2404edd808a349229ac36b0a6a114a76dc04906851df6066877c9a93316c7264767887e35243b3478786560d4c3c34ed980a23b5e19587869dab18bc2a44ed3883637da768c377161d3b3e04e8c4e876b10cc2e083b48c9317ac3244ecd849a177a6d2c0531b4938960718e2484d309a46438ecb8482064a764c49b1d5d3b1e20d838708fd3b1601e833c9c2f385c02c4ec398820ffa760c4bf1b253afe1cf83b29d7b0bc47584ebb8e9a0e5275cc2f1022208ec18d4eb78c662c32690c591073512a61958d2082bb12a40ae4eb5819e3972759c05107160d2a758c26506353abe2c5839a9d5b0d4c19b4eab86ee16041cb4ea984260c72753c6d70e66351e01c8d469d4b0dfc1a04ea386f20e52750c10118f13a7e0d28072931716ec2ef466188ea0bfc33048d981ce01e246bc29b05420a3c4c548d591ae256c46a828111b1256e46b82850516256a73dc1a91d3d24fe73d893f09f224ea4b1c1af1c8525660228e1300b5235e46b8959052e258a74fc1a517093a7622d83ca9a5b00cc6968e988147028c04f802a9d3718a42694e998066016274bc03700e13a561bc807e9d2718c422a4e9189760cd2747c5931c85364e01b8d929d1b02a40154e8b89ca0d4266fc32519bd3a262ed82309d0f1b0c2d24e858b1e2332741c9d7126e14044ed4e8186f20e5a73fcccf072d39f62e182a5044a186436187a0921313f44844e7b8a0a) (q (ReplayFast.packedGroup 6 0x1441c5818b031a12ba269c0dd1f7d12be6d98fc6825304a471b8b06825301447d887870251118e1068c2682533ec4028838b0af60ddc28f806906a63b441a683c709ba04a451584911dda1544323874f0e8e28c43b787450a22071c61380f508c63d242058a291aea0ef462e84a3095e0cdc74d844c825300bc7b8838b06a63b441ea8051069a147c2a583bd18ba04a419b80af18e631d425684d3047a309c2e585d102221024210848708a63b9c0668e029ee33dc47738d1b8e921b5470d8b08825301441c58353069a137476883d50a3e152c1de8c5d066e31cc63a84ad09a608e411e8c270b96174405a8111081210842438453019a15ec773874f0ea21bc43b781291a3614427edc03f1b813f6625784ec9faf0bfc6134fb1960a38b61bb8b9e9ab30f4471641d58206090c0ea808698f731ec6ac4b67819e2d9a2bcc5790ef61d3c71c4e2d812a3ec21b1c363093a0f3c7164dff884e041c6ff4fc98b323f227eac5991fa13f4e31c85348887181c2214f7d8c5a3df27e8c4a30c5a3df470f85409f9f12dc7be4fcd877a128c2cc862d1bee3df47a1c41d1e853f2e1de8df69f9318b42a44fc7840e021a312cdbd1b4218927e2c49b0afe0e6a7e1c7491c713186018818718c13f063658d989f7f183c2214e9f806a3a7a483ccc91c7123a648388cd027a23a27decbb9034a2df202ec05d0af13c6e01c8f1a9f770ddc1ba8a7e9f73162c5424fb78a8a152428b84d696e3036c5b84447888e151a7dac0cf15cd39ee31c8e7a8a6b00dc36a873100de0cd419980cd0a6939ee79f83ed0c6d34b66968ef4996b036c65a4e478afa34ea31bc6391c8d1896312863699bb125c66e49f1835239ea49fc93f13e227ac27e893c9a571b8437186df0e621b2c3a38d2b06693ece47c8501118937ae6f580c89cf739ec5df4b2381b22c8a7d8c3b7075901b6036808a9f5f162c5e14fad883632727d5c18d0316090a29ac4b7075e14d20bbc373072905ce0b9817704853d862a48f871ec211427d4c4a512e93e9e0d98e7e9f4b126c5e14d7f8366152431a8d7e9dab06cc76a4f6786d6114a7b0c0cd1e292dc60678b709ccb3d9c19a495b8aee256c7b949b58232048c4da44158c72151a1c2c385082a04047324e7f8c7214d2733c0ff1bb118a626e86289b2b0bcc2b84d2d9992399a1e5c09b07951dfe028818b09d21dfa68ac0710daa1d2436986df06f2345463c811d1d45149e01b85271ec22a2425d858518e239fc6ca8f4f0e660dc4067874b0736048c6968043010e2b7c0838b0a8a4f071c2938a8903b200dc25d8f4b161d3e8e3d1864c9f430de43a487470e961b5436f86cb196e31e408b8d9699d7161c6754799814202d2293c03706f2149c3cc8070845310b41b741ab835608a27cfc1a7170d0e4e24783929f3b06ac10f49b5808a26d268acce51a2a365a7cbc4b71b0d3dd61bc8df29ed3369476b4f61806e3cde1bc8e7e9cbf35a40654e459cbe0e5a65cc0d71b5d2a8e0d38aa28a4f011401b83791c8a30fc2938cb89e03075c32a856c8efb1b54398877c9a070cac25485711c7e107c68148a9877e22a2768c051069501ce01b844d08a20ebc06680729c8f108407284509bdb332465b4dd7891a3cda38ac16f111d0abe17682af19f5144e0818c268827144c20987148a230ddc2884d17820e03a2652c73b1e8106767b4819c98ef096c1214c3986ea30e2637c0371cfd2ff62be8bfc8aa70e047ba45118a22154a5ccc3c701ea3d223bcc0330ec105866528160833b1de40ce8ed11731307e6eb8bc18b0a3d820cec19d17822e641ba8bb097332e7c5cc4629838e15b230ec61d0c523c025e0cb99033a2f04028806914a6375c3a4858519a22eba5e0cb99033a3e5c5cfc0331cfd2e6e2c28cd0973306745d94b97889a0f7435a477589d20d423b0c3751cfd06763ba8b990ec216240ce8b9700a20e2c7cf8f2919a22e6c5ce4b978eea2e643b0819d0b122e7c7238cd1172d2e7e3ba8b991f3e1d863b08f29173e3e746164b9f8ec22f04028838b173e0f4c1a884dd0b1e337a5cfcf9d173d2f062c78cd10f22307a3b0c7490e62351c5c246ef8dde1d825ccc775161a16240ce8fa11c8e3ca41cb839b09362e6457c805106e216245cdc18918ee137452d4b999732345c5cd80e71781295e52b86c8978318c46f64775961a16243ba8bc11f3e3aac6688bda882f105c57241a18b1206847714bc18eea2c347d08eab1e1216246378bc09f433e7c5864775961a3e841c8858900663e7c1cd8cd11ee23e8c1e98051097606241a884dd0ee93e8e7cd8bce9f433c242c480691f3e3ca41cb8d1700a2294c5de8c6f834231ba7cdc3731f353e762c78cd094a70cac5294ded883637b2734cccf1d5537360288a5b87a60d423a1c39f0e863afa52bc7311a8d295632b860494a7373471f47798ef200cc5268a531f3a2962529c779149a3e845298f9f0b0a3bb41cd8cd114ae121c24d8a55083639a452d4fa180660dcc73f47798ef229340198a4f1f3b0ddc73f4f9b80923e6a3bcc54b149a16247ce8f9f1dda0e6c66884870936292c1e987789f3f375c3a44f9d806639fc1b98a469f3737bc3c84f99892e2fda7cbc373175908ae0a7825d059208aa7cac58f0f22333e6678d469f2702841214d3b89c227aa068c0f901a11de65248a511496293c1c7841b1a75) (ReplayFast.packedGroup 6 0x24c44aa866d0cfe1a145024d179a2e021a821c3751be52dce0e38e9488fb11f417f80ab0cbe16bc1eb4b5585ce0264362475589921d52488c47712ad243e0678b7291f723ec462850511f124360678b5491ff0cb419484510789233e4868901119e23fa486c90f12221a04486490f8d0e243a7dbcfb70641410606d8b08928b251421c8952a07f033c56f503d843a024a81dc07b012140e61778209063d082e177820b063d3e2610e8cc284e30b8413848dd91ba141445f4bf18672135a5b3cb6714c5287e179865e929b0bcc34d831e91af145446b49439f12250c51449478bfa319a4a1c0d3143d2346359859e91930e1c1aa48c7833a2fc221ac435119210dc21988c6886b251c4a6843511a123264a188c8a06f0db41b3802a874b02a404b83a507fd40d61ba8cce947b061c51e50339686035c5184cbf86d2151a63bc2e3197d117622e82eb1e3123c61498a368f871f0c3e2802a91bf23c4488829111bd240e281894091df23bc63b890293c7108422647858f0a278a818c1310b6540be0ce8090a05b2ee406e8bc69287250c21c894ca0570bc40884c778522236a3bac05507121dd2487c67d121d233e33d88ce921704bc0af490988be3b3a467c9110d0e240a05ac25f0169232e4678909119613e446649098a0a2422467c8cf121a13ec48549ed85e631da3c2c78513da13fc4f549e7896e40b481549e58cce253a4f1c9e713c613e44f24deb9bd6030a816c50309fe1ff2815c7ff1156140444f493b887210dc43a4939927224f427b89ea9273279449d893909f6278a49cc939127713cc280893aa053128435a50278a8a13427fec16f010a3ff2694c2db1a511be638d86f89f4300bc7d04f5d8ac607821a4c51d06dd05ee1a4834b095a05ec2d98c73085614742544ee78c5a2f0a700c4f700b5361e0198d869ac714540718421036a16546698d9d0a89238e36f873b0e963764752845b0729053e0a788e28b7316e42ef4d2983da3144694830c98d317ec32d4b8f883618b47698451075e03343cb4b75870e1e1c1a98d6300aa3f6469741e782de079a31fc069072231a2089c4971c023822029c0530225051e38682ff021e04544ab80a70191050622482c70c7d00160a3800502812a860c38189171d136e5ba80ff154112ce2d384da845316c42d6842c826b00a409a85b10b5a12cc1144ed581423a7e23a8110820304044ac47558652376c3aa4e178066399252bcdd90dce05da506c515071a35d24e3c04b1b45263e38c8ed480bb017477348f38092385a3e6c34106d61f32475cea71d3d0efe1df8dbc83bb0774624472b94ae39e2292c683050e0c34395852491c70974116461582de3d72153c6150b421862150c68f0f910a3e147828905460a84479428f851e238c153898e851f0a4414788ea938727144e18a0d138d368e79486e71b45409619484c31af13bb66d186e71dd9318e0188c62a027036c59049c58c8a27124dfc673137d3a6e1468e9a9fdf066c7f74f5180d63d42790c4c52025239613388e4844f171c1134ed585ca3c826acc4291ab138ae2cc8ed49b6301ac6d846e980ca1ba22a8c3810aa134b66968e2a9b9f0dac6e750238bf60dba810c58f1ddd407e2138107075140760cb86e09beb00dc6fa4ccf999e35ea80dc0390b1e406625f8e64a02f00c40c0805aa02b13ec7a0501382623f9e2728fe692b7125c06d895b19a1404636a87491e8d403e1bc8b9ea01b00bc315413b80661b2c399813b1cf134560178d148aaf06042ab4e1786e6385a805c1bb0a85077e42481dea01315ac4248956a00f0f64759500586162f0a801c55f18e940062b182fd0cb93ffe50689c3141f283450749c59ffe270c50689c49fff19bc33b866913913ff617d81e6941f1a0c5074a0d8d1219cc50649c58cde199c4e24a0d8cfe28327aec2fb1eb93fee33589bc937f199c33889be948312ec25f8a409ff3038c0da8f449a0318b46804ff7896e3b127facec51e8a14fc2294fd1877a3f4426484c30e2e37da79dc4ad1a99358e194800d002e358a729c0f31ca52e5e213806b06563cea30ec1bd11b10f3e24f841b1c2a194c1e7861d172d3fce3c3800d1b813776211842506d60e3432985931d1e150c2b586271bb93fc60de8fed8c5e3a3a7f4c0d7196d3d5e3d08610896303840db417582ea12c427748ed81ee3762472c6af0bcd089e125822691af3d5c2b848d591aa235c47688e305062392476c295051223b2473cfe911cd3fae7f58fed137a19dc5024fef834a2ea27f6c6750d1a272a7f5c6890d0e19bc4e04fe985120a844774fe78a2e12d2738c3f31ce137be02483731bde35ea238c3291c7d11a6238846906dd3f963168e8e80df035c0374cf386e638721d4c38d19e502a61d480a9012d38ce01d8e32897b161401a81a7097a0d646f94fe380a20e2c1a64fe1830e39e27efc379187d3f7628a8e3e9f7f011403f86e30d9631aa7bac04518d539be2808f748dc300dc6c98071019a39ba0fdc58f03f5155e2c485568c57163c0c485568a431b6c3bd85850a5d018e01785851be5002e1bc80f718f21b7c3a386e10ec60114031849701a610443158ef7087e002c290835c9f6300f46e04f718b16337a664c0cf199232da768c1d9072214542ca856e999333247944e9b8b8628da5b0c1bd00f11b3606c80cf16c114463668000895f)))) (q (q (ReplayFast.packedGroup 6 0x27544e9839f08660ecc30982a50ea60a3447e8759134e3c8c0e1426984d2083c4a0824907f6278413383f506360fac4e9827f13aa171c11287090eae214475f88fd08660b1c4fb4269841e250412483fb13c20bbc17882ed131224644d3816907ea0fac13489d313aa1bbc791420f841e08ae09e904c841f099c10782170f020c5a107c6a513ee083c2e18665027a0ad44f983fb13c20fac1fa89d513a60e7c21983b30eae1e7c30c8e9b0a5208ac4d342c98d4a413215ac6af10a9083e13f82a3051a25ec4d3820f05da33da158c433054d097e05f827c84570aac4bd413d8b9e26642e689d30b9227dc2f085e3027a08ac4db825f04fe0a344d382ed063508ae2e78999027a22ec12585cd13a6172c4f485c913ee046c14c8e4d0e061c2436187590eae0ad41f189e108661a14309413d8b9a274c09e89190b9227dc1fd89e108660fac4ea85b504d23a7209ec5e10bc6173c4cc85cd13a616d4115813d136e0bc475e831f04fe0894124908a827b17344e9822b014217244fb85cf1332172c4f48247209204f46438940845702841f589d5073e17244fb83fb13c210cc2f185cb13d2173c4cc85b50e061c2436187190eae1e8442883b111fa08ac158898920f23e4c4f784f7128108ae2f085cf133217244fb82f105ee26dc4d3822b1d350ac62f085cb13d2173c4cc85c913ee0ac44db8299045612ec15342b19d7a09fc156872084bf097c4c485cf1332172c4f489f70b8222ec12582250e061c2436187590eae1e8415882b507c6278421983b50b4612ec30b42b5917617041d7886f10e22754200839f0136313c1e68ebf090e16941bd840d1aee1192158c7590b9e266412585a920fa04744f789e107c627546558b55067e059c27742698132027445d83eb13a9097e1778267209a16a42e5825f1282081418f425f93d2140427b89f31cb227ba115c26d07f6323c4f0868513ed070e6638918829f27d44db81c313320b5c12f826912f60ac413f8dd513d2053c4fb829f11fa08ac481414f84be09fc6ea89e9029e240a158c26912f6070c4cc82d704be27d4158814f059618444a042b184d225ec4fa81c313320ad43c68769136e278434589f70d7216dc5e182b10592269c47e8437146d09a616b89f50386266415a878b0e3226dc4f0868b0b4209a44fb86b91786049447e82b3134e0b6464042699c9209a22d0c29d053627dc72488fc85af278416b89b6856b26dc4f082b505af049c45d42b5936e094c4f0868b1316274c2ed82d712821e744bd850313d209fc12985df0a0a16842db84fd13e627dc4f782b52006269c694898885af26dc129868b046216e44f441c393ea27844db868b1d9a26dc4f081c304d3049447e41c38f2632644fa8127117623c434582530386423c08f830d0ee2262448c82d7134e028468341c393ea094c2de88f10f1a1c141118137024e22ec0f48269128207e4846813913e627a44bd853b00ee070a683c0bf010a0432478c27f052e0a6414088fd13ee269c683811f12311e764c5850313a627a40ab8e8884f302fc17b8278829f0b2c0a742b7856e331a390cc83134d18466ea850313d10c4e189866504fe1ac435786a513c227cc4fb85c311e225ec29487211cfa262447e82ad134e17bc308879d0e0e088c09b81391caa2502478c5c304fe0b0c15588fd134e10dc478879d0e0e3c72390c5c304fe14a473e88fd055a269c64185ef0e423d5a73ec4371cf9423e16d830ca11b140c4fa42bd84b60af418b508b842e2502472c5cb11c9422620d8450a10f0ef422a50859126089278fd07b1e3e1c0a841cda506a101360268086a0f7092c78e503d843a1a7c83d903d037a167a83fc21d20fd42062d3904ca0ff099c661507d82da2d5283dc69f1d5141e60bc8242a0ef15ac0bc8570a0eb13342a14e1593b624dc27d89d8944b03745124df78ca6165c70a83e70d7901c601a81a500e1260e0ba84ef065e00aa1dbc62d0b3206bc7ea85451f0e132c6c083b71bed25be4b789829f2705bc7c950738aba1ae27a1cf431ec9281e3178e42940b066c6f949c1940a281c33f89c0a0e31654721506f8e2e0eec6848d7492e308ec11b811492df41bc4b8866712dd41be339866d1301260e4c289730cfe260a6edcddb141941b62148ef0a0d7418c2a2506980663d4a65fd063037232fa833c61b0c4e33e2832c3f71075418e311863519f141861ad852c9bcf00cc6f34e7f81ce39fa249c0e103623d121c2c49307093e5e01b86391e1e15040cb8f96a0bf06bc2cc821e8b4b16fc2f684ab0b4941760da8078a02b109c062405b8066012480a805a9d7712242068ebaa0b71d943a68f38971f37643738f2483c702140f1491385860c6a482c3a71de1240648289130cf22402482c6730d16241224fc49f171d04ee022813b0dc63a5282cc9791a2624f282bc05509d20d3282ac63f083e10746e38d36a0a712dc6af50518a2a16547bf4eaf892a3aba0b2c1651e8213ec3c84cfd871a164c67e504f85ba316c82442a5854a184a826c2670bcd412e17989569f270bec7c950498b860a6411145a38b42168c1d94e8d859a326a130c5cf04c1331e05f8cc6815b02b47465047857e384a13cc2bb04f1184e2e082250e121b0c3ab87a10766168c30943c39b2213346ae83c308963cd27fbc3af1fed218627c8860a08b27147ff89cc9263) (q (ReplayFast.packedGroup 6 0x22bc33688ac87d70fac429867b109d0fae344868311650f76194832b06a90ec627c84fb0ffd0e4e44e87f90a0a227a1bdc4f710c50dc607b8b8e869f0da40d9906a86930e3c034842506910c4e0c3872a861f08ec65e42a1877a3ab20fac06b0842363a0f2c49b1cc905967868e5a82b300cc7754137812a3bc2078c1f50c3618bc09b837b02aa00ec26285d10a7203c41fb86ab041e03cc049808b069e232a078c1370076005400784cd0a6e03c41b782a1011503c607881f50c3600ec1b083eb1de20e8c049830f011503c60b28137099a12dc29c853f06f60c4c0fa861b0c5e07940ac803b00221af41f983e71de20eb42d08a3301e224cc1b888d50acd0dc65328a6314ba122447388da86270c4c01d80928627003c29b8015099a04dc21b82a106de102c18981f50c3618bc1bd8155007600b400684c50ba214e43038355041e3bc41f5876707460d44243830f069f0ec40ec8e56861f1a941878209062a100c3cc804c862707d430d862f06f600ec00884cd096e2ca477883711b2507d61a784cd03ea2cc40b284cd06f6162c189874907263abc606439386ea0e4a189c539099a00ec1bd8137144e079400785370daa1d8c595848f1402122c3238c11196e0c4c1ee85a18bee41b2245c13706f6003c26685370c0e122c32383dd01be2cbc58e83130c4641b2239c3751edd07d61bd816519ba11cc25b802d066a1ccc3a58f4b1d5e3ce458781f5169111ce25b802d06f60cd4399874b1e9639941ca858b06ea30dc0fa8c308803162c5db43dd99622ca21a7c37b094a059609b800d099a16941aa838714b504de1a786230a72055409b816500223bc42d2893f07de36821a7c539007605541bd813702ca0d3c00a800f002213142e8863d0bea17e42d284731cbe28cc07888f7118a13ec47c434f8c5e1a8c1a74371819a28cc2148d9c869f03cc47d820f841e036406e8a2882f341dc649856a82cb04dc1bd84a50a7214fc0aa813700761aac351893f02ca087c0494165898a395c0bc85a1192504de0b285a103ea04dc0aa84cd0a720d3c59584891e7238543a384dd194a2c9a1a7c1f5005a12dc19a872f0e721ccc39d86d10e963ce402d85a1166907d60f285370a7216942e74165826e00ec016800d099a14e425b81f5165e0cd439787390e661cec368874b1e72059453f8ed714e2016e02d879082cb3ce40b28b471dae2ce20fac57d1c6e3d2c4ed848916563b5c593413786f607940ac8155005a003426284cd026e14fc2e88539096e0dc42f08ed7069e395c1ee893713b625d428281f50afa27745fd82c9043d0f7661783dd1ea6124460643dd8afa2d021a7c93f069e385416483dd080216e42e38997124613ec4ca45e1896e3bec2f08c211e96301a2f0c5e109c22d022f0c9eb1e8215f439e8ddf18210dc61bd81e5005a133429b8539096e0dc426e85a1178e0cd4397873b1e822cca1b8c56b0ada0dc41c48391038e2ca47a983350e5e1ce436f873b0da2016c61f8ace8b43003c29b85a1095217dc778437d951a0df454a45cf871a15aa200c401132e25e449e89f3136609240f986790b9d100620084fb12ee26544f789b103ea09242f04401923a248c49584011282091c2f0c68d0b9f0a5416f8c91044516e64e7893509f627422dac00d00220f441d683610695169600a800f098a14dc3d6836f0bea168e2118ef0891b22a46d0437b886e0054007853706f60dbc26285d10e2d0dee31084c511520e441c58efb099a14e4246838f06c2188431681550076004449f8c8f1de208e41d683e3089e0dec06685a30b4a29cc7238a848b4b123c5378a7f0b1634ea2d1cf150b46123c3ca8c0a8b471e54604448d802a003c26284cd0a6e174421b82a10e2e0dba21bc03b01150a861c5835483cb0a842f9815902aa00ec00a802d001e003426284cd0a6e14fc2e88539096e3bc421b81e50626102c214848d12ae412c17f82fd03ba055429f8539043e00ec046448d8c0e18bc316869501e228cc62588d5177a159c6008a5d091a1d9a2b3ca331b26290a189c4a906a907962f9803b002207943e48e310cc6355c317862d1cbe0c4c0788a33119510de4a388c906dd0a8621b85f302aa131429b85d10a720a8477844378be6131429b85d10ace196432984368acf14dc0aa84c50ba214e42b3893f03cb1a3c647823703c9159e00a800f0f5a251c1b742a18be6159c15087c90cc60c4c49f45678076005400785a10b4618bc316868f127e159c1b7842901e228cc47d45a38be610dc11e823709de323c49f45a1801e00341c4834b074e363a21bce41002a003c32e89471c79100649e891d03ee24aa1f5c5f712090ed66ed833a87633e7482f864086f73a0c6498e14862708f432a84ec85631a0415842d784c6086466142b584b216f484242a58bf21902134c5cb09a108ae40e867f1035083e8098a2514c1070e2db867d0bbd04f609e904d0d6227840e188bb024623f410782bf1332092c189420f8d6227840e188bb023a246417886af13e61a944fb820f04ce0c5c10b8213041225044bd8529177e152446b8491177a3da477d84fb13dd083e13f826704561a944fb820f13320a3415189a712f60bb41098316841f09fc13041c387f627840e18999208e02d447e80a1023224620e1c3fb13c2083c4a0824904d21a9418989f70b86199412483eb07ea) (ReplayFast.packedGroup 6 0xc7c18782f1016a1f9c08b87ba8393096c17682a90635063e05b885316220574322816710de07340e4818e839b0734452815d0bc1063e05b885316220574322816710de0da41b3832d04c608640c7859f063e0c741768604839b057405b8853162219140b3886f065e0cac27781c9847a08e465041678cde19a4459415d9622059c0e4815d162219a40b381cd03930724334866b1119072645686751129059e3228b1106ce0d7c0b381c907ee0fcc1f38895089a221423f845909322cf20e4c86d02cf059c588866b0392221c0b3879c839317ac588866b119216fc0f683fd07ee0fcc3da83e7192a21d443f81c9104907b6588866b03da21741f7885883db17ac588866b10ba23242df83fb192a0f8c3d9882110b607261cf8121897e12e47438226816f2c4418080b70c8a19b446d815d0ff102de05b8b110602169205bc0b7024222540aec3f710d9048605b886d07fa049c3de40b796221a1409080b70392057440088cb2002169c42a825082bb072409080b707de07b412383f7101221cc1f190010b4e17a42ff83fb10aa1fd442c885f0f66216c4198863049e05ac2e0809b073e0b640ae424796221a0c0e641ed96221a0c197832d06563c342e58c9707f6059c21b88790ffa1ee445083e3190a1704127816b110220d404d82d9050e1b143818225192a20aa0e4c121016e07240f6824704e209ce1fb887284e32c44341836906be0cac33083f704e2325c0b3856e84e3219c3fa885f0aba0dea123c3f710e60b442d3885483db2c44342832f06562004409847d05b621fc0f68c9510aa32b441285cd1112091c43a816d10ba0ff43da809b1a9107b658888cb04a220020e4c121016e2c4434281c91002232c40987e103da0946138888702cf059c12842718fee1f2427b888883db0b6c5888685065e0cac64a8855195a20942e68889048e21d40b6885d07fa09cc3da41c9824202dc197832b03da0fdc0e4819704a20fbc1388c95195a0fec15988110fbe218c41087b302da091c09f8099209d0ace43b88150fc6226c41387b705b605b412382739c9a026462d4271824207b40e48197016e09441fb83fb04e221cc3fa87c906f509c63f1811b0f6d0946786872083db02dc58886830fca0fec08d87b8839b0fdc43341c9824202dc1fb87c5024202dc1fb801d06be021c0e4880482cf14ec4624115865e0cac3e540b7962219fc180801d06be1f3c1f587d10ff202dc3f38115106e17fc38682f9200211b432e822b010e220c2ae809d0bee05b40b3880d0393085403b808e82cf0c043fc82f90bfe0fac33f879b04fa0acc070882d048e413c09c8caf0c21045605b8b110cfe17bc14383091622073408a8b1106020fac106859c822b07343f382dd06020fac197832b0456045440681ed04e21c7438f81950392059c0b684f10bed072638880fb039107363f382dd0ff20c041f5854b0aba158c2fb822b02da045440681ed04e21be40e54115842a01dc04940b796221fe43e8830107d619fc19582ff0fe6206423a847d1c96152c2b18837110617dc11589870bde0a1c0b6825116220c041f587d10ff211d417f8e4b0bee05b419180a1016e0454139807b0e3e321c0ca861103de0732128c7bb04a2026c387871b19050c8e17f8ed485a30bfc7964121819a2c44342867f0d060c041b38323065604841f587d10ff21ebc45c82d108a621ec21c85c10f922ccc2fb84df0b420f841b98417110638342f6874285a32c4433f83f10fa1048616883f702410b4664a80cd08a2214414f8b110d0a0c0449d8b2105a22324588832f065a200464285cb110e12ec25f8b3f197e2bda090cb110d0a21741fd81210f650fc61f881210f7521461f7885091b7200442b88530cd6210a46bc5c90f5911461b3845107de114a465c8cb115a1a3444a48cb8d061a1444648b986ce009c064881901891fe63fc867f0ce622e2464c32916092316197832904d11a2601480150d12058a2d2c3290656169245dc5d909b121c619783290b961362437c8ab115e199c456485186ce173447f42c1858231b2425c2ef1b29211e00a821300f12076406867b1015206623a870c8f930cbc19587c88a57160c405889d0a5622b21c9c9e70725198e197832b0472098c2778662901f203c40c88990cce225240cc6710cfa22e2407c8b3116e19ac4484809865e0cac2af8c449003200445c867911292006342866d11311f463e888b30d1622523fcc8b70cda22ca3f9cb110fa219fc3368661116d1fae183830b17d11f4633f8685112118163028ef1197d1f2e4318cad0fe91f262ae84ea863308e418c4659914613fc44d43b18762196445547ad8be633e23cfc84f09ea21123cec3f710bd15d61b4835f05ae098c10585748d631ac442f475389fa21aa395c86b10da199c439422b8456203a308c61110011c8619783290052005472d86ef8b96135a358c4f510d51a26786815a8cc722ac450865989fa1ff232ac819103619ec40e464190d6186628287f48bef17dc4524613901a202427e87ea8c231fcc33f87fe8bef228c33f88468bc322cc27e88008b9f21ac2dcc4fd10c516961aa85a1907621ac33f886c87d70fac45688ab0cfe212a29bc5371122225433d888c8acf1f443e5867b0f9d14de29b88ad0d0e22ca29bc6810cfa22aa245c85d10da1a044334437886e19dc34188b8886f))) (q (ReplayFast.packedGroup 6 0x172c0a8902684470b64292422185b20a1c1864219865e0ca437741a383460ec428288a0827f107409f420b86d638ba0f6c1bd1cfd078e0d98f1083c308340f1413d860204f209cc6770271073601b8334839319ac22e4195893a3eb20c7c2071ff90506355814082fb172416441678712415a043c607010d05761c48d02810302040be414780f601b209fc5af06c504f64e28ffe827315dc50741218702104a05cc32f065632b2043c18f1622021c05c8537043a063c5888087017214dc40782d70242157409c849b1121048658880870172203c29b818f05e6330c11c8f5d04b6048416b832f065613c40ae81398cfa1fdc27e88888243063c58880870172203c81e8536817304f41fc8121031e02e409c813f0f7e087418e8167055a051a0b3c0b9031e04e409f87bf0242087418e827f10720b8c08b87d3057e20bc78f87be828f045c3e9413f8242063c81e818f0242021c10e813f1986096c16b814702bb088c40d4147831e021c090821d063a00a409f81cd1986096c00a82d702b609fc3e481470c26057427e881682bb086427e8828828f1ec43f887ed0fde0b8478f41398242063c09c8167043a0bcc45c8e4f05ae0c7409f8f0b01ca05740a34167827204f4090818f017223243f4821d05e20c740ca88d1031e0c7400a816716c2023a0cac19d020e39ec25241398242063c05c88c9002a04e43f482f1043a0c3c18e810d022206740b38b610fa612744a141678172063c18f8263100608e404388b706d20cac7858547192613f445341398242063c09c821d05e6393c16b830f027e3c2c74f8147805200540ad87d50fae1f6410c87da8273063c0908139043a330c18e825b207a0b4a090c13d010e063c05c8b1102ce0bcc1f081950cf622040f081e9024220ac0e48e4f106a159c1fc87b904b2026c08b87e50cc211d42a5814700f6076410b86550ffa05a46f14121832a04f4588867b02420fe43dc4121832a04f458880b9010e059c1f0867b11020784464818f05e607b418d834f04fe16dc1978329013641ec38187090eb21d5c1f68879073e313c1d984570c12287c09085a709a222720f6c1951622021c33d8663031d0786588867b031e02e4043816705e6198c18f4195831e2c4405c808702ce0bcc0ca831f0472098c0d1c32f06560ec427788a2832b07a4588808703c2195445580b902ce063c1b48213042e20742a287ff0a52068c0b4827f039a20dc1708c830e3e06542bf81ca83c3063c1048087031e2c4405c816705e60c7c195832f0ad2228c13183b0827b021c09e886a839b0bcc2ff827d055a22e20d1c79b177e0a4441b413d962204f433d886682cf22dc33d88ae827b021c0c78b11027a0b5c395413d810e04f43fa87c90b9d057623a84a4827f330c11c82f31eb904f6043872b1621021e0c780b904ce04fc04383f71f1221ca043c13f031e099c05c808706360bcc1394087827e0fdc0c780b9027a063c13388c916220bcc4a6834f010e211c03b8e4f0d1221c42958afb097e217a043c18f04ce04fc00e835f2072022c043908105a104fe58881a309160ff41f98b11034604fc64a88250d0220aa09fc221031e099c58880b9034605744a682f306360d3c13f8367089a073444681e11276182c3e3891302ce1a244388afb027e221a0f0c583167d07362e1868110f21ee4219907b0e121d5c1f38ebf1101068e0c780b916220d9c1af907f113204f41f983e7089a21f423f84331f09063e05b8b11031e126c421418f831e02dc832418f816e213c58880b910ae063c40f85c3049a19f442181a30e1a20c414685a107c2129441f842f07da20f41128ebf0eae1c220d1c0b71622213c33e8843031e207c12685c30172215c22b846d08ea20fc3ee809d034620c414685a103c2313c0e641e1816e213c126875b0e0a08920e6c3ed1079068e04e80b7109e2c441f580b910ae0cbc19685ff190a372c800855d045617dc173816d046a1d7c27a8c4f108a175c41e418f992a02dc58883eb0172215c0c785d90f921e7c2fb418f99f20fac42787c90bee1e7c1948f5f02a613f4308416b86520cb42e683c482cf201c340880a82bb22bc340889882730bcc44b40b9816e2c44322815d101e059c437818f0cce213c0e68b110cce08742f580b905da20b42e18029002a0c7418f827f05560ab4131880d00f21f3c3ff815b03da04e43618aef14421e8406d81a30c2d02e65888667105a17ac1b3832f004e0cac41b82e5043a0c740f082c30f9e03240b587ff04c632b42ba820b063e228c40d82f10a9e1f9c05c8b5a82d70c3c14685c3049205ac40d8169044e0c7c17887e718ee1c743838224844f08dc13287bb1e3a1c0c5aa82270d8905ae124828d05de202410588a304ca05ac3dd8f1d0e061c643628c77044f026c3f3888308de04420f0cb110cce20dc10e830f105a0a3417285c30bd60cb4195880d044e206c17788090416228c11c824504c609940f681e10ffe1eec381854b02d61e8c32786c508ae026c1eb8882844f2c44333880d106e0874416828d05ca170c2f58367065e009c1958c830e3a1c6c38387a703da0c7c17887e70196088c65685751146153c32780f916b5088e406882d005200543ff815b043307ac66041ed848a098c11181390ffd07360ae80b71622063c333884f0c8a059c4378ca904b62c4433387cf043a) (q (ReplayFast.packedGroup 6 0x1a44436883b10d6094c3458029002a00740138125023e1f0c3ef82ff03861e4c64c8221106617fc12f40b590762174052886b0d162c441298029002a007401386b9024a047c09387c30fbe1ecc724827910420aa441987290ee1029641d80b5014a21ca05ac69711ae02da050c09b0046021c05a883b10ba045408f87df0142321c3fa81ef0171045642e8115107502e60f08810816b20ec42e88730cf22c44052886b0d7202d405c4115824e1eca05cc85d10e600a400a801d004e02e442c8273024a1f0a05cc2530cf200a400a801d004e262c092878b0f86047c3ef8279131e20ca05ac85d10e6029443582530cf20d9c196835f065602d405c885913161e2c3ac81151c922084140883304f2120c3ef8c411212216a08ac27f06ce00a400a801d004e1f0c227829705360a1441088051066175429e82a4817309fc0148015003a009c13985db0f860a5c41040b5865e00a400a832d003a009c20485d30b6617e441982850281029633c8b110052005400e80270d4221b4052827f053a0a7c14c8287100a1f0c41088331c261ecc08e82b70fbd029633c8b110d4221b405287a70ed217ac6298859024e0fd43d940a59cda072422b84590fbe08d442d4087804620ec04d885d06d20d7c4338087014a07e40f887f5102202e42b5818f023e1f7a052c09b10ba008c41d88670d1a2c4404386bb0d7a172443982df065e0cb4833861f0b6617a42fc8833055620840938e130f65021e011809b10ba20ec433868d16220da4197832d010e21b435f80a5016a147c2a082190b961fd4642824f10660a1c11087270ed20ac41538859085e05aa05ac0230136217441d88670d1a2c4404386bf065e0ca4134886710be02d428087f4816b219c05c84f310c5029604380230136217441d88670d1a2c4435f8369065e0cb40f481f903e21fd4408821905fa15040ce81e70ca2335a043c0231076026c42e88670d1a2c44347886b04921eb2011c09b0046021c05282f30d2a317c3d685d30b921022052c0230136217443980a50d522c44338817d10d50296011887301362174433867516221a9432088670cea2c443528270810f008c04d885d03d20874104821710ce20443fa8169055e20cc170808710e619d42a685f11ca21bf40e540878d2a1eb458885c90d0e21aa011c86d010e008c34f869b10ce21ac05282170c31029608a886d010e008c34d869f05e6029418b823904c6068c197832d065608ec11c83d70ca613c2052c86d010e008c34d886b0b6e1a7c433809b05e6199442e827f014a1ecc11580b50f1a20143b48529092e0a9a052c86d010e008c34d869f10ce0bcc052411590da021c011869b0d3e219c04d82f3022a02960528640822b21b4043869b080d02d613f82bd056a2082052c21706d233dc0488093033a06f42a2402390da021c04d80a50fea008c4318753016a218a011c11510da021c011887310ba216c22c886d0bd6021c332886b0d6a095c40481c310221e2c1748fa2822b21b443985eb010e199442e811510c6008c43586b504ae20240e188110f160ba43d1864d0392115c11a87de80471abc011411590da021c3a980b58d5e13ec43340a590da21cc2f580870cca026c42e817f04c6083443386af022a21ac2db81b7014a1e2c3d182270392204430a87de814b3b3411588210f66029405a41b790d6021c332885b08b206dc3d4878f1d9a1ac41188820836f17ac0438665044e06dc32488110fbe152c0c7420d90da021c04d85770d6a02e410c825110c5026e04d8867041a0964138c86b065e0cac27c8cad10c50966106826b04b221b43518c8e84b3026c10680b910ce218c303821904a313cc42f420d8136219c3fa820d10d6094443680870d32008c27d886284a30834435809b10ce1a8c58888d710e619dc0be883a841b1fd404d850510cd06de175845f1e31050613887c2813709643fa809b10d6095c0a086650d661a9c34e883b10da21cc16f85b70bbe1e4c64c8db710be09440db414184b21fd404d886b010e21b40a0850310bd026e3fa832f065a1ab41fd83e3010e1ecc42d886d04aa026c2e487ad0b6621cc2f485f910660b94148883b057e083410a8811100a05a47c68c50857f021c436832f065a17242d985f91066167c29e9063100a07cc1418ba88523005410e831d01260b1c162807884b3096443586ad1a4e021c436425982fe04542ee8259010e21b40a086b084b305fc08a86650d661a9c34e883b10da21cc12985b70bd60b7c2ef878b0f4639b432582270a9620440c787df08be216c1f2811b0f6509460a0886d010e1acc41d81ef102220242dc41b7861a0a7414c8805104214ec12841418d4e174429c829116221eb44398673107608740a08093036e0c72124c32f065617441248258856717cc2e48cf085570a043b88bbf0e4a15ec78b42a984e63b342ef85bb10450a4619783290a721362139c5d304e30ca4196844b07890966197832d04b20e4c01185d11919008e197832b004613aa128c15704a1099601b8d8484b30ec43fd88a10a0a228a0d1c1a307621fea011c369002a008c00e835f004e0cac83b89830ad50926656824884a30cbc19488ba8493092445084f51139092632c84f309f2227a123c23b1d9508d6196832b01560f5a115c2590bbd089e2a78e50816f02dc043885284330da419783290432) (ReplayFast.packedGroup 6 0x22454442df86e22c3400281b505fa0d0468f808905be2a1c6308d99152a1b2c7f2874b1d922a5a16fcd1f11da1b8c36f86cb0e8e3b2416f8d9915fd0d0600282fd06820d0c1a7ce37161d0d2671b8a94868706d403380890536354c5458a91096e0baa1a0c005036a0bf447686e30dbe1b2c39f87471dfe3b241a0805b165d0d067f28b10865f12fc7a74005800a2c02133c8c7158100161b980050b120e5c3a7870105fa0ac47848b03034306240d0400585fa0cbc00283c316190016197803d05fa34dc25b826706822efc46c8197000a2bea1a0c34115f5099e17e832f1a6e12dc0f4803d0c3a1324261809104a6099c5788c611649099e0f481910312163c133834115fe1c5c7e5434183320012197cdef16090cb628a844705490cae6f78bca865338dc5a043239c0e2bda17ecb0900072b7c00180891c222a22158ce0715d908062c28bfc817713ec1cb400396022b7c73a87490ec60ac417e8373064e1044157850f160a0c8c24b80d3087e39d43a586cb0e9e1c043a486eb0b1e2c3431581890a46000c0008201023602ea191cd911aba133406683af08823cd2158c2fd06e638243a586cb0562366457742b186e638243a586cb06520c8c1588adc8647163c1b98e090e961b2c3a787010e921bac3b18497064e104406982af087e0c8c1588afb0c56062429180030002080408d8ee0864738dc1b98e090e921d8c24b843d075e3b14069874b0d961bac03382b115fa18ac6ed800308320c8a194cc6315e50c8e6318af885fb0c1417e8ae5063e23b437186df0d961cfc3a3805a82c71454162838d0a8e09a41668635084640c40b142fd860a0bf218fc089151d001663186c9000a1b3a15bc48f056d001637987010d82001218bc08906172b2c7038aa8849b1d3c3808ee283ff125c0ff4183892e033473a87510de20c0c0968e750ea21bc424b8ef301321d1c39d874f0e02163c0c48e371e8202cc0c141ff8b0a03f20c1c4e3039d00162c781831dc6001428682010b7a0934112830b1125073e24b83031de607fc17381ce861b16142c78bf8861300c407b818712b10c1e1648aae860b0dcc7bc8e0884330e3410c42fd9bde2eba162c38d05890be6212826885e3067458242ed85fe37a2162c4250a3a09a2089c5151b2213346ae81131e6905b60ce8bca81fb0b247fb84d281f72cbc24b804b1dea021c52b8da30e921d1c07d80fd0e621b7c39d8c591d4a05b416242eb80663d3a164c60f20c20b22174c39100d20ef420d849d1b7a11c467a851b1b720cf4008800d0c4a345a172c49b09222a0216bc5151abd0afe0258da31742106c1c6849d06821d1c0bb8791093615dc1e78ba6807310bc16b8491057e1e442bb849b090e019c172829b00721b246318b16807300e43988edf066a0ebc25b8f7d16910b960ce8a9285c72e1414d8b8285c300c42ab42bd857a2edc1838ba885bf128c31681b50b323e1c2a282db9c3e113215bc2b7202d0b6624d849118750b5e0188049010e05dc3a582bf0d9638047a742d38c660efa168c49b09222e92073c63901ce4222165c493012106160f48090822f3bd43a386df18b21cec7a0816d06e639843a586cb0e921d8c70580fb01fa012c6d18497006239e46cb8185022e103a164c60f19d90b1601988f31dbe36a47674113819a0ebc08942c3871a0a4415a42bf80660dcc3a487470e961cc439d86cb1dbe0cd47308e9909820f2a15ec30320090ade6fd8d20856b0e3463382688227181c08942b19dea37ec63142af80ca37c2155c58f1f050aa62ca81b30c46390a153c46b08f61af200ac015069105ce00a8172815b005405640a3802a028a152c0150c7d0a7e00a8d9e853b0054234429b802a3f720a6c01502990a6600a8d78852300542fa4287802a38fa13dc0151b6109e600a8c6484e700542ad4271802a311a134c01506dd00ae00a802a84cf1994182831d0b3a24ba12fc63906e6097c0cb8df5197633343708577075e121c7e7425f8a6a1d243c881770aee121c7b042599c4e36720dfc1bf0a85095e0dd84cd0395094e00a905484a3180c13d424f896e34da124c5870c1a14c43c8423583622362118c58b1e550876329821c845b116c730422b80620c4a113c631210d088645a83ed1d89087602486df0e763a543148f408433194c0bc404d9b660132106ceb70c7507e620d8e2083c3065c0f04073894601ca0f8c5931fa107be0c38de683cf0c1410041e19fca2eda0e5cec5075e3d142a380cd0885072600a8d5320e201a40ec83911da218fc6ed85f51926371c1208239047a10a407041c39bf63ce20dbc57d1e55068e2d5842c831f163c757830519c104962048125080d05c600a8d910376357426683c300ce00fc28a8a0d06923cd46ee8d4d1d1a04c40b1416f9322268433989a282d70b2c116414182e2324a039c62d1ec2065c03986e106d6414a093c06b08563432092c5d70741047e3a68b9a823b380c7e24115802a255c811865e81d739dc649893e81c3044402640b9a0e61afa05bc189030e2e4205ac5f10c961e9c3d487830eba129c1e6833f09dd02966308c18814303b40758077059d026e0dd8dac802b0054464408786e605dc702834280530bcc133869b0635009e0b7856e80470b14754401587ba005200ec0e116c1005604d885d004620ec04380a1014a21ac3458b11016a))))) (q (q (q (ReplayFast.packedGroup 6 0x366436487311a8e29a47038a831bfa0d0c2c58a791f9a2a12096c06118c2000c018862b14b1045e6e38336818f065c0d28116814b0bf456e406195da38dc1b984bd01f6360c3ca8d99030e065c0d286c90d8e1b2c6e286d50e761d2c2bb858b1db60e5426e812d02a2031c03085151da2045c05281e317ba3fa479c8b5d04f22f8a052c51500060dcc5198279177a12240528ac480c338dc09680c7097a0dcc07d8d83032e06943ca80cd1b321b24365874b030e37142bb858b02a20e5424386c70e763b6c26e8061064e2efc0ab8bd91e7210c41ae850f1a3a2f7c55c821d17cd055e1138be6818f12f41b98d83034a1e540668d990d961d2c0c38dc5072a121c5f280c719e62f6a063d0870c72031a0a8cba9176e2ed45038bb2825b0dcc6cc86cb0e960e54363873b030e371476d84dd0b1615dc6c181a50092349407d84bd1c6e2eac5e68bcb1da22ac428a8487014a03140898c16822f14547f28f7f1785044e0f18bbc81f700d42c78a04818f162c77340c5871a1f32052c6df0e7608b46ec4081834a2aba03ec6451bd101e628a81be8097181c3b1843a8073186c35b40198daa3862002c51519f9000e0018019000a00ec03e40058072001400c8089069100e60028039009638d4019831315f9001604080790032000c04480a5000a06c40898a92800b029400180190102001404480791ac62ae2052c0390006020403c8019014a06c411a8113005a0c4c07d40a5810200e40028019000601e46b1822b01f500e600c8089018a000c00c8039010201e400280a50691031600180190072020403c8005014a02241858d63036a044a052c421018e045c3718dd901ea0314008905d014a2df208bc73f1dfe2cba063c0c703622cb4089c63920e1031e6b18bca8103000c071800480f30dcc5cf851f00720c8403c8317003101e679287470e76000c0028421003200e419f83550b0a2e3c1bf80f509ba03140088079042a084449c40398032000c01e803900fb06b478380048073000c00c803d046a001421080e31ff234dc25982b100470ef467a84a3041a114a00cc019004638dc58d4019804640ec001800501c6108400c807d0a3e36441528aa500722aea03ec019004640bc58940198006001407184210226000c00280e31e8a00f42108067012201f400c83911a4609a469b814b02da00aa011c0230006001407180811b220bc404840818046045c001800501c610840408191018e34042ce40c7867e0d542c78cd88103008c08b833f0b1e06441aa8cda8047045c001800501c60cfc7a28091025a364469b815702a23bec6918421077a317467a845309460fe41fb8023116209bc04080c6825b000c00280e30842044c08b833f000634dc77d81910b1e166c096818912a213845a5412d8006001469b84b70b1e038c7a281970842019c7928749198a14bc29981890a1e181c82c8efd04d1045e001800501c604b401d8079032e364478481170842019c0488391033a09a4287851b0006001458e8b2d04923e2c598412d822e000c002842106e604b4152832b1e4a381c1b1412d800a000c08b812d053e40ec07184211a020d7c0248def159a0adc564412da07604b208bc003000a038c08b8003000a038c7a281970842019c1b9809100320e44134807d1e12348c0e081cf0b1e060a0e7c48719e907062108067072209a428780e31e8a065c2c483970e923314127852e83072efc181839107361d3c38081fd038e3124082827b02db0254684407d80060014210806701c602441c882690a363d140e08d371a6201f2096ca9305c22a1a08bc42102270ef47fa40fb8006019c15f407d9b723cfa001cb0900fa045c0898003060a03ec0448a8a81f70dcc24b83950e8e1cec36f8e671dfe03ec596829f1655045e03e811706e6044c24b8395000640ec0488f79007605b400e8d911626060c58e411380fa0dcc5cf8b0480fb07fc08b811300060dcc19f8497072a1d1c39d808900fa2a4c6cd837c80fb0dcc24b83950e8e1cec36f87490ec6399c025807d1d4a3bfc07a83c7025a35746a78256825b12c40338b4b168a109c1628279071a158424282210f36131c04a80ca822707fc08b800309620dcc81d8e37025a2efc0898b24825b0dcc70487510de21d1c39d874f0e0238dc76d8e6109c604b458c8113163504b606e84970b1e34141818189013a04b405981ce83ff3c943a48763198a07fc08b800309622c0a02fc40d0912017c7774117861a0c8c08b831e861b0c341918341162a3e54594430d807a00141918341022e2ad47038aa11b32318436786cb0e021d2c186801d175e3b242c78ee51e0a12446028bc3203e2ef2186cec9061a30cc61a839b0922407c616434197020c8e1b9834106460dcc70483639ef22bca1afcaa91bde2a92191c32306870dcc1a0ce091f821d2a191c117064602245434323822e0ac41918e3715f90c8e2a58373000a38243a886f10e961b2c3a3873b0e9e1c043a48763092e39847a08a8715f62bbc17e818909c60a9428a858f07920004214842b0166371c0e781cb037a2bc216fcda31679045e08b832305be31845a042df800a0b7c08b89c717b20a7c5eb432395ee045e16f804b000a368c08b804b1c6a0bf657e8afb053e2be216fcf250e9233143b1807b000a0dcc7038b9f06462bcc0ff82cb15e1001656f800505be) (ReplayFast.packedGroup 6 0x11e07a81e9030e01ec01a8e1901b61b6c36b86d90daa144437b86cb19de1d2405880b30dda04ac7578cd10012011c1808c170f56050c1ab8e1c828703d40c380350ece1ba43038b69020617940a2821f1242065c27f8142828b084412e854905aa12dc7de86f4800b001452440d782ee10ac6ad407d8b2a076403e8c2681a70f1c2304005800a01bc0498187006201a41c485150b2a076476880d7184e15c426e84e901ea05b40698d47097e3dc439b87350e72379c02d86f70d8233bc3688009028a142c6d5824b0b7a3b343c68705092e089406e82950255034e53284750ca636cc083849714d628d42c58eaf0822034c4a48749042e09ac3b189bb13fa19fc21f416d9aea11ec515400582da00140e4c03106262842002ca13065229940228f2b18d6162c3638a6b0dbe2dcc002416d80de05b40e48017143107260c3803106f201147958e790b161b1c36f807f038e072400b8a8083930014525416d9e721d2c3658031030e044e73c8a10802f1e1c1a9800d002e0ed2037c06f01c3000c5e7406f856e01bc04980d703b200d400180e1178a3494174804317a2041c62440e1892e16541c88069000614546ba81c901c2102c0d985410c0e1d9c06f8b1e81af1034244837503b216540e180431e723124127874680df000c037830d01ae346456740d78006035c68c8ad11b1a1b543a481fb1d5e071c0028ad681af363436a8749204101be0018515061a05b4001830d022601bc001818701ae2af465c8b5e81af061c00182e715a22a7c7f480d708221b54374874901ea3abc1018ad685cf061c1738dae84070ea400282031bb901be001851500de05b6567832b17e501be00180351e721d243a586d50d9601bc7f08a9e8227044c00182271dba2b3a089c0030a2a0c9c089827917e9044e001816d0a2a0a7c56881871e5636bc2c580df022630a2193c003064e2af41948bf2864f000c1938515159e0cae02281871e5635b42c581a51846078c6014329808a070a193c0031e721d2c3658f7515650c3650a8a6d008a0de46358f2b03861b1c1868a6f0dbe34cc00241c3838631aa155c37505550c8e621816707aa0542190c32315320c8454d4323819e3ad46c982650daa12fc3a48ec915590bf601b8379097e0bf47f2862d20390c8606c88ea83ef246c48a81f7122d0c7e24d8491185105b60358c1d02da301a18bcb7f177606645d6430d8b1629ca16bcb7f05ae291a185c5930a2a12a41c482210a82186c10ac215085a0e9c3ba430595de067c57842fd9b120de401b84bf034a3ebc7a942f98b1e1002178cfef171a067c5c942e9897e364c5e782e781ae2d4a170cc930ad90b5e0d28bba857f122420687771ddd0ade0018a4684cb04b47f284b7032e0992158c515071a3774134427b8522326a133c59503b20e446f482a500d21454070812d0a82045422282ff067a0034624425f854a3a441964257837a3c3a12ac4b70259093e3a2807c84930b1415a407d872203d4042807d08c908b603d808a81c316541c881d90a2a3b440348ddb02ee0124649824104720382113c4bf1ed508867af81fe843b25bc0f989c91ff6272a10ac42d026a0eac01541ff845210b42d584d683d71a4c72041df83be15ba0f3c04912ad068e2a08291034618f20e7c5930a763ea20bbc06b1b9209a20b8c58d03cd05a61d183a707fd054609a8147805603961d580968133062451e4061854a00542d1405b8066378419a4059872201a401f84cd1aba14546a290751aea3cd41d18593052218f425881710859012611e8c931091000e02c8049069e018404c805b000607fc06c8d23207e2c0c544806b0722039462e4099800641043ca405980b202640bb40bb8b1630f204cc05b00c2347c0e7832880b301640e7805b00c22c346cd8d1f1629016680680028093012402c8f468093000c0248373017501660018ce5005e01243a3874b0dbe1b2c62c8dd90dda01640f5816901320b9c12a87131c6e369a05dc6d30dae1b5439d86cb0e923b6c05d86ec824714547f2808787224024152405b960a000c1b98c6f0006051c02d81ff00063e6c0918b2300061cc40e684b70daa3a5c0cb857700920544713877d090e13cc043405b8d921cf43a4805a82470854091800302a2097c0bbce371695048e00181230e6234b2091c00302a201b40ff80cd1f3615dc1b98481075e3dec0bb84871c46347426e8edb0e821b4409142158006054412f8def04cd05460a88bc7039f33cc001415182a2000c0ff82150a4e073a10ac151060a000c0ff8d2d0e62073425b8f7b02ee126c65a8e2b1685048e0918e9883ff1e5400141fd87720ce20e7c0db167d070606c8b24837f036c06c8c04830712342d940e5884203946ba851b1a1241bc714416d884e28320abc5150b2615aa001c003144504b62c982d6818b146417c4061818a01840018a3a818b000c030816d02ae061c0188ef90aee366436386cb0e960dcc1ca8487025a0314525416d9b321b1c0ab83730d96238a0abc12d1b321b243988d470d961d2c7038061000605440ab816d1436299c53e81d905d23bd453b416d82a204b46cc83730d8e1cec76d84dd00c2000c7688a1082af05440968d990d921cc46a383730d8e1cec76d84dd0d961d2c703806100063ce42398a4d1da2285c5098fcd143905460018092825b04b40018c6100c2)) (q (ReplayFast.packedGroup 6 0x8cc13740ab800a02640cb80ab096e344c0f78077030e23342c78b12815702ac002851500ce363c04c8541017235a431385d5032201dc05b40c3897e07ba05cc38909ca12d409981de815700140338d8f0132145403b80ab0a7e009431385d5032202de17c88e8804b0e24215863d1ad21e2427284b519f615bc0128085018502ae00280671b1e01dc0cb85150132150425b8d1303de02ac0c38e8517d902ae21384b703de00c40558f390e921bcc0c38f33038502ae5f780b71d09026600280ab019a0262055c067071214542ca81b51b1e3e1c14885430ba218f4158808920ba3d14669800d03fe17441c48d69095a3a2c4248cfb1bd602ac0614099800a019c6c783890a2a16540da8f870522150c2e8863d056202243038099016210b41d1822101670d4c7ac40b18a2a05dc6b484ad0ade071c05883791f7d02c65638ac920b6375a04cc067071214542ca81b51b1e3e1c14885430ba218f4158833103fe14542ca81b50a8612dc01883350e5e1b7c03383891b1e3e1c14885d10c7a0ac40448d69095a15bc0e380811fbe2ad2040c031066a1cd43b286071bae0c4c548407b8b2a0e240ec8007184e37a417f8e4080f335a46c7407186a60e2428a806b02ee35d42a0833b066e00342e9834d09ca35a201ac0d71ae90016001803515ea00d40028a3a803300cc6954005806a001400c8071011a01a4152829b083e107403c8197060a18e47a18b7c80f300bc0588b8b172a163c8214071800a00d400c808d005e1454034829b00e215dc2c9807900f6065c20a84b700ff0b44732407b805e37cc1ba8b8280f30a6c182802f19ca37cc36d83750e022e4405b8bbd02e22e92038c06905360e2428a8f9700f212dc0e687390dba3a5c0cb8545024613946884019871214542ca9051003201ec0cb8fe520e2354c31986211f7a01c42618dc700fe1c5c1dd801f001e2fc41d6834510923c4a03dc3890a2a165403d8ce50da61b5436f8749010201c404c8fdf038e15bc272807f001e370204ccaab08e607c45564081803201ec2ca81f515522d447ef8ea1038e02e45ca401980f641442ca81f5071214541988019032e41c46a98633096e135c0e68d93095a1cbc2b786df038e3f7c54c80d5154d006603d90510b2a07d467280190dae1b5454c8aa70e661d2406a81cd04ca12dc55680b308e62aaa03fc3890a2a363c6b384c90e2d01c682885950a2a0a6c20d80b30172007c26484c305ea060c3108a54806b00d415b808100fe01c4002803506ea07d40188187013207c406384730e961b2c08940c7943a040451c40999426040451a4081800a01ec049407f806a07240388375006a001403d80991a8e1ccc3a58473097e333c0f08de680e301c401a8005011a16540c38a1106f201140188e790d8e1b7c03f81c70172292a038c035000a01a414d8a4a806b01c4002800301020dd401a80c701be0a9406d80fb032e2af47f282f91e55037e06d80fb032e0bc45f586391e85031e1ba803120a20b5c2488cca810301c40028081011a000c034829b16690206040807100620014001905105ae339436b86cb018e061c73c8ab2818f01a414d82671811020603880050006031c040808c818f414416b8ea719c901c60028071011a001403880c706ea0a9401a80fb01b6065c7f786391e862eaa06dc187006237cc06d825505f1031e00282a5083a107c034829b00e2145404080c7032e066c7f78bef1b8e1052063c00500e201a414d80b70102036c25b82a1179102c66e382a0810301a414d8d8b176101c603d807103ea02c42ca9051030e02040228f2b1ada162c0634081830e0dd401880811be6036c2c584b7025a0a84566407180f6165403880b3096e41442ca818701b6031c118808081b735ac6b640b98536007c1c485151bd215bc32b84e505a6060a059c29b0042007c28a85410c6618847f3818280e341445de80710dae1b2c01881871cf22ada058d05105fa0c8203dc3890a2a16540348ed103b20a942728c27083a0a646888d6702ba172c2a28213094602e2037c40d091201ea002c00500de2e0203dc3890b2a07646138de901ea191403d406f80de00140018b7e80df01bc049407d8312163c284406f800a022c2ca838903b2309c6f480f50c8a01bc244840d00f501be0038af8808f0dd470e4019808a00bc6c38e6f1ad9001e2ca8389003100161168093000a011c01a800700de2ad42ca83890a2a01a40ec8c271bd203d43228bc71aea102c248807b86ea32cc1ca4035806a0cba023c005006a011c1bc8045030e31ac6d789590d961d2c08c8ea2808f0014003806f0126011c0c3807b00fa005c563407d8b2a0e2428a806903b23ddc6138de9020e11ec6ba8c1316ce37b4764407b871214542ca8ad9181a01a40ec8ed11aea309c6f484e5081603d417f811503c632d43748b6f06a6035a023cd47097e1ccc6c9874b1d922f5c55a81d91eee309c083890e803307641528c2708f637a2003c007011500267578acc800f00140378007012610342448375006a01f400c876a800f125c002806f0126061c0348035071214542ca81d91bd2309c17f80071aea102c23d895703c62ef406f81a50ece35b430380091b761502003c1d9184e3b4427480f503b216540c380350a96089c0238f77020e386436986d70daa315c36587490dda3abc0038e7316d5) (q (ReplayFast.packedGroup 6 0x2404540299bd20bcc10f4009805a28cc0778031000216541c481d91bd21e6c61382ff0efe06bc25786571eee042423a821f1d6200a44f68f811a8200240378bc2806300b400081af01de28cc2ca838903b237a43cd8c2705fe014403481110476029c018807d11aa01d475c407d829a328c2a4407591aa085c34a802900df0a3c46e88de80632ef40378a6119922d92016c0010b2a0e240ec8de90f36309c17f877f035e041c081818d043e0c5401484a51c8200b410780f319ba23ba016c1d9184e16541c48de905fe041c7208bc30013083c07988ce800b2474495829512450006001800916fe00240028001000600c428a81bd082a12dc12b857711b200f40168ff100ce0a6c18f8e65178900c60018009000a000403a8031012101d6001800500020024018807506ea01f46678253178901f6004807780062eb203ac00500020024033829b00b7000c5e8403180ce0a6c0448d63036a3f9418f8031030e02ac1c18a8c80130014000805b0a2a019c14d800900ea06f47f888d9082a00b401e84b705f201dc1ba8f5315e501de03f8b9480eb002400280010a3e01d403b8fb116f901de1ba85151ea2016c5bc858f006635ec7a98751096e1bc40968b7b169e2e2424780d080eb019c1714009800a00040048515037a105425b82570aee236401e8ff10062016c033829b00ea2c146a38ccf0e660dd43a58ec917c501d65db81e51625002600280011f620014033800100b60a6c03a818705f201dc5d5800903322ee2004c2f900fa00245e4407d97863e943f5808080ef061c01884bf1bce3d4c1ba8bbd03322ec203ac00500ce363c28a80011ea2094402d81910536164c0968fe5096e065c0c38de71756163c03b8bbd094612444a4405b80ce363c1c4829b0a2a16540da90711fca34442729008808718d42a3401d8c0609da00ac3af016500060008aec80130dd41268d7a800300040028015037a00741c68ff1000614540048043179e125c033826908460be466887490ec61d540e540438086308c60380b117e5010e17c8cd10e921cc46a38b26801300040028015037a007428a8067071a000c2ca8d5320e200240bc863505860d5414e84ad0ade2ccc24b82071c29000600a801d000200140de80091e620242004c51500ce0e3413484230eaa354a000c0090122001400a81bd1fe200740008009030e0be428a8067071a09a421182c51b9a137427285b30c6a3d9425b85090ee61b04398874f1a8e0e6c24d8c1280130004002851500ce00741c68269058a00540de8595011241c431a82b509ca15bc2b581c708ee3a2c0218c6b0d921b1c39886df1a8e3a545634001800a007400a80090122001400a801d0012064428a8067071a09a421182c51fe206f40858dcd09ba13942d986350a8a3d942af855d096e34d42e58c2708f211ac0c38403015e317c00089310d9e2edc360807c80131454033838d04d2108c1628ff1037a16540448d5320e212dc31a85b309ca15bc2b581c708ee3a2c021818718d6016c36386cb0dbe1d2c74a8008803b0074012c003160d0076002801500ea025c048835300a200f400e8067004a363a04bc005002a3fc403a8097165200c404c9035186202c624d901a81330cbc5fb4097800a00545828ff1092e01d4018901b176e162c80c407580ce363c1c48ff1037a14542ca82a91aa641c4804863509ca135c6b485b3007a0e8c03a83471eb100560028097002a0244038c51500ce0e3413482c50b2a06d40384015812e00540018099179d02ae5688e0f16d90266559832917a1025e002801500062f3c5dd8089175a060418b8303092e02062c78ce280ef247c4948077119a0a2c1428293124a24bc4a9825b02d501c615880b8804b0e24191401580e200547988005002a00940408d3d0a7603b47a24081800a019c6c7802500a200f403a83890bfa145483b813502a202b41a98eb280eb0e2410a4015813200140338d8f004a01440c883890a9602ac2bb85930102042c00a84231b9a03b418e827509ba13a4272855f0aba36fc02685b3184e08ec2358097206e01d42f181870162337c81640b19186230446988bf050624042b940818156164c04c8191010102ae04c800500ce363c01285150162019c6c78221015601d471340b1802a02c405c8197016e030c81640b98a86327c7c340b78322061c03b82f9119902c6002806707121454329815709ca092431385410b9640a2055c05100ce363c1c4851504420c2c0d14025813200940c88593000a019c6c784270103129418e818719ba0af44964025804a01c604c8090804b026428a8025032212dc0388081015617442eb8545032e07bc0c38b290162163c4a240b181ba2ea2055c00500a202640338d8f071214540128191096e01c404080cd084e35a42568ee91d1621242b7856b07b60fa41f083d5022a0f9c6da823304de1a542a2819703de061c21a8b28804b001404c8071010214540338d8f0a82389c0cb8025017235a431380c3030e2c745948b13031e2cc2012c515000a150406680671b1e109c04c80250c4e1754252831d0322061c17c892f1292249414b8fa481030e2428a800500ce363c2158427013202ac2a18f87096e17443038c9f032235a425688490ade15ac0e382b30d2a02dc058808103de04ec5628199157d02de0288ee903b63a2c1f483d50486) (ReplayFast.packedGroup 6 0x1c0188539000213341aa80191116050404a8ed1009211246c8808a8093001c0188539000213341aa80191116050404a86211da2062c28a807f047e012402b836504e204dc1d24095894a33744ec89db09f2277200cc001099a001c1aa8003006214e429f85150132087c04481d703a63904649817906c2025467d80eb192a323c077800512e2032c5de8ac317fe00645b14095806214e482884a519ba385203fc007028214e472082070ad900160608005015e13ec4d282891329017e28a8067049100c6000851500be000426584c5006201fc03485150491021e11c80ea810b001c7688141013101fe03f8595012101fe0008e43037606bc046407d815a101a03dc23d05e60bbc17040318002026c747803080872eec0218bac80f317f42d983a707461012021c19f148d00c60188043012600046c881bb04be0242030ca5f177a2ffc1558ba88063000428a803100bf3cd402f40318086001c0008003096e13341aa803100c2129403c809119ba0a94825806e80f3000402f84a50376390c0338003000e12dc266806100620d5403c82730bfa05a47784079829e01bc4df86fa80df27844ef866713b901866118c0b02b230a202fc043012500c60038001099a0d5426584c5008632548268f0d00be14ec04882a51ad2129466e81cf00f224dc01889af03e62ea202fc0010a2a017c0dd854480bf001c64b8515010e0232021c9630001001e021800700023c841c4851500be31fc688405f8002001c021851500be3cd4049405f80023c84265871700bd010e00380011aa200042658f21071214544b186211a221c5c77888a9003e35ca014c1b902c63642007c00f159203dc5b4400f81fe03e454e400993fa037c4ff40078012003c00380290a2a00040dc85470c4618d479085b30846017a014c007001e00040308090800f003c000800700ce363c16285a31aa1001e00780070115003e000800903723fb425280290086003c000800903723fb413f85150a9601bc0338d91007602446c782ad058e0c3c8258f351c8603ec25b84cd0aee23940a48cdd00fa01ec4a78573124d01f605c807b8312385c589406f812600a60078001001206e47f683890a2a165415480b6801f000400481b91fda12940148043000200240dc8fed0a2a003c2a386350c460404037805e801f00a4000800903723fb4021800f176e0e2428a854b00f601f43118539085a40241ce83a7074613a40498d9101220b3415d8cdd01563d6c2b8808503ee0be44fc899d13f626ec50089ab0b8e027416e80b480fb00a4021807b06da000400481b90122014403f85af0756053403e82ce80ff002400081b91fda00a402184cb00f6024403c805106da133421683c50c060b3c0a680950152027c201407d81b609f203dc02900bf145425482a51415010e000800903723c8428a806b1b1e10a42158d691de2010a007c029000200240dc8fed0a2a017c2a386350c4604040078d8f00df10b41d38775018e31f400982cd1b22024a007c00f00421c2c0af87811c81017e0148001001206e47f683890a2a017c311853919163bc46c783a7012202ac7598f5b0ae2021424d807f07fa0be403e405f800200240dc8fed1c8601bc6c784cb0052024402f8079016205540a4824701f501e664a85e7059e08dc301827c80df003c0108165109900a6000800903723fb4252800112c6181c00481b91fda01ec03780671b22363c066840b005233745a1843f0eca1d347518f39152100a600085951aa200241548ef100de019c6c789631e42132c03c81b91fda01ec04b849b0712165403f8e41047e00a464380c6812f323c136849b021e162c03ec9bb1236046c45e406f80023c846a884cb00f200240dc8fed021201f40728595000201bc6a8407d8002354425b800903723fb46cd807d021200042ca8d51001201be1548ef11082363c1d585950002029c0378096821300042ca8d51001206e47f68f0d012d040664a8855002503968198aea81b70bdc32140b192de02c449880db043a07cc4df867d1399036e24a848f17ed03462488f98816f287c1048570812f025c7ce401986ea011400c8ea0815f02bc4d9405f8ac63f5c4ab40098002017c26580091b223c8403c80ec80bf00240338d8f000206ec6c883890a2a3cd46a885430c0e0a442c980d519361e0406d8c5519f602dc02f40c192d62574140896480bf14542a18593194e15dc0008d51019a024407680c104f2309c252855f00be337406880e5162205bc14a89b881cb034407284f513520a244cd40e5935a0a244cf405f977a017c5904095829a03946c74039812a04dc328803881f701a40288147054903be0088f90804f1e04131802681bf199c500407980d601e206dc88f0eea0f9c0b340d58a7a09ec00940d192ce257c140896c818f0e9c1d18402818702a401540ab871202ac32140b992aa27944a540b7871215744888350816704140ee40b1938226fc501866d137900e601c8d610d6d02be14a82831319009e1238027032502ae17f82fb0ae1009e62680268013002404940a78b2a0e240eb808b05da309a04cc21f012f076404540819aa2000203fcfeb141227f433989ba80fb01f46c98b3080fb2a04535815914f501d64e29045138604e433d89ca80df06346d282708063264c4ba82a313bd00b612c8548805316540eb80288013)))) (q (q (ReplayFast.packedGroup 6 0xd4c45a84b7092e3bdc02e8749032e1d8c6628f45059203340768021036e2dea003c0070596005c7088b58802f0d4c687807e800f011421783531eb20ebc0038bbf008e03746a58e33002e03b2003c3531eb20ebc022803d000e417468780cd1a9606dc5c1408d86a607f203fc1b715d9011e0db8b84805336040bb4015960a005403f808d00523cc40238b46811b023403fcb05002a02b4057809900fe02247988a4a80ff0dd424b81d906a601fc3b6811e815f00540578089056d02be5828015013202b600080a7011202b405881d9015d02c67988a7c815f125c1ba8f290e8e1d141a9807e815b029c0008e1b01563cc45ef40ab8daa1d2479c40a7800602aa04fc37509123d2200acb050116027c00a8e11014d005604f800b00290156697805518e500560018a8d092e2e6c3a48763002a10f2052c3531eb222d40338d2f058a3cea04fc09f014a2ba40008ae6814b000c0528b390157000459b40a5814e02ac0228f271b461d2c3658c6b06a62d2c68780a4815700040228f271b461d2c3658c6b15f6005e00b8b44814f2a54051c0011525027e56f809f09262c0a04fc4970b0a2e6c3a48763198a03f2010c01706a63d641d78020802f0d4c1c383d3116a3d6426783b9002d02762be8e628133026470d409b86ee387204cc6d51781025e1bc8062812b1b9c71c408f920e32da046c0031671021e25d8e6480370d2c00d80c280b7016c02f8b18810b000c01e8dc11759016e048809300b6017c5db807706a601f4038405b80be2c4c3bc805a80c300cc77c405fa05e2c14030805f0103000c5e9406180be024c1a98f59116a175c033809100c22d3202fc025012600f46e080930102016c0c8858906a622d47ac8d31095a2c240c484891292017c49f40818122024c7d880810b1201f4041c353094a276a040c07d19b901fe7598b99184d01f60348353007e0cec19c84cf00c30e2c0288eb31fc639c41ec83df095a0184092405b97622f7c02d8091033a2caa02dc091012600f403e805b092e01fc6e08b3c80ff16240018c1d1e122ef437f8df90341016e2c4805b06a63d6475983d913b501f60018bd100f70d4c038c8b51eb23f8c2568d3080d70a8463a8fe280c30a441ec86b50bf601e4134405f87de0fdc7ac405992fe199c4be403781b200dc08e4057920e3972024c63903663dfc7c382da808725cc4708e4f089202fc4b08985051a25a2018cc690cb617f41344029811228ba013c38b00a2191c1ba848f0e8e009c2a88745038e1374613846706a1009e1c580510afe123c1c086470e9e1d1c2a8876f0e8a13742aa835106b6034a00fc0031789007678d8a3e8033007413a806b04d1005e035817a800f005c5ba4005894237da000c0070002145401880190b26001400f8695005200fc2668043072215ac0ba802702c100a60218007003200c400f86950a2a164c1c8817902fa0014014401f803214540008593003e402c002809280733ecc47a401f800a001c01880190c5e18b4000801f0092050402b80911b22019c2c98515072215bc01c808304e100e62628593007203b202bc0070092006400280570061012628a80070032164c018800101e214fc266862f0c5a010c1c8817906aa0acc0244043800a0242010cebb1779007e28a80070032164c10c8003006214fc00084cd000a18bc00f815300421e2467d83550085015e0a085930d1e1c542b64021800a023a00fc515000e00642c98001006203c429f84cd000a18bc1aa808d072201243478178800b001c01880190c5e164c0008d9b035e007c01d8355004201240be8004804300046cd8007003e0d5401880190c5a18bc03885150b26402c01d8067029205041038f010ada3eac15981eb00b10016003801f0002366c01880190c5a18bc03885150b26402c1aa803b035e087c02481d703a61a8c6498cfb1c2a00841308004804312445de401f800206bc01880190c4e18bc2c980210d2a0c5400f8d551bd20814117401f8032008400380310d2a05f400081af1b3618bc2c980f1003e015a010c0010042354202cc0a300f9008600081af0032164c042808a8033001c0188001003205f40108d91058e0c746538d9b1aa2085c1aa807b010e0c6a014c3550051015e1aa804981d608e40978d7c804300040188019011600840494029804e39da010c39100d214542ca81af03b2212c1608571042e39040098515098a132c124401f828208142b640198002012401d8019003e019c14d8d91053e00a4076401f8032000428a80491b2206ec01d8d51003e34fc02c8090803f000402480191aa206ec6c8801f065a024200fc003000e00c40108bd5003e222c3c08e41094a0d5424d89dd135e19cc0a74021800e007c1aa80190b2a00c44458785195a16c42d483c5094a3b0a00fc001003200c4010853d002601240338d91059a007c1c8832d01a9007e00f80908093007c0494021803e006428a80012016024a00fc0810033001c01880010a2a131426684cb0a720064124801f111605041aa886910c2219200fc515000213142658019049201a402f808f0002000c003803101e214fc28a8539098a132c00c82490042056c64a838d02f2195c778801f053e017c024848d0c79012682882cd12861f0459d4043808603040304019800e00c429c804900320242024c51507220a940f381788033) (q (ReplayFast.packedGroup 6 0x6471c84b70e921b5472e8cb51c562cf401a8b42803300cc7a540138052008c0d784af002635bc00c894300ad00660838463202a15241668018805300cc7aa40239e362e0200cc051020e3db47298c271aca1522006c0070a4e38b460f8a78800f001c0068baa800f00340038018803f00a400d4019801a024a003c085000e00345d74011807e00b2006c00d0049003e0338287058a127428d88a91c490036003800d001e2c1401e80111b8200045ec4011807a02246e08010801700f41a9808d001622d2008ca8f008a029400c8b3c801f0034044800d000e003c00f80e11a6e12dc0018011151a34dc017803d046a0ef47fc842101c6114c0118e330b5a36e2017c003005e347c59b402f86f2000c571830915e900460018a8d00062ce41bc8003007a3cbc2bc8747032e1b7c7838dc315c5003e0068007002200bc01c8b2f001e2a2c071803f084201145968b2b1a022cc42bf8eec801f00b40078a8b06ee31e437186e50d961db40218b2d16562b841db83851661010e7ba8af2807300445e3402f80222f1c5588bcd008a15ec01c802f007f038c6ac838707a612745cb82b91ba6373a01cc379005a003c04a8c78805f3bb45e4402d80ce0e1c1e9841b032a005c13487a505fe420c08682411fb100662c28eec802300f46e08b08801b2c1400380111446003401281d9072201a4000805106a6309c1a68ee9003202cc0168b3f077a0a8462e84211b72342c6ba8cff009e114c79f85590aca03345f38bbf13e2071409e804300b219a43378980805b00041a98ee9072201a401683bd0542317421084b71b7235d42298f3f0a1e03340d48521196d00b6798802d06ea2cf2016cd1b1e790066798800100322d146648ae68033076461383531d660f54798811101b608dc8158ee9000200641508c5d096e32246dc803f032e0b3c0d440199e62006436a8749097a3ca46758b9d1862165c03e4019921a32da006ca230022001c006801f000200646078acb008a011c7d08da30b163a8c60a8c1b090e39aa00cc0191561003651180030022001c016800d1566000c017800106f2011401c8fa11d463b246d189b5185630943918d3880730114001804b1b462f42006c02d077a00041c4835305423fcc6e08c5d096e00341a684e51b7200e45498aa3007f339436d877b0b0a38ec0314039800200e468a89f11e7e3ed469c80f709b500e604b81a715d900b655a8001167e00662c280468023001c0088019148a2f1c00f8bcd005a008401c803f00aa012473d8637200e3d3202ac02f1992033c08e8c1680932da401a8b6a807f1664251804880730ddc1c5802f00d200e42108d5904d2145c28c8d81115218cc7b389e3019a121c04e40398d9a023a010c38b004100b60948b2c804301a420d80c504d2145c24e83d311523b4c1054019802229145588b2f0afa011a00bc49d1d8d0046012808b00d2001c1c5801100323cc40168021005e01546e0835305420ef400b803f1fc63acc68584ad184e31cc1ea8db9047208f43cc811108123cfc24384a3164600e4731405586ee30e2016c38b00d228b4010cdc106a60a841de85b50992409200cc01100323f6c79881291f3e339436a87491e5212f45d140198252293a00bc35300d5004602a8f3114522f64617838b00a201a41a98fe31d660f541e8802d1aea004406b802909ce0cdc0ea8e7107b208dc00c8cdd002d00662cc8c7a802f00bc66589dd13ae065c2818019043624da008c06907160d4c75983d1005a35d41ea8fe3002208a400b802080ab04a45ed404b8836127467a80cd202232da023cfa11d0100e62be80ba802b15f47dc4007800e005403b40359f8a15fc0134015802a001c5d54015800e10bc00a806900a20e2c01a800106a63cc47f18eb31dd20f541e880d1012600f445a8f5900e2131c2678e7107b20f7c14881271a1a0e9403c8603005605340a58f45014240ac613855f00de016a01ac035071601440348353012600f400d40359e6210bc06880350402166c02d8665010500d6049803d07160d4c0468029116900b628c8d4f022d005600380908017131c2678126800f2c1400a800701122c1400a8007004a002c094854b085e00b44a18011145a125c0178377013900461a98eb307aa3f8c798838b00d206cc00883531fc6118c61381d1003100b604d83531d660f441c5806906ee125c51681b3005200b419b8577075e353c1cc8d750a8e1d24205804a805b00a46bf400b8252152c21783531e623acc1e3820f01e6008407a800b1c721d243a386d50e8a32dc04f8a7c80170d4c75983d51fc63cc41c58069085e002c008c111047a13b47ec82291ae9002e1a98d0f07163acc1e88fe300a201a42178105001600a419d833700220f0473883df1a9e032411980350856139c081802d0422084c137402d9a8600b2014c4c9005100861a98fe3071601442318c271f8e0744079820f18e600e200ccc731fb2150a00bc111047a13b2005c2770c020062003c0250116001c00b81b11e8a03340054017804a022c00380170af60ddc1a988b5096e125c77b87490ec633141834017807a002c066905d1525002e1a98f59075e22d42a58021152215f415f4007804a022c003857b0a96005c0d882cb1e8a03341a988b51eb20ebc15f802100162d5a010c35300aa1e1a00bc0250116001c2bd8377085e) (ReplayFast.packedGroup 5 0xccc1d780351d262d32008c7790a4e292a007c0070022003c0404011802200341c78005000e00640168013093a005c1e9819505fe37fc7da87971b260ebc25b8b4b03b21dfc3298657009a06ac074820d08a900b65268019801a00140038527025228bc00b8653005a126c51840118006001c008800f166d00460038331008200341c78069000a01440088a2d002637346df802b17ca076461381071f6a02a472e81f90daa1d2400c8ec9174d00667da8ec0802712741e98dff1f6a015a008c007000a0034028833100820e3c03480330a4e04a452781d9184e373452081071b7e0cd4015873301521d2c0fc8ceb14a1003e0018527148d00365448013000a022c006800f0002000c0088a8c801f003400380050116019c00c80030072003c0178ab28073004456a40198a960ddc0088003173e2b4a006c007000a022c00681b500020cc424e8011007e00641db8038807f039c20d80e319a63674844403985a616643168fb71f9100660018ae31676126c707400d8006001c002808b00ce003400c800f005e403c59b402f893a106c64e8a5300a6005a00cc00300222ce2006c0030a9638b40088bd2800b0014044800d0072028c00c802e807300340008b0d201e001a017c00d000e2ad4000900f167d00360068a8880530c941ca874900471d8c2088de5055d00360068013808a368c585400d800e001400680330006004c01d81ad1e4e1d243a587310d960cd473c84b702fe35c4485815f00522c1a009c00704562bb2006cab5001a011416f400d800e0014006801317b22ad40018bcf1682008c0da857d007641a403084b702fe057c48584d5005304c46e8402384562e02009cb9f001b0de41bb8ada800b001c00680010026149c01480051c3602ac5ef4005801a001c0098527014e001c006801300520004036839103b2149c0198c271b9a03d408384e916e238646d98d930da61b6436a824518ae33bc3b28749092e3d8c70e812b1ee615dc1ab830104461a0c05e8b771db2008c00240298002149c5ec40238bca0a9a009c007001a004c00080230052125c526802d806616140434029800200cc53b876114e9008e0008a2d183e000c1c88001006629dc5368dcd173e31c42c284bb09ba0d6439b8e650ef61b04243849b0a5a141c53d86070bba3352009c00d0002004c5168019983e001a009c00d0002001c0198a171e6e29da006c08b001a001c51180130032026c0198e190dae1b6436a87330eca1d2419a84b7004606cc4ad40238066386436b8733066a12dc36a87490db21d940df84971ec63dcc2bb86070a9206bc6a38b8680332f9404d801397b22f6c0018b330026))) (q (ReplayFast.packedGroup 4 0x12dc3a48017001e065c00680191b2212c40668325002a2b7a00ccf1b15d9005e0088b0900062c0c2c08eab0ea21bc43a78701092e0c0c77980f51e06309a00ac4970045004e0c28002801f003c008c001161d003e584800306ee1604834800f096e00340de84971cd22bb46c884b1019a00a456f400f9606000c755874f0e021604674400d99ce000a002c5c50e8a0ddc0328553024212ac00b400396020034044800d000a001c019800f0002004400180130e5a005418f83950e921b543988333066a0ebc25b82b71cba033406c8fa7163d0056000872d000616640398a6f05d612dc7ea4013802200040098019003a0b6400a8001199a0e540cb87490a6a1b5431c81c11cb9007600e8035006e3f145de874903663f4a00ec0331f861b543988e5d06660cd406680d9075e12dc7d38bc2803300042cc807306ee00561ba8be0802700440008013002a293a00bc7431f1d00560008fbb05ca0e5400080151496009c5284013802200041db8fd5096e0bac00e8a7e80230004034841b071e09a4008849f05a604fc6c04011856e0004010400f800e003c0018011166e000c293877914dd00460038005001a003c0088a4d17be33241758f29096e1d2436a8e5d01b22efc57384bf15f606ac0098b4b03b21dfc28940139e521d245df80330e62) (q (ReplayFast.packedGroup 3 0x1402f4017807a01441c5806903d2166c02f866500620d4c04688b51fc63d6400d84c718e639c42588291063201d200ac001001201ec006400180120004006803d06a63acc1e88051071601a400f833a80233cc4004c0031609001666e80088007001400181e9205d003e0f485770b22017a002c0250022004c001858106ee41a425b800f006639141d7800503da339a002c003001e003400a81bb00763c1c2c0837720d23aac0198e450e8e10bc000832515be00140108b0a802b00545768199160500562c08eab0e9e1c0400a8ce916f500560c08f05160500162488004801f004c0088b0900063aac2c0837720d2) (ReplayFast.packedGroup 2 0x1280130012003401e8dc10012003401e800100a20e2c0348003000e07a4008800f002a005c1a9800b011a22d47f18eb31eb23ba426784c707aa02a473883df07b23434148802b029a01e4301814b1e8a03b4050902b1892190c0b9855f0622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21303 : (runProg 6 (evenMask 217) (s21303,get4 s21303 0) p21303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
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
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h68 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u4 := (R (R (R (R (R Z6751 u10 10) u21 21) u68 68) u74 74) u85 85)
  have u40 := (R (R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85) u104 104)
  have good : Claims4 f s21303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4308,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1227 u8 8),Z5849,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2271 108),Z7691,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u72 Z331 72),Z4636,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1501,Z7030,Z1501,Z1501⟩,Z2430,Z3278⟩,⟨⟨Z739,Z5175,Z739,Z739⟩,⟨Z1606,(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),Z1606,Z1606⟩,(R u52 Z2660 52),Z3550⟩,⟨⟨(R u4 Z1001 4),Z5506,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1972 37),(R (R Z7495 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u40 Z2869 40),Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4432 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1307,(R (R Z6903 u10 10) u74 74),Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z7785,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3192⟩,⟨⟨(R u91 Z544 91),Z4696,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1517,Z7065,Z1517,Z1517⟩,(R u108 Z2467 108),Z3301⟩,⟨⟨(R u16 Z789 16),Z5337,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1658 u80 80),(R (R Z7242 u10 10) u74 74),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2755,Z3596⟩,⟨⟨Z1110,Z5640,Z1110,Z1110⟩,⟨(R u121 Z2093 121),Z7558,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2915 57),Z3879⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4526,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u91 Z1390 91),Z6956,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2354 u38 38),Z3209⟩,⟨⟨Z648,Z5076,Z648,Z648⟩,⟨Z1539,Z7115,Z1539,Z1539⟩,Z2561,Z3326⟩,⟨⟨Z905,(R Z5381 u36 36),Z905,Z905⟩,⟨(R Z1787 u36 36),(R (R Z7281 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2800 u102 102),Z3651⟩,⟨⟨(R Z1143 u85 85),Z5737,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z7586 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2952 57),Z4146⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4570 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1424 91),Z6986,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2403,(R Z3262 u123 123)⟩,⟨⟨Z705,Z5101,Z705,Z705⟩,⟨(R u27 Z1564 27),(R (R Z7178 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2600 52),Z3384⟩,⟨⟨Z933,Z5442,Z933,Z933⟩,⟨(R u101 Z1895 101),Z7343,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2840,Z3724⟩,⟨⟨(R Z1196 u85 85),(R Z5773 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2254 108),(R (R Z7625 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u108 Z3090 108),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u72 Z1235 72),Z5869,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2275 108),Z7736,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3161⟩,⟨⟨(R u72 Z382 72),Z4656,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1505,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z1505,Z1505⟩,(R u40 Z2437 40),Z3282⟩,⟨⟨Z768,Z5183,Z768,Z768⟩,⟨(R u16 Z1625 16),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u52 (R Z2670 u36 36) 52),Z3569⟩,⟨⟨(R u52 (R u4 Z1008 4) 52),(R Z5550 u36 36),(R u52 (R u4 Z1008 4) 52),(R u52 (R u4 Z1008 4) 52)⟩,⟨(R u101 Z1996 101),(R (R Z7500 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u40 Z2875 40),Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4452,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1344,(R (R Z6911 u10 10) u74 74),Z1344,Z1344⟩,⟨(R u101 Z2320 101),Z7790,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3196⟩,⟨⟨(R u91 Z554 91),Z4710,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1527,Z7085,Z1527,Z1527⟩,(R u57 Z2490 57),Z3305⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5359,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7251 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2768,Z3616⟩,⟨⟨Z1115,Z5688,Z1115,Z1115⟩,⟨(R u121 Z2106 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4538,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u27 Z1396 27),(R (R Z6965 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2371,(R Z3232 u59 59)⟩,⟨⟨Z669,Z5081,Z669,Z669⟩,⟨Z1543,Z7132,Z1543,Z1543⟩,Z2584,Z3352⟩,⟨⟨Z913,Z5399,Z913,Z913⟩,⟨Z1812,(R (R Z7286 u10 10) u74 74),Z1812,Z1812⟩,(R Z2805 u102 102),Z3690⟩,⟨⟨(R Z1169 u21 21),Z5750,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2188,(R (R Z7592 u21 21) u85 85),Z2188,Z2188⟩,(R u121 Z2973 121),Z4174⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4578 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1428 91),Z6999,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2411,Z3266⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5123,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u27 Z1571 27),(R (R Z7186 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2639,Z3441⟩,⟨⟨(R u27 Z941 27),Z5453,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z7357,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2850,Z3750⟩,⟨⟨Z1201,(R Z5778 u36 36),Z1201,Z1201⟩,⟨(R u108 Z2258 108),Z7633,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3105,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4384 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u72 Z1239 72),(R (R Z6888 u21 21) u85 85),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z2285 37),Z7757,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3180⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z4664,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨Z1509,(R (R Z7048 u10 10) u74 74),Z1509,Z1509⟩,(R u40 (R u16 Z2444 16) 40),Z3292⟩,⟨⟨(R Z773 u80 80),Z5190,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1645,(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),Z1645,Z1645⟩,(R u37 Z2703 37),Z3575⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z5602,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u101 Z2000 101),Z7507,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u40 Z2879 40),Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4472,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6916 u10 10) u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2333,Z7836,Z2333,Z2333⟩,Z3200⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z4722,(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1531,(R (R Z7097 u21 21) u85 85),Z1531,Z1531⟩,(R u121 Z2529 121),Z3309⟩,⟨⟨(R u65 Z866 65),Z5370,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,(R (R Z7256 u10 10) u74 74),Z1712,Z1712⟩,(R Z2777 u38 38),Z3633⟩,⟨⟨Z1135,(R Z5712 u36 36),Z1135,Z1135⟩,⟨(R Z2138 u44 44),(R (R Z7573 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2942 121),Z4060⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1400 27),(R (R Z6970 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2379 u102 102),Z3239⟩,⟨⟨(R u16 Z674 16),Z5086,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1549,Z7140,Z1549,Z1549⟩,(R Z2588 u116 116),Z3359⟩,⟨⟨Z922,Z5408,Z922,Z922⟩,⟨Z1817,Z7310,Z1817,Z1817⟩,Z2827,Z3696⟩,⟨⟨Z1180,(R Z5757 u36 36),Z1180,Z1180⟩,⟨(R u108 Z2198 108),(R (R Z7600 u21 21) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2977 121),Z4184⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4587 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7007,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2416,Z3270⟩,⟨⟨(R Z722 u74 74),Z5135,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1585 91),(R (R Z7204 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2646 u123 123),Z3475⟩,⟨⟨(R u91 Z971 91),Z5462,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,Z7385,Z1958,Z1958⟩,Z2856,Z3763⟩,⟨⟨Z1210,(R Z5783 u36 36),Z1210,Z1210⟩,⟨(R u108 Z2262 108),Z7649,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3118 57),Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1245,Z6896,Z1245,Z1245⟩,⟨(R u37 Z2296 37),Z7766,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3184⟩,⟨⟨(R u27 Z518 27),Z4672,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1513,Z7054,Z1513,Z1513⟩,(R u16 Z2451 16),Z3296⟩,⟨⟨(R u16 Z781 16),(R Z5276 u36 36),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1654,(R (R Z7235 u10 10) u74 74),Z1654,Z1654⟩,(R u101 Z2734 101),Z3589⟩,⟨⟨Z1106,(R Z5616 u36 36),Z1106,Z1106⟩,⟨(R u40 (R (R Z2035 u8 8) u38 38) 40),Z7534,(R u40 (R (R Z2035 u8 8) u38 38) 40),(R u40 (R (R Z2035 u8 8) u38 38) 40)⟩,Z2900,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1380 91),Z6931,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z7846,Z2348,Z2348⟩,Z3204⟩,⟨⟨Z621,Z4732,Z621,Z621⟩,⟨Z1535,(R (R Z7104 u21 21) u85 85),Z1535,Z1535⟩,(R u52 Z2544 52),Z3313⟩,⟨⟨Z894,(R Z5376 u36 36),Z894,Z894⟩,⟨(R Z1760 u102 102),(R (R Z7263 u10 10) u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2790,Z3641⟩,⟨⟨Z1139,Z5732,Z1139,Z1139⟩,⟨(R u108 Z2145 108),(R (R Z7578 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2948 57),Z4108⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),(R Z4556 u36 36),(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨(R u27 Z1404 27),Z6980,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2388,Z3257⟩,⟨⟨(R u16 Z685 16),Z5091,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1554 27),Z7158,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2592,Z3376⟩,⟨⟨Z929,Z5431,Z929,Z929⟩,⟨(R u37 Z1880 37),(R (R Z7329 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2833,Z3716⟩,⟨⟨Z1184,(R Z5769 u36 36),Z1184,Z1184⟩,⟨(R u108 Z2250 108),(R (R Z7620 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2981 121),Z4200⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4608,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1496 u89 89),Z7025,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2421,Z3274⟩,⟨⟨(R u16 Z728 16),(R Z5153 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1592 91),(R (R Z7210 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2652 52),Z3538⟩,⟨⟨(R u91 Z980 91),(R Z5469 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7489 u21 21) u85 85),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R u52 Z2860 52),Z3813⟩,⟨⟨Z1219,Z5798,Z1219,Z1219⟩,⟨(R u108 Z2267 108),Z7675,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3138 121),Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4312,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u72 Z1230 72),Z5850,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2272 108),Z7699,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u72 Z332 72),Z4640,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1502,Z7034,Z1502,Z1502⟩,Z2432,Z3279⟩,⟨⟨Z761,Z5176,Z761,Z761⟩,⟨(R u16 Z1620 16),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u52 Z2662 52),Z3563⟩,⟨⟨(R u52 Z1002 52),Z5507,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1973 37),(R (R Z7496 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u52 Z2870 52),Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4436,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1329 u25 25),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2313 101),Z7786,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3193⟩,⟨⟨(R u91 Z546 91),Z4700,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1518,(R (R Z7082 u21 21) u85 85),Z1518,Z1518⟩,(R u108 Z2473 108),Z3302⟩,⟨⟨(R u16 Z790 16),(R Z5342 u36 36),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1659,(R (R Z7245 u10 10) u74 74),Z1659,Z1659⟩,Z2762,Z3613⟩,⟨⟨Z1111,Z5642,Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z7559,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2924 57),Z3880⟩⟩,⟨⟨⟨Z88,Z4528,Z88,Z88⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6960 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2355 u38 38),Z3210⟩,⟨⟨Z665,Z5077,Z665,Z665⟩,⟨Z1540,Z7119,Z1540,Z1540⟩,Z2573,Z3339⟩,⟨⟨Z906,Z5383,Z906,Z906⟩,⟨(R Z1788 u36 36),(R (R Z7282 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2802 u102 102),Z3661⟩,⟨⟨(R Z1144 u85 85),Z5747,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2160,(R (R Z7587 u21 21) u85 85),Z2160,Z2160⟩,(R u57 Z2953 57),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4572 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1425 91),Z6995,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2404,(R Z3263 u123 123)⟩,⟨⟨Z706,Z5115,Z706,Z706⟩,⟨(R u27 Z1565 27),(R (R Z7179 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2604 52),Z3385⟩,⟨⟨Z934,Z5443,Z934,Z934⟩,⟨(R u101 Z1896 101),Z7344,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2841,Z3743⟩,⟨⟨(R Z1197 u85 85),(R Z5774 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2255 108),(R (R Z7626 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u108 Z3094 108),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4356,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1236,Z5870,Z1236,Z1236⟩,⟨Z2276,Z7740,Z2276,Z2276⟩,Z3172⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z4658,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨Z1506,(R (R Z7043 u10 10) u74 74),Z1506,Z1506⟩,Z2438,Z3283⟩,⟨⟨Z770,Z5184,Z770,Z770⟩,⟨(R u16 Z1626 16),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u52 (R Z2671 u36 36) 52),Z3570⟩,⟨⟨Z1016,Z5587,Z1016,Z1016⟩,⟨(R u101 Z1997 101),Z7502,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u52 (R u40 Z2876 40) 52),Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4456,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6912 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u101 Z2322 101),Z7795,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3197⟩,⟨⟨(R u91 Z557 91),Z4712,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1528,Z7090,Z1528,Z1528⟩,(R u57 Z2493 57),Z3306⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5363 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7252 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2771,Z3619⟩,⟨⟨Z1132,Z5689,Z1132,Z1132⟩,⟨(R u121 Z2109 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2933 121),Z3884⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1397 27),(R (R Z6966 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2374,(R Z3233 u59 59)⟩,⟨⟨Z670,Z5083,Z670,Z670⟩,⟨Z1544,Z7134,Z1544,Z1544⟩,Z2585,Z3353⟩,⟨⟨Z916,Z5400,Z916,Z916⟩,⟨Z1813,(R (R Z7290 u10 10) u74 74),Z1813,Z1813⟩,Z2806,Z3691⟩,⟨⟨(R Z1170 u21 21),Z5751,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7594 u21 21) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2974 121),Z4176⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4580 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1429 91),Z7000,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2412,Z3267⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5125,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u27 Z1572 27),(R (R Z7187 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2641 u116 116) u123 123),Z3443⟩,⟨⟨(R u27 Z945 27),(R Z5454 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z7361,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2853,Z3752⟩,⟨⟨Z1202,(R Z5779 u36 36),Z1202,Z1202⟩,⟨(R u108 Z2259 108),Z7643,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z3106 57),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u72 Z1241 72),Z6891,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2290 37),Z7758,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3181⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z4666,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨Z1510,(R (R Z7050 u10 10) u74 74),Z1510,Z1510⟩,(R u16 Z2445 16),Z3293⟩,⟨⟨(R Z774 u80 80),Z5191,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1647,(R (R Z7228 u10 10) u74 74),Z1647,Z1647⟩,(R u37 Z2714 37),Z3577⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z5610 u36 36),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u40 (R (R Z2032 u36 36) u38 38) 40),Z7513,(R u40 (R (R Z2032 u36 36) u38 38) 40),(R u40 (R (R Z2032 u36 36) u38 38) 40)⟩,Z2887,Z3864⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4476 u36 36),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6921,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2341,Z7840,Z2341,Z2341⟩,Z3201⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z4724,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1532,(R (R Z7098 u21 21) u85 85),Z1532,Z1532⟩,(R u121 Z2532 121),Z3310⟩,⟨⟨(R u65 Z872 65),Z5372,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7259 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z2779 u38 38),Z3635⟩,⟨⟨Z1136,(R Z5713 u36 36),Z1136,Z1136⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7575 u21 21) u85 85),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4548,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1401 27),Z6973,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2380 u102 102),Z3245⟩,⟨⟨(R u16 Z675 16),Z5087,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1551,Z7142,Z1551,Z1551⟩,(R Z2589 u116 116),Z3372⟩,⟨⟨Z924,Z5413,Z924,Z924⟩,⟨(R u108 Z1846 108),(R (R Z7323 u21 21) u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2829,Z3707⟩,⟨⟨Z1181,(R Z5760 u36 36),Z1181,Z1181⟩,⟨(R u108 Z2201 108),(R (R Z7602 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2978 121),Z4188⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4588 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1470 u25 25),Z7008,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2417,Z3271⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5136,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1586 91),(R (R Z7205 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2648 52),Z3489⟩,⟨⟨(R u91 Z973 91),Z5463,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z7387,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2857,Z3794⟩,⟨⟨Z1212,(R Z5785 u36 36),Z1212,Z1212⟩,⟨(R u108 Z2263 108),Z7654,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3132 121),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z1246 72),Z6898,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u101 Z2304 101),Z7767,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3186⟩,⟨⟨(R u27 Z522 27),Z4676,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1514,Z7057,Z1514,Z1514⟩,(R u40 (R u16 Z2455 16) 40),Z3297⟩,⟨⟨(R u16 Z783 16),Z5294,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1655 u80 80),(R (R Z7236 u10 10) u74 74),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u101 Z2738 101),Z3591⟩,⟨⟨Z1107,Z5633,Z1107,Z1107⟩,⟨(R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40),Z7538,(R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40)⟩,(R (R Z2908 u104 104) u116 116),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4516 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1381 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z7848,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3206⟩,⟨⟨Z640,(R Z5020 u36 36),Z640,Z640⟩,⟨Z1536,Z7108,Z1536,Z1536⟩,(R u52 Z2553 52),Z3314⟩,⟨⟨Z896,(R Z5377 u36 36),Z896,Z896⟩,⟨(R Z1761 u102 102),(R (R Z7264 u10 10) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2792,Z3642⟩,⟨⟨Z1140,Z5734,Z1140,Z1140⟩,⟨Z2148,(R (R Z7579 u21 21) u85 85),Z2148,Z2148⟩,(R u57 Z2949 57),Z4112⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),(R Z4560 u36 36),(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R u91 Z1421 91),Z6981,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2389,(R Z3258 u123 123)⟩,⟨⟨(R u16 Z686 16),Z5095,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1558 27),Z7161,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2593 u116 116),Z3378⟩,⟨⟨Z930,Z5432,Z930,Z930⟩,⟨(R u37 Z1885 37),(R (R Z7330 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2834,Z3718⟩,⟨⟨Z1193,(R Z5770 u36 36),Z1193,Z1193⟩,⟨(R u108 Z2251 108),(R (R Z7621 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2982 121),Z4204⟩⟩,⟨⟨⟨Z300,Z4612,Z300,Z300⟩,⟨(R (R Z1498 u85 85) u89 89),Z7026,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2424,Z3275⟩,⟨⟨(R u16 Z729 16),(R Z5154 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1596 91),(R (R Z7212 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2654 52),Z3539⟩,⟨⟨(R u91 Z982 91),(R Z5472 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1969 37),(R (R Z7490 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u40 Z2862 40),Z3816⟩,⟨⟨(R Z1224 u8 8),Z5819,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2268 108),Z7676,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3142 121),Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4332 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1232,Z5851,Z1232,Z1232⟩,⟨(R u108 Z2273 108),Z7721,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3155⟩,⟨⟨(R u72 Z334 72),Z4644,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1503,Z7036,Z1503,Z1503⟩,Z2434,Z3280⟩,⟨⟨Z764,Z5177,Z764,Z764⟩,⟨Z1621,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),Z1621,Z1621⟩,(R u52 Z2665 52),Z3564⟩,⟨⟨(R u4 Z1003 4),Z5508,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 Z1974 37),(R (R Z7498 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u52 (R u40 Z2871 40) 52),Z3840⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4444,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6906 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2316 101),Z7788,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3194⟩,⟨⟨(R u91 Z548 91),Z4704,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1519,Z7083,Z1519,Z1519⟩,(R (R Z2485 u80 80) u104 104),Z3303⟩,⟨⟨(R u16 Z793 16),Z5348,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7246 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2764,Z3614⟩,⟨⟨Z1112,(R Z5667 u36 36),Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z7560,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4532,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1394,(R (R Z6961 u21 21) u85 85),Z1394,Z1394⟩,Z2361,Z3211⟩,⟨⟨Z666,(R Z5078 u36 36),Z666,Z666⟩,⟨Z1541,Z7122,Z1541,Z1541⟩,Z2574,Z3341⟩,⟨⟨Z907,Z5386,Z907,Z907⟩,⟨Z1799,(R (R Z7284 u10 10) u74 74),Z1799,Z1799⟩,(R Z2803 u102 102),Z3663⟩,⟨⟨(R Z1146 u85 85),Z5748,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2168 u74 74),(R (R Z7588 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z2954 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4574 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1426 91),Z6996,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2406,Z3264⟩,⟨⟨Z707,Z5116,Z707,Z707⟩,⟨(R u27 Z1566 27),(R (R Z7182 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2632,Z3386⟩,⟨⟨Z935,(R Z5444 u36 36),Z935,Z935⟩,⟨(R u101 Z1897 101),Z7347,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2843,Z3746⟩,⟨⟨(R Z1198 u85 85),(R Z5775 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2256 108),(R (R Z7630 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u108 Z3097 108),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u72 Z1237 72),Z5871,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u37 Z2278 37),Z7754,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3173⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z4660,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1507,(R (R Z7044 u10 10) u74 74),Z1507,Z1507⟩,(R u16 Z2439 16),Z3284⟩,⟨⟨(R Z771 u80 80),Z5187,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1628,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z1628,Z1628⟩,(R u52 (R Z2673 u36 36) 52),Z3572⟩,⟨⟨Z1026,Z5594,Z1026,Z1026⟩,⟨(R u101 Z1998 101),Z7503,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u52 Z2877 52),Z3859⟩⟩,⟨⟨⟨Z35,Z4460,Z35,Z35⟩,⟨(R Z1355 u89 89),(R (R Z6914 u10 10) u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2325,Z7834,Z2325,Z2325⟩,Z3198⟩,⟨⟨(R u91 Z558 91),Z4716,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1529,Z7094,Z1529,Z1529⟩,(R u121 Z2516 121),Z3307⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5366,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7254 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2774 u38 38),Z3620⟩,⟨⟨Z1133,Z5690,Z1133,Z1133⟩,⟨Z2112,(R (R Z7569 u21 21) u85 85),Z2112,Z2112⟩,(R u121 Z2939 121),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1398 27),(R (R Z6968 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2376 u102 102),(R Z3234 u59 59)⟩,⟨⟨Z671,Z5084,Z671,Z671⟩,⟨Z1545,Z7136,Z1545,Z1545⟩,Z2586,Z3355⟩,⟨⟨Z918,Z5401,Z918,Z918⟩,⟨Z1814,(R (R Z7291 u10 10) u74 74),Z1814,Z1814⟩,Z2815,Z3692⟩,⟨⟨Z1173,Z5752,Z1173,Z1173⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7595 u21 21) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2975 121),Z4178⟩⟩,⟨⟨⟨Z247,(R Z4584 u36 36),Z247,Z247⟩,⟨(R u91 Z1430 91),Z7003,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2414,Z3268⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5127,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2642 u116 116) u123 123),Z3446⟩,⟨⟨(R u27 Z954 27),Z5457,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),Z7365,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2854,Z3754⟩,⟨⟨Z1203,(R Z5780 u36 36),Z1203,Z1203⟩,⟨(R u108 Z2260 108),Z7646,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z3110 57),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u72 Z1243 72),Z6892,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u37 Z2291 37),Z7760,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3182⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1511,(R (R Z7051 u10 10) u74 74),Z1511,Z1511⟩,(R u40 Z2449 40),Z3294⟩,⟨⟨(R Z775 u80 80),Z5215,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1650,(R (R Z7232 u10 10) u74 74),Z1650,Z1650⟩,(R u101 Z2729 101),Z3578⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z5612 u36 36),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z7526,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,Z2889,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6922,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2342,Z7841,Z2342,Z2342⟩,Z3202⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z4726,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1533,(R (R Z7101 u21 21) u85 85),Z1533,Z1533⟩,Z2537,Z3311⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z5373 u36 36),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7260 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2781,Z3637⟩,⟨⟨Z1137,(R Z5714 u36 36),Z1137,Z1137⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z7576 u21 21) u85 85),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,Z2946,Z4096⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1402 27),Z6976,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2381 u102 102),Z3246⟩,⟨⟨Z679,Z5089,Z679,Z679⟩,⟨Z1552,Z7143,Z1552,Z1552⟩,(R Z2590 u116 116),Z3373⟩,⟨⟨Z925,Z5415,Z925,Z925⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z7326 u21 21) u85 85),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,Z2830,Z3708⟩,⟨⟨Z1182,(R Z5767 u36 36),Z1182,Z1182⟩,⟨(R u108 Z2205 108),(R (R Z7604 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2979 121),Z4192⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4596,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7022,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2418,Z3272⟩,⟨⟨Z724,(R Z5151 u36 36),Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z7206 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2649 52),Z3491⟩,⟨⟨(R u91 Z977 91),(R Z5466 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z7389,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2858,Z3799⟩,⟨⟨Z1214,(R Z5787 u36 36),Z1214,Z1214⟩,⟨(R u108 Z2265 108),Z7655,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3136 121),(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4416,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u72 Z1247 72),Z6900,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z2307 101),Z7782,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3187⟩,⟨⟨(R u27 Z531 27),Z4680,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1515,Z7058,Z1515,Z1515⟩,(R u108 Z2462 108),Z3298⟩,⟨⟨(R u16 Z784 16),(R Z5317 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1656 u80 80),(R (R Z7238 u10 10) u74 74),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u101 Z2740 101),Z3593⟩,⟨⟨Z1108,Z5634,Z1108,Z1108⟩,⟨Z2064,Z7552,Z2064,Z2064⟩,(R (R Z2910 u104 104) u116 116),Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4520,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1387 91),Z6947,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z7852,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3207⟩,⟨⟨Z642,Z5038,Z642,Z642⟩,⟨Z1537,Z7109,Z1537,Z1537⟩,(R u52 Z2554 52),Z3315⟩,⟨⟨Z898,(R Z5378 u36 36),Z898,Z898⟩,⟨(R Z1763 u102 102),(R (R Z7278 u10 10) u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2794,Z3644⟩,⟨⟨Z1141,Z5735,Z1141,Z1141⟩,⟨(R u108 Z2154 108),(R (R Z7583 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2950 57),Z4116⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),(R Z4564 u36 36),(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨(R u91 Z1422 91),Z6982,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2392,(R Z3259 u123 123)⟩,⟨⟨(R u16 Z687 16),Z5098,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1559 27),(R (R Z7174 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2594,Z3380⟩,⟨⟨Z931,(R Z5433 u36 36),Z931,Z931⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7331 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2837,Z3719⟩,⟨⟨Z1194,(R Z5771 u36 36),Z1194,Z1194⟩,⟨(R u108 Z2252 108),(R (R Z7622 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3052,Z4212⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4620,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7028,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2427,Z3276⟩,⟨⟨(R u16 Z732 16),(R Z5156 u36 36),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1597 91),(R (R Z7213 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2656 52),Z3540⟩,⟨⟨Z985,Z5503,Z985,Z985⟩,⟨(R u37 Z1970 37),(R (R Z7491 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u52 (R u40 Z2865 40) 52),Z3823⟩,⟨⟨(R Z1225 u8 8),Z5847,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2269 108),Z7685,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3143 121),Z4300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4344,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u72 Z1233 72),Z5852,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2274 108),Z7735,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3158⟩,⟨⟨Z352,Z4652,Z352,Z352⟩,⟨Z1504,(R (R Z7039 u10 10) u74 74),Z1504,Z1504⟩,Z2435,Z3281⟩,⟨⟨Z765,Z5179,Z765,Z765⟩,⟨(R u16 Z1622 16),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u52 (R Z2668 u36 36) 52),Z3566⟩,⟨⟨(R u52 (R u4 Z1005 4) 52),Z5529,(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,⟨(R u101 Z1995 101),(R (R Z7499 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u40 Z2873 40),Z3841⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z6907 u10 10) u74 74),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u101 Z2317 101),Z7789,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3195⟩,⟨⟨(R u91 Z550 91),Z4708,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1520,Z7084,Z1520,Z1520⟩,Z2488,Z3304⟩,⟨⟨(R u16 Z796 16),Z5356,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7248 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2766,Z3615⟩,⟨⟨Z1114,(R Z5671 u36 36),Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z7565,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4536,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u27 Z1395 27),(R (R Z6962 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2365,Z3219⟩,⟨⟨Z668,Z5079,Z668,Z668⟩,⟨Z1542,Z7131,Z1542,Z1542⟩,Z2577,Z3351⟩,⟨⟨Z909,Z5388,Z909,Z909⟩,⟨Z1801,(R (R Z7285 u10 10) u74 74),Z1801,Z1801⟩,(R Z2804 u102 102),Z3689⟩,⟨⟨Z1148,Z5749,Z1148,Z1148⟩,⟨Z2170,(R (R Z7591 u21 21) u85 85),Z2170,Z2170⟩,(R u57 Z2956 57),Z4164⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4576 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1427 91),Z6998,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2407,Z3265⟩,⟨⟨Z717,Z5120,Z717,Z717⟩,⟨(R u27 Z1570 27),(R (R Z7185 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2636,Z3390⟩,⟨⟨Z936,Z5447,Z936,Z936⟩,⟨(R u101 Z1898 101),Z7356,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2849,Z3749⟩,⟨⟨Z1199,(R Z5776 u36 36),Z1199,Z1199⟩,⟨(R u108 Z2257 108),(R (R Z7631 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R (R Z3100 u116 116) u123 123),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1238,Z5872,Z1238,Z1238⟩,⟨(R u37 Z2281 37),Z7756,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3178⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4662,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1508,(R (R Z7047 u10 10) u74 74),Z1508,Z1508⟩,(R u40 Z2443 40),Z3291⟩,⟨⟨(R Z772 u80 80),Z5188,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1641,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z1641,Z1641⟩,Z2700,Z3574⟩,⟨⟨(R Z1037 u116 116),Z5596,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1999 101),Z7506,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u52 (R u40 Z2878 40) 52),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4468,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6915 u10 10) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2329,Z7835,Z2329,Z2329⟩,Z3199⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨Z1530,(R (R Z7096 u21 21) u85 85),Z1530,Z1530⟩,(R u121 Z2525 121),Z3308⟩,⟨⟨(R u65 Z859 65),Z5369,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7255 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2776 u38 38),Z3632⟩,⟨⟨Z1134,(R Z5710 u36 36),Z1134,Z1134⟩,⟨Z2117,(R (R Z7572 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z2940 121),Z3962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4544,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1399 27),(R (R Z6969 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2377 u102 102),(R Z3237 u59 59)⟩,⟨⟨(R u16 Z673 16),Z5085,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1548,Z7139,Z1548,Z1548⟩,Z2587,Z3357⟩,⟨⟨Z920,Z5402,Z920,Z920⟩,⟨Z1815,(R (R Z7307 u21 21) u85 85),Z1815,Z1815⟩,Z2824,Z3694⟩,⟨⟨(R Z1174 u21 21),(R Z5756 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2197 108),(R (R Z7599 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2976 121),Z4180⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4585 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1446,Z7004,Z1446,Z1446⟩,Z2415,Z3269⟩,⟨⟨(R Z721 u80 80),Z5131,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1584 91),(R (R Z7203 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2644 u116 116) u123 123),Z3472⟩,⟨⟨(R u91 Z967 91),Z5461,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 Z1904 101) u102 102),Z7383,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2855,Z3756⟩,⟨⟨Z1206,(R Z5782 u36 36),Z1206,Z1206⟩,⟨(R u108 Z2261 108),Z7647,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z3112 57),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4404,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u72 Z1244 72),Z6895,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z2294 37),Z7762,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3183⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4670,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1512,(R (R Z7052 u10 10) u74 74),Z1512,Z1512⟩,(R u40 (R u16 Z2450 16) 40),Z3295⟩,⟨⟨(R u16 Z778 16),Z5261,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1653 u80 80),(R (R Z7233 u10 10) u74 74),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u101 Z2732 101),Z3579⟩,⟨⟨Z1095,(R Z5613 u36 36),Z1095,Z1095⟩,⟨(R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40),Z7533,(R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40)⟩,Z2894,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4504,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1379 91),Z6926,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z7842,Z2345,Z2345⟩,Z3203⟩,⟨⟨Z618,Z4728,Z618,Z618⟩,⟨Z1534,(R (R Z7102 u21 21) u85 85),Z1534,Z1534⟩,Z2541,Z3312⟩,⟨⟨Z883,(R Z5375 u36 36),Z883,Z883⟩,⟨(R Z1759 u102 102),(R (R Z7262 u10 10) u74 74),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2784,Z3639⟩,⟨⟨Z1138,(R Z5716 u36 36),Z1138,Z1138⟩,⟨(R u108 Z2144 108),(R (R Z7577 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2947 57),Z4100⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4552,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u27 Z1403 27),Z6977,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2382,Z3251⟩,⟨⟨Z680,Z5090,Z680,Z680⟩,⟨Z1553,Z7144,Z1553,Z1553⟩,(R Z2591 u116 116),Z3375⟩,⟨⟨Z927,Z5417,Z927,Z927⟩,⟨(R u37 Z1879 37),(R (R Z7327 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2831,Z3713⟩,⟨⟨Z1183,(R Z5768 u36 36),Z1183,Z1183⟩,⟨(R Z2222 u123 123),(R (R Z7618 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2980 121),Z4196⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4600,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1495 u85 85) u89 89),Z7024,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2420,Z3273⟩,⟨⟨(R u16 Z726 16),(R Z5152 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1591 91),(R (R Z7209 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2651 52),Z3495⟩,⟨⟨(R u91 Z979 91),(R Z5468 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7396,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2859,Z3811⟩,⟨⟨Z1216,(R Z5788 u36 36),Z1216,Z1216⟩,⟨(R u108 Z2266 108),Z7673,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3137 121),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4428,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1249,(R (R Z6901 u10 10) u74 74),Z1249,Z1249⟩,⟨(R u101 Z2310 101),Z7784,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3188⟩,⟨⟨(R u91 Z541 91),Z4684,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1516,Z7059,Z1516,Z1516⟩,Z2464,Z3299⟩,⟨⟨(R u16 Z787 16),Z5323,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1657 u80 80),(R (R Z7239 u10 10) u74 74),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2753,Z3594⟩,⟨⟨Z1109,Z5635,Z1109,Z1109⟩,⟨(R u57 Z2067 57),Z7554,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z2911 u104 104) u116 116),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4524,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1388 91),Z6954,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2353 u38 38),Z3208⟩,⟨⟨Z647,Z5073,Z647,Z647⟩,⟨Z1538,Z7112,Z1538,Z1538⟩,(R u52 Z2557 52),Z3316⟩,⟨⟨Z901,(R Z5379 u36 36),Z901,Z901⟩,⟨Z1765,(R (R Z7280 u10 10) u74 74),Z1765,Z1765⟩,Z2797,Z3645⟩,⟨⟨(R Z1142 u85 85),Z5736,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2155 108),(R (R Z7585 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2951 57),Z4120⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),(R Z4568 u36 36),(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨(R u91 Z1423 91),Z6983,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2401,(R Z3260 u123 123)⟩,⟨⟨Z691,Z5099,Z691,Z691⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2597 52),Z3382⟩,⟨⟨Z932,Z5436,Z932,Z932⟩,⟨(R u101 Z1894 101),Z7334,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2839,Z3722⟩,⟨⟨(R Z1195 u85 85),(R Z5772 u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2253 108),(R (R Z7624 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R (R Z3075 u44 44) u59 59),(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4624,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1500,Z7029,Z1500,Z1500⟩,Z2429,Z3277⟩,⟨⟨(R u16 Z733 16),Z5174,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1598 91),(R (R Z7214 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2658 52),Z3546⟩,⟨⟨Z989,Z5504,Z989,Z989⟩,⟨(R u37 Z1971 37),(R (R Z7492 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u40 Z2867 40),Z3824⟩,⟨⟨(R Z1226 u8 8),Z5848,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2270 108),Z7688,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3144 121),Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21303 ok21303)
