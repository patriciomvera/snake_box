import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 8707854103567829532742) (lf 57349)) (node (lf 828759099802173604) (lf 6420241640352802766872) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197728433) (lf 7986610184) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203907735783) (lf 891789697402585100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 147337511018500) (lf 3457393) (lf 147337511018500) (lf 147337511018500)) (node (lf 131404458745999) (lf 900822190525055034) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 846775147242684452) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 792714903646765076) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 900827138461597726) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 7084387486198430908456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 1466448) (lf 14967087323) (lf 14967087323)) (node (lf 139104664395965) (lf 8781713113267584204826) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 19327598616) (lf 123158390112320) (lf 19327598616) (lf 19327598616)) (node (lf 11658630518499585720364) (lf 9371972909123995729972) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 13134604257418382426148) (lf 882808885621522440) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227907) (lf 14898937898) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3440961) (lf 1062971565098647632) (lf 1204363)) (node (lf 59926672416811) (lf 1080950782457413662) (lf 59926672416811) (lf 59926672416811)) (node (lf 1459221260487139332) (lf 990890333708189708) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 70926084202577) (lf 140746884644876) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1163404) (lf 3375485) (lf 1163404) (lf 1163404)) (node (lf 11216124835161333678124) (lf 954873082634993736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14295802005) (lf 16576544810) (lf 14295802005) (lf 14295802005)) (node (lf 2089207) (lf 9445624759837960749076) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1080971124227833896) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 16577691740) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358887615) (lf 882795692287361060) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88253503491431971867082756) (lf 963886881576763476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 1117015865776078912) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208400242012121219110) (lf 1071965570347876360) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260685) (lf 1071953475720052784) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 129757271130206) (lf 4630683653)) (node (lf 59927477723149) (lf 783720903631814700) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120453701) (lf 882803943187972116) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753663541424) (lf 8117414147233648443406) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 46730922074131) (lf 878307490654584856) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174817457) (lf 139653010391166) (lf 16174817457) (lf 16174817457)) (node (lf 14967038103) (lf 16577429564) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 738675006653104154) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572181645) (lf 878307492130979886) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526425) (lf 1008922876306948140) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 891789696731021320) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590897) (lf 8781650068370359042084) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8412526040113757855906) (lf 131956428857456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523358271) (lf 9298239987019668127816) (lf 8523358271) (lf 8523358271)) (node (lf 1941613) (lf 666609716033650700) (lf 1941613) (lf 1941613)) (node (lf 3326235) (lf 120958896275516) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 954858788983832622) (lf 26941189349415) (lf 26941189349415)) (node (lf 778311) (lf 846775146571595802) (lf 778311) (lf 778311)) (node (lf 2056371) (lf 1071934784022380558) (lf 2056371) (lf 2056371))) (node (node (lf 6641530511650192507012) (lf 105563586388032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 990900781685899334) (lf 16711868569) (lf 16711868569)) (node (lf 68726792364093) (lf 8707755000186771390490) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915351) (lf 1080971125033140276) (lf 52228882915351) (lf 52228882915351)) (node (lf 855787295844221082) (lf 6862999539014284247086) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859683) (lf 1153002877057400840) (lf 1859683) (lf 1859683)) (node (lf 141304224751841) (lf 1071964470836232234) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 135802974158899) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091565) (lf 76971182997516) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260715) (lf 120959433146436) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286727) (lf 3473719) (lf 129755660517446) (lf 286727)) (node (lf 101166882300068) (lf 7822194189957278826520) (lf 101166882300068) (lf 101166882300068)) (node (lf 1153027620231151800) (lf 122057803939848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407411994799) (lf 999876089399083020) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11610988677) (lf 3506547) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 1080966175620202554) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 990890335318802468) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 7305793440084505690132) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910025) (lf 1080971123556745246) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 1008911880922071080) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 129754385449040) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513899808129212) (lf 891802890870800420) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2885984291) (lf 1116999922857476160) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187765) (lf 1035951072080609338) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079493) (lf 12616957960) (lf 134706081079493) (lf 134706081079493)) (node (lf 3416479) (lf 15972810794) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3195205) (lf 15972810832) (lf 1597587)) (node (lf 33538124898317) (lf 810740302372831272) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670170696942895236) (lf 1062947927746248716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 70926084186161) (lf 693632413309550606) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1441932) (lf 3473789) (lf 1441932) (lf 1441932)) (node (lf 106114751783081) (lf 1080973872201597000) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 417834) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693423836756623476) (lf 1062930883168305172) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6862900449933387776138) (lf 878297596391964716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 7084387488397454164012) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 14899142750) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445881521099734106334) (lf 108862657576996) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063587) (lf 1080980471888609364) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 9150666030031676768320) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 655368) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 130853695766576) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 9445795937305731367006) (lf 13221601413)) (node (lf 103915728511117) (lf 900814493943660588) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 81369229582356) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 107761669537806) (lf 679987) (lf 679987))) (node (node (lf 10182981044251920580612) (lf 1026927927625547800) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 483379) (lf 1135033560404557926) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 990899682174271556) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816747) (lf 1071941381091835930) (lf 17114816747) (lf 17114816747))) (node (node (lf 990878240020267148) (lf 1026927929101942830) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16711622809) (lf 1008923975818592300) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 9395339272) (lf 140202699612319) (lf 140202699612319)) (node (lf 14167680482238421401664) (lf 8781713118765142343716) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 8412526040113757855876) (lf 138553498624124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228243487) (lf 1080987070233444438) (lf 4228243487) (lf 4228243487)) (node (lf 68726792429613) (lf 738667307521572876) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277089) (lf 130854501072956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40133852209159) (lf 3457381) (lf 40133852209159) (lf 40133852209159)) (node (lf 61026049810471) (lf 1080959578550435886) (lf 61026049810471) (lf 61026049810471)) (node (lf 778255) (lf 84667764465690) (lf 778255) (lf 778255)) (node (lf 9224480056518695862450) (lf 129751902421006) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957683957892) (lf 116558702665812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 9298023791147809767454) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711852233) (lf 13288128563) (lf 16711852233) (lf 16711852233)) (node (lf 141304224768189) (lf 999883785980477466) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014032031887) (lf 878307492936286266) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 8855274923874838855732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772459235) (lf 84667764260872) (lf 15772459235) (lf 15772459235)) (node (lf 141304224555201) (lf 13288128554) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 4362575921) (lf 98416625664008) (lf 4362575921) (lf 4362575921)) (node (lf 1135039063399415980) (lf 1152998479011069964) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3408175) (lf 9445732872617296904260) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 9445795924111591833670) (lf 1138821)) (node (lf 1342097980676988962) (lf 9298023787849274884120) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1614019) (lf 129754385448968) (lf 1614019) (lf 1614019)) (node (lf 1080995317913796782) (lf 1152998479011381260) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 900825489059938368) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916741) (lf 11006828580) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 8707745989688981749780) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 878297596123529256) (lf 10268893333) (lf 10268893333)) (node (lf 1466519) (lf 1080987067146436648) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 130853897093200) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 1062939679261016100) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235080355) (lf 963880284506996808) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665325) (lf 8855392024062220468288) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099008066820260036) (lf 13153894408) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211529) (lf 103365904662576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3342661) (lf 1153052355081388112) (lf 872488965)) (node (lf 26941055082509) (lf 954855490448949288) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858438) (lf 135799216144398) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13577380161132323012656) (lf 90169483231246) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 123159530668116) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248672278) (lf 135801497845808) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 8707854076080038838292) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618172539877081226) (lf 954870334929666092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 7379562415175108132908) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520860) (lf 1071978769118249054) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9408965512754617893054) (lf 11006509092) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436579) (lf 123159665205334) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697964) (lf 9372062987713613070400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108016365720617126) (lf 14764703752) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 891816085681651772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 882795696851353733) (lf 3178845) (lf 140753461313646) (lf 882795696851353733)) (node (lf 130304812884133) (lf 1026915283510263852) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 999880487445356564) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 108861181181966) (lf 2007267) (lf 2007267))) (node (node (lf 86321931657363) (lf 1144021517937393688) (lf 86321931657363) (lf 86321931657363)) (node (lf 1532083) (lf 1135043456009207928) (lf 1532083) (lf 1532083)) (node (lf 14430150857) (lf 13154312260) (lf 14430150857) (lf 14430150857)) (node (lf 16846119099) (lf 7305793443383040573466) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 1135030262943416364) (lf 34638710399003) (lf 34638710399003)) (node (lf 1144037465621479582) (lf 9529573384) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304359002337) (lf 1062946276330831914) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6912548903) (lf 1035953271707844708) (lf 6912548903) (lf 6912548903)) (node (lf 12953575599) (lf 1144046261780856944) (lf 12953575599) (lf 12953575599)) (node (lf 132507057873125) (lf 7305649320498383061004) (lf 132507057873125) (lf 132507057873125)) (node (lf 3309861) (lf 8707755023276515573828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3178861) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122137102) (lf 837768497206870068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 999897533902471194) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 84672327663636) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838659603) (lf 126456924700774) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424759972) (lf 6641602578033813061672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950489) (lf 1071965574978715718) (lf 16711950489) (lf 16711950489)) (node (lf 141304224719085) (lf 1153006175592775706) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365592719) (lf 1080971125435793466) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 8412580087702768582708) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772442787) (lf 107756703268872) (lf 15772442787) (lf 15772442787)) (node (lf 141303419248833) (lf 122052099571754) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31338833158153) (lf 774704908015599640) (lf 31338833158153) (lf 31338833158153)) (node (lf 8657575993) (lf 12012830728) (lf 8657575993) (lf 8657575993)) (node (lf 69826572574823) (lf 8707655913298387664908) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211569) (lf 9445795923012080205892) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3178813) (lf 1062970465587003472) (lf 1138823)) (node (lf 1417261) (lf 783713207050420254) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 891811141905858572) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 122055186694156) (lf 1974385) (lf 1974385))) (node (node (lf 11745353871) (lf 3506553) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446957) (lf 1080969474155085888) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804037) (lf 107764152565802) (lf 14832804037) (lf 14832804037)) (node (lf 1040503) (lf 8191246162823429537812) (lf 1040503) (lf 1040503))) (node (node (lf 1270046982769172498) (lf 954870334661230632) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1368215) (lf 7379481350381815316524) (lf 1368215) (lf 1368215)) (node (lf 23354646612) (lf 140754065293392) (lf 23354646612) (lf 23354646612)) (node (lf 115457101795695841518534718) (lf 8707655926492527198244) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 1080973874818842696) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 8855401031261475225664) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 990900775847247880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326217) (lf 990888681219424304) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 9445732885811436437596) (lf 1409392645)) (node (lf 59926672416781) (lf 1080956280015552552) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 16577052686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141303419347121) (lf 792711605111881742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 125359359230052) (lf 16174686381) (lf 16174686381)) (node (lf 14967038163) (lf 891816092325429308) (lf 14967038163) (lf 14967038163)) (node (lf 2056315) (lf 129752305074196) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 1116999921515298860) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 9150449846254446313516) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 15972810803) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 120957285662756) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905424130181) (lf 1135024766928781398) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 1080987069293920328) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 15972810760) (lf 16846266603) (lf 16846266603)) (node (lf 3195163) (lf 8707755018878469062716) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617319431) (lf 3293533) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877965025444) (lf 1135001674567352364) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 663623) (lf 1062947928283119636) (lf 663623) (lf 663623)) (node (lf 2023651) (lf 990869989521752078) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 107213927710764) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661720085) (lf 7084324430306089467934) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950551) (lf 1153029268759904324) (lf 16711950551) (lf 16711950551)) (node (lf 68727731888189) (lf 891797393983979546) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6375596059) (lf 900827139937992756) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665770) (lf 9372026947921477763116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345490653) (lf 81369229328392) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904033) (lf 1071960072789655594) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11342766215) (lf 1144039662764933220) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 9298276037806919712880) (lf 12819325087) (lf 12819325087)) (node (lf 130307900350637) (lf 8781388846397831544844) (lf 130307900350637) (lf 130307900350637)) (node (lf 3457321) (lf 13153992772) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1171595) (lf 3309933) (lf 1171595) (lf 1171595)) (node (lf 105015240155279) (lf 1080962877085319220) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 1062947928685772826) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 81369229508628) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429659287) (lf 138551552606332) (lf 14429659287) (lf 14429659287)) (node (lf 466995) (lf 1008900885805629480) (lf 466995) (lf 466995)) (node (lf 1117015867253227672) (lf 135804450734160) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224653501) (lf 8781650062872800903194) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581552459918) (lf 900827140743299136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738221977645) (lf 9371846808334429126708) (lf 35738221977645) (lf 35738221977645)) (node (lf 55531981545509) (lf 344072) (lf 55531981545509) (lf 55531981545509)) (node (lf 9482770506746634698944) (lf 140746078945322) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10920724719606218145800) (lf 123155772538904) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 141300197744829) (lf 108863664209928) (lf 141300197744829) (lf 141300197744829)) (node (lf 69826438291503) (lf 882782498147827724) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391797) (lf 1062958370958999622) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 122059079008326) (lf 155653)) (node (lf 96768366002340) (lf 6641602569237720039448) (lf 96768366002340) (lf 96768366002340)) (node (lf 141300197695665) (lf 16576544776) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507192058031) (lf 108861046964236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17985536013) (lf 3482023) (lf 17985536013) (lf 17985536013)) (node (lf 855780697969049742) (lf 954865386053599290) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995625029) (lf 882803944261713956) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114405) (lf 96766955749396) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 954870333990141982) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 7379535391378320605224) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 974928) (lf 14832853203) (lf 14832853203)) (node (lf 139104127525053) (lf 9445795899922336022554) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 19327877150) (lf 1026927930309902400) (lf 19327877150) (lf 19327877150)) (node (lf 11658900736126696767532) (lf 8855301948771138011194) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 130307497681093) (lf 891816085010481160) (lf 130307497681093) (lf 130307497681093)) (node (lf 3252619) (lf 1062971565098647594) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1071978764487606352) (lf 1335435)) (node (lf 33538124898341) (lf 1144001177240715294) (lf 33538124898341) (lf 33538124898341)) (node (lf 1026937276696404162) (lf 999897532962947084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 70926084202545) (lf 666610815545278478) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11812323468) (lf 3391869) (lf 11812323468) (lf 11812323468)) (node (lf 11216124835161333661736) (lf 963880281889751112) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16443416725) (lf 120958292295722) (lf 16443416725) (lf 16443416725)) (node (lf 2023655) (lf 990873288056635412) (lf 2023655) (lf 2023655))) (node (node (lf 120407194837147) (lf 1116999921246863400) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543157) (lf 1008905284120641580) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 1071977665580089436) (lf 139103053766869) (lf 139103053766869)) (node (lf 140204578824415) (lf 107763145932836) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88255274378863047984037892) (lf 123159530987604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557073053) (lf 1135030264285593664) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407143526599) (lf 1153030364848504840) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293453) (lf 120958090969136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 130856782774366) (lf 4630814725)) (node (lf 103915728511141) (lf 810742501396086828) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 891794094777851924) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753663525040) (lf 103363622961166) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 46732801122323) (lf 900827138058944536) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320616) (lf 1080989265364385892) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430036119) (lf 1062952878165819452) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 90170288537626) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 900827139535339566) (lf 121508719730837) (lf 121508719730837)) (node (lf 16711688377) (lf 8855392013067104190508) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 76971182751752) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590849) (lf 129753378816036) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412490009117514285188) (lf 131956429316208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341807) (lf 9372081006510169096264) (lf 4228341807) (lf 4228341807)) (node (lf 68727060930661) (lf 81373255860236) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178785) (lf 122058407919676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 34637904994347) (lf 963865988238589998) (lf 34637904994347) (lf 34637904994347)) (node (lf 909383) (lf 882803943590625306) (lf 909383) (lf 909383)) (node (lf 1859795) (lf 1152999578523009038) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 107215269888064) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 7084387480700872769566) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101239497) (lf 990900777659367494) (lf 15101239497) (lf 15101239497)) (node (lf 114852675792889672658419772) (lf 8781541976481743814682) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882915343) (lf 1116999922052169780) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 9150422825756193669166) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 846761396367736840) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 1153029265336860714) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503581351) (lf 1117024662070427760) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588751483038) (lf 16576544819) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139104127590573) (lf 990868890009813004) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309867) (lf 8707854102468317904964) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3506487) (lf 130855172161606) (lf 286739)) (node (lf 32438747504683) (lf 1008900884731887640) (lf 32438747504683) (lf 32438747504683)) (node (lf 1153027620231151792) (lf 417800) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140203773485231) (lf 9395896332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11611119757) (lf 3539315) (lf 11611119757) (lf 11611119757)) (node (lf 26941189365801) (lf 1116994972639232058) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 999897534573559844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549845) (lf 882786896194338836) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677893641) (lf 1116999920575774750) (lf 1677893641) (lf 1677893641)) (node (lf 2023609) (lf 8855301938875533361192) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 129750358917200) (lf 16846151899) (lf 16846151899)) (node (lf 9335178535360133824700) (lf 90165322530852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2886000675) (lf 1135014321366990912) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187757) (lf 1080987068354396218) (lf 106115557187757) (lf 106115557187757)) (node (lf 134706081079461) (lf 891820483057057800) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 17180917802) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3227973) (lf 17180917840) (lf 1597603)) (node (lf 59927477723179) (lf 837761900137103400) (lf 59927477723179) (lf 59927477723179)) (node (lf 1026937276495052932) (lf 1071933684510515212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722499121) (lf 84671925010446) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 11879702697) (lf 1117002669220626504) (lf 11879702697) (lf 11879702697)) (node (lf 9003002017000365523092) (lf 1466410) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515448) (lf 1071938082557263892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043492070650799079562) (lf 837764098019508268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 1008908582655574060) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 16577708126) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099734106302) (lf 8707755005684329529380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905424130211) (lf 1117009268907638868) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971869) (lf 9298239982621621616704) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720846534) (lf 129749620490248) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195157) (lf 140749300564016) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 9445804944504986124382) (lf 11074183301)) (node (lf 130304812916909) (lf 954857689472204844) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490503876) (lf 81371847065620) (lf 13490503876) (lf 13490503876)) (node (lf 111830139851395718072385586) (lf 891790796914212878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645284720658) (lf 1080971123154092056) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 417827) (lf 1117024659453182064) (lf 417827) (lf 417827)) (node (lf 122609976533143) (lf 999906881429028932) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816731) (lf 792718202181648410) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282651873428) (lf 1035935128356700206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9150449853405299277976) (lf 1026943871886327852) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 891790796242665480) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680481138641338432) (lf 891809487940616234) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 1368103) (lf 138553499082876) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 9150621006130030886998) (lf 8523341871) (lf 8523341871)) (node (lf 1639371844329701420) (lf 6493992581253686394892) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3326241) (lf 140750105870396) (lf 3326241) (lf 3326241)))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585067) (lf 1116988375569465390) (lf 61027123585067) (lf 61027123585067)) (node (lf 909327) (lf 98416626106394) (lf 909327) (lf 909327)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 116561320050772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460773) (lf 1080987066475347998) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295834777) (lf 13289021510) (lf 14295834777) (lf 14295834777)) (node (lf 139105067180253) (lf 10335420442) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 900827140340645946) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 9150422829054728552500) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 10334978056) (lf 15369789603) (lf 15369789603)) (node (lf 141303956250849) (lf 1062958370958917674) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 22542605918217) (lf 1144050657881211000) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862567473) (lf 90163376324616) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135037413930598572) (lf 792710505600253964) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440943) (lf 129755526299716) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 9445804931310846591046) (lf 1204357)) (node (lf 1342104577880981547) (lf 9371846792941266337816) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1630403) (lf 806225706555179020) (lf 1630403) (lf 1630403)) (node (lf 1144046262788374702) (lf 120955675049996) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1215997190170861574) (lf 3424633) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62126769446959) (lf 954868684588482624) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 16577232932) (lf 14295916693) (lf 14295916693)) (node (lf 16443416757) (lf 8781532965983954173972) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393365) (lf 878300894658461736) (lf 12416393365) (lf 12416393365)) (node (lf 1564839) (lf 1117015864165466152) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 130849870561360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634747966) (lf 7305703376888051138596) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1017911383462019235) (lf 123158725681224) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 103916399665309) (lf 9298113881832055013440) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099008066820260004) (lf 1062957271447273480) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227913) (lf 882802289357127728) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 122060555403356) (lf 1409359877)) (node (lf 59926672416805) (lf 123156577878056) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 9529876494) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419363565) (lf 78070694625294) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 1117009266290393172) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419007622332438) (lf 11811577904) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114361) (lf 9445723839029763080212) (lf 16712114361) (lf 16712114361))) (node (node (lf 86322065875085) (lf 123158389948460) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639529) (lf 7822284272944942678060) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 15839158380) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 1062939679261327396) (lf 2105473) (lf 2105473))) (node (node (lf 99517413531813) (lf 1026938375871692886) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401632412) (lf 9372081002112122585152) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870067985174806694) (lf 1153042459476590600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375385) (lf 8117459208518689669180) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 1035922482765021228) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794187) (lf 999897533499818004) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 8707754993589701623822) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190675) (lf 92369446854696) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 1144050655263965304) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 16577495108) (lf 16711868629) (lf 16711868629)) (node (lf 9372081034554964132026) (lf 882790194729222170) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080595991) (lf 1144021519413788718) (lf 2080595991) (lf 2080595991)) (node (lf 33539064422427) (lf 1144037462198173740) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144037465621446814) (lf 693635708220506120) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304359002305) (lf 891816085010481194) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6912598055) (lf 1080989267981631588) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 1135043460572610680) (lf 12953575583) (lf 12953575583)) (node (lf 139104396091627) (lf 738667310071709708) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326245) (lf 8781541999571487998020) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083657170950) (lf 3195245) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943849737030778894) (lf 864790094971142196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 10335182874) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 738671708118220820) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 131954482839664) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 6862963506918730334248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711753881) (lf 1153030368271532102) (lf 16711753881) (lf 16711753881)) (node (lf 141304224719069) (lf 120956614574106) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 855771350710796430) (lf 1116999922454822970) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064504365) (lf 8855301945472603127860) (lf 33539064504365) (lf 33539064504365)) (node (lf 8634112179769926238370) (lf 108856349114376) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770506747171700960) (lf 655402) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 31339370061833) (lf 837755302798901272) (lf 31339370061833) (lf 31339370061833)) (node (lf 8657575985) (lf 103358119960584) (lf 8657575985) (lf 8657575985)) (node (lf 62129856897071) (lf 7305757406889440149516) (lf 62129856897071) (lf 62129856897071)) (node (lf 3244337) (lf 990900775847329862) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1071977664975962192) (lf 1204359)) (node (lf 26941055131685) (lf 837756402578964510) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042054213) (lf 891789700019830796) (lf 55531042054213) (lf 55531042054213)) (node (lf 70926084202605) (lf 9445732841830971326476) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 783713206178758790) (lf 3539321) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446953) (lf 1116998271174115392) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443482325) (lf 108856349188138) (lf 16443482325) (lf 16443482325)) (node (lf 974951) (lf 108861583835156) (lf 974951) (lf 974951))) (node (node (lf 155033153003538) (lf 123158389915688) (lf 155033153003538) (lf 155033153003538)) (node (lf 2023591) (lf 7822203208151649861676) (lf 2023591) (lf 2023591)) (node (lf 23354900573) (lf 14764703795) (lf 23354900573) (lf 23354900573)) (node (lf 141304358985967) (lf 7305757420083579682852) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528357437477) (lf 1117002671837872200) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 9298122889031309770816) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008066820014244) (lf 999907975236206600) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178765) (lf 999895880608383024) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 129757136912476) (lf 2483134469)) (node (lf 33538124849165) (lf 1116985077034582056) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035937878814244998) (lf 806234503185203220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140753663541484) (lf 8117360104038119899150) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161240211) (lf 3211649) (lf 14161240211) (lf 14161240211)) (node (lf 12953460905) (lf 131956428996720) (lf 12953460905) (lf 12953460905)) (node (lf 14430134471) (lf 999902483382517820) (lf 14430134471) (lf 14430134471)) (node (lf 8523849851) (lf 130851816718356) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230797) (lf 1135014320024813612) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 9298023798844391161900) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145188270110) (lf 15973376110) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 70927023808625) (lf 8707854084876131860516) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592315) (lf 1117015866312949832) (lf 4362592315) (lf 4362592315)) (node (lf 16040943843) (lf 17180917768) (lf 16040943843) (lf 16040943843)) (node (lf 3244315) (lf 8781541995173441486908) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025420) (lf 1144008873822109740) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 778321) (lf 806234503587856410) (lf 778321) (lf 778321)) (node (lf 2023603) (lf 999877188910710798) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190661) (lf 95667981738030) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 7379472335485979164702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255833) (lf 108863664291910) (lf 15101255833) (lf 15101255833)) (node (lf 70926889492573) (lf 8117459189826991996954) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080563215) (lf 954870335466537012) (lf 2080563215) (lf 2080563215)) (node (lf 94905178124558541550665754) (lf 9298276000423524368428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821471) (lf 990873288056143880) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 891820483057057834) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15503532199) (lf 1080990367493259366) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 9372063014101892137072) (lf 17114325179) (lf 17114325179)) (node (lf 139104127639725) (lf 792710503452721164) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162411) (lf 1062957271447371844) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1269899) (lf 3342701) (lf 1269899) (lf 1269899)) (node (lf 131404458762415) (lf 1116991674104348724) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1071941381091909658) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 9932455956) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 139651064234110) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 8412490009113151242280) (lf 516147) (lf 516147)) (node (lf 1117010369560772760) (lf 122057803939920) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224522429) (lf 129752707727386) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581552427150) (lf 954870336271843392) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311925) (lf 1035951071677956148) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918533) (lf 140746078633992) (lf 64328745918533) (lf 64328745918533)) (node (lf 9482770504547611443392) (lf 14764703786) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 97318121824421) (lf 6346436649659320827928) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 135802974158856) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192090855) (lf 8117450174931155845132) (lf 132507192090855) (lf 132507192090855)) (node (lf 3424565) (lf 1071965570347958342) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 8707863110767084290118) (lf 286725)) (node (lf 101166412513444) (lf 7084324427007554584600) (lf 101166412513444) (lf 101166412513444)) (node (lf 869299194305118384) (lf 120958292295688) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140203907735727) (lf 8707754992490189996044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 147337511018500) (lf 3359091) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410598) (lf 123157785837626) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 46734814781461) (lf 891811143516471332) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 7305757411287486660628) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 123158389833758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 1008908582387138600) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 2023504) (lf 16846135515) (lf 16846135515)) (node (lf 9445872513900345131196) (lf 792723697592254500) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 19327877144) (lf 1035935129564659776) (lf 19327877144) (lf 19327877144)) (node (lf 11658900734477227950124) (lf 9298023806540972556346) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 130307497681061) (lf 990895278289027080) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293443) (lf 1071978764487606314) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1153043558988234832) (lf 1597579)) (node (lf 24741897609229) (lf 774711505353801768) (lf 24741897609229) (lf 24741897609229)) (node (lf 954873085387358340) (lf 12013633548) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129856716849) (lf 8191020979543525720078) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11812323468) (lf 3416479) (lf 11812323468) (lf 11812323468)) (node (lf 106114751783085) (lf 123158725361736) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 122052099334186) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023639) (lf 999880487445594132) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776339) (lf 1135014319756378152) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639465) (lf 9297969755648862617644) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 14898937907) (lf 139103053766813) (lf 139103053766813)) (node (lf 140204578824383) (lf 891802891542118436) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274414891845003001860) (lf 1026937276360065108) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472877) (lf 1144037463540351040) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526567) (lf 120952453726216) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326221) (lf 122057602613296) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 140752387571806) (lf 10000375941)) (node (lf 97318390243469) (lf 837764099160358956) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 891811142442729492) (lf 44535120453641) (lf 44535120453641)) (node (lf 974965) (lf 882783597659455502) (lf 974965) (lf 974965))) (node (node (lf 46732801155093) (lf 954870333587488792) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 1135032460892930148) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 891820490371940420) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599003) (lf 84667764391962) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 954870335063883822) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416524441) (lf 9150539918246993887276) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 990868890009567240) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889525313) (lf 130852890460196) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8412526037914533249156) (lf 136354475368568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341791) (lf 1080987070099226708) (lf 4228341791) (lf 4228341791)) (node (lf 62129722662957) (lf 693631313797922828) (lf 62129722662957) (lf 62129722662957)) (node (lf 3211553) (lf 8781650081564498575420) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 123156980531246) (lf 26941189349391) (lf 26941189349391)) (node (lf 581647) (lf 891797393312735258) (lf 581647) (lf 581647)) (node (lf 1859763) (lf 120955809267726) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309074) (lf 109961632899144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 9371783745845017919518) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 1112510067527876678) (lf 16711950549) (lf 16711950549)) (node (lf 141304224768237) (lf 9445624763136495632410) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87421577519247) (lf 1135014320561684532) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 7084387492795500675124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806307) (lf 882790193923571720) (lf 6778806307) (lf 6778806307)) (node (lf 141304224686305) (lf 108857020432426) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 2023475) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 9395585036) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326251) (lf 122058944790596) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1161947396767268868) (lf 3522871) (lf 140750776959046) (lf 1161947396767268868)) (node (lf 32438747488291) (lf 8855211858086892765208) (lf 32438747488291) (lf 32438747488291)) (node (lf 1153027620231119024) (lf 1466376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140203773452463) (lf 1062926485121794060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 1135009371148746810) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 11006271524) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 8191237155624174780436) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410057) (lf 1144021518340046878) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 9298023796645367906344) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 135805524607056) (lf 14967070875) (lf 14967070875)) (node (lf 9445872510601273245884) (lf 990882084149346340) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11208532131) (lf 1144021520621748288) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187741) (lf 9371846814931498893376) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497435301) (lf 107757508788232) (lf 130307497435301) (lf 130307497435301)) (node (lf 3383707) (lf 1071986461069115434) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 1071986461069115472) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 864783497901375528) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 1071933685114978316) (lf 1630279) (lf 1630279)) (node (lf 70926083956785) (lf 738668409583337486) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 1135017067730141256) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 2023466) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583224) (lf 1153002877057892372) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8043618172539944263818) (lf 878307491996762156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 9297996777246626889772) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232520916) (lf 1062971569863491678) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445881521099733975230) (lf 990882084149657636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499043) (lf 1135023667417153620) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905906333) (lf 9372026958916594040896) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720846502) (lf 130849266335752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227925) (lf 107764756545596) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 130857722298476) (lf 13221666949)) (node (lf 130304007577741) (lf 963864888726962220) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 135799618797588) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 8117459183229922230286) (lf 2023669) (lf 2023669))) (node (node (lf 10182981059645083369476) (lf 1116999920173121560) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417811) (lf 1135039057962696816) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 13153894451) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 96767358402586) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282651873420) (lf 1080971124630487086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1531963) (lf 1080987067414872108) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 78070694395912) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304359002361) (lf 96762392346666) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2751782947) (lf 139653010251902) (lf 2751782947) (lf 2751782947)) (node (lf 8523341855) (lf 1117024664016584816) (lf 8523341855) (lf 8523341855)) (node (lf 1639378441600868396) (lf 6936714439023520940044) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3195173) (lf 8191246189211708604484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3408231) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91276186993368266130636814) (lf 1135002774078980142) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 184725470322760) (lf 84670381948954) (lf 184725470322760) (lf 184725470322760)) (node (lf 8389599349) (lf 140747018862606) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080579607) (lf 15033983132) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 1144037461258649630) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950537) (lf 16577511494) (lf 16711950537) (lf 16711950537)) (node (lf 139105067180221) (lf 1062934181703188506) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592731) (lf 954870335869190202) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026805) (lf 9297996781644673400884) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 90165322481672) (lf 15772475619) (lf 15772475619)) (node (lf 141303956250817) (lf 1153030364848504874) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 26940786663433) (lf 1144052856904466556) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657575997) (lf 98417296834568) (lf 8657575997) (lf 8657575997)) (node (lf 1135039063399366828) (lf 8117360102938608271372) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3457327) (lf 130855037943876) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 999920069864292432) (lf 1335429)) (node (lf 1342104577746755618) (lf 1080987066072694808) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1728707) (lf 882803942651101196) (lf 1728707) (lf 1728707)) (node (lf 1144046262788341934) (lf 8707854071681992327180) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671480967) (lf 3449251) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 123158188490816) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785989) (lf 103358119960618) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 891794095449096212) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101165338640532) (lf 878307491728326696) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564823) (lf 1135030262674980904) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 135805658841168) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 792723699739787300) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351717) (lf 1026930679290298440) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 9371900858127027437632) (lf 139100906021045) (lf 139100906021045)) (node (lf 1062975421309026468) (lf 1071964470836232200) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260681) (lf 107763951239216) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 8707863122861712195676) (lf 2483101701)) (node (lf 33538393350157) (lf 1026913084487008296) (lf 33538393350157) (lf 33538393350157)) (node (lf 127007083520135) (lf 12013649934) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507192107185) (lf 990869989521440782) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 1135023664799907924) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248573974) (lf 12013928496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018041) (lf 122055723565076) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386186389) (lf 1026927928967725100) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639513) (lf 1008911881190506540) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232471708) (lf 15838666860) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023841401) (lf 1071946878650286116) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125905692598437) (lf 1080981571400237142) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298010295745849426076) (lf 9371900862525073948744) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040960235) (lf 14898937864) (lf 16040960235) (lf 16040960235)) (node (lf 3424537) (lf 8191246184813662093372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 1080958479038808108) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925259) (lf 12013699092) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 8781541969884674048014) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626131) (lf 107213659275304) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 1144052854287220860) (lf 1466515) (lf 1466515)) (node (lf 14430150809) (lf 1062957276212330564) (lf 14430150809) (lf 14430150809)) (node (lf 2072701) (lf 107762474844186) (lf 2072701) (lf 2072701))) (node (node (lf 2080595983) (lf 878304193998700596) (lf 2080595983) (lf 2080595983)) (node (lf 34638576050203) (lf 9150666019036560490540) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530088606) (lf 846758097832804360) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304358969569) (lf 12616957994) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11342766243) (lf 1117018065000661092) (lf 11342766243) (lf 11342766243)) (node (lf 17114341567) (lf 1144050659827368056) (lf 17114341567) (lf 17114341567)) (node (lf 132507057873069) (lf 8117306059743079727116) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375401) (lf 990899676335702084) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9740205152083657170948) (lf 3244397) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524477583) (lf 900818891990171700) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 12013748250) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 90169885884436) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 136349911965816) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 7084324435803647606824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253227720) (lf 1153057307581481030) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304224719037) (lf 9445723842328297963546) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999886538786652302) (lf 1135014320964337722) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570860085) (lf 9298023803242437673012) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 5369053192) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700928) (lf 129749620490282) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10920724719606218145828) (lf 864776900563173400) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 96718788228421268288241712) (lf 103366105989128) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826572574767) (lf 103363488743436) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309873) (lf 999907975236288582) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3309885) (lf 1153042459476590672) (lf 1335431)) (node (lf 33538393350187) (lf 900806797362266142) (lf 33538393350187) (lf 33538393350187)) (node (lf 1459212463588810756) (lf 98415686582284) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129856946257) (lf 129751768203276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879440525) (lf 3187075) (lf 11879440525) (lf 11879440525)) (node (lf 11215908654132681343016) (lf 1135012669683630144) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832803989) (lf 108863664209962) (lf 14832803989) (lf 14832803989)) (node (lf 974935) (lf 8707754996888236507156) (lf 974935) (lf 974935))) (node (node (lf 155035032076315) (lf 1026927928699289640) (lf 155035032076315) (lf 155035032076315)) (node (lf 2023575) (lf 1008901985585709100) (lf 2023575) (lf 2023575)) (node (lf 191323345494100) (lf 14765416540) (lf 191323345494100) (lf 191323345494100)) (node (lf 141304358985951) (lf 103365099356196) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528894308389) (lf 1135017070347386952) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 1026943873228505152) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 13288128520) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 11811815472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 130856648556636) (lf 4630618117)) (node (lf 59927477723173) (lf 1134999475544096808) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035945575395639430) (lf 81367283351572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507124990128) (lf 96766553096206) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 878294296514854936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 136354475507832) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134423) (lf 12616958003) (lf 14430134423) (lf 14430134423)) (node (lf 8389615675) (lf 140747421515796) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 1144021519279570988) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622837) (lf 9371810775139363586092) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 16577839214) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023808577) (lf 122056797306916) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125906229436549) (lf 125359359549540) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 1135030264822464584) (lf 4362592303) (lf 4362592303)) (node (lf 16846282987) (lf 639588118269378572) (lf 16846282987) (lf 16846282987)) (node (lf 3277083) (lf 9445624781828193304636) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10134610055) (lf 3162463) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 837765198671986734) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 909393) (lf 84665818234906) (lf 909393) (lf 909393)) (node (lf 2056419) (lf 9530114062) (lf 2056419) (lf 2056419))) (node (node (lf 117110136316053) (lf 107214061928494) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 1008900885134540830) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868617) (lf 135802974240838) (lf 16711868617) (lf 16711868617)) (node (lf 70926889492541) (lf 8191246166121964421146) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6375596055) (lf 123158390014004) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 9372062976718496792620) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821469) (lf 999880487445102600) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 107757508788266) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11745419427) (lf 1117019164512288870) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 9372081028500401651824) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091621) (lf 846753699786473484) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195179) (lf 1071964470836330564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 1135006072613863476) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 1153006175592538138) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 1071938082556952596) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 878294296917508126) (lf 14429642899) (lf 14429642899)) (node (lf 417831) (lf 7084360464600666636328) (lf 417831) (lf 417831)) (node (lf 1117015867253129368) (lf 135804584968272) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139104664527069) (lf 130852219371546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362330137) (lf 963877535526600768) (lf 4362330137) (lf 4362330137)) (node (lf 68723839311917) (lf 1080987067951743028) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162274341) (lf 96762392346632) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482761497348356702400) (lf 1071977664975962154) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 101716705222821) (lf 6641584554839210524696) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171377) (lf 5369126920) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203907735787) (lf 107761535320076) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473717) (lf 1153030364848586822) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 9445732873716808532038) (lf 155655)) (node (lf 101166882300070) (lf 7379472332187444281368) (lf 101166882300070) (lf 101166882300070)) (node (lf 9445602264933595545776) (lf 122052099334152) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203773485287) (lf 990868890010124300) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10537246853) (lf 3391859) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959783715618958) (lf 1026922980091658298) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045637) (lf 90165322604580) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 103364025614356) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 1026927928028200990) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 7379562412976084877352) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 129749620490291) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345000124) (lf 846766893926006820) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1335331) (lf 1080971125838446656) (lf 1335331) (lf 1335331)) (node (lf 11658900736126696718380) (lf 9371846811632964010042) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 125909316706469) (lf 999902477677985800) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 15838576682) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3178821) (lf 15838576720) (lf 1335443)) (node (lf 59926403964965) (lf 783718704608559144) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026930679425286276) (lf 16577036300) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 70926084186193) (lf 81373390077966) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1441934) (lf 3441021) (lf 1441934) (lf 1441934)) (node (lf 11879702701) (lf 1026930676673052744) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 122057803939882) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 9932767252) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1144021519011135528) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 9371756731943835041836) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 14899634270) (lf 123709890928797) (lf 123709890928797)) (node (lf 140203773386943) (lf 8191246171619522560036) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044026257412) (lf 1035944475614822484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 8855464081656258527296) (lf 139101174472861) (lf 139101174472861)) (node (lf 127008828350631) (lf 122052099571720) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162383) (lf 129754184122416) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 8781713150650979549278) (lf 11074117765)) (node (lf 130304007577765) (lf 864785696924631084) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 1112497969544347668) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007715) (lf 8191237152325639897102) (lf 1007715) (lf 1007715))) (node (node (lf 10182836929063844724740) (lf 123158389784600) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 434227) (lf 1117019161895043174) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 1112497972765573188) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980598971) (lf 10335109146) (lf 16980598971) (lf 16980598971))) (node (node (lf 846763051944411276) (lf 123158389964846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622825) (lf 9298113870836938735660) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 999876089398525960) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926621089857) (lf 140748495257636) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8412526040113556504708) (lf 136354475827320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341883) (lf 9298239993616737894484) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930605) (lf 84671790792716) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244321) (lf 129754989428796) (lf 3244321) (lf 3244321)))) (node (node (node (lf 22541666164743) (lf 3391845) (lf 22541666164743) (lf 22541666164743)) (node (lf 61026184060971) (lf 1035923582276649006) (lf 61026184060971) (lf 61026184060971)) (node (lf 909407) (lf 891811142845382682) (lf 909407) (lf 909407)) (node (lf 1728691) (lf 122055320911886) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 109964250284104) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 1008911880250982430) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101239449) (lf 999907980940656710) (lf 15101239449) (lf 15101239449)) (node (lf 141304224768221) (lf 990876586591518746) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218076311) (lf 1144021519816441908) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126003273486450842) (lf 7896044232040197341236) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 891797393312530440) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686273) (lf 999907975236206634) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8486285992611741450374) (lf 1144046259834699888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592305) (lf 98415686025224) (lf 4362592305) (lf 4362592305)) (node (lf 1080994218402152620) (lf 1071933684510441484) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359023) (lf 8781650085962545086532) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8781713137456840015942) (lf 1106053)) (node (lf 10994520702001000833058) (lf 9150395792063801491480) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1153027620096901296) (lf 2023432) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1144046262788374758) (lf 1071933684510752780) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 774704907278172292) (lf 3375481) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 1144016570403504186) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804051) (lf 12013830180) (lf 14832804051) (lf 14832804051)) (node (lf 16443547861) (lf 107762072190996) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428896601853558792) (lf 878296496611885096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466535) (lf 1026943871617892392) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 130849266335795) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 11006197796) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 954873085252239432) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 1008922877649125440) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705543946405) (lf 999906875724562440) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178761) (lf 7231970450385677025328) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1153051255569743952) (lf 1089541)) (node (lf 33538393350181) (lf 900812294920405032) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687899719) (lf 98415820800014) (lf 56630687899719) (lf 56630687899719)) (node (lf 13577380161132323242032) (lf 8117306060842591354894) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 1144024266984898632) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672326) (lf 129754385449002) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1693423836756623416) (lf 120956211920916) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8043618171440365453450) (lf 900827139401121836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120705081) (lf 9371783753541599313964) (lf 8120705081) (lf 8120705081)) (node (lf 1008927827197329564) (lf 1071978764487606323) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445881518900173848766) (lf 999889283538616356) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125905692565667) (lf 1144030866671910996) (lf 125905692565667) (lf 125905692565667)) (node (lf 7084401006900703232156) (lf 9298276011418640646208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108012517094375590) (lf 140746078945288) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3277077) (lf 8781532987974186729532) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 140753327095916) (lf 13221798021)) (node (lf 103915460010125) (lf 123156846313516) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925315) (lf 990890334245060628) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 8191246159524894654478) (lf 2056437) (lf 2056437))) (node (node (lf 10182981059645284720644) (lf 1135014318682636312) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1482931) (lf 1144046257217454192) (lf 1482931) (lf 1482931)) (node (lf 15101255893) (lf 13154803780) (lf 15101255893) (lf 15101255893)) (node (lf 16846250171) (lf 7305757414586021543962) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651824268) (lf 1116999921649516590) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 34638710399019) (lf 1117015864433901612) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008928926708973726) (lf 999877188910170120) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304359002353) (lf 11811553322) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3154452519) (lf 139653010710654) (lf 3154452519) (lf 3154452519)) (node (lf 12953575611) (lf 1135039062526099568) (lf 12953575611) (lf 12953575611)) (node (lf 1639378441399468076) (lf 7231862344203410636812) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3227941) (lf 108864805060676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3457383) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122169894) (lf 1144009973333737518) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 999883785980239898) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 693635711844433940) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 125357413072996) (lf 5838675991) (lf 5838675991)) (node (lf 6936804533563976614036) (lf 9372080983420424912926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101141145) (lf 1062958375723958342) (lf 15101141145) (lf 15101141145)) (node (lf 139105067049149) (lf 1071941381092147226) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218043535) (lf 1026927929907249210) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026797) (lf 7896071253637961613364) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 11006148616) (lf 15504007331) (lf 15504007331)) (node (lf 141303956119745) (lf 120952453726250) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 26940786647049) (lf 756690509506084888) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362543153) (lf 3422896136) (lf 4362543153) (lf 4362543153)) (node (lf 1957999) (lf 96766418878476) (lf 1957999) (lf 1957999)) (node (lf 3178801) (lf 140750642741316) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 14764703824) (lf 1597573)) (node (lf 1342104577880973346) (lf 774706007795662878) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1859779) (lf 891789696731340812) (lf 1859779) (lf 1859779)) (node (lf 1144045712696983726) (lf 9445723834631716569100) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 3473785) (lf 11745222791) (lf 11745222791)) (node (lf 62125695672361) (lf 1026926278626541632) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785941) (lf 103366105989162) (lf 121510330785941) (lf 121510330785941)) (node (lf 991351) (lf 8117459186528457113620) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 900827139132686376) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 1144037461929738280) (lf 2023615) (lf 2023615)) (node (lf 191323345494100) (lf 140749501890640) (lf 191323345494100) (lf 191323345494100)) (node (lf 115457138711701987074490430) (lf 96768029491236) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 55528088969251) (lf 1035937878545055816) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399599773) (lf 1008923977160769600) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099004218327990436) (lf 108857020432392) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293449) (lf 108863462883376) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 8781650099156684619868) (lf 4630585349)) (node (lf 59927477755949) (lf 1035920283741765672) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575462789314) (lf 9530433550) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141303419363505) (lf 9529802766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 123159664885846) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038389123694614) (lf 882808893070671932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284664) (lf 8707863083279293595668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 1080971124496269356) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526453) (lf 8855301941074556616748) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 16577822828) (lf 1826911) (lf 1826911)) (node (lf 70927023841393) (lf 1153011673150914596) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125906229469349) (lf 1117010368419266646) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 9371909869724328706120) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906726115) (lf 15838576648) (lf 15906726115) (lf 15906726115)) (node (lf 3162395) (lf 108864268189756) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1543577607) (lf 3277149) (lf 1543577607) (lf 1543577607)) (node (lf 846773498580074636) (lf 1116987276057837612) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128657491771530) (lf 16577101844) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056439) (lf 9445624756539425865742) (lf 2056439) (lf 2056439))) (node (node (lf 99516339658901) (lf 94568470110252) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (node (lf 15101255881) (lf 1071964475467087940) (lf 15101255881) (lf 15101255881)) (node (lf 68727732019293) (lf 8781532969282489057306) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4228112411) (lf 878307492533633076) (lf 4228112411) (lf 4228112411)) (node (lf 67623924883483) (lf 9298239971626505338924) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101321437) (lf 882786895388639240) (lf 15101321437) (lf 15101321437)) (node (lf 141304358969537) (lf 1062952873400696874) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745435815) (lf 1135032463510175844) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 1144052858850623612) (lf 12819325103) (lf 12819325103)) (node (lf 139104127639781) (lf 90169349013516) (lf 139104127639781) (lf 139104127639781)) (node (lf 3408169) (lf 999906875724660804) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1155211) (lf 3260781) (lf 1155211) (lf 1155211)) (node (lf 131403519221927) (lf 123157383184436) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 16577151002) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 8707601874500905631764) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 136352529350776) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 7379472340983537303592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008923978503880856) (lf 120958292295760) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224653533) (lf 122056126218266) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459926) (lf 1144021520219095098) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860077) (lf 9371810779537410097204) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162520133) (lf 122052099260424) (lf 59930162520133) (lf 59930162520133)) (node (lf 9482770506747171569856) (lf 130849266335786) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10920724715757726105608) (lf 900805697582202904) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115691421873) (lf 107764152565768) (lf 106115691421873) (lf 106115691421873)) (node (lf 7584210991) (lf 8781496932788888633356) (lf 7584210991) (lf 7584210991)) (node (lf 3375413) (lf 13288210502) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 14898937936) (lf 1597575)) (node (lf 26941055131661) (lf 123155906789406) (lf 26941055131661) (lf 26941055131661)) (node (lf 1459221259681832964) (lf 135799081926668) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129856946225) (lf 130851279847436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11812323468) (lf 3219847) (lf 11812323468) (lf 11812323468)) (node (lf 11216124826914795126824) (lf 1144019868938387520) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416773) (lf 5369126954) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 8781541973183208931348) (lf 2040055) (lf 2040055))) (node (node (lf 155035032051730) (lf 1035935127954047016) (lf 155035032051730) (lf 155035032051730)) (node (lf 9076653869361316282518) (lf 6862999537914772619308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 191323345494100) (lf 14764925020) (lf 191323345494100) (lf 191323345494100)) (node (lf 141304358887647) (lf 8707709969688055742500) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894341157) (lf 1144024269602144328) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 1080987068757049408) (lf 106115557138589) (lf 106115557138589)) (node (lf 13208400242012121219142) (lf 1062958370958917640) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244301) (lf 1062946276331094064) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 140752253354076) (lf 2483200005)) (node (lf 59926403915789) (lf 1144006674798854184) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 98416223141908) (lf 1646665) (lf 1646665)) (node (lf 1153054011731837104) (lf 7305757407988951777294) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 878297595049787416) (lf 1220629) (lf 1220629)) (node (lf 16174686377) (lf 138553498763388) (lf 16174686377) (lf 16174686377)) (node (lf 14967038151) (lf 12617932860) (lf 14967038151) (lf 14967038151)) (node (lf 8523833403) (lf 8781713109969049321492) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386137229) (lf 878300895061114926) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526441) (lf 8412616112101741101100) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 17180917811) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023743041) (lf 8707863092075386617892) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6641602578041397330052) (lf 126458871177318) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 1144037464077221960) (lf 4362592287) (lf 4362592287)) (node (lf 1126030764565946594) (lf 78074720927756) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293467) (lf 12617121852) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11208351879) (lf 3211615) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 900815593455288366) (lf 1433647) (lf 1433647)) (node (lf 663567) (lf 792718200235491354) (lf 663567) (lf 663567)) (node (lf 2056403) (lf 1062927584633421838) (lf 2056403) (lf 2056403))) (node (node (lf 117110136348821) (lf 102265051504698) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568007182266614972436) (lf 9371720695450234617886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430052505) (lf 990900775847247923) (lf 14430052505) (lf 14430052505)) (node (lf 70926889361469) (lf 108861986488346) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6375596047) (lf 1026927929504596020) (lf 6375596047) (lf 6375596047)) (node (lf 138001394393243) (lf 9372080991117006307372) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668572) (lf 9932275720) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751857) (lf 13153894442) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 9372081032898448162936) (lf 17114325167) (lf 17114325167)) (node (lf 132507057823917) (lf 891789696731267084) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244331) (lf 1153029265336959044) (lf 3244331) (lf 3244331)))) (node (node (node (lf 17985282052) (lf 3408241) (lf 17985282052) (lf 17985282052)) (node (lf 131403384938639) (lf 864793393506025530) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 98417296883748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 1153002877057581076) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 417815) (lf 1008905283852206120) (lf 417815) (lf 417815)) (node (lf 1117015867118911640) (lf 655411) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139104664527037) (lf 140747824168986) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 158333969612824) (lf 123158188351552) (lf 158333969612824) (lf 158333969612824)) (node (lf 68723570810925) (lf 9150611980239078457396) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328208785445) (lf 11811553288) (lf 64328208785445) (lf 64328208785445)) (node (lf 3162371) (lf 1153042459476590634) (lf 3162371) (lf 3162371))) (node (node (lf 828759099802173604) (lf 8855193843688383250456) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197728441) (lf 12013142024) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507192090799) (lf 8707745985290935238668) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506485) (lf 120959567364166) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p31871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d243878ae90a363932574c50122ed1d2e8c2917f0b9a21dc43e88570e660a243a58d8308160fac574851b1b312ba622d8d9b1423155c8c6474b9f6e0a24399840b22fe1734439889f1072461403b88bb0fe2116c1f582a3054207cc12f809b001e007c897870915d211b43a58ba300d6284427384db172644845cd512f9072116c236843f088e46342ab912f1f99463659a918b81162a528c4c07b016642c28c3c03120cd461614480a8a2ff117c7298fb907d6461403c845b200a1ccc144840b23022604800850122fd46167dc83eb08b640148c085572001460e059850d0255460628d885910ae214c430887d113e1fd441e87c5054611b46cf806b030945fe2a88b9f22fb17f431f517b806202028bcc46d0546456c41f51778aae15428bac6a50d4215528b9c6a50d4215328b8c30f0cca16b28b7c07f0f361e7444e889f0f6e1e4408d800700e145b624d86b309f145ae0188070a25b454c056912c8f7b21f43de51698c6e184a37ac6e90dea19a28b3c2830c2d419e8338080a2cb12840715163a29e21628b0c2d505a600b2833d0670b99457e0f781a0a2bb116c7f2515b90c21fd28acc85b0a31449e01e9126a2af0084009808ea2ab01342538424a2a700e403f515183a21682042c039010a419c2e5514f90c221e28a6c4510a9d17f62fe8456a1971a841ed90ca8e5b1a84396514b868e081a8a4c6bb0d321cdc2fa8712a28f0b3c06b833b05e527260c49064938b27244e25145905220e28a1c7a5103e210287ec0810f3e01c43c9c88d0f2522b687e88aca283227c4394f0583323c1289fc07b00f20f4c0808172a27b0f543ad840ca277136c2aa435b85920d6a89cc309060a05ca89bc8af115944d618a840ca26702b408d513191560202414c89f105144be24c8424a25b046c895d0690f35449e893807ea25312742975127883a22ae3d2881f1061208e41188251155449644a87faa247031416e480f915e203a357c6970d5d448607990f0a23f0ce4103511d857e029288dc1db0b5d1e263c487f905b9446607984710965445e31686290c4640b2863c69f218d445610083130819444e25f854ea2230d1408a510f891e19a2869c33f21a5443634f8347218d442e1ef8610938327144bf8747138144261898305040d27364e689c48d6f1a7c1a386b6a1f71a7c35b50f18d2e19c425886ad109343f4424506f83ea0c0483787d4939b43c44e6480187b643ea3c5c78b10010b7616382dca20f14542af51058d421b043944843914a210a881c39f22030b0420550ff859e0e8419b868d05e5433e35190cea1fb22bc44750eb86661a5c87547d991061f6287dc07b05a21b341b450f98c6a028a87bc8211127225444950f585821032879c6890e0d0bde16782f6a1e31cf44bf50ef80f60d861688360a1db1b0438250eb83f21ab4874c7d91106225a873c2cf066e0bca872c3330d2e0b1c33981990d5a0b6c871d0cd112127264e4874312fd05e61f0817282eb05d418a8178a1c30ae432150df830243763ce90db913e1f1286cc68d0e0d435e34686c10e0d43563c58822a1a70f5420647b5912a1ed21b0c3cf06c121be441886ea1a31a7c34190cf060e1ada442c69f0d0e0cf435b478d8f1a221432547b3a1761eca867c5670b5d433645287f8a1971b3439648038f1a200c180486b915e21aa864c06b1abd431e34086b69103220c44046618cc20c7a862c07900ee0282861c69105e93d462208bf89be30b4435086cd0cd10bc616782f085eb0b3c17a4ddb9be23d4411f8dda9be308941138df09e330f0c10586bd06b30b241ac4dcb9e32372c1168f04a18301e485fc077014942f611685cca17722bc42450b98d821caa85bc41d2166032285ac18d03cd42ce41687af90fa1eba858c50702551c3616883630cae0c7a177c2cf05dd1c26386864f0e1142be16886c706cd42b6344870b215719742c94bdb85a20d822cdc68b0e15165635181df0ade16b2207c5950ca2166a205c40f060a102a5eccba517a21d1c5ea4ba997522f6439c8bdaa1531a3c2c850a7868a081a852c40307f60c7a851c4bf087121d643a882b911a20aa203c313080d12d634e84b4a1430124213509f84e24276180909b8fd62254403443b882610ea38bc69907961c5c13888b50fdb220c3f6509985aa03ec82f420983b616c2101c203060e082284bc1e30ace16b284ac89d0fb5424e04087838f3e1e0c415841ea1230cdc204508f8f42423643e8856a11715f420f50898afa010c20f47e38b6a1f8c0158015032616bc2c6860f08561794365868b08ea19a23f1c1df03ba18423c3c7870fc5421e2da8456a10b010c20f81a7210720bc3e8c8610fa1420628486688fbb227c3ee507f8a1a115a832c03b20ca020283ec04303de110c02d8070a0f7099c10850798682103283bc8a5110d20ce44e8832a0eb1f3444f8790a0e7187c2e5507186021fdc837c8af100541b60858180a0d71f6c44e879a8f4f22743d35069913a1eda833c87910c21e8a832c1a320c71e7c3e7c88d0f9d41861dd82c904160dbc1ac44b188e212c282fc6a303b60c7a0dcc3db0d9a0d920d5c1ab037200b282ec6a10c1a416e0f185b2a0b3076c2d650578ac6160282ac08b029d414e19182c7033e0de416d4bcb8d361a745e54b6387760ef45b145a18ac61682354c6970d51283e191832d141d) (ReplayFast.packedGroup 6 0x2cdc0458a9890f308dc67a85cd10f221843d1835108ca11647048dc5010636f2704c46108b2020c7044dc586a208dc67a85cd10f221843d191a510e222743db845915d205440b580831b8a04741a98de0a34b118c22c80831c1d33d61a8846308ca118422c86d5230a469472d8e610a0233d28d2d1850daa0d448ce9006a347118480f519d88c611641448501173614c4296814102763aac77780ad0902118c22c8dad216f404c24c8fdca02701040858443216d401e2308459203d2e6e5cd816b15d13fd61a98f729e4f1c7c7934fb386a63dda7d8c87d0f293db67dd88389e4f1de43b98343080a05c4140855108a2184a772c25f05412e6e03c8ae902e22e6a1a8c3511f6d1eae3c88075913e1eaa039c075000201ca771c31508093a7e2088e9f0a593b761f0872c9d431e8489781849d3f129424a8da09caf1de43b98343080933ce06687ad911a1eb2426c7b70f8f227441345ff912a21321b1c2d106c50d461a886d5230a17fc7fc91ab046e1b747fe87c70daa33ca729c10b2266392e0bf8da38f6e22743e14cf39ca63fd476c815923521f1444f87b91f651f1e7fe85010ab214b4298813b0f8e15642808e4b08d63fec574871f19e615323e3cffd0ab2140429883e90a5a12043e3813b1db2050474a80ad1b2e042c01980c90f5a22343f9919c8f8f3ff42ac85010a6204ec7fd8ae902a205c43e345ff86a217fc80486e11ffd1eee38f91208bff461445d845b06a21b542ff90050dba401c3dd81511cae0fa422d8da322661edc44e87c302fe042c6cd47bb88b61b7480386d50f76395e76e8e538276141c6f9c55d0a611eee22d845f1c9e1b7480386d50f76368e74c81410aba469a6ccc8410f97207c3e547bb9b360fa403b80ad021600cc3dd888d0f5a031c16b837505b2047c79387b7008e227443887ef0b960a84151857504be07a48d281c48f771eec6f945ffa30a117422f83510daa14042ff8e531caa1b7472b855919eb2ba438f85310a5a153409d8cf3820205cc1e991a28bff11748c283510daa17fc0a8817102d61f1c36e8ee123521f1444f87b91f611f1e280807705121f1c5cd840b19e633d477283e91b323a840a0853311c612a424b8da19422115a6ccd1330f6e22743e1817f0216368a5cdc5010ab21c7c296854d0d4a11cc269849b0eee10141818a1108ae105c3348bdb0da528462de85bb0cd11f1e28090131dc615641f4853102823a7c89987b7113a1f0c0bf810b1b4117fe1a886d5230a22ec2ff82890e66102c1f58a108bff140414487c715d2102c1f48077173604ec09588e31532006c22b85ff01352e6e67980771dca2e6c04d801f08ae16f47b6836706a62ca40458a7e9737097c1508f6d0fe21f746cc47c788ba116c5cd8501202615641f485310a5a050409d84811d3e3b8c08580ad006603243d6888d0f8e06128d5cff90dc23fca8d4c3e903051f866cc83530fc21ef408e51a7893a14d26f9c0ad1be6047a8d2c01d0135468e2698776a34307b4038519f85ca0c7a8cec2a104ce3d921a8c3511f6d466e0858033015a031a876c50115d243b42a85199820e038a8cbc7270aa1465638f86129ecf1b1c1b147a588ae1d2e20b866886a31d2c3d283511ece392c1328f649ecf0fa415087f1113e21cc7b3519386a60e0a8c8c3531b32463e1c187db113a20627dac2e501cd3ec68c7811c8f4b0d447d883510f4a05441f491911ff21734439889f0f8a060a3d2c3e906a21e948c88d9700f23fe42e6887310ee3ed444f887d1db21fc440d82a105460e1c1c1825f03d207bc16b834d01363c9400d800f003a04a404581be8f4b0d443d28fb09f673ecc08e5191846e3fe28c7c3531ed53ef624080e69f6b21dc43e881b07063ece1a98f648f4b0d4470087a506a2020c3d1886110f23d9e2e68ff89c7f21f440d47a5846e08d47024749903e1e921a8c45f11761d241a88e531c7e17341f48873113e1f14767c15103053a1624c852e9be70d4c7b343518e92054445d845b06a23ed47dc816b1d9e360c2e6887710fa215c439889f0f8a21c444e87b7230e37cc22d8fb5023602b4742851b1f6646047de918d87e6060a8c0c50102821564894435186a21fee22d900286a31fec1a8512f90fa1f221a8c8bb0e9205440b58d6706a244ba3dac7db113a1fba1a8c3e908ba117c438887310ee227444f887d0f6e1f143f8881b023a046c0bf82a105460e1c1a88353015a02bc0e7832504e6043c3da87eaa25f17346cf4fbb913e214a3fdc74908be117445d87fb0b9a40223fdc16b02a221cc43b889f10fa1f143f8881b07d20a8415181cf03e607bc0bf8383070e042c08482c90786191444a87eb04e60d4c76f4645900e1fec180864505bd1d2622f8e5108ba22ec3a4845b225e3ed47de8fb91f761734574887722ee3eca897c45b200644bc45d83e92302173443b887d10ae146c7ff518191764604800517f90ee45de846851aa25f0fa422e88bb0e9201e41448501225e404c808840b0b9a21cc44f87f10542097c04d801b003e115c2de91771eda33cc39385fd06c62e0c09883531dc944be5c9871f201544862ad85509b330d4c1094b9b9b3636846d18ae98a021c7c5744b938a022ba62ac855091771d2c7dc82211ea51d2e11b821d1ed51d268bf85cd08be1d2c71f83eb08be116c727887710fa215c439889f1176)) (q (ReplayFast.packedGroup 6 0x102c3848b3b0152022c54e4b9b8dbe1b8481748bba03218a480e46518ab619423dcc89f0f711f267d887c88ca322ec38f864504e618641448f270ca205c404c86130c2a16ec2de86a30e161a045cd877a8ca309cc32288bb05121864793871f0aa2154c228850b0d4a184c307870b04fe19442d74cfb804e039a635c33f0809300644986a89177404c45d4b93830a214e86d8852917719141398619201e1c7c45d8b9323560fa4635912102a205ac6004c6b88a214343098ed904be46447b24b9384e6403c45d86450c320a24315900107d2156c38f8f270daa146c42c885310c2227c40e87c50706060c0a885511ed614341a98ee08c8b09cc8c286450512102c808855708b2118c5c9887307d214047d986d518d605440b5887319f618a46834cfb9de233ec6844c6b8a0243b43458c6b0a5d3ece2988c6b81162cd25c9d117206119168c2850104e61864144855917261c7c5748f27213615340a8816b0daa1bcc35291811f661164439864518d612e4508464587d2342432283531ca639e27d9c273117630043158ee11b3e3a741f48e5297274614139900f08b2118c816823708b2118c1f48dad216e1b545c9815102d63bbc7d98d08972715645c98753166a15648c550b788c611642ac85010a5a14c4240814102763aac77780ad216d341e6838eec98033b647b283e9180140468948ff90c5a4042894c6290c563ff284dc71f15d2409604c8612a02711642319028a01f404c7fc845d201d404e30f862b1ff5401e3c8879d913e1e72772c1b504053b8e20a84569d9f104402784269c130fcc7e54daf80f6460a0dcc2d1037121f602084890a3a107442bc85710fa20b26d5c6cb0e59342e37085cc99eb00c48b747db9d7212247f547c78f8e1f6a636c7210502184a618c3411dc604521b2c2d107b20d92617c6b5022613e2600c3531a112e6e20283070b5d221e16883648f6f1edc064889d0f5121e61f482a090ef1b8481e4873846e33d240dc4730cd10d462ab912884e70d4422c82731f7d1fe6443864a84e70d442308459203e0d44139860b88b2409a139d1850c160d442328459046e0fa4618815104e6396437085cd10e621dc44f887d0f8a206c42b83870706147416b84810ff221c471180c502fd21c60228133016603a23fcc46508b230ba139cc3102d605441f4823708b2342c2e6887110e621dc44e889f10fa1edc3e287f11036215c1c18b9b04e61472322cd6906a635d2139c3e9070e19fc1c1846308ca116415082a302fe03141398c0110f235a2139c3250786073c163810903de0b7c32287f9112a22943f5880504e60c041a98c6c986308dc23284591862396468bc6e122fe1732618c3e9046e01dc618850d1a2e17344398877113e21f43f8881b05420e0c12f834d0136006c0984c3187d208dc22c8c311a2f1164685c6e1202d30c62e6887710fa206c618838299f73bc41a98f7898633dcc1a98eea97373b9c1a98f6e8feb00740e1460b86a211942308459230a1fd430590252042396c36e83eb046e17344398877113e21f43e287f110363b3c5cd460b8aae182a617ccfb1c511fd62ae860b86a2119422c82890fea102c8c2860b1cbe398c11b83e90dba173443b887d1036118422c84651cb614042318e61185e30c403b8383069a345c6858e289a2f11642328cfb86a638ca305d1850512102c23084590c16409481086dd07d608dc2e6887110e621dc44e889f10fa1edc3f8881b17360544230846308b2408c1c1838705ae33ec2838ee92266046c75280ab008a05040748523153933ee1a68cfd19f601dc7b883531dd2342e09d8a9d11c604bc297845701761a2c5084b9b87060e1c16b919c8c174614144840b08b22e6c1f4860b19eb08747ba460b88b2118c81685010c1605440b58eed19ea1b54683cd071a130e0c08e90691031341e1a98f7499eb1164231902d1a1a342403b85310a5a3a7c0a084811fb63aa405690131b55182e03b855119ea1814305898708ad2e6e28091850512102c11b83e917361734438887310ee227444f887d0f6e1f143f8881b1a0e05440b5845907d201dc1448dc50c7e46940a08a9d11c614bc22b868b0b7a1c12683c2891dca33d62a880770136007c8be8dc4973701dc23184590daa1b74298852d1a3240c468b81410276120474f8ead1de23f7c05690131b5d21e60e7846308ca0e0c1c382c9064a0f0c08d8353015e33d23fac35108c611942308459051221e468390211a16397c8168ae907d205440b58eed0fea38348c08b9b1d521b5489987b7113a3dd440c821d23251fd61f4823501061e8c3cd879d10c2227444f87f50f6e1f1415082a3023604740bf81cf078602bc1a9833119eb0c0484d827290f30d44231846508c2116411b8cf50b9a21c443b889d10fa1edc40d887900ee38246188c2f1cb639842808ae907d205448c08e2322660e0c714834d027604bc298802901761bcc6d04e099c12401a8cec3e900ee369c15082a304be07a40f7809b1e5e006c007801d037e022c8588f7106a63ba2704c2370b9a21dc43e881b10e6227c3f887c510e222743db846308b246747048ae902a205ac8c091a587d20e0c0bf91a51cde042c6b451a5a2660d4c73c4e0987d20a8c6d681ef1e6a011c704815102d63bbc729811b070e05fc75580ab05ae041c0a080e09c132e4c3a787531b8b) (ReplayFast.packedGroup 6 0x4a3612f9234a5171b542f55289820e039a841d08303454a1e1e1909ea50b1e6403852838ace19a2940c50b0a12495a93fc651113549f6261843886a314040a08350a4f706ec17852518942494293cc221042149de0979203025549d6938841ca4e712248e4927190ae1462937c6db0a3d49b619486aaa4d7140425f926708ae49a62b6843ca4cf12fc2d6843ca4c7498c06452658a6214bc34586c30cd1498e003806ea4c3140425f8557087a181c2a6525f815a48b292ec6cd07b61caa890c055008247ec89091c8a4b70f6409751c9808247223e4c7c903014966288850f24af160c2c48668a0e745048395255806601548fd87910f724842929c49924a31124212524f83be15bc0c9524d8aae14b2925c79d22a51e9637591ed0f4949263448592a48f0cec17952458f62216a921c49723d9490628085570a5d48fe0b78171063d48f609b923b816604ba91cc457025e1b3c1b152378f3a2272263c4c708fd48d60a8809aa46702ac00580e905ae069a918c1b1005948be0ac912ca45b056408d522b8aba14b28e8d1d123f53ed60898fb4a453017402f831ea44f05a479352078166481c44f5225a3da115a903c12f02d2481a911c8950b0e445c5cd8411093a01e42ab84570a5a1b0c80980b5241948864448554a43f01342508424a43b368c0c0521b90061f540fc52198226044418f5217845a08548358082a42b104c843521380ca0c7a908c1552265483e05680c8a41b12e423f520b8dfa12a429952098b6a41fe03d907ea40f207c29952058a6604bc901c3d9103d480684d8668a3ff16348db51fd80aa01ba3c1c78300fd47ee085806ea3f309948c0435586aa0d5c7d851f784a6011c04751f591563d9a8f9c7af0f4147c6256848109f547be070869301c547b62dc91eb8b6e19a28f4c69105ed479e5cd86690b72115a8f2c41108ad478e25d847ea3c307a40385165809a459284dc0b508fd3b3e2c68ece81d7426c17940e581d6004c07251d58b1616148ea51df8bae115a8eec50f0cd1476e2f291d98dfa3b8e3758b9b1dc619a28ebc04b0386009c07151d5973614c429786eb221d474e1eb881ea3a3401c03f51b78b6a091c8db51cf8912449a8d6d1ad22f5436e027858d21b5473624480c8a3971bdc2f251c9891210728e3c77f2385471684a91c38f3602028e0c04f0b1a10aa398c3db0d9a1cc28dfc5670b5946f63a68706a377128421551b98b6a46de31a85e6a36b16e42db91b38922127c33451b1906246be3a4807ea35b00f422186450336107a8d5c5890bd61a2c21551a78d161c1a8c1d1832265469602280e8a3471124850519d8e3e153207fc0fb01fe00b28c8c04921b5462e34784aaa30721347b35181831208428bfc68f0b2545f636d86290b9945c625f8436a2df448420f516d88861072436c7f910d9458e030915184be026a45cc18d0059205e40b88b8a23300e40405093809a10aa809c5870b1e19a27b3c489084122be34185670b2522962408518914702b408f489f816604aa44ec03100fd225602684a708552236030809a91171544444c6cd07b60d8a441c031202521a601e909290c71a7488c48258d3645422d0c69b0b41167e34d859e896f1a7425b44af8d3a12ba258c69d09611aae34b86aa8d5b1a5c35644b38d3a12ca38ac6990e291c6634c87188e271a6438942db858e0b6a16fc2c705bd207e1688f66902f209440b4805912a20123f2c81f0fc91f4e40f87d28f83207c3e047b1903e1ec23e6c89f0f99213e431884e908b218c4224867910621a23fcc8a50ff1218645288a290bb22944334811914a20423f3c8af0fcd2076430881c8f0322343c0477f913a1dfa405c89d10b9192e445864a90132224325430190160c02403c8090601201640383008f0b2014180400d8f0a00323c0c78100191dfe3bf800ca2930f2c8a4511b8d46446a85cc6a1217142c603d90b0a12f1a8c84b42098d460822096c07b025904a603d8128825f01ec097413180f604c221ec413087910de2098436813701e404d47298d421ca2507c32f141d0da6168836886cf0b441b347318d421cc2395c6a10e5504ae03d812a88ff105423f408f80ee023a212c41108491cbe350872e817b0b5405e42f3859e0bca2d7c6a30b5d416e351905a8b671a8c2d945ab8d4616aa829c67d20a5416635190588b5b1a8c2d645b18d4616c221cc413087115ce20b857288471044211442b882210aa214c4110851109e208842683270b4c0c944cd8d4a133288bc411222d196e32d9170a2ab10448aa475f8ebe44325e5c6971795428620890a0a25316a40f3512190521e4288bc04f094a163c2154b9b8a0a2e6a876c4130892455285ac2752169436e2088499085502161168084a16f09f4308509b8096070a83bc03d047e15f48495013a2d601bc198906ea02321d42e54799903e1e62783c23f045a3c1a807c6890e0940062088499009e10927dcc6e10a35191602d916a839319140e48fbe9f67156c3bd4fb18602192c83b8804839309cc22c862b1f7107060e4801503813dae344870a9e4f059418f4b9b8a0619a2322c64504e62e6c8d18b9b1fed3bc60028ee1801201b2683d16d0cd12e6e22c845b0c56401245dd1630b9d21ce073814a8f7f1e1c3df480d911e1aa2328c301104a2032322c64504e60a24328901108b20fa443988bb1736))) (q (q (ReplayFast.packedGroup 6 0x420c20f51f983de086c02a803523f201c2a07c12d026202cc0a75285808a023a8fcc7910fba47e2936d28510610e661cc91d2902f0f1c35f8359102e1c4a871d3f321c649b2a06c0b3025122e620980651171502e260854ea81319d435e85c30dc5501e33e82dca48f1a4c06e9246a80b074c2f985a0a8070df42e486e2a80319bc9ffc3330d554ff61bf819f05b54fee19986ae9803300445350f7865619cc3a390f6801b1f4400653f98cda1aaa9fbc1cf03e94fd633c82dca7e719cc16d53f1866e4fbe34682f0a7af01ec9eb53ed87be1cba9f5c73927d31aec38a53e787ae0da2495c2a712554f9684a8212a0c7020483181a6a27f01ec03c817508a644fc3b487530a99492e9258838a7c71afc38a53378c6a4cda9f0c5750f054f7e1e98408a7bb1e8c3c38210867b0cf417953db867a1a1c178438586a602041c28e3f9c7e1e8222ac455048e17a29ecc6390df217a283ac1a120ea01b29ebc3d717b54f5638185e8a7a708b404053d18746102a9e7c14527814f3609d808ea797062483d43ef8de60fba380c7010cd14dc602b9370a793018401653c789864f162d4831ea73b08bc9ce53c1808e4f029e1c6691422105c96453c1849e023a9dfc3e5076d1e2605687b9023d0fbe373866885df0cec17743e7806a07bc2368839107e20ec3e6915b0f260a8c9ce807100e60fbc1f3800900ae016408581a103461e1433e8788a723042c9c853bd897e4dda9ddc35304294ee61a490c68feb003c3fa53b7803a165421d53b58ace16aa9d9c3bd213d4ec632e872aa75f1e1c10a47a786a6047a049c15503061f143e187b90f4e024c003811aa75b0ba40df53ab826a36ba9d4d08f01054e9e2c585850cd13f9e22e845b1fcd4e9616483c50ca14e8e03085a308754e862c5858517354e7e10f808085d7070c0e0818f05d619a29cec3e905454e6e01b844708394e6601e841ca72f11442e98532a72b41c496853938a3646be8d7885aa72307bc03950a388261124851511f8386071c0ed911ea71f44ac03f538d80c24e2e20990a2a7131be42f65387a5fa020a951c50125454a1e9438214a70b03cc258521380c6484a9c1c13b10b94e0618c8206a6ff05ac098537d88b240229bdc89b0d594de6813844120114dde280854ca6eb0124215537380b6110c037537180b2200a9b7c027002a039a67dc04b19f6071a9b6c1f526d743a43565369887e1e0a9b3ca91269e2922245c47109154d961e99358a6c70f4c0bb830908114d862098456a6bf042c0c24eb788b63ada7d8c5631f614a9e9538072a6bb018421c535b95222a4c20d8a96a6b30d04204535788363faa9aac44908454d4e21f8422a6a348d40bf534f856a102a9a6c04b01ce009c0e2534b93ea29cc0628a92a69308ec04053478e061c042c853458ce21aaa9a1c54326830f84397533f9c6239242be8e68a67b0514047533ba0264ce6027842a94872914521836d148d2c961208b24a66f091c9664b2996523e1c1208f54965308b41148fc6964b08a411d8f10963f2c7c59d8b2506da2cb258fcb1f16520dd45904b1f86e20dec58f53359a0a11046765333899a112c27a5331806e45bc997c447006e01ba996c03d01014cae6068447199d469616782d523494ca637d8534a64f49fc35553258afa37f23dec7bd10794c8e31992cca6431f440d0531f83de357a3c1c03d0f054c7607e802ca637168c21e53198f7a1e8404053178d461a8430b53159bae15f470e4a7794ee2a141ba8abea627357c74784471d4d49b6339926ca623203c450530f807a44c6898841ca61b1144985c6a30d42183a984c06308754c1e02580e0a60b3b343158eeaa52b012c07280e3059e4a52981c4cd086613fa04fc4132146018404f51698e3e45a2980c55b1e8d4bfe8a992fda11e146297dc6db0a354bde2ad92f6a5f3134c21c52f7897e467297ac8a3019a0dd428e52f390ae1472978c2e301c14bbe3ce883908d94bb601e807e8f53042c05680c90f5241a490852eb801e006c283813b025e42c4047853107b20e6440f52e9910a06fa973c60303c616b2972c06b21d54b8e0eb8200a5c3143409641dd805a45840ee831e8d871b0c3628456a4a3013492843cb87961c4a96fc00f003a071a96ec26704254b6e2238868a5b319cc35652d78d7e0d6a96ac39f08114b4e35d8712a5a319dc196837b22451d3e3a783df0c0a42e2967c6010e5d17f62fe872a86cb04841b252cd8b6a17a2965c6c10e594b262808456a58f18d430852c5848a023a951c55d25454b0e8a6854d07c21caa436c86d10494b06192819d05b607d43fec7d90ff9496e92d889e8faf07d43eb8580a57f481409552bd8a02153a95dc4510bcd2176283852e8faf21743eb52b988a214ba95bc5c5083d43de35590f707e94ad62ac919ca56701140a0808ea3f700cc8fd52b1891e126c8f652af8a1a4ab6099889ea557141c09751eb8bda179c36191eaa38f08940c491c6a5531e043cf487b8b7216dc25284950cd11f4e3e9887aa54f1e6442049c9844a2722952c05b23a300c48e852a38dee14b2950c81f02614a7e0c481a2a53b3efc22c8fb6a537456c151508b8ab214c26d0c4131b411f1e02187c721154a66286817aa52f16d43094daf82d636ba93dc69124f54a56058831ea527107c41788310fa21e640d19291801201c2947c15102fd) (ReplayFast.packedGroup 6 0xb341648c9f14f6047c62e4a7b807a0b2c16680810f361dfc0298507027a44642988481261e10fc2208c9b099e10e21c0cbe107022dac5f78c9487032f8468d912b18e601a4128821919fe0e0401e808105961e8c3c387d105922fcc61e820e87030e049d58a7a987b0b2c1638291034232325f9ccf3187a04d46d7838097c301a410c803d01021e8c3c38c5f17c2092c5f9943718a1317e03e80a9188601a410c803d01021e8c16582cd0f361dfc029878718a2319462f91c498cb05ac153809a98bf116ca1b8ca498a300f404087a30f0e0b2416582151929310e034824b1965302e3d1881d284e32f2603c0b3026a012c17480e897fb14448ee4bf3a25631725f7d2ed1c7e509a5f5c15123512f9620e8be3a28a11b25f0d12b18bd2dae16482cb007a087ca1c939e80d301a45b34b6988a217aa5b3c07d015129ee67992ed0f3a4aa441c805308b2116c2368c4318a21fae21f938a8ba3450c9cf438185920b2c97687a30f0e116c652821f04290b1697681a5a2ee1e82034d44f00d218d40d28d3908ba471210bc017005606fa0d2c0690c6a0afc15882c10fd617442ee8be31a720b146398217076604d495483810349085e1628c7306ba085a162d43114f5085e10b8079012a29ec6398165096e049c17081b108ae0b140f3841327692d8617081c092ab02cc09847eb97c607041748d392552014c53d809b070331cc0b5803d00fe1e7c3d6845d070250ac62442fda49611b217cc69105e10816327865d0b2d01a60348ca9007a01fc3d18787040a085e4468ce8840b0b24165825f042d0696029809a80d308146348099040a025453d8151034a0be42ba8c7302d205ac0b282fd05860f940344649891e14ca034c03d00fe4aa43c187a1225e0e04034817e87032fac5fe42c5858a2f9418f42fd858a07f40fd905905f60c7c21e8be085f302640d285ed190e17b437c87030132081404a8a7b034a07f40fd82bb221a0be41f082fc85f30b1417c82fb0bce10f42db85ac85fb05a40b88c7b18fa31bc2af871117b10bee3528101063d0be60a882c518ca2f84793420584fa19242da827d0c2606940a8820505f20b0c1f282fb0aea0b24163803d00fe4aa43c187a30f422074897817f00d22fcc5f7822907010bee2f681c10ea634ba17cc5b504fa184c1f08095288e01e416282c9058e07f482f909902ca2f6c8db81b712aa06aa102c5b504fa184c1f0930b288e069417c82c307fa081417f933685f316d413e861307c202540a8930b288e069403c82c503fa417c84c820502ca0bfc63285ed082606aa0d2cbe3180e19240d285b5180e184ca2385ef0512302c17c82fd05f60b24163841907c2179c2b385970c9e1a24341869106c62dac5b08b6916da4fe413887ed112d069660381a50c9350c404d41a58b6a301c309930b288e0f840d282c307fa081417f92cc840b0544162816b02de4f1463241a58b6a301c30983e1288e0aec0ed820506120ce40d2817705fe12de1d88121076d0bfe37c92ca834b0a2460585ef05f60bf460385b5288e076c69f82710fd617fc102833902a2184c32482ff05920b1c29b816b0a9606946328b67085a12da69fc20506720b2416381a516c1301e13e8be39a7200f403f87a30f0e11746034be197c611645f04d2f81320b0c687c33727bd31a60a882cd059200f48e2807f0f3641a408c845d18d1321e0e083a1058531a66878c7b02d6116c6974c65859a0b2401e807f0f3641a408c8c6908b23192603cc87193e0894a1f4beb88b6301a53dc2cd059200f403f879b20d248d408c41a583d20aec1028339068e29ec2ba81a494f70b1c2f686f90736514453d8a730e8e34fa0d2c1a5190e2faca2ac4470f05069616582c7007a06943e887a300fd514e3bf878ea8a30e6c1ca8a78a38b00f47df91c5193d33a667f845919d1513e6058c32a89b1b542f651c5a86e08a48e2544b85d20702841c04321050e161148384a38f00ec8e351838082460aa01c675280543de14d90f6a663111c998542b806650aa8afc03522bd438e19490e2a7fb19d49fe53f98e824fe2a24c66f0d591ea601987a89e0f090478352d5866e4b52a23c27d258d3d9e0208f66a7e70ca49f953eb87824faa9f1c3c727c54b6619492d8a5af0f1c96b520d8a124832808d011083d51160b883df01354fc61d093f0a887012421254418d061adaa1fc2c905960852075c0eb038150f62839360a8770204a1cd06b042950de16482cb04520852a1ac337081950ce38191189817302c02a92a8a5e3044c9785427846a509aa18c053255144ae976912b285f0b34164811ea5530b34165803d25524bb2885d10b0c1d41662b3905899e700f416682c722a6122467953ad80964eb28fac03d23ea454a679ccf30f3d50b6024808ea8570b3416394298216031a8c4c1372311457e16582c722bd509e16482c707d20e02997c05b265d5096381911902ee4936280924ca233141c09e8532915722ac88c54239126204aa10c0d3005914862908456a33f22e48cf541f88ae1d2e20a874aa40b05040598507240a4ab28a6c4130a02155c25f8457229a1534296926102e242e2a0ec2530bd5456622387b1806e122408591590f321ec4931541b826636baa0cc06d034700240d1541780c2428aa0ac6110c2a0f842de94138a861cb28ddc04d2375504608589eea107)) (q (ReplayFast.packedGroup 6 0x467e315919e90cb21ac4325289830202ac94447c78f8e4712a18c57d210550ae1e983a30809506638f85590ef54cd61bd90e2a6270b3c16981c49f7b15f478b4fb38e3e3eca131c0ab1f79098613082630f094ade50886128003002400092b704214c1e09a812ea60b1c3c3ba4879846e21e28e6c159235147161139180a33f010c2be82332021187630e8fa8a2c7189c7d551438c4a413284cc21d23892e9e2a5877697230a845a1c15122c52d0601381be963b05c458dc28111192806209807902d602cc500888c952701e409b9189016603a4505c16502d2467a12dc25b19524cd212dca0b1a02282c12d8b1c852308cc8a78291284d282601b810b015a4732500c02d04be061c93c425b9416096c41787d11f3a409c5008f311b52010c0f7857d04664a7c7b94a0194163e7461e901f228610fc030843b0b46282c20c94191ee6065412d882d211a209c834882f229e08845008629205628242e786d516364264549808b1f7e42a47dc8b910aba405a58dc047187a407c20c8b1b1f7e4f3c80b8b4f26264c1409f82e91dd60ed40ac834d023928265059419087e018421d8f731b52168c21c84bb008e30f480f857515262c6c5048fbe9403282c20c9419087e018421d8f7304b620bc8a782210b52011c61e901f104e41a48ad94270b9a15d420d86d514023bac92f93131526447c58d8b41004e06a47df90a7027e4c1a549d419087e018421d8195141610e403c8a929683011c58d81c105d23efa500cda9087e018421d8f73044216a40ca84391682280414f82a304be0f941f4888d1f7e489c5d38b429683135426d9383202e345ca158b40940336a4035843f00c210ec2d181951402097c97382a1141a0fa4a15d0991f7d28066d4806b03d210fc030843b008e065421c8079111a2804549c08b21322a4aa13c2210b950a463c387d1253e0a448c054199c16282e22384411416367212dc25b1a02106499553c58fa6173a429c18510a6147a9cfd3cf03914e5e2868557279e222c5a6535b8f2650629a5c24f05d204fc1da532785d20ec2982c1332781481624e93cf24094b7600d813b012a42c2956c133008e47bc98380e305ca124c91386690a224ab2500c9fb1402070c0e0828f031a281419b9226a5530a040b8809aa4ff155c28081450a5d492e12793aca47b02dc0985235827648c628385328f6f042c92f80ad0f6d478610e835325ba1efc5f751c587d20d4c15093e50fdd44ae40887849ca702cc09980e298d302cc09a9306969f122428c4b4d82762d1e283812c968b15748954b4385c212da4aac50d12a9096e12d8a34966705444464a35946a2c767fb84431b5128d622384411b39096e12d8a0b1c1606541018419081e3dcc8138f9d1b52089c2be81ef15f6022c51a4a0b80c22d3212dc25b087e018421d843901522d3461e901f1e623dcc813804716363efc8a184bb0b46282a58dcf9d044236a420c83e91636405c3708fb910b2216c8a7881d0f960e0c8d48185069a0d4c0a8810b26262c7498285cc963b04cca064b1b9b521064959808f262604ec77581591ca5282e6d48f9d204e088401b8419279e405c50484211ece120498982e9027e039426d8a4e94133e74813822119fe340c20d857b14122d0c31485c320561bd45a884cf168d282632186030e6628245a08b1d09aa134c130826314162d3c0868109264d282639984d909b6133c3b88b4514122c6c599832f0d560424130826324fd2d3621f844718d12d0e5a684cf168540de1f982a284b710fc030825b006e40da8a2cfb910a646a212dc25b228a111c8bbc45d1b71451661e901f2287119c814425b84b642665d380a9049e35ba5d3c4470152093c798425b887e018421d85a30872106403c825b04b2022c84c84471f3a3efc81383e9152615d42c890a9037610843448b9109b6039498984892696405c2ae840a972314d480b86e1157d2a4e25d8fbf1f3a0fa481385a3082610fc54986430bf64d845c884cf0ee24d6a5c8ca97202e1b8454a8767157d2a5e89586f317352a4e7df8f9d07d2409c549841b15722e442ae90170dc22a5c3b48ac497233efc7ce83e9081640ac3148ba695273efc7ce83e9204e450c2678b910aba405c3708a930ed22ad25c8cfbf1f3a0fa4205902b0c522e428a1d0271f7e450c80b86e115622afc361859aa2873efc7ce83e922561b0c334868b0de6102c5c7512b8a6214d424d8b9aa133018421f90379b5231a622d8c689e4f141c91e4e7587da060a0dec1bd246138fe16782d3038d34fe0fe82e5038134e602991e10fe934be5b5812f017647b2679c22904763c2a674c14f12aa053265ec16b0136006c0984cb388a217a2654c6a30d4a018421e4ca58bda4e5c2f54c9f807a0d4ca1d4c9ba39221348994c9588ba116c81b4c879e72122473a4c7d88b2116c6cd4c7b84961c0c2f648ab91564722639c5430a9613e2088c05d02de13040588111020931be12593d498d34e2c6da4c5f8bca11442964c5d8c7209f42da919498a308947b94c4385d233ec0e0810703d201ca61ec43f1b52110c9c68ff698170afc0e04bf3821647ec00380c696c307f45b04bef82b204725f0c2cf05a20ed25b5c2d505a204ba53dc45d1d750e0607d80f7260d01a6a27838117c201a410c803d181602021c0cc4307021c0c0348b6b043200f4040879b20d2) (q (ReplayFast.packedGroup 6 0xb5c316842d1d72450c82780e517d604fc7e343e78f9a3e1c10d915f1a6a0f9a242c83b0f2621dc83e90088187030c315846d03e6030c002919f1e1e20e4414939b090245048cf862b0b9a1b54926845b1e7909862808061082601e425f8557229a49ac9bb92bd0a5a0c64183874d022a31ca061c1f3000a030c130845b08ba018403c90411ac24132130c26108b636147c1426182161f843c888292736120422d8a0b1f05096694881a0818701e422e845b0186018412c90411ac20d4475f425984c24e6c240825884c3042c418879909090966085806108b6117401b807904c201cc3c887cd04b215ec0c4821b03420b647e3457b9e92358479f425988b649fc82040c388b6030c43c88310f3215ec24e825890f34e6c2408d2284b309642808f3f20fa4012061c45b006e042c3f087910f1e1f34414939b10f207242408e7d0312086c0d080c30efe016c93f90049cfb49fc79f4d2388b611648028a0ba4fe072243cc1ef10ef116479542598fc2041c085857b25660504a238259075203923f0d32f00e607bc795457b9cee41f474e448580e609860f78f4283e700143f0862b10f2282c236845d006e20e4414841f0aea4e6c24081f304c212148a0862b1efa342c7ac4485a86e39f2130d1591ef907ce315846d08ba18ac01b8221202215d441c8829273612040f98a7b286e45042e688771f9107ce41c8829273618ac8a085cd10761e4c3ee8037044240442bb857b22b2042c8fd848500e6002402b81f324f2085483d82c90d7a348c3fc826094171f843158a0b08d9347e0c78572941721e43f08005279e282c671c45d1f11337e03981e903820b5c5f94a0b8c5620e48a085cd0daa20a49cd848110821f2c41d87930fba07245058a7b02820d4429a845d08b615747e286dd2095282e08591fb00e6002493c825f051e4a3c44648798fc20014315846d1d8e18ac41c914119be21e47aa8d0b1ef521e601b88391052107c2ba939b090221043e5883f22b64504763862b008e01e411085cd0392104c030916119c6347c43c845b0dc23f0a43cc047082601e403091610c563f048198eaf10f2473412f8ef3111a02cc50588709a3f018436a84bf163a10f498d85a91a3e45f43708fcb1d0e156c8ce81110a12142c18f866905ca1ad434a4d1f9f823abc36e8111207e0c7c617c55b185d337e023824f19be3dec01b88391052107c2ba883b0f264e6c2408c4322b239ea66fc83b0f2600dc41c8829083e15d49cd84811886337c6718d1b88b63ad2671c62b107245042e68221006e20a420f8577273619ec41d87930fba456408591fb090a347c68d80730012015c9a84cdf8c5620e48a085cd0daa088401b8829083e15d471f883b0f2634e49cd848118861f7466f84bf163a10f42d4911f030e49e410a825f069a22340b7831f05c2070419f83b099bf337c22c8e9a99bf18ac41c91410b9a088401b8829083e15dc9cd867b10761e4c3ee9159021647ec242845919be01cc004805719c64d460f99279042a098435e87f89d8f18ac23693cf1072210441487cb273612049a8943f28ae516473d92051f0247347635459a79e20e4a2b91410c56173436a86dd28b2050429a845b0aba4112a2cd3cf1072515c31591410b9a1b7442087cb1d6a3af48e6855d270639c2a2bc45b1f8550fe41c8829273612048a0862b0a02155c1a8852d0daa39ec2e6c2210b994d4641c88410f9620ec3c9883f22b61f74315810b23f601cc0048053287e3d541f4887904be4d42a1fd27904be0a3c9a847e18fc250ee22e904c9d630fa4a1f4d6384ce42623f0c0051ac63ac422d862d0c324104a1d904f1f8e1c7c2ad81c9097e3e1c8ce8553043a114428681510c263bec12f87e0a8a312049a6543ba07645646aa8eb8a69712e48ce4beb8e3e156c5f54eb19d6211b2845cb9123513ac6758908b107220a49cd848110821f2c023934b20823f1c1f491cd1d723bec09980b3233206129a5c83910524e6c01b841f0aea1204a1b8eb69d63422c41c8829273600dc20f84811d621ccc1f9934b08161c247e3903b0c861b7c5d5534b8aea50dc75c4eb1a11621043e58eb108b2413c38f855b1f8e2fae80484bf17d6154a758c83910524e6c01b841f0aea120420c94370fb63ac2845d15920752a5e24e855d152e14ba6c3c35314fd36161a88eb89ac7116c9e78079039201848208d61882650ea6adc45b2081355609f93c0969b14048454005800a36dc8cf8d6e9403018425f843c800b36dc315846d1b6e35e422d883910521f743dc91411f7618ac0238221284e17342ba86d5169a35546c2841d000a000c93c821504be0d346ad934b039222340a88d6100c2361c08d8a011ac5356e28c8d5a9b0b12046af94371b1235863708db09aab47246d84b4d8c5620e48a082210b9a116c41487dd279e07246aa8481083a00145a682149aab4f3c36a8d851aaa5144a234d558daa35546ae86dd0a0235842ac852c9b0b14546c294518a0236d2685c2371a152d361a688410f9651441a98d6b17d62d32a28d3cf1b11513e39186d2a88f05042995437808e093ca1b4d8590821f2c41f915b10721ee43158db1279e36141f488791686060a6c2cd850a6614b409d85571ac6497c6c3543f84ce0874150543ba4c24b22a1cc60d087950de09f82e901d2009c0e340c181821dfa91dc1332475) (ReplayFast.packedGroup 6 0x2d82812c33326d909862be8260a02336ec221900ca00b06948bd4fc584860b0a30dc61b205122ae6af88ab1b613ef66078c0d063d132e90984cb08793ed63508614802b009c00a80e89f0745ec80391fc9efb090ca254f598d3e1a843bd4f49845a08fc7874f3f845a3dca788c77d0ef21ad4390921308724f1c21d4edd818a0db40378009242d3b1e13d87210c293b161a993e523853afe20993610c264b242828edc9cfb126c8874e6f82b24632725d22d02b24a226d7c03d0a5a12048984da38a0e04f42984c6985d231a26c2c1370a0e481a69ac1372461348e01e841f273215d4a284d0b86a64f9265ec50d1979342609b853499ef050c29a4ce5826e36ba648c1e905ae0702643c14326510e3e1e7838f103d31266248ea68c8b110c32240c1818201ba625c04b1f6931267fb92a51b51311e913888c985f4e3c9164beb87e606125c9c507026122b6456871293eb0b841a5400196ce0002452c337063d21d626f843c8f13116c823421f8462087c78843c585ca039212dc6a50d42154a002c4bf0aa5000612d8005000202a216fc03702160b645f59084800300047ce4261883e21d42e7415d87ce368c8e640019b52409c452815d1b5209848138d551f7e00043c887951f7644bc16f80371052107424087b91f7e0fa40228141240a407c7758159185e48b2000cda904c2409c0ae8d551f7e0fa411b8037078a407c3c489f5020e00047b78fb90dc249d442c8481103a0e1c16b88711d8900063c48fbf07d208dc01b8b931f721b8493a91451a2e216442a848102a2453c3c3881d1056173c1c381c90aea0b5c44687e104be00025c9ccf919ee3b9c0e480b3008a01e42098061117200b40c792ac93eb0fa480b87c397263ee23c4cfbf02b21e248a28f6e8f133efc1f48237202e1b841a9878907050f167df8045006e12740a09205203e3bac1f4815919ca041c07180ab023641a43e191a882bb36a4130902719223efc81389f502ba1e447dd82df9f72405a0aecc8707d2409c11b8c47006e34246248c4b1d463ee4370885910b649d440e87cb090e0e1c1c191a9030a0f140ae810d05be1fdc9b891a110053426939901693eb3efc4fa8795225e3a9c1f4935e93eb409c80f89f51d4d33960ac806f02fe001c3e287b9245927d67df83e9046e00dc08589f71dd604ec4fa93830902107485992629923311c79893cf202e32369398ea6990f40543d88ea4985f05fc055919897d7002c06349f58aba102c9b384ef13e927de0ac8e4b24bd1e2640e88591f7109866d49027188e1e241308ec102d61434a0d8e7302161ec4796855702764e0c2a784d109aa27da130c78904c2506c77542619b521e241308a0ba02e21e63d88ea684c300dc1a88a0b105a20c43d7879910f239bc08591fb04c2498a505c557006e107424093831dd51e266d490270f1222966238f308f1336a48138789185e321c505882f105a20c440e908d0f3222947df823707d21b847fa8382914b22945f54a0b806e282c7df823707d21b8464680611ee60d4c1c18d09103205448a893e4991b00dc50581c8990f36a48138789202d30be7538a09202d1e2662383510f1230bc7394c47806e42242be823303de20c48418799252130be0858c2f10621e6403981ef1e6130be8448f308f133a9c01b810b015a1e2441688310f5e1e6406491fb04c312046178261273d1e269e78037083a12043c4826103911e269e78fbf185e47ec3c88ff50f1130be03c80531ac24e7a5f5c2e9027e011c07280e9020e009c03981e92495282e20f841d0aea1204a1b4a09a39242cc504487982d64e5a43bc771081520261ea872e8fc301bc038810703d24d32061c493018507ce0258a92800b096c054800503e61b5e22e8fa883e700140f9857b88b63e920f9c6d70af600140f9874d006e12fc7de841f105620ec3f0871f0ab6154c8ce845108da186481247e19f7a107c415883b22c611b2242c6e70de64f0a0f9c6d70af600143f08061008e01e420991611ac2202441c887708da018425f931b1952458c741855b233a1214284850b02261ad40f9866890ef45647d14809806e3eec414939b083e12047d1857522b23a0ca1b8fb91f211f86002874d88b23e5a36bc0051afd173636783668af700147d344af8a5a134c3b9448580c22c7425f8111063e0ffe2d4843c87cf0d4c5f741f3894613e2061c0b5241900160618d37233e324c00280c31a6e18ac0f9846d19520f9c8ac8037107220a420f8575273612040e4943708b2311a1f3c45919c907ce0618ca9273d030e00281f301860f9c31583ff08da467c01b883910524e6c20f867b0aee12148a0862b1a163c3c24191410c5608842e6845b22fa1b5c79e842d097e321c6488c8d1e3a3d1c404813f0ab6213c2578ab6890b467c79c43ff800a07cc06183e7233e116479443e788b641041f3937d1e8607bc242882d106244bc3cc8073020e042c030842d097e080c21e846d0c5a450c8278eb917d634cc58e85a902223f1c18f83ff05c61ad41a54485a6fa117420c939b0902018425f903b1a6641343ed843d08da2c7408885a90c5a0c7c617904e87cf00dc41c883b10821f3441487930f964e6c2428f4303de01cc03881070216002400383e70af63ae43dc87cd090241047c3821b03420b5c438922d1df515ee7c381ef2736120401b821b0342))))) (q (q (q (ReplayFast.packedGroup 6 0x8f416f4d999b32060283ec2251eed41de01d93488b7f15a42df864f0b2529e65618a39033a29e2837cb2315f206745a5506385b2031a10ac1890429069e16c81a693e70d4c4f94f838f9a1f127bec2d920c53d5e113929e9e7f08ac88746598cb2165a78fc82b084112de1db84b70291348e6918f0f04523c7277bc6a509f13b7629285ea9b470be49f785ec823302b408c47018e06368a377c6ef0e01198632b8660964b3c1c5924869828621a273dc05523f50e0e1f6838298874a640974b25964a310a738c48f08fd36be28091129b0b07f40fd831e990f12746434d39871a04c2691c22504763d5220ec41f083a15d42408ca499e733cc7df41dd83ba078418f41cd832e073225ec4bd08fd29d61bd8a7498af482c29986eb2401047e62b811e99c7062464f4c91849617b437f91ea98ef1b7c28d4c75807a02043cd90690f461e1c3d3c7a706a6315e005821498ab05647144c4982ce0c7a3ebc24b271115962288532839b07342b287d698873c7c1128f5690d3449c3c184810aea21a25f9c39501d12f8e5f1841e95d31864549d44d0a3522ae7a182251f0d229638185ea91072c4458b873f161121a63818ca4869f0f54309427784ee0d3a3f0c135113d0d3e13d831e84d7462479392031a69084616788a480df22ac6d488ab051200f46818cff20ee2a4c43480810aea1e7c3d087930f5a44bc5748e5d1ee609ac814806f04fa08446248ea7111a042c8e88bf302a201cc0bf805700b20c949d9421195d23974135902904fa00f483b88690aea3cc4040879f0f263dcc037879b20d21e8c3c3930f090233fc6828d031a020a241088fbf069e3bac441888d01363fdc029805f00ba34e423087e1057244c480f4883816640a483b8f311a0a34040b5901f08c2312c7fb90b5244d0d3e88783530792054c10a80090316220a135c03d20ee21a42ba80810f3e1e4c3d68f7319fe340c144806f04d609a41a78ea7021647445f9807300ae0c94837434f807a41dc43485751e6202043cf879315d239747b9806f04be4c3c24082111f7e0d3c7758c43111a118c7fb4c4382d630ce233901e869f02043cd90690f461e1c887846302a222347fb42118486310a037c0810f3e1e4c3d187871e6233fc681828904260844004818b23a245ac0378ea703d204247be8883069e3efa607cc9100e52ba601e80810f3e20ac3c987a3103a4c3c24088690aea41dc7988d051a0201f402a846b1f0611948e8846922d640a40838ff71d4e407c0f4934d097e030c6918f7d05ae0bb47df8a1120fa40ac31b871f0ab6183c309919d26ee078c13d850d029a4a52549cf3f11572a4c62a8c33007a01f422e8869261e02046dc84810f3a20e4827845b1b7636d431b871f08be354413e861308a2303c4558ae90ab214bc6d7816b0df6051a607c71f0c6e09f430985bb0c2a35e401e80810f4242343cd90690f461e1c2ba8c0f181a315c6c48fb91b622ba46c28151221e35aa62bcb611efa07ec88d923f1119315654990771add30ce1168d78952700f4671930f01021e8c3cd879f0f421e7422c878720d21e4c3d6912f211a20e48a68c331a76413c22d90fd18aa090c63a81511526315c63b8edd1ce131de7e58fb71f863a1c31b871f00c2456430992611f81315e6558f8b1f0239ec62b863722b20ad47bd86b528312a4e01e808108b21e84846879d1072413c22d914d18aa090c63a879f10562a4c8cc4c75911a40348018fb715d23ee47ff4a93a29a012c121803d0102116c3d0908d0f3e20ac3cd90690f461e1c22c930f090205448a2910f1f7231d48018d2b1a4e3bdc549903298eb0544887816b18ea31dc0fe8d22a28b090c65f8fc3228a457a8cccf691956223462b91458566348a62ac03d0102116c8a6879f0f261e6c83487a30f0e1164987848125b615d469c8cdf0136054462a91451cf63a1c738ceb5221e05ac738514582a2012c69f8e3f18ae31dc7e190031a56443c85a92271ded31de0a8816b22be443c63b91451dbd457e7db8cc12289315e7b48cad228a3e0262acb611886315462b8e9b1d6a451685a923ea1fb00f4040845b229a1e7c3c9879b20d21e8c3c3845d08b24c3c24092db0aea3e248059043111a05ac0a88efd221e3f241218c4319be3aea85ac06103f616a485a4d3b80fa028261bc55b233930ce671914d007a02043cf882b0f461e1c96d857508ba41dc12f845f186609d413e82791f1234ec69e821108b6002482191d121fa3aec0f49144986702043cf87930f461e1c1448e37186630dc10982110012062c8e890fd00de389c0f481091efa220c1a78e42a29b00f4040879d1072117422c90771e8a3ca4827845b1e8e3cf431b871f229a184c22892f6a29b41dc13e845f1c61338e116914d19c6457a8b1c04b05d23df49d68027031e42a4074515f843208b466f845f1c6e39ec8af8459111a3da266fc03d0216454c3c1879f0aea1e4c3d68cdea2bf08b422f8e370f061704594822d195a32ac2ba8b611efa07ec91f915188b63e02671c45f1c6e09f4671514d845a41dc78751459a46044418f5143a1ba01fa898c2e505da44c418f4edd82162fcc76e817e9a470b940898d22a2631c9c06192b6a23f02cc625510f86a608540058118a16715d43fa5083820e31a283ec6dd07da0e1a827c62708d911062208ceaa08f144c22b4b618486) (ReplayFast.packedGroup 6 0x1140438c5313fa0a245f68bf104363102629c30d06060b4416783af076a1be42064c41861a0c0c16882cf080a290c5fa49fd888a2fe46088c3505120c3418182d1059e27f40f78c7f18764564644930f080a320410e8a4293fb11145fc8c11186a111c1888303022a0c3c14481ff13fa504461d49fd859e27f40858c3f043628924fec9fb13fa01cc0cf916e986b0c441818115061e0a240ff8c8317ee31040f79410982b0c0c1878445051230440ff8bf900ee0b4c18882d5000233546418bf7046607bc4878459198a01840168045022a310408589fa98232fe403b844505120c3c18182d3059e011c60a8c3522c2029c04a8c1105120c34181840505a20b54129808b000232640948cb718c631161f48d86986b111460a8bf9186a094c144830d0606101404580a7000232dc1f488e2986b011c169844505120c3c1818c23859e304260ac047088a0a24187830305a60b3c6114bf9888a0a24187830305a60b3c0248c1517f2308e1278c11840e06fa5fccc05088a0a245fc8c4506060c3c0ff8c11014e01846454c11888a0c441818c15182204541448c05184607bc61a810b189f022c4f74c45888a30a40308459190930a614480a6984701840534c11827e30425fccc23088a0a2460a8c05285a04fc053806106220c0c08a844517f230a461ac459188930a60858c8a97f30c0c187828903fe27ec22c8bf898471114647821b180a0a2405380611843116464e4c15888a30541448c05014e01840e44bf997f207bc6424c15982a32aa60ccc7f045e0a24187830303fe2fc40f78c12982b1114144830d0606101465f844507d230544348c8e982b111410e886905120c3c1868303062207fc60981ef1f79304e57a808b145921a6024825310d1304625091a4980b01dc208804922c12f9e2509442834f062401f81a697c3050c5f04b33822a13e256bc745030521a616982cf0b1a071a222c44510d127ce1a98ad690d3117c61a47178092494a332c79d10521e648d6444588b61114693941708b233aa222d34d08b632d433287170882111422c82d105aa30646228ce7239e3384280937f10d111162208bf7182a31049528cc4888311045fb844519891c5e9958b33082601e416982d500c200b40288717199e27cc6108be722b2304a4f9cccf082601e416982d500c200b4028935f13e6091c6028c4f25da1e0c3d08a7b0aea423431a8a9298131b5428d4c0599be473c6024b33882601e416982d500c200b4028932b0e2e30245fb8c151882454c08587a108ba44bc66b818104fa2cca604c41300f20b4c16a8061005a014468e89f300de30924f9c311060604541688c291822316466f810b048631940a38cc318f227cc6574be18e062f8238bcc091996314c611935119be091c6964665a69a116c65a8c750cca332c60a8459198a01843f58ccb0a020184209807905a60b54016804b19062fdc1688f2718c622743ce88390f3641a43d187870122117466b827d242a223464c8cd502a20894887904f238a33d465b8cd9039e1c5c0a185590e3e2b02332c2d118ea3c9c3328c2510d331c44348c8b088e11646338c9d113a1e0c3d1879b0f3a15d43c39069107211b422e861919e231ec8dc8cb904321e9a645c45917f131c695e8f5100dd21a622c8cee8ccb0b4463a8f2700f20c341888c2526be199413e888d02ee140490a8d328ccb104c03c82d305aa0184016804b1992111c1688f27061a0c4433281771a5a322c638888d054e329c4348189044a327c65d466580c219941879266999301e40308665061e3024608850119913476280807900c219941878cc9a42a499a63acc25199e3324187830d06060c447de82d1088e347422c92ed224e1e0c3d0879d08ba12042ba912f211a20e428d846d0daa18646988ce719de457c2f68c67193a08641258c75197134c636a82cf00c234c413e888d02a206040c1810707ca039469382d1059e457c0a683b1049634ca698c665061e499c6984cc998664d9c6648c05257a30829b3d36717ee332c60a8cd7113a1e84846851b25f61b543708cd9196e18dc200936d8e3e156c3bc5367984a4d7e995806ea6a3302495e8c22a69b027465a52c784fa16d49635349861e0c3418183111f794c9e09d9326a65f2a741ba8a7ea653095404753278a0e2daa987c1450e0609545f0530788ce386243ac87508754bde22d8db4a57b111c03747c98f9201ca0fdc061195207ec0fe92bca5b702cc1af9306a57b48fc8d452b7854e2232956c243264d217609b885c986711746194c3d85622232619c4631fee018461e90a318654a662b685aca5231a44334528f87c2223261ec45d187a382a944c2d7277d30f67ec806f187a30ca738c4bb1ce149ae90c936e841308249da859503851e9603c87a4a4c702cc0a652618b1a46ea3d2c5010aae45cc280849d0186493437e87a4a463100c3be516b831245aa90bc481288539c605d8e70a40b05ac04d52038aae12e49614f1f9e3e1e7a900c50d02d6153a8e1c6392385473605d920c98bf157437b8c5f256217928e1c6f70bd946a6155809aa343493490686eea33f11147ec519988864a928b5c0ad06a61e043ef8214a28b088c8a24dc19b821ec4703515f82d625528a6c0b3260d45161a9821487071b741c15131888601ba87ec33303e9147e370851e85bf422441687af0afa)) (q (ReplayFast.packedGroup 6 0x159c0f28669237e14442de93609e733a8444e4cf18b6a04ec283824d0c6a455c93b85e8836706cc67841d583aa00b2798c6c90e513ca69518481224d3c8e24492fe9e3f42741364f1d80f2421a78bc6f70a6905e603181789e1f14a41d3870884b300d43f887f30f9a1e4c12c4eff806a01b2761c0051ce33e8c0f78db09c633d7c1a98ed49be7193c855456b8ad6064a331c6630cba144a6eed1410b9d098602182608ae300ac0c986630cba15c48234ddb81ee150c0bb48b5a24a501a318c5f10e2618c444088b49baf3f2c77f83531f1537360ce80049a3b04fc68e4dcb97b60d8c0598511199107fe189830503fd1f4e7ab87d3284d2556208928124491f063e0885a8ba71bac2e986fd283d222e28689550fc2222a6b7c5b523c934ce86f92ec9a6314348894d2d89364932693c2810135347612a928490471d141b883f510465022611c19d184533c619c93ee97bb0b3c19c831e96df1cfc5eb437f96de0dcc1bf8a8c96df29c41bb8a7c95c32ddc5b7853915c12d961bf837716c9032608580c896a7376c6e54b4996922b7429c8b5296db0dbc1be837916d92ea65d78ba917ba2eb2677cfc7164a37341138ddc99d310442c191e699cf042c8fe4ce19b12337e0f780049973056465c4baf8e1e2eba64cc73d1931243e03d890e8c37189c30d461d8c56187266cc07b28791ede01987b699af086c9e54cb78b0a32da3b6c3430ed93356059925a97ef0f1c5fb4ccf8a1e39c23ebc6390fad332e19993f8999301ec91c435585920d52175d31305d533160019232998711449324cbf8d92115a65dd0dd25d91eee286816b0f7532e692f810b243901c601a81ef00e1215e20f88570a3532de0c78c158b463052574cae908d932d612985e6995f442c1414cab8c1e442c6d54ca7899e4d7211cc5872365087e11c821e9947181464fc3df0e5508c611882391e7532765ee8ba917bf2f745ef4baf975e2ea45ee8c9c975f1cec39f8737175d0a1e1ee828697bf1d145ef4bdd8e8e1cf45ee4c9d8e761cd45d54bdd8e862f7264cc7351745325e01e8f1f0101324e01e91b10841182630481e32531323e28892da9917437c8a94bf397e64462644c6f71be532162ba9374818300cc0604c83a4ae4282640c567236531fe1448b6698f315d42f64c7599d24b82638c4631e51319e286807b26c1318e12a933c98c30fa478b455990f64792257c481249912162ac8501233a1c7c25c8485095d316e851800f24a531660b5855098a7142428584510e3e18cc99185e70c1e1bc49414c418ab6102a41ec255013f1be49914005800a38c422f8f30800b027c41e8061000a35bc6298dd7013a3102629cf3100c23d0c6298c4180023102629c061257a31068518f22800b001441ecc531e510016002809f9e7a116c7984005800a027c798845d1e8a14f631a80a8813f104c03c809f1e7227f429e409f813e14f67a2845d1e61027e0028dd700f216d490a8c59111a09f404f85e50daa310204fcdd71926323c2ba92811e461e0c21f809e800b3cc4030841300f2324c647845d1e8a16d490a907f0a161424761809d1e2e20f462c8005111a14f412f931b1e1e19a462d8f1d213218b49804c5b84aa1bfc966483d80f211747a2921500c218643198f4707e62804301809b02a2151c0c1935d225e10fc41e846c800b018462c888d000a1514a1c4c59813215243094c5388b23cc2622c09d0001310628d885b0e9201fc0188d6e987f022c51e4c3b82724f022b7c1df0ade16ba5f9c14301662fcc7934c3581da4e949bd476d8eda43ea611c743266921b634d856310d929fe18b830d23d5290e5218a7f14e20dbc5394a7f86f20dcc53f4c2198422e8439f8bd498431d1c39d8ba49833012c17481c6982b16dc2b94c1389d24be2608c6271f952fe620892c897ef1afc1ac4bf58dee4c8a23dc235010103f623d80fd01791f9602392c48f831f043f2811e97e30f541e786d2861f018421d42d3861e0c0c10382d297db127407242d385a60b3c0238253037d2fa603c82d305aa104c9e449fd8b6a4b223dac30f06060b4c61144458f6a0a7a220c445230a30445fc8077088a0a24186830305a2029c22080890116243c4fe8be917ee000412a840517ea311460a49fd888a2fe46088289014e110404580770112243c4fe821906060c3c0ff830d03de2fc412a8405182a2fb463083e918253056144830d0606101464b83e918312fc62228bf918220a2405384410116022416782d5000230d48d280e108b2135466284eb26b92fb62228bf918220a240538441011601dc044890f13fa07bc181830f03fe0b4c16a8bed11aa00b4030845919712fb61688b6b86a628aa4fec289061a0c0c1688c8318b6000412a84051902311463f490f85a20b540948b6b012a11348b04441888a0a240538c1113fa323c222807705a60b54047890f005a01849a481ef1842086c03b82d305aa023c487802d00c22fe4181830f088a0a2460881ff0882112c57b490f86060c3c2228289182207fc5fc830d0622104c2208fbd121e2fb45f88c7f043a32025f8c22f0436325a5f6c90f0caa199c99e8139027e12ac5f681ef0436246464c8c3f0912328a5f6cbf11905243e48781ef19062fb499e8139027e2fc66448c5b141230ea5f6c289061a0c0c2028c8107d224b24fec4450512029c60a8c11005e) (ReplayFast.packedGroup 6 0x21de04a83a1073a17b419d82c110ed22b689d855e90ef02a468e811481d7113c2f5409586760254075831308091d9e47790c5005917d647288e7005903ae075809501510be65458ad106ee295a178c6710cee2b42075cb9301d507de8748333039e07da177c28b182103ae1788095248e102c17780eb0ec62a5a177c76710ee14d2075c2f105de0254205873314fe4acc92382f90772421c075855d0a6a2a1456081b30d7e17d23e1c333268917d65608a6515622af455d8a330ce217d445693fe8aa7024405342f1812a102c19d8095040e0be419d924711d223d446983d305de421c04a83e5143a0bc42a984bf09be1c3455242f18676491c47a88d305e2041c3e142f191a647dc17893db0ca6029c4469332943b13bc26d876f014e22343868aa1155e2aac5178a1d19822a8a3e1c7c31437000405341df950a077c55f48f581ae052a474cb9311d123c6283852c91d303ac17c83d30676503408a47c39f5a3f843e18fea91b7311405348d3a6ea49eca1643ff831e19a217cc33b012a1012177c09506760f44202425b84523b120f2c3d302ed0256160809483bf0ddc527412580ca0ffa04ac33b012a2e4c9f88a7f248e0be484982ef1b9603ac09282191b4608646918cef1c624c540f24125824a13bc5c982b5149d07663a08abe812b049404a81ad882610442254095835a4d9453f80eb01a62e4c543812500f2025426f92470676077c8238d2a835b0ab492382891726065446d812505de29fc04a82bb11d2137c27786a711a607640d6818d11ea421c84c8a1f0aa638641148f80812b0aec04a82b50fe90256156812509be13bc5c982ef012a0c4c1e983d5143e154c16080a1111a433c30a900308c6410a04ad24705122e4c0ca88db067649ec47a80eb14fe049427780d305de372c04a8575087e096c5948783238238c212dcdf504b6017c50d48e991aa23ac4748671188640940e888f091eb28945258ac3148123a646e88d5158623aa46dcb93024a13bc2798abc812b025454348d391d223d44698ac311b5372e6e582ef17270cec5c942ef8fca0ad41778fbd81b6023a6e5c07b024a03ac923833b14fe034c06b940d1e4e04bc9b28a87089a143c28884df03be0b3c22590930d220be493d933b0b1a1c2c6e541df859e32a403081df08793dee7058d3788b63862695d0930895315e0c681c283bf077c8524125a18a0492608c1cf20492b0e0e790fd066619c49b54a1b9b7e371c50d8de484b7421c10886a504b632b46958c2704522d22092c2c102492a9e29c9384824b0494348924718220bbc06d842901ae1a3407582bb056a00142f68aa70b8a2b0c52881e521562b122e2c5c514b2292c52a85c326ad17160cd8a39146217149ab4aa7945e2a9c0cd8a48982304941768a7f867604521fdcfc718223efa092d147024a0cec179915505e206541448a7f09e2136c2ae935907aa0f4415d82b5256602841fd935d0e1929fe9239147024a0cec53f82f322aa03ac06980db05e24ae462b870d1172421c69b4f1f9a92111c7054d3788260ad415692b30c2602849db806103b1315e15a82ad25662a045248a5f165234da54bc76f0a6929fe19d82f3024a034c8a382f1248e0b3c1238a97194a4aec37b852f26b2136c23f8a7e952f161454b9359062e2e6c62b91d4952f2a5c37b855d15531a7c3508772824b04945544cc1866603cc29c90f083c3073c0f04aa98676451c17887e5067643ec15d935907a20f541dc80eb05e6451c9b2940d07ca041c5548cc105120f9415a8f1f1de63f041a98f7a9e3f33040c287c51f761ee478f8d6b1e72371a78fd42f1e3e2b2c56987370a353c7e34b8fbd147229545348a21039e0ccc105815502a63c7a7dec7410a3534de1058de499832a24545873b151d2aa66dd8f391c410fee5548a2f14be2aac55781cf0e7643ba092c3fb0676451c17883e5024a3484660831b020e3ef43e18f391a6e47dc613412586760bcc06980db228e0bc416790a5031a22e4092805f03b2104438688e6a1df2aac51793fb21d243f2386ca350e1a467c7e74a1b86a6055450d412586760bc48a381249c633eb47af8dfd1c6208a45224c5789b6315a543c3d3150d42662a98a1f1f85421e35083d50421310e1e886a303c60842543ca8702e52e4e06b8114962f053c5c98146956f1cd458b4a87988604a20f2cac5150e0ddc52841df83be0792075c33b079e03ac84382f083cb07940ec470d946a3642075c3cf0676101484c83630cc203ac02f812483c343f43369160824b1f9405040eb83c243bc19d83cf06c619842029099156e2f6c092864f05e6036c45c82cf0cae3614367865d11124d6438681e722de0adc31b93b501d545be30985aaa2c343a435442a58ab61dca0f0c33b079e0d8c330864f05e60b3c20286571b0a1b3c32e881f0e1a43bc15281e1055e03ac0ec841121bb17a42c850ab8b8e3f1a6e5cd21184e34dc6e58cc0a13b2aa45568a490b8e34da84cd087228d372e12086e114b12ade84c83cf156e227c5ed4ab7889a372a50fca1f156e14e4560509986760f3c17990878c9e0d8a386c18d0e19411e0de82f883b3036ca1041d583b20752143c1d701320a1a7abc6bf101e44dc5fb826707951fa640887e89ea310fc90b400d8312003494f4f478c0a0a127a2c5bd08ad3d0e5a7885b0f96060279ec4370872))) (q (q (ReplayFast.packedGroup 6 0x29ac336816106d60cec450888f1122203c43081f5051210341dc83d506b229bc11087350dc507d62738095073e29840698a6b074229b433688a11122218442188970fb2223c85d83330d2e0e2452e86bd0592058406e869106d60cec10890eb03ea065408a84db017e298c238878d091a158420c84430b32218c2e08a190dc61aa439a8a6e84230e841cf8a6d039607448438a6714de1a8c39a8a4904210bc643b816109ce034c04a839d073e0e241d0833b06d60fe420683b907aa154c1458a3b147a28ac51f82f10cda3d5c40645539f560bc45688a8b1476082c78c81cf102a1fb42a9826c85e30bc451e8735147d0bc62fb8a8d156a2b5410582f1115622822fbc66d0e6a2a3c45094231e310fe61b5828907ee0b041fc85f715a22a3455a8a3d05e2073c3f3888f11411f9e10583c3101e1f9c4778bf704de1ae44748ad48bef22045458a3b0786082c78c81cf102a1fb42fb826e91031d044408a2b1e324c4444948819102332a1fccacb159a28e41fc88a1110319b444788971122203c44088611e322a243a085c7143e1b8c31786b911d317bc395487782c2034c04a839d073e0e241d0836b0676295c52c8a45144a1a5c1998a17148221dc1608a55146e23a44474877942e29045128a4514b2295c20683d514b61cd47d58f5710ed285e1e882ad081923a689b82c922920f0c0e78a5b1006136c3548a4d01e6285a454c3d1055e1032453c2c12279228619986ac8f870f4c87a46a987aa150c39681e5191e0452338c5430abd0fe6338866d178d058604a836b073e1ccc20083f90ee20e841c4839d01a6139c3ae8a1f0d522b2c52a8acf159a1af40b0888f149505861e386970592203c89b88ef25ae4f8c3898a69022e14dc2f781e5050a28840e581d702c228e419988028d5302541b583a107120e7c1ce80d309ce1ccc3b8875d143e1f0c52b8a5914b619b435e83c70d52223c89b8713229217c45208c4314a51aa63548a568f871f0c04a836b07420e241cf839d01a6139c39987710eba287c4498ad1156a2b54178880d0d7e0f1c407913711de1c4c53685f118862b22449c6bd0b8e1b8c178866d15651f0e04a836b07420e241cf839d01a6139c39987710eba287c45388a11152224c407888111d228dc3e186bd199623bc5358c4314a11f0e04a873309ce034c1cf83a115a21f0c55a4a51852e332c2e38ac715a617c43174a3794ae332c52c48e9914244dc167833b012a0dac1d08389073e0e7406984e70e660fe43b8875d143e28dc4748a5b144a0f1c969905f0be2294a51bca3d15aa417c1e386bf0e2617c456448e9914244dc407809506d60e841c4839f073a034c27387330ee21d7450f8a51147e23a41e392d3188617c451b4a51914244dc167833b012a0dac1d08389073e0e7406984e70e660fe43b8875d143e417c5288ac715a60f1c2f892d294a3229c4498a4b8cda1aa250fca4515122a345478a831516171c35d82f118021b8a474ca3f11d2289a477c20b07860d62474c20b17ed21de44793fa8a6b10942cb40d389e2034a0f3c3d50e59034e04a80dd14fe034c1cf82e9073a079c270cd1d285a103a0f3c0a101521a7c1fb82ad0422017c04d40d3859e02541c4839f01ba1a442798a7f09c2034c34f839d07a62a1c108807926ba017c04c8aa50a6a100415d90d103ce00ac0c888e903ca030c334850b197e15322e2cf3520fa383a29ac0a9285a1c32118c3d50eae103206ec23101ba29fa118c231012a0e741cf8fbd14fd08c61188a7f012a0ba42e28877073a0e7c1d0853511de387471086db158923be2008def1c3a00141198a508a6b29fc06d809505d223bc21485c510ee14d46e793251bfd14d643b85c5012a29fc17493148463025453f80db0b8a14d443b839d073e08c40478e1484632a8c525809514fe0ba42e2853510ee0e7450f8c450e2a37546a28043152e37b411881ef15f52a5e2008e171c0e189c2238be2943f292c04a8a7f05d223bc29a8877073a029c5558b3f152e287a555c535202e2a8c29a84471b612a5e54b8b3e954723bc53f80db085214d47f04a4b91de29fc06d8429012a0ba42e2853510ee0e741cf808f1c2a37ec2be8dd494930fdc7d548e596a608cc4724a1d8ee2190a455c88f101e2fda2e2c33b022a22ac4778877012a0e741cf80db05d21c542e28429149229449ab8a4a8e2b0aec10145c591de036c214809505d222ac43b839d073e0e8438a82c1000a29242e28a508e2b02544558a1d073a0e7c1c483a10676295c5288a59148a289433785c30d7a0ccc52a86ad227a223c52d91370e6a0f1c38a8aa188ce4b4a455c07d10ee025453f80db05d22a8c455823f045a2a8410f4aa380fa0aec10f4aa1873a0fdc0028c57195a084250ec09516ce100444248ef91de13bc50e4a97847e089c6f1809d1ede117c71a4a1f9e763c341168dd5013a3cb422f8e2e943b025419d811505d20aec1ce839f149e2ae451988f583360012477c095073a0e7c477808f015123be19d80db022908c61188e1504663752474d14d191e4772472c2211b91234e229844d0059087e10f8b528a6b02541ce833b022a4acc054809507420e7c1ce88770a6a0cec2778115112a0e2479392b30aae07941fb80a105820ab404d888d00be1c3484e82108a6b02541cf83a1067614d406e811488ef03f405e847709e9) (ReplayFast.packedGroup 6 0x485216ac58d1bfa15d45c98dc30bae15d42c68585172611cc1288dfd1b8601049a382d51c3e4b3430c8e0b1e3e2f8a16ad307184e30942ba858d0b1616145c9847308424e9c2478dc705aa21343628e12909b16345c98b171b85123e6138c250aea16342c58585172611cc21093a70a12370c6fe848f02a212e42a785570bad123e6138c250aea16342c58585172611cc21093a71b8637f48c18e13268e123c92644219bfa370c21085d79c2612be24492711ecd108621086ed0b72309c6128b9b0da63dec3918e1f08ba382a210c6ed1b8637f41a6835f1b8e213470985d71c3212bc6fe80410842209c83488a28baf116c70544739726370c613858d184a161423985d71b7e2c5c70986eb171a051c73e9241176711a470c4b8d984e30949d3858505aa1b147bd45d788e6175c5c98dc30b1a16142c58079184e309458b8ee31c2511ce5c98dc30b1a16142c58b8d08e62c5c70944739c16309c612845b1c32155c5cd852d08e614c25c6c58d1bfa2e4c6e180410aea36fc5c6841f10621e646738d48962f382c6fe91591a9111ce0a3807b24022b240b584731be2479c0148b169727309c612858b1c16116c70c80c323da4e9c285845f08b236fc701807926c12e3678f8dfc970f510497447258e4a4a5a16ac2d501764e9a5bcc6d527252d4e0f190cf0c1d1486290804b008e16342ba8b531c16405c75391f51fb12d4e290804b008e00bc2c6857516a52d7622c8fce96a71b545a98b5d1fc251547094b5da726370c6fe8b3f89122cfa5a9cdb11a9236448fa8d5e967f4bcc7b34b39801e12ec21c4b338a124e9a51ec50b274d1b1673e920c8a4328f400b80110bae115c290839d0a46161434486c517361a7c27a4a3d8096005c00880130b0a175c344839d147a115c29086c51736148c18e830b166528f637585850d121a7c27493a71736137423f46c58d4a1b1451e4b2994de109a2d8c5af0b6215b457ec7270c252bee8a0917c8a5714ac8d34ad5818a2afa323c33f057a44f20cdc19b0b9219d4a0088971122219c43085810c8e500a385c6c70e152b4e4a88743129d2b262868c58942703dc1f0854302ee432c793855e9127284c569889285530f4415447fd8cf2066416d87fd15912b4e3b78bbe873f0e7c87347638ec6224a568c74505360fd2509c68716f21a145da868117861ac43598ad514262e34569836b06ea2e1c1e7840894271a1c5bc8ad514261a145da868117862b449684ad589e22efa569c68716f22f0c33b8a13018a0c9c16e8ad18fee42ec56884d9177d2b465098bb708e203bc258846109650aa6154840c8753178c7b541b3875206ca567c3bd07e92b360cc90e2959751042f64ac985164fda3b6c6830ed92b1e909843c958b1a144494ac38d3a0c0442784b4958348a404d4abf864e4fd255ad07127e91d6e160875b156a2afc12a8642957f0b040544ab98d362ae255ec2c1068644f255cc1d301b52ad63ad934e83c7183c0f18612956716342f34ab18e3e18dc8ce84dd0ef52abe2b785af082e00b2544c3bd039e0cac90d48e581ee079210fc21f11ca3872543ca89150d28862da930b0e962e6c78e41f58e0607d22b2ca210ac907d69ea8a2103e92aae5e68bcf0e862e7a3bbc6010eed1c562408714954f1a94351843695472f545eb874317492a5e31a92cc892b2e6c24a8a1123c92a3e184830502f52a2e1828309024205da544ca8916761cd459c4a898e7a1ce45ad4a8796be2cf43a18b5c95071c0c0fa4a7f809a129c5f94a6fa50235ba536c337067e0712535ca5f0bd129a652f825101d5299e1288c1894c71b94378874a94c313b44bc4a5f8dda1bfc3a54a5d87d22a5252bc44714ad05860b0829e94af00dc94941ff83fe31aa529c68d05e51ebe05684892392209c41690690f5e423497a4a5182720924a164a4d8aea2f8a42bc5e90bce1b542ba88569497074c2fc85a0949314340954a4587461022426c8a3109a3d9a24bc0b50096050c174849701d128f623c93a6946f2af439e8ac09443114490592428473428411c9442943f01942d4843a94333c74282850324ae4642222c44519ad2556200877491d316d431a8c6e916f1b849c948ab8c664652440c2c7077e41c44404893868643ea440c67906f60b6a43dc3ab21b121de293855e8f670e7c68743cd8a720f3455393e9109e22da19ec6870679040e081931c821f03bc23880c509661ecc087480d9e6244142f447e7a3ee16348e0887b0a5650723ecc48119091e3607180e705d2053238ac575192d098611581890afa42241309085105e0dd49d746a9a4aa3d443d445f7975e32745d9455380620204803864487730b441678afd06ea2c021cec4411a0105863f887dd230103762a583e102021cb432f84cc81b70f24076880281a716244aa4095867602541cf839d01ba045417480d309c202a2069c09501a6036c156840102c20e741cf838907ca041c1dc8f391af5034e160809502c2034c1cf83a103b1036e04a83a107120e7c1ce80d302c20cec08a80db0aa60b040ec4553855a100404783b91bd112362a28daa87f3508c35641d9957a076455d43b9949e2a141058a6485e31b4c3a5416181ba05840db871484230af488a41f58aca4f520b0c1f50676058450b41f590ee02541cf82f1144e07d42778a5e83eb02541d0839f14da0e2452e86bd01a6)) (q (ReplayFast.packedGroup 6 0x7146e640d9910a275c6f4802b002e106c4d686850d6e07146f640a5962e036405280ed1b9e3b8c651864f0d6e0a32076c0a501b237a427280ed04de13b46f1839309b20f7c3028ca326861cbc32786b90d9a14dc27886b7051e09b41df83db1232269c46289a1065a25b21edc41b123a274446489b312de0cb619581d101de10bc1648ac2851f245c4c78995118626444b589970656074433b80ef0d3a11c416483bb1f6109be0768b170e8a37a44e9826e81db2c5c3a28417082a104ca20868321a213c41388bf71352248446589db09b237c433b832b0d3607444da897101de0b241dd837110061fdc891888512c1029606c8b171bd2029407684e507b60a3c5fb84ed04e20e4a147cb170e8a37a4227841309b237ec9a18f3b0d7213c4276828f21a209c4308428f8bde0a3c4cc8917131e26544c8896b0c0219dc23882c910da265a147c9d30c020cb420d8949123a274446489b3051e25ba196c9451232269c46289a112da0a3e147869b00d603bc19643db9bd2510427683931e76193c35b4393933e276420d89ae81db2c5c6f484170826373c4a380dd077a26c434e80ed2882221435b911b137a257434289bf058e0c8c4d181d30836264c27988c701de4e52076cb17051a3b8a052c0d9162e02947718947120a03b4146c28d137a09c61388c56865b0b24544428d8aea246c0158017110a07146e6895c81db0ef46f484170826510444286b7223626f44ae8685137e0b1c19189a30d36074c20d899309e60e4c46340a581b237a420b8413051a13b4052821918ae03ac272832d110a446c27883db0b924de44a18901132e2564461869b03a60c8c0cf80ed11010f6e4d28949120e27444af88c9077a1a6c0e982c706460e4e96880ed20e10cb614680a501b213b46f48413110a28d41be89171286256419587fc851b036458b8745121213c40be88ca84df13b44cc40a581b237a40158017003e00a427680a511b2239c13887670836139447540a581b213b400f809b04de029449742718bbe38d2137c41108261c32136c9070836240a0adc4170826265c88d891681b32c5c3a183e5003e23dc5eb8cef1b920364485827102b625cc36690cb07b6328c2a0872b15a6026c4db860101e630940e9826d1272029615c808b014909b61f28dc907b61b345eb874311120da41c9813912c60c8c4408199223a310a0adc0d9162e1d0c35e837107e22c5c1378cef07ca3724138815b162e0f945eb82b10c81056e13782c912160efc1f28bd7082e104c569832d1272082c14688ef102620543f6815b0396074c2d98c2482b720140ad826c84df242c1df8dc907ca2f5c2f786010c0a309456981d3065a24e4105828d11de1fa4137432d8572022c0544271962e2f5c20b84130d361a7461289b70c0216cc2a083130e5d036658b8dc919de0f945eb874308260f846bd8dfb0a86037496785ef0c0a25cc39689b7184a2f2c5698b6305921af41b881d301b209c4466832d01de200c32888050fee204c78c89390f0a21dc4d547858e86104433b84710c964b442b1896313aa06ec1024271962e0f945eb8cef1b92150c1f092cf184a074c6ed80f7022e05ec1ad8091102a44443f68c43051e09c206cc1d307c2150c58b87431bf625cc1b882c91af618145b1841301ba4b3c5e589b701b2284c58b8743135619dc05f81d30592233419680ef0f0a210c883848a81b302fc06c80df119a283c4b180ef1569376e1f08dda9e770f84a094f2d883626f24e9c9d3083626a278fc69309553c366e7898086071a041818c849dc7272c3a289c29b9337243a1873d13d938d620b84111c6925360158017129a071a60cc41108263062762c6910b3138c620b84111c6138d634185909c631a0c2cc49e393c6279c39a89e487430e84848434f87a20d3a717c017056a023a70bc93b126f24e43a089369c2b24cc48d894712ba1ff44e54dff856e102a6fdc5432195330620b8413198137be7f586271fb137b649289d71b9a25926f4c4111fb210442098b5c938f271c4e787351395378e20b84130c06416a6eacb1708262f5c8688985130210bc26c897c97e72fcc4ce4dcf93961ce44e74cef99de272a6e5c335289137264f5873913d1368e1f090b89af72c5c67787430e724d0c4f54d45962e262c4c48735131a4d0c4c04d2b87da0fcc7c74d0f92420cfc4c34c57a882315a677c743138d339e36993a714d1330630085aa880f0c1c2034cad882e104c4e8911b1239321635086c10e9531ae2278647067e22a430b4c599336267439a899e95a72b4c4a04c439886249262bc417082200ac00b92e912a31a0c2cb494da88206fa32ac94d129e1d044a843038606195487d4c25984a277a621c9150e86248a612c9dd0e86261260cc44b0e1a30464bc899b0e8626725f8c44f089a0d0c5f8840897af2f5c4f289e30e86261a600c9c713961d044e148f391f223cc3a088f697ef2fdc39f874513d92fde4f3873913c92fce03588ce97af2f5c4c5874113112f5e3a3874513d12c5e58b845920552f561a9811c978f122475e4bc383b616ca5dbd27320392ed634982f69727135c2aa4b8d8d460c5c18d86a122cd2c5e209900c94d7113c1258a6a8c4b189482847af80821eba426c0790a163d122ebc3092269123e997836d06f62a3211ec005047e08f46fa447389324d52210c07b0a0e) (q (ReplayFast.packedGroup 6 0x1a7c1ea8409073a29ac01581f91c62090ca2093ad129a1a0c1cf88ec83f337a479689a2839713cc27481cb110a25720e5c2d701ba0d0c58b80d90332273c118869f07aa10241ce8a6b089a005c014852d01ce268c46380c51d5e1b6c4768a45126625347188e77033e26f20ccc0dd01b22af44e7410f864a1ff206ec0a513020374052819912ae298405281cb09b225f4272897b1bd2106c4c194411baa24542788325118201ac08741cb89ca25ec1378de881bb02940cc89570cf20b1c06c898d162e10542098bd713120ca44c081cb219625a41ba81f912fa037426684db11fe133c18a88c112f61cbc96791230c0a30943fb8ab915a507e658b80a501b226340cc89570cf22f5c4c483291302072c865896906ea1af410081f91a8a376c302811715a60f0c1fc835a83f308040528989162e03644c6819912ae19e45eb83291302072c865896906ea07e460888ff09ce25ec6608c25085e218c42486ac8403029406c898d0332255c33c8989065226040e590cb12d20dd40fc91f112f6157c29388e283f3135c2af897d0a2a13bc27188c112f60314891848b108a1ffa0e5c0a5162e26244c0819912ae0ca433c82c701b2263429b85410a8625f447f80f3040225a41ba81f91182072c608828d09620a12146c0a513120ca442590cd22460a16271897a839702944c482c7065208044b481cb109e226496c41cb814a26240798697162e2f5c06c898d096a10bc4c28c350c02072a100c0f3014a262434b8b1717ae03644c68417082a1b346f8925d194617bc3008ad3184a0f240e98807060221bc42785a10962260c347897a83f3029406c898d131226042a0897d0a8623fc07985370332255c19484e721e225ea0ccc0a5110a2624336898111c62c5c0cc81ad18210666052819912f6262458b8bd701b226346f48417002e10fc20d89830d2214d40ca81bb036e24b462182ef03f225048128605051219020ccc411082a037c2938f1e81b3029458b870f01b20a344f182010e6a26241478b170e6a0b040cc840b071a23da0cccb170e6a0b042058199074623da0cccb170e6a25cc16085d712c60dd41e38679058e1aec34c8415082624e416d894f07a2378c45489dd060e0c8419f834103320a1449188cd0fee17bc0e891370e32200c29b80ef099a26da16dcb170e6a24e44b982c112c60dd41e386790d76113420b802908263c641058813102244944588199081a0f4c485813105b6446c63589dd0bf21c640ac8ec885b724e44b1802b002e248c0df828b1e090666190833f05b60664491428f81b2029458b82010e6a2624387828d13c6440c58b873511ed09b619b83cf07121022100cb1701b21c3c14689e3014a262c1009103162e0364387828d13c602944c58201066e271c147826d089a14cc2af84d70f861552147c26d135a02944c58201162e0364387839d1bd2316420d89d70d22085c96a88f884db0364052898b162e1c3c14689e305821c3c1ce80a5131608043499435042f113c2268317079e0bc2100c0a513162c5c06c870f051a278c10b83270401085e19689df12ca03644f48b170e1e0a344f18411124a09b40e88217032a066420785df1275085e4b28673124a0014812821705120a3a100c0a513162c5c06c870f051a278c1ce844f089a105419f82bd0402190c206840b062e0f3c673432d81b202944c58b170e1e0a344f18417082616bc193c313060e43d2147c0a513164f4447c428d8e761cdc4f440d98e1e2c5c14680d9051e139419680e307e225946f4841309b213b427889b9133a233c20d832713ae5104868892507b6277a071c4e5059e038a1f8cb170e6e036414784e5065a37a4209896109b213b427889b51332232c4e983272882434449089db07b701ac217810e865b26b439b89a8851f272c39b89c281b30a3c06c84ed13950366138828f01b22672147c271073a0a34387828f137a139407184f104e2257c27684e5002e00a407384e5134a23240628995082613644d990c9195a10bc74d428f962e09c414683430e1e113c2268411002e00a414784f309da13a446384dd110a268c29689b10a9a257407380c51d6a3abc38885390db61f6c75d890511da17ac31a942a851f0a34147832d158a268a196c39d051a1c3c27280e309ca256c1a1832d032a067c0ce893112320adc88a432d89ca005c138802b065a246415e8005038e4f44475432d92b600ac00b81e901d90a3e35d828d0d3237a420d828f1325038e34f844f089a005c01484f10d0e1d2c36983cf07124b54071833c851f37a420d84810cea09c41ce869f162e104400b802909e2221426c88c312b2039c4c882c7018a11c414788470c96122c2bc85770dbe1f6c0028a691d0d0a3e1938de908361e2c9fe8ad5125e0dac6ff428d8e1e02946f48b1713163c3439b84e5130e25ec137c27109da260c20d8978814b37a458b83e5014a1c3c39c8f0d1b922fdc27684e504e226744d6841b13ad072e58b84170826072c2d98c2503a610bc56984b50a6e4fb2052c0a5162e0f9460c41f997ae07440e78c251bc62b4a052c0a513da2c5c20b8415082609bca20868321a209c44928df113be3b8c4f2832b053607444ba869b09b213c416483bb1372233c07788030faa07e42768bf284df02944eb8de9139613b44ce841b09ca26b2136c96513ae00ac00b892501db) (ReplayFast.packedGroup 6 0x245c19981011332105c20a829b073a056c4ce86890ea2267c1e086af113643541fa826f14c619a4373836b0d12074c4ac81bb0e1624bc1b7896a84df266422786a3261634f42f8899683a70dac344836d06f225ac49785e30e15056e1f287330d4e26640158017003e00a436a8ccb061a1dd444d90d5058e25ac36682cf12b20dec87b8acd077e24bc2fa8901072e0d92080c101122e056c4cd833303a61ccc3b887650eb225e44ce899f078219b4355888f226e2a849f541d38202056c4cd80d9133a09bc0e985e121c1074e48b89950056005c0e188f5125d056e48b839d082e105434f876b09e2136406c88c31322267419880ef0d3a1a046428669133e1ae4363896b05920f1c0ad897903a60ac415c8943125e073c895906083a703644ce869f073a105c20a86810cd21b1c4b586430bc2297c497829506de3e420adc0170582102c05483a7074a023a080c10113361dac3af80d91339040620b841322360afc1ce810101b22674137899502b625e419f840b18d6103431f831714bd056e33780d9133a2c5c0f4815b057e0e74197873d0d5a267c44788910e9e321443590cd12861a340e989590b42414c2f7892f0bc218fa080c1e902b61ccc3b887650eb225e44ce899f065e19b435d83c10d56223c89b93eb0e2604042f7894304e2240429c899109b605f4461426f873a1d9434485dd065a2c5c642899f0e7a25e4160826f01524f0420543938d3e3bda1c6c6c10d0246f2196c417082217742cc432b882e104c01285aa864f18747d3432590d617c441241bb83760c92012c44f002e009400f80290826078c557860e864b105c2088ec4859f105c20a82cf25210c462a18a8a861b1a7c3508774860300047ed42f1882e104c5e142ef86124e02080c5f907950296052841508260404266855b174d029605280d913150af6227841708220af434181b521b90b6e1dd8822858f0cac1dd837115a10af620b841112a1032601980c883ef140c0fb41d1807e074215bc4512585072e18881ca855f00dc9b942a984964f62147c8690fcd0a361be8b64821f0f9408740eb8e7e03aa145c03d083d0a1e2ab8dae850b0114729427185560a1a137c7691e1d09b6340876281b31b5406c4231a61a1f8a10bcf591e210846111916a8403140c32441f9812234ea0fbc65f2405074611d8f7c83970c242654199845a443a087cbaf193903ae30c8bde81c700cca1440dd8452338a06dc4511a5d036606e8b1701c6036460082c101b6037458b80e301b230044e38647227a0cdc205836b06420c1c1ea8f471c29036e06e8b1701c603644e3875b180103660d680e30822104c06c870d1335036606e8b1701b2038c06d80eb07aa029433687411332043c144819908120dac0e5892106661ab4447880f03a2285c32a41d1962e0ad449b87fd1e32258413689708397037415d810e8333105c20983411a1e232c97281cf03a2195482e89da821f2c5c3a080dd01b2038c07583d5014a102c206836b066e343c4b090e51c2e0e8c47940eb93d61d044f340db81c6037406c8de9082e104c1ce80db067e0af4323911b055210344f589e112a60f4c1e782170d2e19b40e9890d12ee03ac1c9869312ce0ca461a81ca81d70af419f82110b16190a06dc0e301ba03ac66081991246247c160866d0d2e0f542088415227a175c205810f06420d0419b836b122222f448981d3058e1ab4447889101b6433447e8abf2246150c79d80bf123205dc32788d5027a12aa0ccc19913360ccc160875b227a102c087892f066e0dac4a187fd12b106660cc8341114d06666608199119a0cc4160913d0816043c19b836b129e258c3fe875b1271066600b801f0332097c160840b0eb602a4053933d0ce2026a0ccc66d03320a2415788bf129607449724199a27a102c19b836b021e24fc872892907462372087d13d060e0f547a340eb81d6038c06e80d9162e27ac62c8927021e259c0cc8953055e102c1b590e5127a0e8c47d419981b203ac58b80e318b2249c087896713d60ccc33680dd1bd2073c0cc834103ee103420482b706d61ff449e41f786661a5c1e983cf121a25dc26d89bb114203cc9d2889a8333249c0e788d125ca0a24145893d0152177c46d410f81b2038c4f5866d073a0374227844d066e09b434888a90da6085c4a9874b081a073c18e8289012a4b9446840eb873a038c06e80d91bd22c5c07589eb0726276462c89270cda043c4548953039e06644b3869309ce085c468840d05124b920ccc19d0332072e27388d08333372c03581f6821f2764493802b002e0cdc5368dcd12cd03ae08780dd1bd21d6c05480eb11b5043e16080dc81c7037406c8de90686066427280e304e213b4453839281c7066427280dd06861a7c06c8de901c62fc4204830d07aa1d2c34184ed0725038e0cc84ed0332139406e80d91bd2104c08780e311260e4c4d789672882434426c84f1124e27844dd88d1064a0f6a087c36b0332139406e83430d3e37a41ea8231073a29ac15d81cb1c5e022c96a8a17129a38c408741cb81ba0dac1a18231057603741a18231033213946f4844d003e104c50b80a1056a026c9a18543282a157c86885330f66043e0e581f9083624bc4a18917021e25620fcc949123a24d4087895e839724644a28931021e256a0ccc0dd158a06640e5899301ba0d0c06c89cf0462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77456045f99f4618b481f426b894e09aa2fac24322c5005685480148be7124421245db8486176a2f8c6c50cd112a625492428bb74eb40a182e90029172603d85070665171e2da86330c1d170e2ad839309f21ad491f457784a215da2d9c07906b2386220ac633082916ae22f8dbe89d316e427445a18b6e347a2ccd257084515de31993888acb157478b42958c6a16d49858294865716d419545618e8a06122a0c5b5115514d692f87bd08d9149e2da8edd06c9147e038800487ff16d424585eb06660eac37f850907fe071a27eccdf1d9913c60488c2889db092409f942c89c304fc27043c5878a4a52274c50b0665132e9d5915f0a1a05ac91044b587c24a5a258c50d186d122e28585bd066511c63d5920e88af1f6428f444f88ba387a226c21d1f8d111618e831702e645d2217ccb91b85107603c8358882f118c70f44158b6a472a209c2891435104637b8aa918bd10167ca8fe51ebe3eb40ae8ed4812f025c7d583ed1f210fe603b834287eb176c2b243f18dfa34b2017c70304aa318c0a2802f08390f7e11583de83ff07fc15e43df8dc20124a218427090215d445d851e87b72944053430384fa0c0a1e6c1330166335419c43cb84ce49e21e4c46920650f1e1a283ba8783117c732409787d2382202fc05f219e025c30843bba616420419943a9a49e00b21d2caf70747022c517433b850a21c419d93ee873f18d412586ed25990e661a28512872314fc2a4877a802f005c426437d802e477a07fc01701fd077600b81dc8207005c08141d5802e07521bdc017208d0d9600b8f1c86b7005c9044359802e27f20dec01703790d1e00b91e6868b005c3614343802e4b2219fc0170bf90ce600b8cc8866b005c83f41ab802e06aa199c01708ad00b600b802c82c308cc0b0432f8a1a34e4524432da57649da195c2570bcd069e11181a6865304ec05d92be819b49140664325a6422162188c01714310c363688366834f4f140d343038d463ed2178c24926790b7641a8665106d0b4663c841e859f088c0d342cda142138c9ba42cb8ea64b2a164d23f15810b1e28092b4857b0624113928723890a5600b91b9152e01e413e92c71e3a29bc36190cf24ae0c6418383130a1e03da149c6270db6461a147c6530a25055e5338157275909c627f80cf09f909be00b91f704a647042c6828f00ee013c2da8d6f109a507462991b310f6063c0e3426d84ce07bc10d844483ff0b2c166877e83af2dc45bf873d1701074e1ef860d2171055e0ed90ce82ab05540ab909e83772a540be89f8836b01ec2888da0819f1a3c40d40cb819e000c06541b3802e04dc28380b319aa33220d6c26b0e0634d20adc01724ba27f48654101857607fa07cc0171b5632fc39640f782ee2b02076c7770ef903a666f8fa481b31a7416486bf0e2622c445987f90bfe1584259842d0b5d029666f8f94812b03a427580e08057052c0a4808b0761005e00b8de880530f541a187570811009629483ad20a9005e0d68016803f04e49944017802e104c51a4017932604044cc802501b2266c052899f0e762c5c00b832f066a0ca44bc88c312b21da42738095133a263c07c80f713220f344804017933626644cf873b162e00ac00b801f005203b44bc82bb0ed20cfc4ce866d0d761aac4478891226e21848a4894307a210141b586e30b8e24bc1d185f481db266c4cc899f0e762c5c20b841507ca1dd4357888f1122226c435880f226e433486a80ed06d6056c4b582d10d8e06cc4ac868d0cd20c5c40f41b382b625ac363836b133e113c0158017003e00a41bc85f5125e14a41cc83a90c26250c4ca82f11496265a0adc36d06de25640d9892e81db0f0439d83f505260a644a1892f03660e644ac896b0ce64fcc16e86bf27c60d641ad871319ae1efc92f40a58202266401280d9133600ac00b801f005203b439987510eba26744bc866d065e1aac447889b101e43540ad80a506120c1419c834512b2230c1bd817d120217d42a1831102ee25ac08b86bd07760d6a0adc28905660aac497894306fa2b3a052c1011332009406c899b01da1d744bc844f082e104c052911b214e265c0eb861112860a4c2f98fa8814b03644cd810113320094076875d12f20cbc3a88733014a263c4ce866d1332113c20b84110d56223c44b886b10ce056c4ca868f2152165c0da85e882b7104c20b911b132e170ca0290571286065497140a5918625e4240817d09f6029448040ed962e1d1c4bc82bb21a50366076899f0eaa0364181899c81db00941a380ed133a1d8486340ed8202113c012870f13321b5415e89950bca170c0dd402582022664209891701da266c0ad899d01b21ccc3b7875512f2267c14d86bb07820cac01289970be218c40cdc4592015056e076899b020226643b08b170606267c39f826d12f103b648b8101133200ac00b815b132a066c4ce81d3162e1d1c39d8979133e0f541d080ed12b1074e4cc87330ea250044cf832b111e0c944cb419b932a04044cc844f0daa03643a08ccb0b86179444d90d503761d744bc8c2303360b1c4ac892f12d60e4444441bb9332267c1958025132e17c4826415b82b604044cc8b1701b21cec4ce899f0d120e74642415b8202266448b815b12f21da43ae899d133e332c44791372292250c1568101089e00ac00b801f0052029c05480010bd2022c2fa415b8e66) (ReplayFast.packedGroup 6 0x3efc2328e2d1a9a38cc7118e29006a016c10841b988ca116401f81b9073a18d402f91b7266e16142c586eb144239720dcc03f0c6a16d40dc8c6f00bd06e60dc805e85e718d413e816b0a1a4a5c444940e837306e403d85b50a0e0d941a184591cba116406041b988b23bac02f81b90b6a0d0c03c845908ca39720e6d32d010200ec79041b98ce210b401f839d08b23efc31a85b519e611941f3827d258e0d94291930b252e06e41798525039a17921f3ce2d1cb638cc01d931907cd148e31a827d252e0d9403c85b505ba10542f280f90a460f84215800f01350bce7df844b0e1a3fd4540403f88b216d401f855300ee094c023805f279a0d0c17984611dd10bce01f855305a6017c0238253267a2fd42058459012e4acc2da807706864f342938fbf0d4a0c7418583170c9a195c3508cfd02ee0bcc443815915c22b641b98ae28a4f00fc2a991f700be011c129933d17ea102c22c80970b6a01dc1a193cd08ca15bc1b293a10a4d15be72d81750c3a056456c455396ce19c201fc05f007e141c1b280a68a3b0bdc34986fd0a6500fe22c8f9d000a2d9c3388459085a00fc0a28c630092080c0ea870d089628ba01fc45916ce19c405383650a0a10b47df83670a3a07bc01f814104063bac5b58f728a3b0d9428283671f7e300c5ff8d691aea0c441a9820303aa13c6386844b1605121e12a93d48863179438a852c84af095c5fa43318e0650cc38a85e481e3122c1dd405f88b2017c80b40c188d2407a02fc46509e216d42e08459085a017c078839d1f3a397431a91ff05ba00146d491bb0bca00ec7b9805b1d4e1b5403f81890f361e7c3d08793211a1474240935301810b7631a827d0b6a4c2c963807914de087c0e6c655219e0c6418380f682af16d48d585e70bd618cc33940f18b82017c2788459085a191c7ce8e5d1fb24b1c6d4844b0e1a167402d8f7301e23efc11492ed224e1e0c2a987a30f361e7c243878710661e4c21882af08c212b4198901f099607349dd8eea81e3116472e8f9d085a4b1c2b78f731b52016c2ce827d1a0633fc2f7824b02ae001416e8189044a4bb421885531632471c3d181eb03e203c43c392868c8f170402f8459085a3f64753870d239d13c627886468cdb22d40d046478b8231fc02f42ef85de44243234653840a194a333cf6f1eba49cc73c46658a2615c423e802c8cc71a2c8d38d1d0955194e33185130ca6165a305c0b50166144a1dcc07b016600b21d1ccaf0c210a562f2828f868a0a3c383405f80be1992137ce251c8e1ec46a7421f80f6496419940d18c324a6a02fc60b01a209bc10f805e846333847c8405f8ce234741b280450cda16d422c842d0406075414a91bb074618cc9858b530e3e017c099868480bf10b42da8b5306ca1b2c2c180450a26199c05a823100be234a1d1cfbf0b6a102c04b8af50bbe178c32a8b0d077219e214ac4590cda19c40ea8203085a112c38683a3052919e61b285b500f24c2c33c8b5314de36aa336c5b500f210b402586711a3a094c1b292610f6a112c386866d2616179c966858b0b0a2d4c1a287070cd20e343a8847508f213d2336c6332202025c5984631806e49d21e2c04b01ce498c1e2426f843e034433886310cda09bc22c8fbf000a3e746d48f731d4e07bc01a805b03120b6408590748d0b243c92c4679a6ea17943458673868a1c1a137c25304dd19b6318804904aa007c137803f88b200147ce8da91ee63a9c77581ef007e016c0c4810b015a514c77f463188b210b4386860da02e32347ec452b8ae200b4226c47d01790a561018af703ab07546d440d181a2199410fc459013a382a068c29501a2086422c852b089a087ca16813f1f8e3e7c1178f32889b14ac22c860d1aaa3e7c2268f748c1b14ac22c8e0c8a571164930866d1a3a3efc1808f4d04463c52180c21d045e3c2a068c29508b2034472f829501a211646de8d1d0c39034622c83010432116421685b50ce2011468e808f026618347df844b0e1a016c33a80d10406075431885750bd6179c857863322022c0c1b78b0683ab337c7ce40d18432011468e8fbf011e04cc2da80790f6a19cca0e85e7068a18cc29590d919f6070406881d5214d19d67ae821d1f2519ce2ba8037083e209c8348673043a3dca339cecb19623d3433783e71f3519b622c8dd30cda37aa338c4591c1519be1b280171665169606193a6852b086422c842d0b4a19bc332839d013a0a54706466f8b4a19bc22c842d1cb239147118d4d0e1a1ec2337c459085a1c3404e8df91b82350a2d2c5a508b23e7422c800504363dca336c21b1bc1199622c8e5c8c6300dc936841e8b4b18c4053821908b21694813826fa85a01e402788690b1a47042da91ab15664794a0e84750c660d14383887b187607040e38513031a09bc18582068b4b086403c804f1bd6307c7068c1d1bc216348e085b52356479410e85eb08ea3efc1a282eb0cd20bbc884818f0ae61694323cbdd038d18c631884590c8e397232ac313219e442a323c4591c160c0410c807908b20b4c2da83330caa405c216870d08b2191c32446558b6a47dc31993230dca20f498585e7274e143c0a546499d021ec47c94647885a1c3402d845910f23a2c7ef91fb021618fe3ca912f17d518c622c8da88c3b38e4719821d1f7d18366be8fbf043a35d22ffc5b91cf917f60378db683bb)) (q (ReplayFast.packedGroup 6 0x39c4519419181f2029a077c441042a16d4985801900ee4854288850d01f211040c885e7196615d434490f304062ff42b3910b0c22183c1c6875304fe08ec077832b08be39041178e3a84ff01849d1827f2636134426f84c306760c7c17b834a8323006403b92150a1a03e410c81910aea0cac8ae4191883a00642da930b00ee485428680f9088217940c88bfd0de21a2c346833b0406022c53c85f907463fbc3168f94874715ec0f7862d178e28c20c8c5a30ae606441d1441d803201dc90a850d01f211042da808b08f6178c25986f10d161a342af833b040629e42fc841d0aa7111c9398a3319be3a0a259d30b0a221c1c5fe8c6d0b4615cc40f8611004e0264094447b803201dc90a808b043216d498580f908821794772850d0aea0cac23d8bfd0d221a3c7d68f9510e207bc74782d9145111ee03093a32636135c20ec0a514650cae52b80e988b603a207cc01901f20b7604e825788be354207cc01900ee485422085b50c6a4c2c1268cb3068a179c34487070a4a027407c823b0a2611d43298449288508ee2da930b0882087c0e6c45f1c9103e62da8635049a179c2ba8077242a32cc04e83c101df00d4223841f105a423460440ed8c6a09f4317888d252e0f849654019800a0b7401f80191fed03465fe921480330b74705801901a223a4051801901f20e741b285030a0a32a434c40d181a2028c06882dd003216d431a839d261603b420e80c11cb903b61ce80190c6a034416e8fbf047603bc7228f5d031207349ee846904be19c47eb40d185ba3efc11d803b003203e407681d501da0b747df825701da0d94281850519520b746808f9d2056495c23d83eb065603443d140ed873a03b200cc019015103e616e80ef1fb1006616e8e0b01de0b742598d8d1b4a03e46a685b50c6a4c2c1ce84690032369a10ac4490aa503e601d86350b6a01e4030827d0c5e026c94b815107c203e403f82a90f461e849c98fbf0f0e44bc11d81831aea0dc410a44b385ba03bc25945538b6a4c2c03d821f23ca17942138423001e1a2c21d85a317f9150629d8fd689673f64628803b01021e8489784b31cba16d431a930b073a11a400c901e896709f4446815120da494475340ef85ba382c07780a9073a19da077c2dd1c160b746d480ef0151108617386b30d2903be16e80a10c6a09f494b870f00c2026c0a892c70b4616a42da930b202e22743cd880b01de10fc9ae938b095a14ec80f40ef913a1e84846912f0f36202c681870f02a20e7431a8069007e21e43c191270aea15fc2bc8481090603bc80f87230a8248fa077c51b0a76060436a80ef096617b4425824b0ff21b647df42dd85ba0012195c5b50655107647486350b6a0d6428086470ce200842c4858327ae17c4375944e85bb0b7420e855285bb116c2d9841d05ba028c47486350842110470c8dc71bea37941ac867104460d4c9eb892a8b6710742d982dc883b116c34b82dd007e400c20e8d3a8d47140c28286991da91a7628185050d32392234dc5b506660d6428285030d351a5e16e869701510cae2f2870306551a6e7f28699a4ae11ca34bc4410cef03b469d467186b200842da930b252e184439185a307e217c2323c359004600842da930b0bca1bf43758c150be103b62da8635261601e4963827d06ca168c4468503068e47648ed8ebf0d0617a415a855d01d90b7616e80048c5f18d431742dd88b619c40fc82dc877b00647f042dd85ba0ef405486351cca40cc317c27d06ca22342a49296877b028422d83bc8a9748dc42f43bd8ce200ec16e862f015232a403c84410b6a18d413e92c7252e22342d48db50a8605ac91f85490a9601fc19091e526ba1e843ce8d91087e423441c83bd272518be16e8671015209f431a9297111a0f840a892c70b5232a403c803b088216d42f7862f18ba0b242a4854302d6152c19091e500fe4d743d0879d087e44bc846883908da4e4c1de8ad71fdd0ef623682890f06191c12582b5111205345328a95150a0ef4411462f851200ec2e08d291a4a01fc3d0912f211a41b40c18eb524a23f942238659224e146c3a290450c5e21fc33b8783090615d42bc87f90fae1b647e146719c26116c16e85ab1a9200d40548ca900f211042da863504fa4b1c309888d0b52168c70c872302a2152491f854b02d647949ae8dc71bfa10fc64d92751b8612042a0c0c3022631cc35986688033428c224800f00322ca216ec2dd007e3ffa16ec5530d0a02a401d803f0d0e116c16e844704fa18d42a0807f0f421e0c8468c770ce2191a16ec441007e3f3c31a85b505ba2de42f24687807e36722a0d0030a824032342c03f0cf334ec701467184963eda332c03f1fed196697792ec8cab194c2f583450add193621c8a1f098614aa14ccaeb15ba0a6457340cd85b229ca021c04305b22d3c24480cc8c8f15d4549461d8c3a3c4c78d821d1e11187630e8f5304363e4230ec223045e3d2a2cec6330b6a4d8432985e50dca15be332851308f204922a9c03f1c05149e22d845f1c9d14962da8c530665148e326865887cf0d1486c42118bda4aec95041b988f2144a02fc50706c900fe2da8459007e18d41ce81b900ee027412691b9152e1a2410880470b0a017c17883c725662fd46788fbf08ca353472d8e231cc638a408583ed13ed084601f81b9049a027431a84590b6a017c63792b319e2) (ReplayFast.packedGroup 6 0x6402180a508820e341a582550b6a01dc1998509091634740308ca914021fac2d186690dfe17a430c80f908d90d2e2208043014a0d2c1c6c01904aa034ca0b80a681a716d403b83330a1218d48dc930b01a50d2e00c8043107a34741a5838d1ce240fc7f08fa3088e0a9431f8072871b0d2c00c85b500ee0294199848b0086095468e84410c6a46e454b930b0aea1bfc1dd85a30c1e151498d805308820ef415293308697006405280430696029c00c8043014a0d2c01a85b500ee0ccc284848b06b620f412a8d1d088201846548b1d1402168c33486ff0bd22da4301857523161a44341888d02a2151c29f8439087e11ec27c810720f201cc1d88791069a1ee4414811d083e3b521a5c0350b6a01dc1998509091609542208635013a2a5c98586ff0cd2168c3078545086e10fc173c8570399029605292f681f320e47dd88291b22357c7b384890aea4a2c28b40a5807e02947ff80a50032010c68e803f01f2012400f82cda0063b7c65c8e9a81f3029400c8043007e347422d80f8814b0064021844101260294053826588920992152c10b1d5d09960308049003e01dc90a8d1d0c990296052819f88b640ca052c019008620f42af883d0882024c03b92150b6a080c13280a51f2a067c32981391465067e12a8af9043617ac587819f15fe4fc458483f31ec509962208093006a095468e85b5088e09940f78af904ff086c8a8426584ca186442b426597ca1224741409380ee485441e82550b6a18d41cf91b9152e4c2c65586ff0b46165c5fe8669009211d42b784352885010e02180930d0d03a66b38d831ae6088c85789f28127006422080e9041601dc0498043007e099402482a519da2ca421f827e854b00fc02180931ca109fe7cb91f91ed1082e2da80770666122c31a824d2616082a132c70d1f2e3da48fc8e5081f33a648ac8fcc812700fc0218d9d01f2024c00c836501d20d6c186803f008602741018f9703de00641ad844100ee00fc6768edf1ed229bc1a982cd160903e6021803f1f6d03a601f80430ff5024e0218019007e027430e82030e1a112c7cb81ef0749010e02180f901d209fc1ad8d7f1b1235446b58d7904ca0fa4049427f8086505c07c80e9008636246d88441003201dc90a8509091632a450085a30cd216a41018b1d06b64e3425f843f022236446b587af1abd064631982a48223128c088831f0d660b9c08984f918820d2a021c043032108c6030827e842b16d43198c6d1cad010e00c806100ee4854021821500921124928864c842b010c07c80e9042a08c411dcd7f1af236d40ae8d6a842b010c00c80f90406085411d427f861e135c21e423b8816157c11d421580ee485432980610c660e8c2ce40439952110400c85b5042a006407c820301d2010c205855f012e2c241188d7f045e2cd40458a5c808700642208077242a0a1407480f9040616d4319827f071a010c2f28ec30aea35fc98f84af1b2109fe31985b518da006403b92151952018499185e70de22ff42b393a32636183c30884dd0ea609fa021c2030882022c1c6804314650e3603b9215011618cc2da85e30de212ca021c077242a18cc2da85e5071a135c0928042871b287c021c56b00c236c404488d3015636246c880431abd0a160998284841714941c640efa42a112432640e9832203a4a0b80ee82072c7465485a90c060b22077c01901d203bc10581032346177c0a5942c8207006403b921501de0184024856f0d9616d40f185710a56040c14ac44926b9082e92880e981f2006403b921501de01841018ca9088217bc14a8633083a03a458e80170a1228040a5840b17b616a42d186030c02493c1648669111a0c240a885470a7e02f49ae88d3087e0224359820b08f7337c76184fd014a326c741420b944e28b45158a3f144a082c1b78a37102d107614a863301f2006403b9215040632a4220840b01d22c7400b8509140216a42d18603059219a417381130d660d2a19dc40b0406022c1478cdf09fa08c47d58f4f07da361a147c40b012e28b2074c2950c6603e400c8077242a03bc10185b50ca6157c14785eb011603a4519429581f2006403b921501de11042da833b00ee485432982950747022495d433b963a005c5ed82a506760e362f390f319650cee20582030676337c27e82311f563d3c1f6808b1b0d0cee10c840b067615d452b808b081628ac5168d2b1bad0cee2f287070d02022c51c8a2b145a28ec3a38dd6854b006403b85b50e3e171c2d180f10de2179434182a4852b018403b92150b6a194c2ce829481df03e4053801901de11042da8ca9042b087c8d140ef81de18cc00c8077242a03e410a82030a1a0cec30c850d071a0e8c1e08447006a2f8c2ba8b690daa21f468d43a3808a04cc047438d840617841e0857b03de30fc22f8e430dbe39b210ac0f901de080c319801900ee4854286821506750a166548061071a2ff49d1931b09be1344142433b8abe102c052823b812e2c2210ac0ef0c3200d42238a4d088e006403b92150a1a03bc319855f01f2080c288823b042a2da486c91a706760e8c20e8fc1045e3e8a20ec55f20dd0e8e22d92731d6908560308203011608541c6c5110a1a182c02291ef11a6493c43a423b803201dc90a850d01de18cc2af8ca900c203e41018511088216d45fe870727464c6c2f584df0116134414282158aa6))) (q (q (ReplayFast.packedGroup 6 0x48640824193897e15520c8c0ff163e0a345ba83731709058e05982471a7e31241084127824e1e0c22d8fe8824f116c70d40eb975e17dc5d480eb0e822ec2088c1fd242606aa05bc5b50c6a4c2c1238013004e02dc05d81bf038e4e9c0fe8d8504ee1c92081c32d0bd903ee31a827b01f503fe1f28b6d163d010e02180a081f74a5c1ea82c2814b0bec909843880bf02cc03d82ed05ca2ff466a9277242606f42f640438032091c31a819500f2018413e888d252e0f84444805f029a021c07d8029803218d413e9297111222341f090b5048e0a241ce819503f61c8c62e816f0a860b0c9ac8029210e31cc8d38043014a3f2a07dc177061203eca2b80ff148602f49b140ff837a294c2f640bd8e660a2452182bb0ea600a4052c37f05f2296451281e11481021e13e888d0c6a4a5c1f08019216a091c03c85b526160e7404387230592169469f408780960f84123817701fe0e040d881a90bda0b2c161405f803218d413e9297111222341f090b5048e16d4985839d23fe05ac913816503fa0b0c2019359210e157c96581c10aea017c05e83c5010e120422d8d471aee02946c740bd829e077a043c019216a16d431a930b073a09f44469227048e07f41618403252e0f849ac8165210e05ac1f2815123fe0f14240845b010d02961148c96810f021c418939b1fc9021e3e5818280bf09f4446816b28ad010e0a781d88033006402186648033006402f8077242a14142da8cd9010e347412a81450e062294049c08d06d2023418283cf21860eda046c3b507660cdc86140878032017c04380a700863efc00c805f010e075410185b519b201dc90a830d011a3c547858ec106020d4c0748af2811b006402f80431f7e021c0ea8203011a2fd404983010149024e04b840b15e902360218d01003201dc2da805f19b20184049808d087e287c9d1935d032603f4044802c811b006402f85b519b2022c021808703aa080c04680430032017c04381d504060a3c65480610dee2d142b284d1263502360308077143e4e8c9ae8a2f032603f4046802c8127017c00c81410086021c0ea8203093a15941474087873a0b7202fc0431b52001402f80a70032024c0308087180a0e3413240878032010c02f8d010126049c41e82551a3a07541018077242a021c329811116d210fc1a281b926b9021e65480610032095468e8077242a16d42458b1d0a1228041b485a3249e19a437f85eb19661a4408183b50612021c05e802c824f017c0538093003204e4021805f003e01246808077242a143441e82551a3a075410185b51952044421f93a3061e2ff437f85eb19661a4430183b5024e2232088c55f0cce03bc10d8af881df19247cc40e9811628aa049c093000902961118f4c8127024c02f80a6812703a402f809324a2018400c8c050086075410180a50322052c14740a580c20064024807701dd024e0308093014a1fac08840938086017c7df81d50125044600c804300be340465481d5040601dc90a80a509162c740c885091402025c20585a90b462c1c33484330221029602180e90032011402f8d0100ee48541868061014a167419d40e980be029c00c8077242a143c28880431f7e017c0308ca901d230142248c8281d307540498045050a04cc4874093806a024c7c98f5d0cea3a2c060c3e903120b6408581851f060682049c035202e3dcc7538b4f0312088c16c832480bf00641ce809d049a46e454b86890c6a01dc90a80430b6a030468e809306b60e34078805f0b46183c2a28437087e282c76992551d15030600c839d0416010c04e80c100bf3974021c0050476006403b804306b200fc0748c7d00ee0d6429385b504aa22942ba933d009223a468e807706b2017c13f40e9847600fc6ce803f0476006403b804306b2149c00c83650086017c186803f047603a4101844119da3edc7b48edf1f2e0c441a981ef09e103a603b8359013a33c41268a9702ea4acc1668d9b1ace352c0b180e88477001400c844100860b742da832b0476095499e88a50092148c05385b5090e186412a88a50e06051468e844100ee48542818cd906b20e8c21f93a326ba0c3c1a384c30c061a4444681e5076d0e8e6da8d6b0a6a357a11dc01900860cac22082dd00ee16d466c835904763622195c01900860cac2da8255114a15d499e80491a3a110416e8cd900ee0d6413fc34b04fe15ea1a5ce8f1fca32e476a427f83de09fc52b432b8b6a0064220804305ba0d2c03b9215171a0cac223869b08d21a721a5c01900ee48542da804319b232a422082dd0a061414195843f088e1a6c3518c831f5a3e540ae8f5e8657006402187170656006403b92150b6a010c66c830d08820b7410183590af607bc1a5822f04363d521a5c40b012e2c048bc862d1bad0cae00c804300ee16d466c844105ba0d642028bf5043210542ba844105ba01dc1ac832a85bb01dc90a83590b6a18d41268a9726162fd48ec85a3195503e637f85ea81a71b441b1404380860012052c061003201dc90a85b5008a0a1432a4043807e03e46ce80f90032010c052883d00ee00fc06982dd00920d2c220843f19da2ca21a5d00d1f2e3da431681ef07e6086c8bc42dd9ffe347474d91591f9d034e01a80f9003211040218255014a16d41ad8d1d007e18d404e80d30e1a0b9c74b8edb24aa393207cc34b1b6200641a582dd014e) (ReplayFast.packedGroup 6 0x144c25586d1076206f409380fd01ea13e2021c019005209440438063002202d404f858d0aea028c02182e907621b44068c1d706d102d604380b18b6a4d841b290be80c700640148251196e16d403d9215017a143c288839d17fa4e9c07c4011810e00640148251013e16d403185eb0dfe1bb411d8011242a008e2898479024a082c85381c1075647dc05440118022008c4e681c322124b2a031c087003200a412885b50aea163406880b10daa1bb429085dd0f6a4c2c86293a7242a11f423c88b9014e018402f935d035606f417f861300c64864146406384a202640d8888309e602d406b862d052e018a06bc57b01de35f2031cb4900c502c600c802904a2027c96680b1242a162c04380a70372035c076c88521f60ec418286d106d1034600c80870052094404f843f154e034437685210f6a4e9c862921508f211d421f828f277213da068c0870052034468e80a881a300640148251013e02c490a843f010e029c030935d08f203f428981bd0da20ec2058c01100462e1c4e24087803200a4128809f0abe021a021c1630085021e00c8cb70b6a18d4985839d236e162c06893370052094404f80ed23fe021c68e80b102c60bb407d8ef51d6640e465c8db281f7117c22d826e816300641ce85b50c6a4c2c8db8029073e4e9c0438077242a11d423c93371a3a32dc2c580d104a2027c07691ff016218d40d892cb062a03ec888820a81631b542ba90c7069213dc21f80b104ee018c0818ee71cb249547514103820600dc42b410388d2391205acb9f15d605f450a40b184ae0d2c01b82e71de63abc65c9032810f00642da863526160e748db857500520e7c9d38251013e47fc13d8163008602d42da863526160e7400c80b1010e04446c284530992040a13dc27b00320e742da8635261646dc014839f274e270490a847d022316d431a930b073a00640588111010d0a3e21f84f484f7006431a91b70052094404f9441010d09de6c68da524e6356211dc8850d6e07020b1c1632055075e1ec8b1a83532f445e78739173d048e909927d063d040e249847e810f021c7e240639d4a405459f8fd680530064081858b005201dc90a825323ee32dc03182d3014e0184654866f01a2052c18681230c66177488081b9051e157c0c881a901ae3f2a0dcc605251e36aa0d4cc13288243ec1428c4a82470064654866f00c201dc90a804704a616d42f4805f068a182c0dc88b911a606f493540638032040c2c5802923ee01dc65b85b50c6a4cdc1ce930b068a034433490f3029602d403182e5037a06a49094063803201dc023858b266e0d141ce8cb70b6a18d49858669016a22e490a847504a6039c03181ab01f64862031c5b50c6a4c2c0238253003a018c0df8d8505561c8494b4103805201dc90a8019008e094c8fb85b5283a46dc2f38157068a18cc13b91a70e0e4364884827b0cd64b7c0e3881f020606348538cfb0b6a179c3199101003246dc0ca803f0b8217bc053814b02460cd4446855f0c060c3c21f82cb04760b7416a81d706f22e72176cead176e3f7a16ec23b05ba158c2c088650b3d0b765c4837316f50b567d5821d1ec639fc9398f7e8597515c7df4127837a113490a4043824e010a06ac0d505090a3e06a81bc851b006402585b52616162c65b837d078e0d1430581b901cd0a160098b4084ff1cd45e840d180f6034213dd14b024a137450f42778bc20f9c0e0426597062dcc1ba8baa814b287c052423b96562c8c1b68b348437004401181c28423120427c420b88f211d427c41e381fa00b20f0ca9f153a1cd454d405f80be2c6a0efcaab03be2f4c3a38ba283bf1d143a08ba0836f1cdc5d241639fde111c6dd414d955a29d4548412f891e29c453e837114e5041658a8ab71625040e300848d0879037e0b48d2681af2a8c64c8bd30e722e8205ecca9171902de0f182830c25017e1f083dd0c2500a601480a88087384480e8ead23ea3f7a014c5b50c6a4c2c1ce8019048e32dc0588029029a053c03d80b3009622e402180df01ae0bb41728bfd24260dec2f6821102c60bec84d86690dca22142af84f8808700a40a7814d00be010c050807b00320e742da86352616012c12380b3016204440df801d0aea22e48ff827d05e6223494b82c302a2489c3878341078a120405b843f017a37e46c68fd501c34bf444e40bd8f06381c3188d42816f006421c84ad016e37e46c6854b0a8102de2ba8c9305a9017e00c8029029a01ec0a7804b016622e405885b50c6a4c2c1ce82471a7e084491380a0805302c402f8028816318d413d80a1096a223202fc05f0032091c31a80b10bda162c0db90e7012902c652990ff03fa0256161808784fa0282014c05f00863efc1ce8019048e18d40ca80a104fa00a444692971112290c04380bd0811021e184840302ee36ac05b812e80bf16d431a930b073a017c189830504f602844469227010d017e00c80431f7e16d431a930b073a091c65b80b10206025402f82e517b6484c0de845511be235c1b788e107421d4c89f81e30209025600c804b048e0e742da8635261602c4070809503b3287c90c41038032091c1ce85b50c6a4c2c0588103010e02820dcc493274d06c66108bd9179a1cf45cf41a98c6a09ec94b872121ad06865428a4f06de2a52058c04b0036009c0588d85037e0b9418f82772251041618f92130986)) (q (ReplayFast.packedGroup 6 0xe74381824b18de31ec2dc80431a3a06dc9e782f1028a0c7418b808d013a004c0bd90b106d1010e2338c6f0b6e16e4125839d0006345470780431d5639f4a19922f1ddd04a622d8fd881b7116c39980030abe036c7df83ed02520634205897f03761b7c5d1910518421a0433941bba036188c7cc412988b604a4233800302af11a404e8e608253071c22d80db1f7e119c001901b1c1e1b7c16240db8e66157c22d800303b6055c233800320363e841f980db1c1e0b1479192ed0daa3aac3d0912f1cde46345f58eef02a2041c09a80b30fc206ec094838b1965036e0018d151a3a09547558b4f095e21442ba90690bda179c92f86ff1dde04e406d838f1529055e3998f931fba188c1f9871102ad076e399855f08b6000c12581db03be1c4480d8fdd03e6383c68e81e683e71c4401e8abb1b5a227479193930f423aac39c912f026a060c0ac8eee83bf1ccc0ab8bd107ca44149f681df15960b0a0edc45b038e076c68e846703cf0e74001901b1a2a36b47559273095e10fc22185751ff6324423484bb26ba39820edc1c708b6119c001824b2036383c01e8dad113a3c8c9c987a11d561b543a2912f1966060c0a881590fc23bba0e3c45b0006119c7ee41b99e621ca43658332836f121c0a2825525622a0a0c6c40b012e2e7a0b1cbd11012441407c81de82bf441418280bd24f617920adc0031fd9055e5e88809173d049e001902882231b7c9c940fb81f604447ce412396aa2d6439a8b568223188c8144103825604b41ca828481f718b43108fa881a7034c5ed807b066503e63978729060a193c87d40f58ab64d2a079c28115f903c66548c4681df157420840ed8a060ca206cc67d2581010e5f0804281a31d140db40cf8d4a033a05bc6371d8d02c6400815a8033142400c40a38b0a168204fc49d19ed025603d8f3c810f012c3c64063873a174a021c14303e900fe2ad8ab0804f0c8c4404021995207ca00cc0b9098d000e2da80b7000618cc00c809f01a1000e01f80030146010c00c8027010e01dc8fb83a7081646dc0318020810f000c01f80a30086036400c8027016201e42da8635048e09f41a783a10c260aec96581c100c716d42c2858b0bba03c2013c03f0006028c0218019013e021c04a807723ee094c1ac84e9236e21ec0e0802701de03b2013c019012a011c04f8253010e01dc1ac803f0006028c02184e923ee21ec0e3818d004e07042da83330a120d6c8db866301de429c031887281db013c1ff8156812b025401f8003003202c605880ec81df0c2c18d820681db3fdc6ce900d1f2e3da4701862d08da00c42e84095810e16d431a930b0032091c01f80030146036413e92c7012a076c2d881fd0591034665a80a8816f027c8db8018813f00fc00180a3008600642da85850b16177404380f1013e01e433c40a38882336a021c003003216d404380a3008618cc38f834f16a615dc06880b70ab60852068c635048e17b2051c087008618cc9b6409f8b6a01dc0784043800600642da8043089647fc2c6809e808700642da80a3283a14f400c80a3010e010c03c8359000602c401f85ed048e09448068fb71f2e3ffc06886df1781028e00c8ecf010e010c00180b1007e15d405186190cde2fec6638cdd006e2f8a051c0190b161614043804300f216d40784043803216d4021941d21f2028c2f6404381da18d400c80870b6a43e403b8333171a010a076c019259a094c051c24701450366001868481af0da41d992ad029103463168ff6817b0fac13240b58d421b2c334847908ea13ea058c43f1d9e1c3204ccbbf177a1cd45dd4087807e000c010c7fb1fed000e1ce80210006006465b85b5010e026486091d88133006400180210b6a026404fd41d0151026600c8087196e162c5cd80b08043000c00c85b50c6a46dc9858020810f0c5c2da831b19524c2c98b86350505008600c858b196e16d499b839d0dd647645cd93a71cfa00848f1406384a238fc1ff91f680bf057c62a402982d60cba011cbcd04fe2f3a001c0190052094465b85b50006008c02f85eb073a1bfc3768063010e1314284812526c2081c10d40638b6a006412885eb0dda1bfc1ce8cb7061619a428480b080bf008c001801900c60e7402f4087817a19a202fc05f0145018e00c82d3014e017e654866e8087142451e4023800600641ce80230b6a18d49858077242a122c59991b68047000c31780a0800700640148251013e157c0014011943e2a9c09140038046018c00880190052094404f85b5008601dc8fb8d1d014e48541d385d7283a4b342ba858d0b1618643b6805f087e000a02fc30f26ba180c23c888d0956239498140038c1a11b441c87b900be2f8c00180370082354c9168d5c80bf0d2c22d8d8e808702a4011c011003200a4128809f0b6a18d41cf81e7055a184a008c0190052094404f855f010e018c00c802904a2027c2da80110bd61bfc376823b004602c2008c087003200a4128809f00c600447d585b50bde16340b180b500861bb42ee8513195611bc23c84750b5202a48fb8d1d014e0eac1cd805f05fe184c04c829905da03445e28b7d17922e7c5e88b8b0cfe03cc1df80d881a317e47f792731d79010e0438063016a114c00c802904a2029c03080430cbe11f40de80d10761010e014801904a2027c04380630b1602d402180a701da018468e84530b1a) (q (ReplayFast.packedGroup 6 0x9de553820c812b117404a420d8b120832069c3630d9e034a032c44900ca428a11dc4490be5071e22c81c6841b47b410f409580720254106823b282e09c622d90428477066c106c039012a083411d845b013a505c70c423b84fa22340a89417113a1e8422d912f20da494475a420d812a083422c809d1c05083601c80950476116c018820d08b222743d0908d04fa0e748068ced200618dc8b4871f1f72146c0fa8fb70daa1ac44aa423b8476116ca0b8003208108ee22c823a84df42b49ba4095812a00e2106c6db2725025604a80a081af035c7dc4095812a117c1064065a2e201948df420d9cd6083422c8e5124a2389a106c20d030909962249443214201dc8b8848b190108361ce8cb900ee30e4733844922e2122c8508c812885025604a820c84c7000c77d423b80064022106c45f1cd6000c7344095812a117c71b4095812a117c7154095841a025211ac50d0799083622f84591ca211241ef4095812a294411a8a51041908d622c8fb70b82112463391712142510c2b6917e812b294404a820d9f8611a47214095873a4a7422484bf2142510c553858f092202520adcfcf0fd63f9206bc3530f8100e60258038817f0914023850d00ee02cc099889f2476335445c816706c6193c32e86610b2234fa025c09d039900e66fe8d9108ba00e40ad8234807336440e6803908ba056c7f68feb16ba09f444e87a1225e0244106888d017e05440c18181021a042444e87a30f0e1f44018836b000a3334668823f05263d7c11f8189238a0af456781cf104219b44e440398072035c6fe8d91039a117422c8fcf113a1e6c83487a30f0e012c030823500063ebc7b082291fce28042ca83b90f4e3b5a11ac89d0f4242347d68fb91fd5035e6fe80a10072117406b8d571b0236548a980030f42364c8468fb881af14540a78459113a1e8489780d704fa3f3c106c88d02a241b474740d7913a1e8489784591f5e3a4c7e9810b20da05444468f61054e08a452789f109de136c9ae4039814237f41ce803908ba1164174804b01ae35c46c58d9500c2000c13e809b1b26054411680830f361e84834912f211a06040838c691aca1464131811a81af22743d0912f08b2077c7f68fcf04fa42d444681510302420c28a889d0f42423403c824308b6146c7f286d502e248fc24583fd01ad00e66fe839d08ba028422c820d00723a24749806104fa026c0b5845b1d1900e6106851508b2090c01c8fed04fa08d46c590b5111a03c41fe82e116f212da11ad1530f4244bc22c906d02a222347e7420d8a2a116412181491d1e454c3cd879f0f4241a43d6908d046a000c13e823b02a222341068f5a8477454c3d0912f225a41b46b2420d8072223404d8fd11da2014c11680ad114629041068780846b00e46ca8ed7021602b428d8f39018e1b54944421b8bd61be410342158a1a31d2105c4591ffd081e32180030c81078e21c93b703c507d622880f5142107ce7098dc71936370a0f3c4590092494c7cb41df9952331a0edc0011aa1061622c8e5082bb0b5c07140db82ba116c0c28fd90002036c0ae41c788be39420c2c18508b605720ddc4591c05049e6548be9024d06de9ae93a309761bd20c6d3a91f710616054807702ba061422490a12886127c8158d011a0a036c093c06126ba0c3c60984cf09aa159c0938270830b05742308ff682f7182421e417580624e4a0aecfa52082407c0ae8fe50002117c73341638892057e8509443061e159c8bf415d8152407c3158459200636d4224925128863ad4085815726ba029a0abc4cf09aa2852094c473212e0c3a093c345099e1dcc36480b5066503ee2ae8c8681b711a472e40d188ce116c09340cd96ae1cd45aa40bd8e66058a046c0d116de2e8a02fc0130849010e6dc8efd19723aea012c003004a407c22e9042804b1ccc001845b01b6010c012805f1f7e102c04b80bd0a0e04ec8fb80c50366147407d8711011a3c540668e8081f73cd40668eaa818b04ec2839157014e42c40b48338817b3efc00184671f423bbc0ae8f7680bf1c0c98781b70d3e017a012c1290086036c22d8467004902363998623175a1cbc3988f3102bd017e399830b062e1a8420680ea804b1ccc0018fa11a22345470783f300be3bbc2838157011a086499681750f423efc205912f030606140a891891d5605ec012872f0e623cc488283050bca49ec07d80bc804b1ccc54f802510ee03ac5ca833d018a2dda0bdcba51e624414218408d800620340468fbf081608d459e415780063e8402f8eef07e6345468887330e1e055c10c932d0f461e8440e912f02ea3efc2058183030a054429c91891d5605ec07d8a991732009426c8bae82f71ccc205818d01a230845cb838709a603145c74175a8664ac4198415787e61ccc0468fbf081608d459a8a47166e14a439b8b3a811b1c0ca19813d27aa17b4100868f23d9017e65d8e6e8087036c22d87330006010c7df83ed011a055c388809d00060934406805f0276455c8588a8f27be2a7a02fcfbf0006017c0ba81bb02f5023606d845b011a04a2090cb3d14b64b542948121164e2d7c1ba8b2e80431274010408d8086000c7df8467011906ee4068adf144614a42f48aef0b9a0ddc572417b80be05d40bd880915cd05ee02f817515d902361f68e0f1b5a4bb43d0912f030606140a8815902163bbc8c48eaa8087) (ReplayFast.packedGroup 6 0x2fe67280bf1f8e037470e4113a0d23e347808d0b16862f5206ecf87000a037477d40bf80c232a422392bd186602fc13e92a91402168c2d480e785920b1425f872301cd02fe6f38df704c23762050c72301ce0b22025c04b08be044a025c45f073a00e4050850100ee05e42ab845922e6012c0a380bf0309012e0258e5482f317bc0258184817f155c28091131ac205e416240a19a7616aa02bc0031c3d00fe223857d2112089c3e39331105e295c0e780570f0e0a5a01cc039013a0284001845f1cd200641e0845f007e117c1e080a1007202fc089c45b1ccd02fe00c81850226000c20c8e371aaa02fc72180991c55044e0028019088e00dc20c8003267e107c415883b209e20b4846840f1cda3ee471b8e43044e156c1248b4a8143117c22e8e6a807f45647134039803200e400180a1257a356c01c80190006028422c92bd20120e7400c80390142067c22380031a7609f495e803719522234500815102d616a403f923f0f061e6c3d0832120d244bc84686590306146c30c83e505b61d1408e8f03271a044c01f419fa57a067a089c6b50721028600c8039073a16ac69b80031c3a11647018e1304fa32a458e888d140216a416484bf02d6054401b844703e6044c93a84810b8638848278f6d25f500e605080390032113c0ef943b08ba066c1388447239e3aec0f3816b275630f40eb41e7888e00dc03f879f0f421e74415908d1072107c2ba81e704962ba20f3c447006e01fc3cf882b083e15d43d0908d0f3641a43d187870cb2146c30c86d50bda08647c48efd0f4e3f220ebd3e103ad077e22e903c83af01840b58c65042a22348e985ec814334ec227403980324af42274019807200647ca40398142006401c41cd84ee078a087c5c102c5028600c80a88073079c01c80191f45012e08780a0803300646c8801900960a0a032c2bd20ed012e14080198032012c032414780ee0d0c24585570b7639f49c1406588b2117c04e8e50809700e400c8065028e012a0cfc0032075051e1ce8049013a494c0a341818092112411d90a1154e09fa0abc6a91d5d051e7328d2104ca0f22032c019013a071c00c803900c9048622e8fec80cb01940e6410f8276141c66784bf0aae319c975917324d2330a050c077097e14042228287058a0ccc89c83e1158e05cc18c929880cb01249298e650892012492990a100ca0f2200cc2a902ae116400c839d007202847e7915d04fa2234030845903be000c25f8b1d0fd6049498d923f021e3f8c16282c70e463fc40738def05fa3a42087c4bf1fc20b1c44e879d1072413c7f740e78aae030c90c8d0680330e7401c82a902ae028407380030416006422c87fa803309f403c85570a022fe474291730b76043c00c814702d632f48cb80d2803301e424585010aae45cc5fc85bb1d0a1264926827d0dde1bec8d083a7075a12e400c80130036153421592a9067e49246c282c2821f1264926889524464922073c27d00f2000c0308ca908922234a0b843b2746060406f80e72076126423990010a0e492445791e51d3e48ac88c85fb0c0e0aec7e38b2504ba043c066c121019a1cdc39d8b5a81cf000c65484492746287c03080df04fa03c4073819f093211cc80085070aea492491591191e0e22743d1914f0fa2172c31383fb1f160a3475e419f800632a422493a3143e018406f827d01e2039c13e888d02a23abc1528c8a81cf0134250921901660b4c21480e70d22164a0c0c27d111a0544a0b8003033e075c876889d0f4244bc0c0810b1d6d075e22d9034833f09f4446844926ba130ca0b817703ae0c140f293a300c210ec001819f093211cc87690010aea04548619249115e13fc2ae823d22f61e8c8a7845b0b96189c822423d84320ec4783419fa82e067a0abc039055237f41658e130376000c62d90ed24a61124239804f27464d7470e80030b261a4492484990006055c6e1800511e2446408584db047a37d412e82d9140504de2538507026e29fc90342d38942447a165c2cb03750b3e83490951e7d0b2e7098c5b176636fa154c039073a0aa416584591fc23f3c7f6845903be0b3c15b84671fc90b3e6198fea856f01e428084e9066616dc2ab84bf1cfa4a8c15b42cb85520732162c55727790af6835914485530aa422c82ab88ba402a154c0a100f200e41ce8ca905520aaca0b82bd08ba1e2215ed253089211cc59c858919d10aee22d90488557505c61982708253112409442a9a82e325214ccc3320790a5e0f882bc85271c743bc428d859e00120abcdc7085e3862082c4a703590256253885c807300e404a8d7e81af42842759374812b00e404a874c813308ac06b4095812a00e47ca4095807214541ce828d00f232a4030815700061124a0b830f26ba4e8c26184bb052602a402490a12886057c809858f1826133c26a8345036a368423b80b50da200b40d581bd035e50b401581e5111a180c06d8095013201ac082429388922f9c054420da0260baa04aca15012a3e9a0abc15700c201e422480a900922f9c0f14157a82e1454054820d064e18f406d87330abe1124187935d2142510c5dc905902ae01ac588420d81520124654839d089208ec10690a0851f16e48da8598851b00e405340958c32189c06d4039812a00e4141c4591b3900e601c80950503095ca0b92f684ff404c2c781b484f70aa43eb858923d9))))) (q (q (q (ReplayFast.packedGroup 6 0x7a40f680151d1e042c0138ed50272293c4f884db09de10e2013c10b005e3344030801908b200ac31580ad1972056c2368839107e21047dd80750f72456c3e5851b01c644cc0c28153004d0056127924b027e0ba40c78015038100b6002802f0032337c011806108b200ac3158f5f02c2097c4468151005a3a3c08587c90097116c0ad402d804604fc017801919be0a24101802b0c5628e4519845b040e156c7f240238092494c0258061180a0124023807700461124928818121424d740a580fd285a06bc01640238096018402380771aaa30ec224802321424d7407e81aa804730ec6aa824f00c230140248ca900ee00ac01780190c560a242e09417089208ec850944327464d74187820d0b1e304c26184cf09aa03f41a28da1016a06f436883b103ca223497380228097043c015404788ba011c0cd4039805e006401582890b8200e2023c0430056170401780190512048401cc0610c7a01dc024941708921094213925101b6057c9ae830f1826127c2678127212e46fc0f181b9111a0c1c61d93df036100ae22c802b2012000c22c82ab0057010c01c80590092494c01c80590092015c0308ca900f2110401780190512012c023809f014211240c08be704764284187935d28864e8c2c79013098603f460984d5099e36841a2802d037a02d436881af285a00ac0f2809b0c06008e01180da814301240308ca900f21104144863d01b61ccc0dc844917ce08ec850830f2886078c80991bf182630ec1a2840701d5027e02b803902c6016202bc0390882000c02c804900ad016601791850031015e224935d097649440308079039a109a025d4170071010e0178c29003100e60178feb005e000c090402f88be00bc01c80430096015c04e80391aa1015e22c80390096046401780fa808f0a2430c862d01b500e601784130071010e14481da805f11740018db9005e1174001819a805f05ec22e81790072111c0018043013e015c68e93cf005e20c43cc845b14f64e447a0404382f2015c02c91f70282094c02393cd08ba010a04fcca902f21104050405988ba000c7e480c1088200e40bc8059013e1174223800308b629ec7a081ef045e0b6412c939c8183110401c817900ae0164654807908ba000c0d9814101ba0ccc186845b1e823e1477c81ef1f860fa41a98d87020228aa050c003056d027e02b845d02f2028404f804704a64f34021cca90882000c02182b72085027e01c817900ae18643168419013e3f2c0c49456813f028401c817908ba015c30c862d195200dc22080030832116c53d80c1056e027a060c00303123d047c281ef045e03020c4c6f707f22d3495185b7011617b408fc68f0b2d028602b8179088232a406e83f90141015e08f845d00ad06165c8817e82f3000c22e903d08ba061422e81790072000c0c4821d1f9106260018f8882f305e40bdcc29007105e622e817b02f211740c2c11f0006387c68e915914f505e622e817902f7000c81e4179807205ec22e8447000611b441f884122b61f2c0bc8fc882f71174001845b2086000c223927314f601e4001811f1c3e13a4a0d83671f123f24a0d80390c5a000c3128efd0ab60d4c542808b165505e61f4908a823f01f48c280388233046401c92f68233012c01c8019023210fc9c68256823304642fe8d488233000c8bb41138276141c126915702564aac1ec80d281f735046cf8a3500dd039e31e80da81bb05041fa92b2817f094c0e0406782d6319c03084bf02f6223201cc03900970064025800108be38f2025c0030dad00e6025809d007100fe31c86f7238615742f48cb3155214b42b485fe8073012c01c8019073a00fc03380a180061174138409f88ba116c8254067800601e422385010666019c794855707e207dc8b991ec80cf06ec02cc00319520ada01fc019007e356c22d92bd1c3100fe00c8459007e402422c92bd1c0500fe02580390032019c01f809f088e155c25f8287240205443c192ed0f361e7c3d090690f261eb48978eb91df647440858119015a0164039817f01c60db406c403f80ce012c1ce803f03f632a401c801919ca027c22e8a01093a0b1425f82870bb60f847e392ed0f3602fc13e90b50b46028205fcf8d0452044a04fce1d00cf012c01c8019088e4af461980671c3e09f44468151058a1c7c6e18e21021636648274067809630cc00c92bd073a00fc65480391402387c13e90b5163a168c073405186a608ac08f403f88b2012c00c8447013e014401f8e9d1c0a3cac8e891530216001c3cf87830f261eb405f40518032106404f80510096019c70e80dd209a09f4446815102d64bb43cd906904c644cc75c40dd80c201e422385ef1402165401680ab0f064bb43cf87930f5a001475c810b017f02fc0714067803200e4025809f00c21064028809100f200dc22392bd1866019c13e888d14024c540b5924f083e00b441580fd10760b1c8278e20817f0674039409f88b2012c00c809f201200fe22c8091006e111c95e8c331ba2306c60b803f1bbd027e01c804b00320e746548061017e050c0bc809f01ba413204fc5ef0aae0b1414380fb1b46027a0bcc039073a006402580bf028601846548091257a30cc03380dd84fa4aa450085a905920b8c90c8bec80cf00dc2238de7185a3764615803f844e0624844803f286220bc4138109021a019c0f5878703fd) (ReplayFast.packedGroup 6 0x4c400d944509d21caa0dec4010c6e45a47d986b103e9069e110812683470b64539808b1641063e18e830b022a0e4a05cc0b90979028e051818f0b0a08242d382ef038506260f7829c82e7142c364833282db463c10941678fba0a5a00cc46b0031055e24891cc8033006413f414b800609fa0a3c225024d04be12c81fb048208f2092c28108c607fa07dc25708c6033a021c2290446010a053c61f04d9028637282068133016c77f409180f20772038c1ef006a1e4c3e781a300e1023e22480dc8033024400c80a680af2f540fd401983f20062022c22d024d0066022839d05ce000c0478515003200e403b848b00ae096404c84a10186494407d933b0142049207dc4650181028628a846505ba054a04cc077029650b43f282b505560b94137812e80af01141ce82e7012203ec02b81bd04ca028202bc045013210fc22480568133011404c8aa704c9026602280990d5206aa050c4650201015e04c925503550066047804505ce024401c83db046a143400180570d4a098c13881bd22ea12c40a88019046d015e02283350b7608d412c807b0916000c1ce91b3288647349ba843f267615d410580450476049c370822b034e0b4c02b87911cf5023e022839d05ce023c050814703ce09841328465018d051e173804506a2316c23280ce814301140a381e70312055c050414780060b9c02285570a0212649269173007201dc1fc927f26ea122c2dd900f0d12009c334408f83be000c0228091011e00e200cd06d00321f12092c46503fd03ee27680a68133119407d408f893201248c893cd07b64e0c91a86890aba029c38282451be501160fc804480ab000c105404583ae000c50d82e70072082c02a8351008a077c047809904b1023e0478054808b0154957816702da04cc022839d08ca037425f8125046a02cc9788161063d023e022813f0492023a02ac00303ae082c11d81f905ce05ec0a38173224212fc244803700aa10fc9c5803902161ea40d584b102c61b6c166926f10a6060442a83ed0f261eb4415825900da032c7b3824903d242cc6e6417382f60b9c0a3870d2241051e17681df012200e42ab850122e612fc1fc814702e50bb638682ed20d2077c280855708ca45cc0679211028e0612176c78f1cf50bae2ba8085845a02142b085ce85cf11a40bc4217943e18dc2ae90a507de085a149c6e905250b962e6830d06650b7612c822b06ce06ac16e826f8b3609ba16ec6e106a62cb40458a8c81b7186431480da83b71b7437081da85b708b483341cba0ee423c7dc41738a0245cc9bb854f0e4e181c0e5817285ab0e6419941ad8a0e01ec19984a903590b4e7dd86e108ae3772166c3f30db6214a076c507066616ec15480ed14210b2e24b86ee858f423497d4099824e02640d542c596a20ad45d142bda1be020a15dcf4922f50ade68e8234855747a417b869326e90a5e14b8004836f32a40db4147a64e051a0dac65f036906ce68e81b283970c540e542a9894a12520dac657036900ae83b91f3005500ee01d9062854b0904040429d87d208bc14e429799ae049a146c3190b5a4c2200ac0150601075600a81d4850f00542e24283802a344a140c015205909fe00a902884e700546814271802a300a131c0151a19098600a8cf884b300547df4257802a383a126c0151c1908f600a8de0847700547534237802a3462113c0151a29082e00a902683ff00547fc41fb802a3dd20fbc015204107ce00a902e83db005475441e7802a381a0f1c0152031077e00a901683b7005480e41d7802a3f620e8c0151cf1073e00a8ea4839b005475541c7802a3a8a0e0c0151d5906f600a8c4c8377005474041b9802a408a0d8c015203506be00a903083570054775419f802a32820cdc0151dd9065600a8eee831300547734185802a3b620c0c0151f3905ee00a8da882f3005480f4163802a40aa0b0c0151a09056e00a8f6e82a700547b24141802a3dc2093c0151ee5048600a8f78823300547bb410f802a3fea080c0151d2903ee00a8d9681eb005479240dd802a3fda067c0151c01031e00a8ff28183005466e40b5802a3ff2050c0151b49027e00a8f2e80b3005479b4057802a35b2025c0151e15011e00a8e72808700546e9403d802a3cd201cc0151c1500be00a8e5c805b04d42fa402b85b200f406580c70836002c0e840238a0e04ec29840199f764bea00ac019005e00546c84019805e006463f802308b200546ce40238086112400a935d00464e8c6068d492142510c067801725ed008e00a80391a91005602c802f08b200547e78015005e0064016802b0c56170401193cf04e500b60168091002a071a016c01508b239447ff8015005e0064015862b0b8209cc011802b005e006422c8015008e3da41108ceb19da0124315824f1aaa30ec74d82cd0216005c11c843f08da015c41c81e915f6083480680278a1203d2011c015005e006422c802b0c56337c0028035004615d43e98f6880470054017801908b200ac31590a1237610fc74d810b00ad0056021802f004600547f08061008e01dc6b0915c802b008c015802f003218ac00a8fad046e345a00ac02f0046018400c8459005618ac14485c1005a3d7c1108015004e3a3c085804b00af4a9c2364027849e04fc1748a55149e081c50e8765076d0056015802f0032008c0168f5f0442093c0ca80610b82)) (q (ReplayFast.packedGroup 6 0x30cc097810e827700bc20c803f006e0e7410580e900de09f421f870d023e4e8c667821681df00fc07740cf807e033c077c63701d303a401740cf807200fc01b85070276075c2ae80ef019e082c0178061073a30cc037827f087e037c00840ef806e141c09d80ef03ad04ee24c922a81df00dc2ae813b007e05ec01c80ef03da04bc080413b893a3422077d19901b900fe01b839d0c7200fc07785d90b9104be898817a823f00bc184831502ca2b0201bc02f006e18e431b805901d3047c1054037805e03a40bd803703ae04bc0b5855b0f7634c4386808b0f62222c0f3412f806e082c011c003004503c60178165247900de074805901e200bc1ce80db025e05940b48d85007200b6017817b03ae00dc2e081df008200b445b8258825f00bc0eb803900de30cc386827f04fa2232078c0e900b2035206cc70d00dd0356017839d01aa077c01c800503ae08fc037804118664e1c0e5843f0e1a09fc240825900c2287c13e80df01e2486406c40e9805e04bc3dd813b005e059c02c814d028a03a409787bb04fa036c1ce8295143e223425684c301e242940a886b50072077c7a4817b006202043cd880b02f201e429d86d52609059e017814d028a03a4097827d01b601641ce816700c20a5450f80df098642946c28fc50586096410c81df031a00e20b3c02f025e1eec09d414d80aa04ba0a5d06d03d90516017812f0f76112409dc179016f118406e4097805e0c4c6368097016d04be09780228267118c06e408b811606c2097c02f00b20e7428681570ab645cca0b812f04f6024a097c12d005d03a601780590c6e18e40749417025b047c09240e98c7218dc02c80e9005e047e619827e82270a6401740e98502039623381f681b700bc01d84630606089a06cc2e301b50356017817b1952334c6769131184d031e56d8b3102fa281a062c39b23a502fe12c8229025d021e8eb80d5010d02c6128858d238246d42f540a38c5240da050c16f2815027e098801b2889025e2dd85ae812705ac5648889042902262d78614810732a42c19097051a16b432d888d0626087c0bb4079834a020a03bc10b1e71019e01d8463044d008e13f801988ce05e2009c0190026049a00cc02f013a0602009c0190356004c1f4821d05120d4c011801900260dac03b820303aa019c17280e880cf2bcc1b08af48047004c1a9801503ae05ec01b83e9043a000c129827f04ce358c8f08d0b02da186441386d503160b4200cc0890006008c00a802f00f20adc25f801900ce022e23180c6811301640c0800304fe022409991f70116119c04f408b802605ec06c81268113005401180be80b30274017402380260dac08981b300260dac09d91f70a0e147400a80c50432022401185e10dee009404b840b0382068c02c4023805e004c1b580c5011206cc09d91f70a0e147400a81d7246a022c0114089805e4b74283813b02d64814044812d07ae0772045c50700060dac64484e309ca133c04b840b26ba022c0589341168d022e0a681e1202101c604981ba803f32a42ac401582f600bc04e8181003e46ec2ba9261243e10fc0018013002a001403887df052e09fa00fc17b003e022c11d8003005e012404e816101ca21a42c691c10146124424f91b5236647ac05085ea81cb00bc04e801306d60aac10181d5000a0b64578822f0301007e017809d00260dac8fb82ab0406075411d810b13de28a461882d918c228b2009c02f00ee004c04e804904b2095468e801f01ca4dd40c485b90b6e05841ce91b281cb05ec0a5818103560e742c681d5028a0394274811f047612040858425087e01cc3c887b924be05e20a2c49104761094085843f00e6059c3c8411f89d208ec3db817881cb058492b401381ca004c2dc825904aa4f3c10288a48127011c0e8826d0399004e072825904aa4cf40078013005e02743818145279e4c3c68e80930b9248d438092ab0b6e0d7408f85b704b21c0c2f681f5076e1a4c0ce82f483eb1dc4206819d861639f2049c2590e06024c652819d076a0ecc349833705e906769f3836907b2026a049c2590e06024a072c0e504b1006600c81b08313086c2f340e59a3a02fe03381de80f701ec05f40db826a0392067c6b52461010e1b58043025d032e8d7851881830fcc0b140bf855216ec2e4403b99520302015c10b00560b7c05f907723a21e7c00387ad007502fe067824d0006105a015c4430056033a033c01908ce08ec0eb817b03161ec2020c1d7003201042e085ef01b602fc0f38067032902fe00c846303ae03740bd87b1087e119c0c44041800205ec2318c3303da07fc3d8843f08ce4e340fb40198476075c00c817b146a1ec200cc1d703ea05ec00c84890082042c28c84af10aa216c2ba87930f5a1d2406480cb113a001c16b825700da07a40ce803d017e31120fac1d7000600bc000817b04fa042c44681511e85036e0d5817b03ae036c11d87b71412062e21f8a35031300bc9c6817881b707d40eb40d999ae099c84a87ef031102b62e080da810b016c018807f0f4244bc3cf87ad0f261e8c8a7810b015a0214036878101c6062c06c4019803239aa0fcc25b251a2f520fac4890475073e0bc816b035500be00c802e832b073423381ce830b0654231818483cf07b4080800308c607320dccc330371077600f80d280f314340b5800300f248042aa855b24ba) (ReplayFast.packedGroup 6 0xdc0d784672089017601b8163005e462400d817b0062096403b84cb097e017203bc02f00360164008803702f601dc4468c3d256e4fb4012812d022d01de00d817b0062096402ec1110115010e1148126803f06c408c86df04524012008c01b003e01dc135801100b2029401c401f802201dc02c801b04b205ec2e0800321b6041405a80fb03ce0fb4691810b1d4245ea008d0c5005e01dc2838059003600dc1ce90ed0022007c0b191c102f608ec01c802f04b2042c1f680031a4645ec3d0912f02fe0544094888c802300dc0b1802f218a006c03b806100ba037c069803704fa48142e485bd0e5a0e74654809b21da141c02c82590022186430a925308e6013c80791e9115e09740218e9f01fe0332008c02f006e018402e827d240a01dc2e485bd01be1cb41ce80590036431401785c90b7a018406f8ca90a0e09649298473199e1124027900f1b420c3c008825d00861acc2fd812280bb01dc283805c80ef00bc862809502d200dc1ce801b00b201dc0018067011a157c12c809324a2112414a80d3029e3b3c25d8277051e108c1998bb5093e14443838a76812b00bc01b839d0036016403b800300ce02342af82590126025444692b724a20ab40a781a0812b00bc00d8093012a2232049c0370036016403b800304b205ec045816301f61b7c0ba408da18a00bc0b5850d02ae0854199925d01262e4c1474077806e058c01b801b00b201dc3848039003609640bd803700b20fb40ed803104820a943d187a1103a44bc1c18183069a054410a855f058901de00d825900b200dc0bd824d0226078a00dc02f013a006c01c4021805e4adc61e888d006e1434500808d212e17b200dc02f0036000c010809f016204dc03b40b1813e008400d8003014b05ec018803702c6037410581270476016c09793d323a2042c0eb87a30f4210fc24c914f225e0bac211409f8036000c0bd80370123058c018807f0f4242340ef92fb041501de0eb805f8e1a00b6037820a804300bc00d827d000600dc0bd888d02a200840168031026a01fc3d0912f211a052c020d06d03824bec0e3402d805e008400d839d04fa32a408f806101be000c0bd803100fa01dc24080910082128402f8d8500590106017801b004201dc654839d00821124248849f274606d433440918196078a020c02f00fa010203bc02f004201f403b8091008301040ef4091805e006c13e8061240a00dc010855f111a05441ce8ca9023e037c2248295014a12ec1fe80910486361402782e1075e0d7c1064091800605ec1058f49057a2a94527806b056628ca03bc02f0042006c03080df1952000c1ce80b3180e017c22481d922c9017e03e80d504150086017801b04fa0184902888d000600dc1ce813d00be1274793802121da432c207807704624ae430b4077805e323c24e8ccf1952168c2d486ef0cd21084913405f805e006c09e8ccf0a0e32a41ce805f0462168c3778533005e138c653405f805e006c09e850704fa22340a8817b1d0a075c11d810b1a65006e00d802880bb4314929847323ca013c2df401b80ce006c09e839d0e0650cc100849b23da1722014c07d01d1006e017839d00be01dc0b5850d00ce00a40fe91a90036003c02e813106ba0242014c02f0a1a05ac121803700524974078813100360a14902944505c209d43308c9e805300bc04f80670a1a05ac01b839d1592064c2aa80b1115a02d426c80bd005227d407582b1158102f6017824302d602c4062801b050a48141c480bc818b00bc286816b006e4b84098801b050a481496a80bd856203aa04fc02f00ce14340b58243006e0e7404f8555098202c46c2810307360eac1428130816300bc13c83f706ba0f8a04fc02f0a1a05ac92e809f217102360178a010326074c446407780ee1b540ef817502f501de0bc807d00ee03440774077816202f401b807d0abe017c0bd80e10902301c0ca848900ee075c8e080ce80ef00bc0bd889d0f4244bc03b906d07ca054461e808c8163019c02f839d02f602d404580e1113a05d424087a10daa1b6c603908d024a079c5a780b103ad02f601780370abe017c0bd880901f2432c9f693410e5e4414394888d062a0c14956865f01160454266821101c1017e0178037017a05ac286813b028209e413a805f00c2064c9d8926680bf00bc05e813b0282031402f8ac8818b00bc8628279006e05cc395405f805e02d40a0827504f205ac033850d006e0e742aa88ad0982135c26784d9063e0ff41538a87018e1c3402f8131018a04aa0a0c02f0a1a05ac01b888d240a02d400d8131025600a492e839b072e2a1c56484d90aa904ee0a38004817b05e403e80370abe008c01b863b019e04b405e871104fd04b630d820a822f09643848031017e02043d187a1229e423409681db022e2d7c08c81210e220502096c1f318ee078a08bc1db217902d601b80b5035d033e0178037019e06ba033c067005d044e01888b7022207ca05ac463016903be08981e2811b02340d440cf986607ca05dc71b0b7a184a04ac27901a500fe01781b903ed00de02c80370aba03bc0eb8499012a063c01780ef03ae00dc06786f30dce0e7401f8449199e11cc941830e807f00bc01f812d218a00dc28380ef03ae033c37986fb073a18dc04b91e501a6284405d813101ba045c23081cf005d03be01c80ef01b604ea087c02f024a))) (q (q (ReplayFast.packedGroup 6 0x13c8dd8575009a016c3e68005006a33140064029809e009421680150051013e0eb8001008b004c0124011846600441514003800602b2021c00300e1010600180e6807f4314076402f82be00ba01dcb1b005d00e600181d4802f005c01740378006175a018c00320f100b6a0b802e80571eec0174001805e000c0004029839200ba012c0030151008e04d802e8043000c103401f800618f200ec0030815006e00181808033000c1014011806a1fc43f987cd26b5003e1e883d500720d3a001c0110356003c001801904fd003e105801d003e0084002802f218a00dc0bd8031001e30bc00580ab02b2006c0eb804d016e018422483a9061d008601b817b006201fc3cd9069003a003c92f823a801f003c0bc401f803a003c0bc802f003a05ec01b803100fe1e84846912f0f3641a43d18787001e09f41ce807d0022056492f8bef069a007c0eb804f0042074479f846104b2040412182950892223492984c3008205240f281b70765008600e801f03ae013c0bd80370062056403f87a1225e1e6c83487a30f0e12840118f3f00420962011c02f02f600dc0188c2f0156007c0eb84a11896013c0ac807f0f424234897800f04fa0e74008819f004a096473a8fb90242056c31b80bb24a6225488b933b012e161c5cd80b90045009602787a1225e1e6c834802185d2392a00fc17b006e00c403f879b20d2497c11d8045005e00dc037843f025e00ec20c817b006201fc3cd906917de0d340ac87a30f0e003c13e839d0022010c044888d26ba4e8c12c84c305d2090c0f283b10daa0b2c03c81de803700dc037817b047e15f4832806b1a6500662f781330032006c01790c508920c3c00882950976505c033839d051e4794041847305aa179415c8b68803700bc01b81330032505c03e8c3301c900661ce8019005e00dc00d81d7003e4e3421f806f041600bc9c6843f00c200dc0bd8031002200842ba807f0f361e84834908d0356049c0fc8259049631ec2f68c0903bd008601b817b006200a420f401f805e00dc0eb800f02f600c403e80110042043c3cf879310560374231844323321914157916d039a1e0c0f48107021a042424087a50aea19ec0458483003e091c043401f82320a0c01280210f3641a43d18787006e01f4087806902f60a24015828703d6065c2bc8355041e055408e401b803e00bc01b81d7001e14dc0bd8031002201a40c5801b0f0601fc89387a30f36120433d878720d206ac139827f000a118c2bc80dd187a05440b78171024e0194112825923020474a1283c304d20d5c0ef848319ea046c32581f1015e194200dc0370a6e075c0c580290516006c02f82470aea302c17482d702f600843cf87ad233608ea014c8310e9200869768036803715d401b801104b205ec018807f0f3641a409381ab057e006a00fc00f003b00a401b401b805e05ec01b803103f20ae43fa400fa18a006c2ab850122e6003c30c839d000614dc01b820b003a1b5474f81d7031601ba00ec17b006e000c105803105b6049a00dc00f0c6e000c02e400f805e003c00e85bb0b7a114406d839d04fa000c0bd803700620044105812703564f4c3d1879b0f421e1c834908d005a077c2ab801b1cfa15440b1801f02a20082016c02f002206ac001820b073a09f402892fb04b206f40b1400f8006082c017801d0b7a036c1ce85bb005a46cca0b800f2676013c0618425087e00dc0bd80dd254a08ea007c00f003a16f406d839d0b7600b48d9871f000600dc0bd92490576493402c400f805e00742de80db05120e742dd802d2366505c38f827d006e05ec849842b2672003c04d815100aa3d248bd81630f461e6c3c3906900be049c11d80dd03320212016c02f003a181c0018a010086082a00ec02f006e42dc031801d005a15d48679417271a4da40eb401d805e09f400e803f013500b6017827d01b60e74079806305924654001817b006e00c403e8011005a07f45b0807704b202fc007808101361e8c3cd81510f0e41a404480570335022601b801103560664093407782f600dc01880110386071412182d704b2082c093816303561b741c2402d805e00dc001827d232a01dca0b938d03ae10fc01640778006082c862817b006e010c7a4917b17f2016602c87a080c700bc13e80f301b60e74183803f1581017e00881aa80bb05ec048803680b3058c16381de807f43141998549007d010e01b80d903ad00fe017827d0c2500e62dd8088806f00bc04e8038805731c401e402580220612011c0f7005d008612c83ed0dba08ac8c982cf1031007e01785570a0214bc92680a1002246841d383ad028603f4161910d222213e200dd0c50909004602c80390036096401b817b006201fc3d0912f0022054473a8162802300bc00f80030022075c13e888d00bd007e011817b0062004402c801b04b2075c00f870d021e01bc0f3807f0f064664015810b23a21e7c2ba80f5000e1e4c3d68247181e038a00fc05901d200dc0b18025003e00940108076804b00bc008803f008630f40108024808700bc862803f0a0e0ccc033801b0022096401b816b02d24d0401280d30582018c2ea8191110a010c543403f806e058a011c059073a019c011803f035a033a01fc05d02a205ec018801b04b2450c73a4023811a017400fc01b04b205ec00f8467005e05ac02c8023007d0236017805d02d6) (ReplayFast.packedGroup 4 0xa4024801b0c3e004421f801323f61e443cb80750fba456c1e58eb10016061c12c824f02ba06fa009c17b00b6023a008c01b0c3e07a400081d70e66012421394430aea161c020801f02c20e7400887f1008e3ac41f28259049e0134273829323650046839801a801f099c30f829f0fe21fcc3ee87931de20f2a006c17b009e00040eb8039001a00d4007801100da01cc02d843f002a054a008c00f02321e443ee802e801f05ec0278039001a006c053827e801b05ec00d804b007a004c30f826700660a7c3f887f30fba1e4c77083ca801300040eb804902f6006c027805102c6003401b800f19be05ec00d8629008600cc05187f10fe61f743c9806d00e6002421f84270aea0044025907b0079003e006801b02c618a4028817b0042337c00c89ff161600c400783d3007500360b1804f00a200dc010800c806f05ec00ec10b0051003600d8629001a00741278b37141a00dc1a08114803b006c314801d1b890146060801a809f082c0d3801a809b2834502829b13f5011e30f826704420a82008c1ef0021010e0068042801f0c4c007402f852e006a00ac015005d000e001801a8053003411d4013808e003601280130002075c92880dd0036013c01291bb09422f9c21f8029027e35542708219024e05ec02d800d0f22147a006c17b0072)) (q (ReplayFast.packedGroup 3 0x1d4a13857526ea1204008400982f6013c00081d70012002c014803700920034001839d02c205e400a842b0b1e005c61d8cb90355005e00d825907d2345c4fb81df007e06aa00ac17b09021edc0d58c3b00f6096468b81de8027000c0bd80330036510c24080130f221f143f8806d053e014c12f802302a241b2009c17b006601d4008d20f0355001e01983e905461fc43f980750f2601cc036843f000e510c24080c8801f313c4fd400d8002075c00b802b02f600cc1ce8161035600b4013823901ba4cec21f805b090211c48fd400b82f60074093800d001205ec00d804f0016003c13f400b84fe05ec0f4800103ae) (q (ReplayFast.packedGroup 2 0x82c093804f006e00a4004800302f6006400d8cdf006600040eb800f01ae00b42ba817b0036337c002829101ba1e5c04c400382f600040eb801b0006337c00c800704b2002c09c800d0002075c4f784e709de510a006c17b0036337c00c8a328017006c0bd8cdf000605ec019801b002610fc03987912282) (ReplayFast.packedGroup 0 0x45004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31871 : (runProg 6 (evenMask 217) (s31871,get4 s31871 0) p31871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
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
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h39 h48 h52 h68 h72 h80 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,Z7784,(R u1 Z3 1)⟩,⟨(R Z1037 u116 116),Z4952,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1647,(R (R Z5999 u68 68) u104 104),Z1647,Z1647⟩,⟨Z2837,(R Z7001 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3829,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1194,(R Z5128 u14 14),Z1194,Z1194⟩,⟨Z2117,Z6358,Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R Z7230 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4216,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z5352,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3203,Z7395,Z3203,Z3203⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R Z4528 u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨(R Z1521 u14 14),Z5642,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2563 u52 52),(R Z6829 u68 68),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3321,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7809 u104 104),(R u65 Z28 65)⟩,⟨Z1099,(R Z5069 u14 14),Z1099,Z1099⟩,⟨(R (R Z1737 u33 33) u38 38),Z6078,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2867,(R (R Z7033 u52 52) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3873,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R Z1225 u8 8),(R Z5148 u14 14),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2158 108),(R (R Z6420 u85 85) u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7264,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4300,Z647,Z647⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨Z2358,(R (R Z6660 u52 52) u116 116),Z2358,Z2358⟩,⟨Z3246,(R Z7523 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z904,Z4592,Z904,Z904⟩,⟨Z1539,(R Z5735 u48 48),Z1539,Z1539⟩,⟨(R Z2616 u52 52),(R Z6854 u68 68),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3376,(R Z7665 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R (R Z7843 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z1115,(R Z5088 u14 14),Z1115,Z1115⟩,⟨Z1819,Z6194,Z1819,Z1819⟩,⟨(R (R Z2910 u104 104) u116 116),Z7122,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z463,Z4080,Z463,Z463⟩,⟨(R u72 Z1247 72),(R (R Z5177 u14 14) u48 48),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2203 108),(R (R Z6520 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3132 121),(R Z7312 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z715,Z4380,Z715,Z715⟩,⟨(R u91 Z1426 91),(R Z5474 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R Z6722 u68 68),Z2414,Z2414⟩,⟨Z3275,Z7559,Z3275,Z3275⟩⟩,⟨⟨Z931,(R Z4658 u48 48),Z931,Z931⟩,⟨(R u27 Z1560 27),Z5784,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2753,(R Z6909 u104 104),Z2753,Z2753⟩,⟨Z3449,(R (R Z7719 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1149,(R Z5106 u14 14),Z1149,Z1149⟩,⟨(R u39 (R u37 Z1969 37) 39),Z6250,(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u121 Z2941 121),(R Z7150 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z506,(R Z4146 u14 14),Z506,Z506⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨(R u108 Z2259 108),Z6578,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3178,Z7367,Z3178,Z3178⟩⟩,⟨⟨Z737,Z4456,Z737,Z737⟩,⟨(R Z1494 u85 85),Z5509,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2488,(R Z6763 u68 68),Z2488,Z2488⟩,⟨Z3302,(R Z7595 u85 85),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),Z5918,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2794,(R (R Z6963 u85 85) u104 104),Z2794,Z2794⟩,⟨Z3522,(R (R Z7755 u52 52) u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R (R Z7791 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R (R Z1041 u68 68) u116 116),Z4957,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R Z1655 u80 80),(R Z6010 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2845,(R Z7011 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u72 Z285 72),Z3840,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1201,(R Z5134 u14 14),Z1201,Z1201⟩,⟨Z2135,Z6378,Z2135,Z2135⟩,⟨(R u121 Z2977 121),Z7248,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4240,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1381 91),(R Z5366 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R Z6618 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3208,(R Z7492 u85 85),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z836 1),Z4544,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1527,(R Z5688 u48 48),Z1527,Z1527⟩,⟨Z2584,(R (R (R Z6835 u52 52) u68 68) u116 116),Z2584,Z2584⟩,⟨Z3331,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u65 Z32 65)⟩,⟨Z1103,(R Z5075 u14 14),Z1103,Z1103⟩,⟨Z1762,Z6090,Z1762,Z1762⟩,⟨Z2874,(R Z7060 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3877,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨Z1232,(R Z5153 u14 14),Z1232,Z1232⟩,⟨Z2162,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2162,Z2162⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7269 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z665,Z4316,Z665,Z665⟩,⟨(R u27 Z1398 27),Z5443,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,(R (R Z6675 u52 52) u116 116),Z2371,Z2371⟩,⟨Z3258,(R (R Z7535 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z911,Z4608,Z911,Z911⟩,⟨Z1544,Z5747,Z1544,Z1544⟩,⟨Z2639,(R (R (R (R Z6859 u52 52) u68 68) u104 104) u116 116),Z2639,Z2639⟩,⟨Z3412,(R (R Z7683 u52 52) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7847,(R u65 Z68 65)⟩,⟨Z1135,(R Z5092 u14 14),Z1135,Z1135⟩,⟨(R u108 Z1846 108),(R Z6201 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2928 57),(R (R Z7133 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z481 u14 14),Z4100,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5185 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,Z6546,Z2211,Z2211⟩,⟨(R u121 Z3142 121),(R Z7330 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4400,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1430 91),(R Z5481 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,(R (R (R Z6727 u52 52) u68 68) u116 116),Z2424,Z2424⟩,⟨(R Z3288 u48 48),Z7564,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨Z935,(R Z4666 u48 48),Z935,Z935⟩,⟨(R u27 Z1570 27),(R Z5819 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2771,(R Z6946 u85 85),Z2771,Z2771⟩,⟨Z3472,(R (R Z7728 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z150,Z3780,Z150,Z150⟩,⟨Z1161,(R Z5111 u14 14),Z1161,Z1161⟩,⟨(R u39 (R u37 Z1973 37) 39),(R Z6261 u104 104),(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R u121 Z2945 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z510,(R Z4154 u14 14),Z510,Z510⟩,⟨Z1350,Z5266,Z1350,Z1350⟩,⟨(R u108 Z2263 108),(R (R Z6585 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3188,(R Z7372 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z764,Z4472,Z764,Z764⟩,⟨(R Z1499 u85 85),Z5594,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2519 121),(R (R Z6771 u68 68) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3306,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3306,Z3306⟩⟩,⟨⟨Z989,Z4724,Z989,Z989⟩,⟨(R u16 Z1620 16),(R Z5966 u68 68),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2803 u102 102),(R Z6970 u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3538,Z7762,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7795,(R u65 Z20 65)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5010,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6018 u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2855 u103 103),(R Z7015 u104 104),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1208,(R Z5138 u14 14),Z1208,Z1208⟩,⟨(R u108 Z2145 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2981 121),Z7254,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4260,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1385 91),(R Z5399 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z6622 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,(R Z7498 u85 85),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z872 65),Z4560,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1531,Z5721,Z1531,Z1531⟩,⟨(R Z2588 u116 116),(R (R (R Z6844 u52 52) u68 68) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3352,(R (R Z7639 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7817 u104 104),(R u1 Z36 1)⟩,⟨Z1107,(R Z5079 u14 14),Z1107,Z1107⟩,⟨(R Z1789 u33 33),(R Z6140 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2884 u52 52),(R (R Z7091 u52 52) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u72 Z1237 72),(R (R Z5158 u14 14) u48 48),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2193 u44 44),(R Z6464 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u108 Z3090 108),Z7280,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z670,Z4336,Z670,Z670⟩,⟨(R u27 Z1402 27),Z5454,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2379 u102 102),Z6682,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3263,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3263,Z3263⟩⟩,⟨⟨Z918,(R Z4624 u48 48),Z918,Z918⟩,⟨Z1548,Z5751,Z1548,Z1548⟩,⟨(R Z2645 u116 116),(R (R (R Z6870 u52 52) u68 68) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,(R Z7697 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3742,(R (R Z7851 u52 52) u116 116),(R Z87 u68 68)⟩,⟨Z1139,(R Z5096 u14 14),Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z6213,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R (R Z7141 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5190 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2251 108),(R (R Z6555 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3150 121),Z7353,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨Z1450,(R Z5492 u48 48),Z1450,Z1450⟩,⟨(R Z2432 u103 103),(R (R (R Z6744 u52 52) u68 68) u116 116),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3293,(R Z7575 u85 85),Z3293,Z3293⟩⟩,⟨⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1584 91),(R Z5849 u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2780,Z6950,Z2780,Z2780⟩,⟨Z3495,Z7738,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3810,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1173,(R Z5115 u14 14),Z1173,Z1173⟩,⟨(R u57 Z2067 57),Z6274,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4172 u14 14),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1355,Z5314,Z1355,Z1355⟩,⟨(R u108 Z2268 108),Z6594,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3195,(R Z7376 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z770,Z4500,Z770,Z770⟩,⟨Z1504,Z5602,Z1504,Z1504⟩,⟨(R u121 Z2532 121),(R (R Z6808 u68 68) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3310,(R (R Z7607 u85 85) u104 104),Z3310,Z3310⟩⟩,⟨⟨Z1003,(R Z4906 u14 14),Z1003,Z1003⟩,⟨(R u16 Z1625 16),(R (R Z5978 u68 68) u85 85),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2811,Z6979,Z2811,Z2811⟩,⟨Z3546,Z7767,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3598,(R Z7805 u104 104),(R u65 Z24 65)⟩,⟨Z1095,(R Z5059 u14 14),Z1095,Z1095⟩,⟨Z1712,Z6066,Z1712,Z1712⟩,⟨Z2859,(R (R Z7027 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z334 72),Z3863,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1216,(R Z5144 u14 14),Z1216,Z1216⟩,⟨(R u108 Z2154 108),(R Z6410 u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7260,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4280,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1390 91),Z5421,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R (R Z2351 u14 14) u38 38) u45 45) u48 48),(R Z6628 u104 104),(R (R (R (R Z2351 u14 14) u38 38) u45 45) u48 48),(R (R (R (R Z2351 u14 14) u38 38) u45 45) u48 48)⟩,⟨Z3237,Z7509,Z3237,Z3237⟩⟩,⟨⟨Z894,Z4576,Z894,Z894⟩,⟨Z1535,Z5728,Z1535,Z1535⟩,⟨Z2592,(R Z6850 u68 68),Z2592,Z2592⟩,⟨Z3359,(R Z7661 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7836,(R u1 Z40 1)⟩,⟨Z1111,(R Z5084 u14 14),Z1111,Z1111⟩,⟨(R Z1813 u103 103),(R (R Z6156 u52 52) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2900,(R Z7110 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u72 Z1243 72),(R (R Z5172 u14 14) u48 48),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2197 108),Z6498,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3105,(R (R Z7287 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z705,Z4360,Z705,Z705⟩,⟨(R u91 Z1422 91),Z5461,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R (R Z6693 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3268,(R (R Z7553 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z925,Z4644,Z925,Z925⟩,⟨Z1553,(R Z5770 u48 48),Z1553,Z1553⟩,⟨(R u101 Z2734 101),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3443,Z7702,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u85 85),(R Z5100 u14 14),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u39 (R u37 Z1959 37) 39),Z6222,(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u121 Z2936 121),(R Z7146 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z498,(R Z4132 u14 14),Z498,Z498⟩,⟨Z1324,Z5211,Z1324,Z1324⟩,⟨(R u108 Z2255 108),Z6566,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3168,(R Z7362 u104 104),Z3168,Z3168⟩⟩,⟨⟨(R u16 Z728 16),Z4432,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1469,Z5505,Z1469,Z1469⟩,⟨Z2464,(R (R Z6756 u68 68) u104 104),Z2464,Z2464⟩,⟨Z3298,(R Z7586 u85 85),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z970 91),Z4692,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1591 91),Z5869,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2786,Z6957,Z2786,Z2786⟩,⟨Z3512,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3816,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1182,(R Z5123 u14 14),Z1182,Z1182⟩,⟨(R u121 Z2102 121),Z6282,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),(R (R Z7219 u85 85) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4184 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1362 27),(R Z5320 u48 48),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2272 108),(R Z6608 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3199,Z7390,Z3199,Z3199⟩⟩,⟨⟨(R Z774 u80 80),Z4516,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1511,Z5616,Z1511,Z1511⟩,⟨Z2551,(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),Z2551,Z2551⟩,⟨Z3314,(R (R Z7611 u85 85) u104 104),Z3314,Z3314⟩⟩,⟨⟨(R Z1014 u52 52),(R (R Z4914 u14 14) u48 48),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1636,(R Z5994 u68 68),Z1636,Z1636⟩,⟨Z2824,(R Z6993 u104 104),Z2824,Z2824⟩,⟨Z3564,(R Z7773 u104 104),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R (R Z7787 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R (R Z1038 u68 68) u116 116),Z4953,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1650,(R (R Z6000 u68 68) u104 104),Z1650,Z1650⟩,⟨Z2839,(R (R Z7005 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z3830,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R Z1195 u85 85),(R Z5129 u14 14),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2122,Z6362,Z2122,Z2122⟩,⟨(R u121 Z2974 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4220,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z5353,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3204,Z7396,Z3204,Z3204⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),Z4532,(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨(R Z1524 u14 14),Z5659,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2573,(R Z6830 u68 68),Z2573,Z2573⟩,⟨Z3322,(R Z7624 u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7810 u104 104),(R u65 Z29 65)⟩,⟨Z1100,(R Z5072 u14 14),Z1100,Z1100⟩,⟨(R Z1759 u102 102),Z6082,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2868,(R Z7045 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3874,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R Z1227 u8 8),(R Z5149 u14 14),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2159 108),(R Z6426 u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7266 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z648,Z4304,Z648,Z648⟩,⟨(R u27 Z1395 27),(R Z5436 u48 48),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,Z6667,Z2361,Z2361⟩,⟨Z3251,(R (R Z7527 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z906,(R Z4596 u48 48),Z906,Z906⟩,⟨Z1540,(R Z5736 u48 48),Z1540,Z1540⟩,⟨Z2632,(R Z6855 u68 68),Z2632,Z2632⟩,⟨Z3378,(R (R Z7674 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R (R Z7844 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z1132,(R Z5089 u14 14),Z1132,Z1132⟩,⟨Z1822,Z6197,Z1822,Z1822⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7124 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z469,Z4084,Z469,Z469⟩,⟨Z1249,(R Z5179 u14 14),Z1249,Z1249⟩,⟨(R u108 Z2205 108),Z6522,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3136 121),(R (R Z7316 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z716,Z4384,Z716,Z716⟩,⟨(R u91 Z1427 91),Z5477,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z6723 u68 68) u104 104),Z2418,Z2418⟩,⟨Z3277,(R (R Z7561 u52 52) u116 116),Z3277,Z3277⟩⟩,⟨⟨Z932,(R Z4660 u48 48),Z932,Z932⟩,⟨(R u27 Z1564 27),Z5788,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2764,(R (R Z6913 u52 52) u116 116),Z2764,Z2764⟩,⟨Z3469,(R (R Z7723 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1150,(R Z5107 u14 14),Z1150,Z1150⟩,⟨(R u39 (R u37 Z1970 37) 39),Z6254,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u121 Z2942 121),(R Z7151 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z507,(R Z4148 u14 14),Z507,Z507⟩,⟨Z1345,Z5247,Z1345,Z1345⟩,⟨(R u108 Z2260 108),Z6579,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3180,Z7368,Z3180,Z3180⟩⟩,⟨⟨Z739,Z4460,Z739,Z739⟩,⟨(R Z1495 u85 85),Z5529,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),(R Z6768 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R Z7596 u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z980 91),Z4712,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1603,(R Z5922 u104 104),Z1603,Z1603⟩,⟨Z2797,(R Z6965 u85 85),Z2797,Z2797⟩,⟨Z3524,Z7756,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R (R Z7792 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z1044,(R Z4959 u48 48),Z1044,Z1044⟩,⟨(R Z1656 u80 80),(R (R (R Z6013 u52 52) u68 68) u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2847,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z287 72),Z3841,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1202,(R Z5135 u14 14),Z1202,Z1202⟩,⟨(R Z2140 u44 44),Z6382,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7249 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4244,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1382 91),Z5369,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R Z6619 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3209,(R (R Z7493 u85 85) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z842 1),Z4548,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1528,(R Z5689 u48 48),Z1528,Z1528⟩,⟨Z2585,(R Z6839 u68 68),Z2585,Z2585⟩,⟨Z3339,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u65 Z33 65)⟩,⟨Z1104,(R Z5076 u14 14),Z1104,Z1104⟩,⟨(R Z1763 u102 102),Z6093,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2875,(R (R Z7064 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R u72 Z1233 72),(R Z5154 u14 14),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2168,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2168,Z2168⟩,⟨(R Z3074 u52 52),(R Z7270 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z666,Z4322,Z666,Z666⟩,⟨(R u27 Z1399 27),(R Z5447 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R (R Z6676 u52 52) u116 116),Z2374,Z2374⟩,⟨Z3259,Z7536,Z3259,Z3259⟩⟩,⟨⟨Z913,Z4612,Z913,Z913⟩,⟨Z1545,Z5748,Z1545,Z1545⟩,⟨(R Z2641 u116 116),(R (R Z6860 u68 68) u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3413,(R (R Z7684 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7848,(R u65 Z69 65)⟩,⟨Z1136,(R Z5093 u14 14),Z1136,Z1136⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6203 u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u57 Z2929 57),(R Z7137 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z482 u14 14),Z4108,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5187 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2214,Z6550,Z2214,Z2214⟩,⟨(R u121 Z3143 121),(R Z7335 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4404,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1446,(R Z5488 u48 48),Z1446,Z1446⟩,⟨Z2427,(R Z6739 u68 68),Z2427,Z2427⟩,⟨(R Z3290 u48 48),(R Z7569 u85 85),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨Z936,(R Z4668 u48 48),Z936,Z936⟩,⟨(R u27 Z1571 27),Z5829,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2776 u38 38) u53 53),Z6947,(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩,⟨Z3475,(R (R Z7729 u52 52) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,⟨Z1163,(R Z5112 u14 14),Z1163,Z1163⟩,⟨(R u39 (R u37 Z1974 37) 39),(R Z6262 u104 104),(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨Z2946,(R (R Z7168 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z511,(R Z4156 u14 14),Z511,Z511⟩,⟨Z1351,(R Z5294 u48 48),Z1351,Z1351⟩,⟨(R u108 Z2264 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3192,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z765,Z4476,Z765,Z765⟩,⟨Z1500,Z5595,Z1500,Z1500⟩,⟨(R u121 Z2523 121),(R (R (R Z6775 u52 52) u68 68) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3307,(R Z7602 u85 85),Z3307,Z3307⟩⟩,⟨⟨Z992,Z4728,Z992,Z992⟩,⟨Z1621,(R Z5973 u68 68),Z1621,Z1621⟩,⟨(R Z2804 u102 102),(R Z6974 u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3539,(R (R Z7763 u52 52) u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7796,(R u65 Z21 65)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5020,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6034,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2856 u103 103),(R (R Z7023 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3860,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1210,(R Z5139 u14 14),Z1210,Z1210⟩,⟨(R u108 Z2147 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2982 121),Z7255,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4264,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1387 91),(R Z5400 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,(R Z6623 u104 104),Z2325,Z2325⟩,⟨Z3233,Z7503,Z3233,Z3233⟩⟩,⟨⟨(R Z878 u85 85),(R Z4564 u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1532,Z5723,Z1532,Z1532⟩,⟨(R Z2589 u116 116),(R Z6845 u68 68),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3353,(R Z7644 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R (R Z7833 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z1108,(R (R Z5081 u14 14) u48 48),Z1108,Z1108⟩,⟨Z1799,(R (R Z6153 u52 52) u116 116),Z1799,Z1799⟩,⟨Z2887,(R (R Z7099 u85 85) u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u72 Z1239 72),(R Z5162 u14 14),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2194 u44 44),(R (R Z6477 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u108 Z3094 108),Z7282,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z702,(R Z4344 u48 48),Z702,Z702⟩,⟨(R u27 Z1403 27),Z5455,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2380 u102 102),(R (R Z6690 u52 52) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3264,(R Z7543 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z920,Z4628,Z920,Z920⟩,⟨Z1550,Z5752,Z1550,Z1550⟩,⟨Z2646,(R Z6873 u68 68),Z2646,Z2646⟩,⟨Z3432,Z7699,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,⟨Z1140,(R Z5097 u14 14),Z1140,Z1140⟩,⟨(R u101 Z1902 101),Z6214,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),Z7142,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z488,(R Z4126 u14 14),Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5191 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3155,(R Z7354 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z725 16),Z4420,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1455,(R Z5493 u48 48),Z1455,Z1455⟩,⟨(R Z2433 u103 103),(R Z6748 u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3294,(R Z7579 u85 85),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z954 27),Z4680,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),(R Z5850 u48 48),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2781,(R Z6951 u104 104),Z2781,Z2781⟩,⟨Z3496,Z7739,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3811,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1174,(R Z5116 u14 14),Z1174,Z1174⟩,⟨(R u121 Z2093 121),(R (R Z6277 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R Z7207 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4176 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1356,Z5315,Z1356,Z1356⟩,⟨(R u108 Z2269 108),Z6598,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3196,(R (R Z7384 u52 52) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R Z771 u80 80),Z4504,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1505,Z5604,Z1505,Z1505⟩,⟨Z2537,(R (R Z6809 u68 68) u85 85),Z2537,Z2537⟩,⟨Z3311,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z3311,Z3311⟩⟩,⟨⟨Z1006,(R Z4909 u14 14),Z1006,Z1006⟩,⟨(R u16 Z1626 16),(R Z5985 u68 68),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2813,Z6983,Z2813,Z2813⟩,⟨Z3547,(R Z7770 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R Z7806 u104 104),(R u65 Z25 65)⟩,⟨Z1096,(R Z5061 u14 14),Z1096,Z1096⟩,⟨Z1726,Z6067,Z1726,Z1726⟩,⟨Z2861,Z7030,Z2861,Z2861⟩⟩,⟨⟨(R Z352 u103 103),Z3864,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1219,(R Z5145 u14 14),Z1219,Z1219⟩,⟨(R u108 Z2155 108),(R Z6413 u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7261 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R Z4288 u48 48),(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1391 91),Z5422,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R (R Z2353 u14 14) u38 38) u45 45) u48 48),(R (R Z6657 u52 52) u116 116),(R (R (R (R Z2353 u14 14) u38 38) u45 45) u48 48),(R (R (R (R Z2353 u14 14) u38 38) u45 45) u48 48)⟩,⟨Z3239,Z7513,Z3239,Z3239⟩⟩,⟨⟨Z896,Z4580,Z896,Z896⟩,⟨Z1536,Z5730,Z1536,Z1536⟩,⟨(R Z2593 u116 116),(R Z6851 u68 68),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3372,(R Z7662 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R (R Z7837 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z1112,(R Z5085 u14 14),Z1112,Z1112⟩,⟨(R Z1814 u103 103),Z6178,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7112,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3888,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u72 Z1244 72),(R (R Z5174 u14 14) u48 48),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2198 108),Z6514,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3106 57),(R (R Z7288 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z706,Z4364,Z706,Z706⟩,⟨(R u91 Z1423 91),Z5462,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2405 u45 45) u48 48),(R (R Z6694 u52 52) u116 116),(R (R Z2405 u45 45) u48 48),(R (R Z2405 u45 45) u48 48)⟩,⟨Z3269,Z7554,Z3269,Z3269⟩⟩,⟨⟨Z927,Z4648,Z927,Z927⟩,⟨(R u27 Z1554 27),(R Z5771 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2738 101),(R (R (R Z6880 u52 52) u68 68) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3445,Z7703,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u85 85),(R Z5101 u14 14),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u39 (R u37 Z1960 37) 39),Z6238,(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u121 Z2938 121),(R Z7147 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z499,(R Z4134 u14 14),Z499,Z499⟩,⟨Z1329,Z5212,Z1329,Z1329⟩,⟨(R u108 Z2256 108),(R Z6570 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3172,Z7364,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z729 16),Z4436,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1470,Z5506,Z1470,Z1470⟩,⟨(R u108 Z2467 108),(R Z6758 u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3299,(R Z7588 u85 85),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z971 91),Z4696,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z5870,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2788,(R Z6959 u85 85),Z2788,Z2788⟩,⟨Z3517,(R Z7745 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3817,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1183,(R Z5124 u14 14),Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z6285,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),(R (R (R Z7223 u52 52) u85 85) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4188 u14 14),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1367 27),Z5321,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2273 108),(R Z6610 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3200,(R (R Z7392 u52 52) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R Z775 u80 80),Z4520,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1513,(R Z5633 u48 48),Z1513,Z1513⟩,⟨Z2558,(R (R Z6817 u68 68) u85 85),Z2558,Z2558⟩,⟨Z3315,(R (R (R Z7619 u52 52) u85 85) u116 116),Z3315,Z3315⟩⟩,⟨⟨Z1016,Z4937,Z1016,Z1016⟩,⟨Z1641,(R Z5996 u68 68),Z1641,Z1641⟩,⟨Z2833,Z6995,Z2833,Z2833⟩,⟨Z3566,(R Z7774 u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,Z7788,(R u1 Z6 1)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4955,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R Z1653 u80 80),(R Z6006 u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2841,Z7006,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z3833,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R Z1196 u85 85),(R (R Z5131 u14 14) u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2126,Z6366,Z2126,Z2126⟩,⟨(R u121 Z2975 121),Z7239,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,(R Z4228 u48 48),Z560,Z560⟩,⟨(R u91 Z1379 91),(R Z5356 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3206,(R Z7489 u85 85),Z3206,Z3206⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),Z4536,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨(R Z1525 u14 14),Z5661,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2574,(R Z6833 u68 68),Z2574,Z2574⟩,⟨Z3325,(R Z7625 u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7811 u104 104),(R u65 Z30 65)⟩,⟨Z1101,(R Z5073 u14 14),Z1101,Z1101⟩,⟨(R Z1760 u102 102),(R (R Z6086 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2869,Z7048,Z2869,Z2869⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3875,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1229,(R (R Z5150 u14 14) u48 48),Z1229,Z1229⟩,⟨Z2160,(R Z6429 u85 85),Z2160,Z2160⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z656,Z4308,Z656,Z656⟩,⟨(R u27 Z1396 27),Z5441,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,(R (R Z6673 u52 52) u116 116),Z2365,Z2365⟩,⟨Z3252,(R Z7531 u104 104),Z3252,Z3252⟩⟩,⟨⟨Z907,Z4600,Z907,Z907⟩,⟨Z1541,(R Z5737 u48 48),Z1541,Z1541⟩,⟨Z2633,(R (R Z6857 u68 68) u104 104),Z2633,Z2633⟩,⟨Z3380,(R (R Z7678 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R (R Z7845 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z1133,(R Z5090 u14 14),Z1133,Z1133⟩,⟨Z1825,Z6198,Z1825,Z1825⟩,⟨(R u57 Z2914 57),(R Z7129 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z475,Z4088,Z475,Z475⟩,⟨Z1254,(R Z5181 u14 14),Z1254,Z1254⟩,⟨Z2207,Z6534,Z2207,Z2207⟩,⟨(R u121 Z3137 121),(R (R Z7324 u85 85) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z717,Z4388,Z717,Z717⟩,⟨(R u91 Z1428 91),Z5478,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,(R Z6725 u68 68),Z2420,Z2420⟩,⟨Z3279,(R (R Z7562 u52 52) u116 116),Z3279,Z3279⟩⟩,⟨⟨Z933,(R Z4662 u48 48),Z933,Z933⟩,⟨(R u27 Z1565 27),(R Z5798 u48 48),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2766,(R Z6924 u104 104),Z2766,Z2766⟩,⟨Z3470,Z7725,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,(R (R Z5108 u14 14) u48 48),Z1151,Z1151⟩,⟨(R u39 (R u37 Z1971 37) 39),Z6257,(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R u121 Z2943 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z508,(R Z4150 u14 14),Z508,Z508⟩,⟨Z1347,Z5257,Z1347,Z1347⟩,⟨(R u108 Z2261 108),Z6580,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3186,Z7369,Z3186,Z3186⟩⟩,⟨⟨Z761,Z4464,Z761,Z761⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R u57 Z2497 57),(R Z6769 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3304,(R (R Z7597 u85 85) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z982 91),Z4716,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1606,(R (R Z5938 u52 52) u116 116),Z1606,Z1606⟩,⟨(R Z2800 u102 102),(R (R (R Z6967 u52 52) u85 85) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3525,(R (R Z7759 u52 52) u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3579,(R (R Z7793 u52 52) u116 116),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1053,Z4962,Z1053,Z1053⟩,⟨(R Z1657 u80 80),(R (R (R Z6014 u52 52) u68 68) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2850,(R Z7013 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨Z1203,(R Z5136 u14 14),Z1203,Z1203⟩,⟨(R Z2141 u44 44),(R (R Z6385 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2979 121),Z7252,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4252,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1383 91),Z5371,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R Z6620 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3210,(R Z7495 u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z859 65),Z4552,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1529,Z5716,Z1529,Z1529⟩,⟨Z2586,(R (R Z6840 u68 68) u104 104),Z2586,Z2586⟩,⟨Z3341,(R Z7630 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R Z7815 u104 104),(R u65 Z34 65)⟩,⟨Z1105,(R Z5077 u14 14),Z1105,Z1105⟩,⟨Z1765,Z6095,Z1765,Z1765⟩,⟨Z2879,(R Z7087 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z411 1),Z3880,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u72 Z1235 72),(R Z5155 u14 14),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2170,(R (R (R Z6436 u52 52) u85 85) u116 116),Z2170,Z2170⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7271 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z668,Z4328,Z668,Z668⟩,⟨(R u27 Z1400 27),Z5452,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2376 u102 102),Z6678,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3260,(R Z7540 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z914,Z4616,Z914,Z914⟩,⟨Z1546,Z5749,Z1546,Z1546⟩,⟨(R Z2642 u116 116),(R (R Z6861 u68 68) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3415,(R (R Z7693 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R (R Z7849 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1137,(R Z5094 u14 14),Z1137,Z1137⟩,⟨(R u101 Z1898 101),(R Z6204 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),Z7139,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z484 u14 14),Z4112,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5188 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,(R (R Z6553 u52 52) u116 116),Z2222,Z2222⟩,⟨(R u121 Z3144 121),(R (R Z7339 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4408,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1447,(R Z5490 u48 48),Z1447,Z1447⟩,⟨(R Z2429 u103 103),(R (R Z6740 u68 68) u104 104),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3291,(R (R Z7570 u85 85) u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u27 Z938 27),(R Z4670 u48 48),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u27 Z1572 27),(R Z5847 u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2777 u38 38) u53 53),Z6948,(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩,⟨Z3489,Z7736,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3786,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1169,(R Z5113 u14 14),Z1169,Z1169⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),(R Z6263 u104 104),(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨(R u57 Z2947 57),(R (R Z7169 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4164 u14 14) u48 48),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1353,(R Z5297 u48 48),Z1353,Z1353⟩,⟨(R u108 Z2266 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3193,(R Z7374 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z766,Z4480,Z766,Z766⟩,⟨Z1501,Z5596,Z1501,Z1501⟩,⟨(R u121 Z2525 121),(R (R Z6798 u68 68) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3308,(R Z7604 u85 85),Z3308,Z3308⟩⟩,⟨⟨Z995,Z4732,Z995,Z995⟩,⟨(R u16 Z1622 16),(R Z5974 u68 68),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2805 u102 102),Z6976,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3540,(R (R Z7764 u52 52) u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7803 u104 104),(R u65 Z22 65)⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z5038 u48 48),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6062,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2857 u103 103),Z7024,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u72 Z331 72),Z3861,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1212,(R (R Z5141 u14 14) u48 48),Z1212,Z1212⟩,⟨Z2148,(R Z6405 u85 85),Z2148,Z2148⟩,⟨Z2998,(R Z7257 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4272,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1388 91),(R Z5401 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,(R Z6624 u104 104),Z2329,Z2329⟩,⟨Z3234,(R Z7504 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z883,Z4568,Z883,Z883⟩,⟨Z1533,Z5724,Z1533,Z1533⟩,⟨(R Z2590 u116 116),(R Z6846 u68 68),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3355,(R (R Z7648 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7834,(R u1 Z38 1)⟩,⟨Z1109,(R Z5082 u14 14),Z1109,Z1109⟩,⟨Z1801,(R (R Z6154 u52 52) u116 116),Z1801,Z1801⟩,⟨Z2889,(R Z7101 u85 85),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u72 Z1241 72),(R Z5163 u14 14),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2195 u44 44),(R (R Z6478 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u108 Z3097 108),(R (R Z7283 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z703,Z4348,Z703,Z703⟩,⟨(R u27 Z1404 27),(R Z5457 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2381 u102 102),(R (R Z6691 u52 52) u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3265,(R Z7544 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z922,Z4636,Z922,Z922⟩,⟨Z1551,Z5760,Z1551,Z1551⟩,⟨(R u101 Z2729 101),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3434,Z7700,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R Z5098 u14 14),Z1141,Z1141⟩,⟨(R u101 Z1903 101),(R (R Z6218 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),Z7143,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z491,(R Z4128 u14 14),Z491,Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5192 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2253 108),Z6558,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3158,(R (R Z7358 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z726 16),Z4424,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1461,Z5503,Z1461,Z1461⟩,⟨(R Z2434 u103 103),(R Z6753 u68 68),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3296,(R (R (R Z7584 u52 52) u85 85) u116 116),Z3296,Z3296⟩⟩,⟨⟨(R u91 Z964 91),Z4684,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1586 91),(R Z5851 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2783,Z6953,Z2783,Z2783⟩,⟨Z3508,(R Z7742 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3813,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1180,(R Z5117 u14 14),Z1180,Z1180⟩,⟨(R u121 Z2096 121),(R (R Z6278 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),(R (R Z7211 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4178 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1357,Z5316,Z1357,Z1357⟩,⟨(R u108 Z2270 108),Z6600,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3197,Z7387,Z3197,Z3197⟩⟩,⟨⟨(R Z772 u80 80),Z4508,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1507,Z5606,Z1507,Z1507⟩,⟨Z2541,(R (R (R Z6810 u68 68) u85 85) u104 104),Z2541,Z2541⟩,⟨Z3312,(R (R Z7609 u85 85) u104 104),Z3312,Z3312⟩⟩,⟨⟨(R Z1011 u52 52),(R Z4910 u14 14),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1628,(R Z5986 u68 68),Z1628,Z1628⟩,⟨Z2815,(R (R Z6988 u52 52) u116 116),Z2815,Z2815⟩,⟨Z3550,(R Z7771 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3603,(R Z7807 u104 104),(R u65 Z26 65)⟩,⟨Z1097,(R Z5063 u14 14),Z1097,Z1097⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z6070 u104 104),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2862,(R (R Z7031 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u72 Z382 72),Z3866,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1222 u8 8),(R Z5146 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2156 108),(R Z6414 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7262,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z4292,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1392 91),(R Z5424 u48 48),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2354 u14 14) u38 38) u45 45),(R (R Z6658 u52 52) u116 116),(R (R (R Z2354 u14 14) u38 38) u45 45),(R (R (R Z2354 u14 14) u38 38) u45 45)⟩,⟨Z3240,(R (R Z7518 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨Z898,Z4584,Z898,Z898⟩,⟨Z1537,(R Z5732 u48 48),Z1537,Z1537⟩,⟨Z2594,(R (R (R Z6852 u52 52) u68 68) u116 116),Z2594,Z2594⟩,⟨Z3373,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R (R Z7838 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z1113,(R Z5086 u14 14),Z1113,Z1113⟩,⟨(R Z1817 u103 103),(R Z6181 u85 85),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7114 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,⟨Z1245,(R (R Z5175 u14 14) u48 48),Z1245,Z1245⟩,⟨(R u108 Z2200 108),(R (R Z6517 u52 52) u116 116),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3112 57),(R (R Z7289 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z707,Z4368,Z707,Z707⟩,⟨(R u91 Z1424 91),Z5463,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2409,(R (R Z6696 u52 52) u116 116),Z2409,Z2409⟩,⟨Z3271,(R (R Z7557 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨Z929,(R Z4652 u48 48),Z929,Z929⟩,⟨(R u27 Z1558 27),(R Z5772 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2740 101),(R Z6893 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3446,Z7704,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1146 u85 85),(R Z5103 u14 14),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u39 (R u37 Z1961 37) 39),(R Z6241 u85 85),(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u121 Z2939 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z501,(R Z4136 u14 14),Z501,Z501⟩,⟨Z1330,(R Z5215 u48 48),Z1330,Z1330⟩,⟨(R u108 Z2257 108),(R Z6572 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3173,Z7365,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z731 16),(R Z4444 u48 48),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1476,Z5507,Z1476,Z1476⟩,⟨(R u108 Z2473 108),(R Z6759 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3300,(R (R Z7589 u85 85) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z973 91),Z4700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z5871,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2790,(R Z6960 u85 85),Z2790,Z2790⟩,⟨Z3519,(R Z7746 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1184,(R Z5125 u14 14),Z1184,Z1184⟩,⟨(R u121 Z2109 121),Z6289,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2955 57),(R Z7225 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1368 27),Z5341,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2274 108),(R Z6612 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3201,(R (R Z7393 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z783 16),Z4524,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1515,(R Z5634 u48 48),Z1515,Z1515⟩,⟨Z2560,(R (R Z6821 u68 68) u104 104),Z2560,Z2560⟩,⟨Z3316,(R Z7621 u85 85),Z3316,Z3316⟩⟩,⟨⟨Z1026,Z4939,Z1026,Z1026⟩,⟨Z1643,(R (R Z5997 u68 68) u104 104),Z1643,Z1643⟩,⟨Z2834,(R (R Z6997 u52 52) u116 116),Z2834,Z2834⟩,⟨Z3568,(R Z7775 u104 104),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7790,(R u1 Z9 1)⟩,⟨(R (R Z1040 u68 68) u116 116),Z4956,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1654,(R Z6009 u68 68),Z1654,Z1654⟩,⟨Z2843,(R Z7010 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z284 72),Z3835,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1199,(R Z5132 u14 14),Z1199,Z1199⟩,⟨Z2134,(R Z6369 u104 104),Z2134,Z2134⟩,⟨(R u121 Z2976 121),(R (R Z7244 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨(R u91 Z1380 91),Z5363,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),(R Z6617 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3207,(R Z7490 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z830,Z4540,Z830,Z830⟩,⟨(R Z1526 u14 14),Z5671,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2577,(R Z6834 u68 68),Z2577,Z2577⟩,⟨Z3326,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u65 Z31 65)⟩,⟨Z1102,(R Z5074 u14 14),Z1102,Z1102⟩,⟨(R Z1761 u102 102),(R (R Z6088 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2873,(R (R Z7049 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3876,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u72 Z1230 72),(R Z5151 u14 14),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2161,(R Z6430 u85 85),Z2161,Z2161⟩,⟨Z3052,(R (R (R Z7268 u52 52) u104 104) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z660,Z4312,Z660,Z660⟩,⟨(R u27 Z1397 27),Z5442,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,(R (R Z6674 u52 52) u116 116),Z2368,Z2368⟩,⟨Z3257,Z7534,Z3257,Z3257⟩⟩,⟨⟨Z908,Z4604,Z908,Z908⟩,⟨Z1542,Z5739,Z1542,Z1542⟩,⟨Z2636,(R (R Z6858 u68 68) u104 104),Z2636,Z2636⟩,⟨Z3382,(R (R Z7682 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7846,(R u65 Z67 65)⟩,⟨Z1134,(R Z5091 u14 14),Z1134,Z1134⟩,⟨Z1831,Z6200,Z1831,Z1831⟩,⟨(R u57 Z2923 57),Z7132,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4096 u48 48),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5184 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,Z6536,Z2209,Z2209⟩,⟨(R u121 Z3138 121),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4396 u48 48),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1429 91),Z5479,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,(R Z6726 u68 68),Z2421,Z2421⟩,⟨Z3282,(R (R Z7563 u52 52) u116 116),Z3282,Z3282⟩⟩,⟨⟨Z934,(R Z4664 u48 48),Z934,Z934⟩,⟨(R u27 Z1566 27),Z5812,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2768,(R (R Z6928 u52 52) u116 116),Z2768,Z2768⟩,⟨Z3471,(R (R Z7727 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z149,Z3776,Z149,Z149⟩,⟨Z1152,(R Z5110 u14 14),Z1152,Z1152⟩,⟨(R u39 (R u37 Z1972 37) 39),Z6258,(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u121 Z2944 121),(R (R Z7163 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z509,(R Z4152 u14 14),Z509,Z509⟩,⟨Z1349,(R Z5261 u48 48),Z1349,Z1349⟩,⟨(R u108 Z2262 108),Z6582,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3187,(R Z7371 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z763,Z4468,Z763,Z763⟩,⟨(R Z1498 u85 85),Z5590,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),(R Z6770 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3305,(R Z7600 u85 85),Z3305,Z3305⟩⟩,⟨⟨Z985,Z4720,Z985,Z985⟩,⟨(R u16 Z1614 16),(R Z5954 u68 68),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2802 u102 102),(R Z6969 u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3536,Z7761,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7794,(R u65 Z19 65)⟩,⟨(R Z1063 u5 5),Z4988,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R Z1658 u80 80),(R (R (R Z6016 u52 52) u68 68) u116 116),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2853 u103 103),(R Z7014 u104 104),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z298 u102 102),Z3858,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,(R Z5137 u14 14),Z1206,Z1206⟩,⟨(R u108 Z2144 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2980 121),(R (R Z7253 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4256,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1384 91),(R Z5397 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R Z6621 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),Z4556,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1530,(R Z5718 u48 48),Z1530,Z1530⟩,⟨Z2587,(R Z6843 u68 68),Z2587,Z2587⟩,⟨Z3351,Z7633,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7816 u104 104),Z35⟩,⟨Z1106,(R Z5078 u14 14),Z1106,Z1106⟩,⟨Z1773,(R Z6138 u104 104),Z1773,Z1773⟩,⟨(R Z2881 u52 52),Z7089,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3881,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1236,(R Z5156 u14 14),Z1236,Z1236⟩,⟨(R Z2191 u44 44),(R Z6438 u85 85),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7279 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z669,Z4332,Z669,Z669⟩,⟨(R u27 Z1401 27),Z5453,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2377 u102 102),Z6681,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3262,(R Z7541 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z916,Z4620,Z916,Z916⟩,⟨Z1547,Z5750,Z1547,Z1547⟩,⟨(R Z2644 u116 116),(R (R Z6862 u68 68) u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3417,Z7695,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R (R Z7850 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z5095 u14 14) u48 48),Z1138,Z1138⟩,⟨(R u101 Z1899 101),Z6210,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7140,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z485 u14 14),Z4116,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5189 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2250 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3149 121),Z7344,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4412,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1449,(R Z5491 u48 48),Z1449,Z1449⟩,⟨(R Z2430 u103 103),(R Z6743 u68 68),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3292,(R (R (R Z7574 u52 52) u85 85) u116 116),Z3292,Z3292⟩⟩,⟨⟨(R u27 Z941 27),(R Z4672 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1580 91),(R Z5848 u48 48),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2778 u38 38) u53 53),Z6949,(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩,⟨Z3491,(R (R Z7737 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3789,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1170,(R Z5114 u14 14),Z1170,Z1170⟩,⟨Z2064,Z6273,Z2064,Z2064⟩,⟨(R u57 Z2948 57),(R Z7180 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4168 u14 14),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1354,Z5312,Z1354,Z1354⟩,⟨(R u108 Z2267 108),Z6590,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3194,(R Z7375 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z768,Z4492,Z768,Z768⟩,⟨Z1502,Z5600,Z1502,Z1502⟩,⟨(R u121 Z2529 121),(R (R (R Z6802 u52 52) u68 68) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3309,(R (R Z7606 u85 85) u104 104),Z3309,Z3309⟩⟩,⟨⟨Z1001,(R Z4905 u14 14),Z1001,Z1001⟩,⟨(R u16 Z1623 16),(R (R Z5977 u68 68) u85 85),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2806,(R (R Z6978 u52 52) u116 116),Z2806,Z2806⟩,⟨Z3545,(R (R Z7765 u52 52) u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z5058 u14 14),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6065,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2858 u103 103),Z7026,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),Z3862,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1214,(R Z5142 u14 14),Z1214,Z1214⟩,⟨Z2150,(R Z6406 u85 85),Z2150,Z2150⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7259,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,Z4276,Z618,Z618⟩,⟨(R u91 Z1389 91),(R Z5402 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2350 u38 38) u45 45) u48 48),(R Z6626 u104 104),(R (R (R Z2350 u38 38) u45 45) u48 48),(R (R (R Z2350 u38 38) u45 45) u48 48)⟩,⟨Z3236,(R (R Z7508 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨Z887,Z4572,Z887,Z887⟩,⟨Z1534,(R Z5725 u48 48),Z1534,Z1534⟩,⟨(R Z2591 u116 116),(R (R Z6848 u68 68) u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3357,(R (R Z7656 u52 52) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7835,(R u1 Z39 1)⟩,⟨Z1110,(R Z5083 u14 14),Z1110,Z1110⟩,⟨(R Z1812 u103 103),(R (R Z6155 u52 52) u116 116),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2894,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z443 65),Z3885,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1242,(R (R Z5165 u14 14) u48 48),Z1242,Z1242⟩,⟨Z2196,Z6494,Z2196,Z2196⟩,⟨(R Z3100 u116 116),Z7284,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z704,Z4356,Z704,Z704⟩,⟨(R u91 Z1421 91),Z5460,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,(R (R Z6692 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3266,(R Z7545 u104 104),Z3266,Z3266⟩⟩,⟨⟨Z924,Z4640,Z924,Z924⟩,⟨Z1552,Z5767,Z1552,Z1552⟩,⟨(R u101 Z2732 101),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3441,(R (R Z7701 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u85 85),(R Z5099 u14 14),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6220 u52 52) u116 116),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2935 121),Z7144,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z497,(R Z4130 u14 14),Z497,Z497⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R u108 Z2254 108),Z6562,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3166,Z7360,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z727 16),Z4428,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1467,Z5504,Z1467,Z1467⟩,⟨(R u108 Z2462 108),(R Z6754 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3297,(R Z7585 u85 85),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z967 91),Z4688,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),(R Z5852 u48 48),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2784,(R (R Z6955 u52 52) u116 116),Z2784,Z2784⟩,⟨Z3509,(R Z7743 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3814,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1181,(R (R Z5120 u14 14) u48 48),Z1181,Z1181⟩,⟨(R u121 Z2100 121),(R (R Z6280 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),Z7212,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4180 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1358,Z5317,Z1358,Z1358⟩,⟨(R u108 Z2271 108),(R Z6606 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3198,(R (R Z7388 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z773 u80 80),Z4512,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1509,Z5607,Z1509,Z1509⟩,⟨Z2547,(R (R Z6813 u68 68) u85 85),Z2547,Z2547⟩,⟨Z3313,(R (R Z7610 u85 85) u104 104),Z3313,Z3313⟩⟩,⟨⟨(R Z1013 u52 52),(R Z4911 u14 14),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1634,(R Z5990 u68 68),Z1634,Z1634⟩,⟨(R u39 Z2816 39),Z6990,(R u39 Z2816 39),(R u39 Z2816 39)⟩,⟨Z3563,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z1098,(R (R Z5066 u14 14) u48 48),Z1098,Z1098⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6072 u104 104),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2863,(R (R Z7032 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3868,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R Z1224 u8 8),(R Z5147 u14 14),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2157 108),(R (R Z6417 u85 85) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7263,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z4296,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1393 91),Z5431,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R Z6659 u52 52) u116 116),(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R (R Z2355 u14 14) u38 38) u48 48)⟩,⟨Z3245,Z7519,Z3245,Z3245⟩⟩,⟨⟨Z901,Z4588,Z901,Z901⟩,⟨Z1538,(R Z5734 u48 48),Z1538,Z1538⟩,⟨(R Z2615 u52 52),(R Z6853 u68 68),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3375,(R Z7664 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R (R Z7839 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z1114,(R Z5087 u14 14),Z1114,Z1114⟩,⟨Z1818,(R Z6182 u85 85),Z1818,Z1818⟩,⟨(R Z2909 u104 104),Z7119,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,⟨(R u72 Z1246 72),(R (R Z5176 u14 14) u48 48),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2201 108),(R (R Z6518 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3118 57),Z7290,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z714,Z4372,Z714,Z714⟩,⟨(R u91 Z1425 91),Z5467,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,(R (R Z6697 u52 52) u116 116),Z2412,Z2412⟩,⟨Z3273,Z7558,Z3273,Z3273⟩⟩,⟨⟨Z930,(R Z4656 u48 48),Z930,Z930⟩,⟨(R u27 Z1559 27),(R Z5773 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2748 u85 85),(R (R Z6897 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3447,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5105 u14 14),Z1148,Z1148⟩,⟨(R u39 (R u37 Z1962 37) 39),Z6245,(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u121 Z2940 121),(R Z7149 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z504,(R Z4142 u14 14),Z504,Z504⟩,⟨Z1331,Z5221,Z1331,Z1331⟩,⟨(R u108 Z2258 108),Z6577,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3174,(R (R Z7366 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z733 16),Z4448,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1483,Z5508,Z1483,Z1483⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6760 u52 52) u68 68) u116 116),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3301,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z5872,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2792,(R Z6962 u85 85),Z2792,Z2792⟩,⟨Z3521,(R Z7747 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3827,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1193,(R Z5127 u14 14),Z1193,Z1193⟩,⟨Z2112,(R Z6350 u85 85),Z2112,Z2112⟩,⟨(R u57 Z2956 57),(R Z7226 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4212,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1369 27),(R Z5345 u48 48),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2275 108),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3202,(R (R Z7394 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4526 u48 48),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1518,Z5640,Z1518,Z1518⟩,⟨Z2561,(R (R (R Z6825 u52 52) u68 68) u116 116),Z2561,Z2561⟩,⟨Z3317,(R Z7622 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z1036 u68 68),Z4948,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1645,(R (R Z5998 u68 68) u104 104),Z1645,Z1645⟩,⟨Z2836,Z6998,Z2836,Z2836⟩,⟨Z3569,(R (R Z7783 u52 52) u116 116),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31871 ok31871)
