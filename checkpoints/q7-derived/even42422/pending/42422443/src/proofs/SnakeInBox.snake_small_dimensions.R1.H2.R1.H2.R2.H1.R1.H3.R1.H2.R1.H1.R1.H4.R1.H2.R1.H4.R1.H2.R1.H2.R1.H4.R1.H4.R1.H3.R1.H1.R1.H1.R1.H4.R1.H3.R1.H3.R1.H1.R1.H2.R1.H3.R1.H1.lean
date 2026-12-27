import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 16040452239) (lf 9150593950447406153752) (lf 16040452239) (lf 16040452239)) (node (lf 6107603027) (lf 87969520812064) (lf 6107603027) (lf 6107603027)) (lf 1007733)) (node (node (lf 116560313385106) (lf 1026927927625547800) (lf 116560313385106) (lf 116560313385106)) (node (lf 1564823) (lf 1144046259633373248) (lf 1564823) (lf 1564823)) (lf 6241869851) (lf 9372081034554964132026)) (node (node (lf 34636696870927) (lf 1144021519413788718) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472891) (lf 15972884590) (lf 139101174472891) (lf 139101174472891)) (lf 70925010329633) (lf 3326217)) (node (node (lf 15369412781) (lf 1117018065000661092) (lf 15369412781) (lf 15369412781)) (node (lf 869298094524989600) (lf 129754184122416) (lf 869298094524989600) (lf 869298094524989600)) (lf 1117024664420122824) (lf 3522881))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849705) (lf 9150422815860589019164) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832804037) (lf 891820486949388356) (lf 14832804037) (lf 14832804037)) (lf 8389566565)) (node (node (lf 1261038684137005078) (lf 131951864545291) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416622745) (lf 1144046261780856928) (lf 12416622745) (lf 12416622745)) (lf 68725718605909) (lf 139104664527037)) (node (node (lf 122608365592731) (lf 1026927929907249210) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905906333) (lf 990895280101228604) (lf 139100905906333) (lf 139100905906333)) (lf 1876069) (lf 3195163)) (node (node (lf 3288670247) (lf 864777999537930270) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 130855037943876) (lf 56630687899719) (lf 56630687899719)) (lf 16040943843) (lf 3293515))) (node (node (node (lf 87420906365063) (lf 107212853870620) (lf 87420906365063) (lf 87420906365063)) (node (lf 434227) (lf 8265105202209998159902) (lf 434227) (lf 434227)) (lf 14430134471) (lf 9298276040562678857908)) (node (node (lf 120409073901723) (lf 878304193193394216) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 11811577904) (lf 12819325083) (lf 12819325083)) (lf 9298167940976811344028) (lf 115457138711704186634616894)) (node (node (lf 53328528777241) (lf 954873085252239432) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 120955809267726) (lf 12953575583) (lf 12953575583)) (lf 1876165) (lf 3522857)) (node (node (lf 59927477755949) (lf 1035933477075992640) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646791) (lf 14764998748) (lf 1646791) (lf 1646791)) (lf 132507057627309) (lf 3473751))) (node (node (node (lf 11812470929) (lf 126456924602470) (lf 11812470929) (lf 11812470929)) (node (lf 1548469) (lf 9150422829054728552500) (lf 1548469) (lf 1548469)) (lf 16711852233) (lf 2039993)) (node (node (lf 121506840682651) (lf 963877534184423468) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977629) (lf 1466448) (lf 35738221977629) (lf 35738221977629)) (lf 140202833862815) (lf 70926889590849)) (node (node (lf 123705863938193) (lf 1144030866671910996) (lf 123705863938193) (lf 123705863938193)) (node (lf 96716463925156082222497824) (lf 96767761055776) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16711999717) (lf 3424567)) (node (node (lf 61026049777679) (lf 138554572406908) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 7231970438291049119770) (lf 15906480325) (lf 15906480325)) (lf 140203907735787) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 6862900449926877265948) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 7231970450385677025328) (lf 1744981) (lf 1744981)) (lf 111830139851395718072385586)) (node (node (lf 1677910035) (lf 1144021517937393688) (lf 1677910035) (lf 1677910035)) (node (lf 4362543157) (lf 9371954905720602493000) (lf 4362543157) (lf 4362543157)) (lf 6107586587) (lf 68727732019261)) (node (node (lf 86441664369572614550765582) (lf 1008913530995081268) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399599773) (lf 1048695) (lf 103916399599773) (lf 103916399599773)) (lf 70925010214945) (lf 3260687)) (node (node (lf 15302295724) (lf 1117019164512288870) (lf 15302295724) (lf 15302295724)) (node (lf 1630403) (lf 108864268189756) (lf 1630403) (lf 1630403)) (lf 1117024664419893416) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3309947) (lf 13355901063) (lf 13355901063)) (node (lf 106114751766697) (lf 9298194926834138529820) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745093) (lf 990899678751719492) (lf 1745093) (lf 1745093)) (lf 7852564533)) (node (node (lf 1319065) (lf 1144021518205829148) (lf 1319065) (lf 1319065)) (node (lf 16711688377) (lf 1144052859924365436) (lf 16711688377) (lf 16711688377)) (lf 68725718556701) (lf 1139548161054703804)) (node (node (lf 8191075032088930599054) (lf 1135014320964337722) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808193998979228) (lf 1112511166905303108) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1603345246266892386) (lf 3490077)) (node (node (lf 11879653543) (lf 131951999713310) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093634) (lf 122059079008326) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056427) (lf 3244369))) (node (node (node (lf 113810124955783) (lf 95667175841838) (lf 113810124955783) (lf 113810124955783)) (node (lf 1482931) (lf 1144046257351671838) (lf 1482931) (lf 1482931)) (lf 9076798001593970114710) (lf 974951)) (node (node (lf 981886983818403986) (lf 963877533915988008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 12616958003) (lf 1548349) (lf 1548349)) (lf 1826911) (lf 1148555360443678942)) (node (node (lf 88521357631633) (lf 1035937878545055816) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325179) (lf 9530507278) (lf 17114325179) (lf 17114325179)) (lf 61029808365639) (lf 3457327)) (node (node (lf 1548461) (lf 1144019868133081152) (lf 1548461) (lf 1548461)) (node (lf 1695949) (lf 130857722298476) (lf 1695949) (lf 1695949)) (lf 8855504637150434525356) (lf 3195229))) (node (node (node (lf 10109185075051814371347) (lf 136352529252472) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 516153) (lf 9150620987438333214772) (lf 516153) (lf 516153)) (lf 15101141145) (lf 8523833435)) (node (node (lf 14832378013) (lf 1116999921515298860) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311901) (lf 14764925020) (lf 68723839311901) (lf 68723839311901)) (lf 9371954918371161194702) (lf 14167680482238152835136)) (node (node (lf 123708011454617) (lf 1117010368419266646) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228420168508112928) (lf 10738073632) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 16711999689) (lf 3359035)) (node (node (lf 91277957943850287122137102) (lf 9150287705672744402968) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714439) (lf 8191237158922709663770) (lf 16040714439) (lf 16040714439)) (lf 140203773452463) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 6420223628153316507676) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531274456545771588) (lf 999895880608383024) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 2056403)) (node (node (lf 5838725143) (lf 878304192388087836) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 9372062992111659581512) (lf 4362543145) (lf 4362543145)) (lf 16846135515) (lf 70926889361469)) (node (node (lf 88521357582479) (lf 1116999922052169780) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 846775146974248992) (lf 106115557138589) (lf 106115557138589)) (lf 15101304993) (lf 3391763)) (node (node (lf 3154452519) (lf 138554572824700) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 129754989428796) (lf 55531042054213) (lf 55531042054213)) (lf 7315742819) (lf 3162439))) (node (node (node (lf 1188989886728814596) (lf 3539325) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 106114751733905) (lf 8486313008707584557086) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443482325) (lf 8707854103567829532742) (lf 16443482325) (lf 16443482325)) (lf 16712114389)) (node (node (lf 32437673631771) (lf 963877533244899358) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091634) (lf 9530433550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 12839492372788973043740) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 1112519965682810988) (lf 4362592287) (lf 4362592287)) (lf 1876195) (lf 3211553)) (node (node (lf 12416589993) (lf 864785696119324716) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 14764703824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1639378441399517284) (lf 3375445))) (node (node (node (lf 927837191354318991) (lf 107215269789760) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1387141674337476658) (lf 9371846801737359360040) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 14430150809) (lf 2023655)) (node (node (lf 51129505521691) (lf 131954482937896) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 13154803780) (lf 68723839311931) (lf 68723839311931)) (lf 52232909938719) (lf 9408965512754617893054)) (node (node (lf 106113677910169) (lf 1135017070347386952) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 107762474844186) (lf 1581121) (lf 1581121)) (lf 13208400242012120989734) (lf 3375413)) (node (node (lf 15906250925) (lf 1144024266179592264) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 7231817309306648477710) (lf 1695939) (lf 1695939)) (lf 1957999) (lf 3162463))) (node (node (node (lf 10403111059) (lf 878294296514854936) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 1080987068354265146) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1117015867253227672) (lf 16980599019)) (node (node (lf 1302559) (lf 878307492130979886) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 14899142750) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9371954918370892693662) (lf 3326211)) (node (node (lf 8265006124671624773784) (lf 1035951072684589152) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171361) (lf 130852622024736) (lf 106115557171361) (lf 106115557171361)) (lf 16175112361) (lf 3506491)) (node (node (lf 16040468655) (lf 6862999526919656341528) (lf 16040468655) (lf 16040468655)) (node (lf 16040714383) (lf 8117360113933724549152) (lf 16040714383) (lf 16040714383)) (lf 9372026984762365821102) (lf 3195245)))) (node (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 106114751783085) (lf 8264952078723155656732) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 8781532987974186729532) (lf 14295916741) (lf 14295916741)) (lf 8389599349)) (node (node (lf 14429708439) (lf 963877533110681628) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 9150621006130030886998) (lf 8120639529) (lf 8120639529)) (lf 14967070875) (lf 139105067180253)) (node (node (lf 122608365609119) (lf 900827140340645946) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 882803945067020336) (lf 139101174472861) (lf 139101174472861)) (lf 6778806307) (lf 3473689)) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 1026932878649893058) (lf 13153992772) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16040960235) (lf 3342663))) (node (node (node (lf 1215988393071165446) (lf 3211649) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 7084346957107568115856) (lf 9150422816960100646942) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248672278) (lf 122054381387856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549813)) (node (node (lf 85232590957989897410068490) (lf 1116999920575774750) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559963) (lf 10737836064) (lf 105016045559963) (lf 105016045559963)) (lf 139103322218653) (lf 69827243663455)) (node (node (lf 35736342749209) (lf 131954483134528) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 103363622961166) (lf 4228243487) (lf 4228243487)) (lf 15906676933) (lf 3375401)) (node (node (lf 128655344124076) (lf 954868683783176256) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436416071) (lf 1048656) (lf 5436416071) (lf 5436416071)) (lf 139104396091627) (lf 3539285))) (node (node (node (lf 10738606222) (lf 117660831580246) (lf 10738606222) (lf 10738606222)) (node (lf 12685090997) (lf 9150422825756193669166) (lf 12685090997) (lf 12685090997)) (lf 16711868569) (lf 13872528070710259515448)) (node (node (lf 10478164998020239958042) (lf 878304193461829676) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064438813) (lf 13289021510) (lf 33539064438813) (lf 33539064438813)) (lf 12913288357932669026334) (lf 70927023808609)) (node (node (lf 123708011454623) (lf 1035944475614822484) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 122056126218266) (lf 70922862567473) (lf 70922862567473)) (lf 16040911015) (lf 3506485)) (node (node (lf 26941189316623) (lf 1117015862554853472) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925315) (lf 7231970431693979353102) (lf 1925315) (lf 1925315)) (lf 1648386740300103782) (lf 3342687))) (node (node (node (lf 14295670937) (lf 878307490654584856) (lf 14295670937) (lf 14295670937)) (node (lf 1515671) (lf 9371846814931498893376) (lf 1515671) (lf 1515671)) (lf 1794139) (lf 17114816731)) (node (node (lf 18144022421519) (lf 1026927929101942830) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 15838666860) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 70925010329693) (lf 3383707)) (node (node (lf 1306097771362959395) (lf 1135030264486920288) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 869299194305118384) (lf 108863462883376) (lf 869299194305118384) (lf 869299194305118384)) (lf 16712081609) (lf 3350935)) (node (node (lf 11745419407) (lf 8486340027006813945880) (lf 11745419407) (lf 11745419407)) (node (lf 22549241928) (lf 8191237162221244547104) (lf 22549241928) (lf 22549241928)) (lf 132507192107185) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 131403384938639) (lf 9150620972045170425880) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 8191345248612301635616) (lf 5704933395) (lf 5704933395)) (lf 958547)) (node (node (lf 116560313417874) (lf 131954482806808) (lf 116560313417874) (lf 116560313417874)) (node (lf 2023615) (lf 9371900862525073948744) (lf 2023615) (lf 2023615)) (lf 6376087635) (lf 2072701)) (node (node (lf 52228882915343) (lf 878307492533633076) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 16577839214) (lf 103916399665325) (lf 103916399665325)) (lf 70925010313297) (lf 3162383)) (node (node (lf 12081004712) (lf 1135032463510175844) (lf 12081004712) (lf 12081004712)) (node (lf 565315) (lf 130853695766576) (lf 565315) (lf 565315)) (lf 1117024664420122792) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783057) (lf 9371846795140289593372) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443482325) (lf 990899676335702084) (lf 16443482325) (lf 16443482325)) (lf 8389566549)) (node (node (lf 10805780631) (lf 131954482839580) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 9372081019704308629600) (lf 16711622837) (lf 16711622837)) (lf 68725987057749) (lf 139104664395965)) (node (node (lf 122606218043535) (lf 1035935129162006586) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 891820490371940420) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 59930162520133) (lf 3277083)) (node (node (lf 3825606697) (lf 954849992085504030) (lf 3825606697) (lf 3825606697)) (node (lf 12027664485213765386246) (lf 13154385988) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16846282987) (lf 3342667))) (node (node (node (lf 96216999387271) (lf 107212988088350) (lf 96216999387271) (lf 96216999387271)) (node (lf 483379) (lf 1080987066475216926) (lf 483379) (lf 483379)) (lf 14967038151) (lf 2023543)) (node (node (lf 837756402579759250) (lf 878307491728326696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845889723) (lf 12013928496) (lf 16845889723) (lf 16845889723)) (lf 9298167940976811278492) (lf 140204578824415)) (node (node (lf 53330676293661) (lf 963880284506996808) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 122055320911886) (lf 17114341567) (lf 17114341567)) (lf 16443613413) (lf 3359023)) (node (node (lf 1450157) (lf 131954281414720) (lf 1450157) (lf 1450157)) (node (lf 1646789) (lf 129757271130206) (lf 1646789) (lf 1646789)) (lf 139104127590573) (lf 3490135))) (node (node (node (lf 1204243) (lf 16107307019) (lf 1204243) (lf 1204243)) (node (lf 16443220149) (lf 9297996781644673400884) (lf 16443220149) (lf 16443220149)) (lf 14295834777) (lf 2056315)) (node (node (lf 12684861595) (lf 1008913530458210348) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 974928) (lf 68723839311925) (lf 68723839311925)) (lf 140202699579599) (lf 70926889394241)) (node (node (lf 123708011454621) (lf 1008923977362178134) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288241696) (lf 103364830920736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712081639) (lf 3473719)) (node (node (lf 61027123585039) (lf 139654084034686) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906611405) (lf 8117414153830718210074) (lf 15906611405) (lf 15906611405)) (lf 140203907735783) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365801) (lf 8264852999531353325596) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 7305793455477668479024) (lf 51132995625029) (lf 51132995625029)) (lf 2056437)) (node (node (lf 2080579607) (lf 878288799225069596) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 9371972920119112007752) (lf 3825639465) (lf 3825639465)) (lf 8255135771) (lf 70926889558125)) (node (node (lf 88521357615255) (lf 1026927929504596020) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 2023552) (lf 139100906021037) (lf 139100906021037)) (lf 15101321437) (lf 3293455)) (node (node (lf 125356406571176) (lf 1135033563021803622) (lf 125356406571176) (lf 125356406571176)) (node (lf 1728707) (lf 12617121852) (lf 1728707) (lf 1728707)) (lf 1117024664285675688) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766673) (lf 1144046257217454108) (lf 106114751766673) (lf 106114751766673)) (node (lf 2007253) (lf 999906878006476868) (lf 2007253) (lf 2007253)) (lf 7852433461)) (node (node (lf 1515673) (lf 878294296917508126) (lf 1515673) (lf 1515673)) (node (lf 9150449853405299277976) (lf 2023475) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12839492374438441861204) (lf 1139548161054572732)) (node (node (lf 8191210140627843104918) (lf 1144021520219095098) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1112519962998456388) (lf 1564735) (lf 1564735)) (lf 1603345245797105732) (lf 3359007)) (node (node (lf 12416589993) (lf 1116979578671136798) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 129755660517446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941613) (lf 3260753))) (node (node (node (lf 783713206245908614) (lf 107214061830190) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1532083) (lf 9298275992726942973982) (lf 1532083) (lf 1532083)) (lf 15101255893) (lf 974935)) (node (node (lf 981886983952621714) (lf 1008913530189774888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 12617932860) (lf 35738222026805) (lf 35738222026805)) (lf 69825498701911) (lf 1148555360443678910)) (node (node (lf 106113677910173) (lf 131954817695755) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226783) (lf 87971265249306) (lf 12819226783) (lf 12819226783)) (lf 61029808136231) (lf 3178801)) (node (node (lf 1941677) (lf 1008916277358231624) (lf 1941677) (lf 1941677)) (node (lf 1679555) (lf 15838740588) (lf 1679555) (lf 1679555)) (lf 9298240007368015970476) (lf 3277149))) (node (node (node (lf 1237139) (lf 138551552508028) (lf 1237139) (lf 1237139)) (node (lf 466983) (lf 9298276004821570879540) (lf 466983) (lf 466983)) (lf 16711950489) (lf 8523833403)) (node (node (lf 121508719763613) (lf 1135014320024813612) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 16577691740) (lf 68723570810925) (lf 68723570810925)) (lf 8265145767599913156766) (lf 14167680481138641207360)) (node (node (lf 123708011454609) (lf 1135024766928781398) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421857) (lf 120957017227296) (lf 106115691421857) (lf 106115691421857)) (lf 16711999657) (lf 3391803)) (node (node (lf 11879702695) (lf 9297861658262689251352) (lf 11879702695) (lf 11879702695)) (node (lf 13893165199) (lf 8707745992987516633114) (lf 13893165199) (lf 13893165199)) (lf 9372026984762366017742) (lf 3506535)))) (node (node (node (node (lf 13020315782) (lf 3252619) (lf 13020315782) (lf 13020315782)) (node (lf 1369129474381430828) (lf 9150341751067296202780) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1531287651155091538) (lf 8191345257408394657840) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2056371)) (node (node (lf 10671562903) (lf 878307490923020316) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 9372081006510169096264) (lf 4362543129) (lf 4362543129)) (lf 14832853147) (lf 68726792364093)) (node (node (lf 122606352326807) (lf 1135014320561684532) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 1112492472791433248) (lf 139101174472885) (lf 139101174472885)) (lf 123709958095008) (lf 3375385)) (node (node (lf 6912548903) (lf 139654083887115) (lf 6912548903) (lf 6912548903)) (node (lf 11953868501719538221060) (lf 130854501072956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8255283307) (lf 3211591))) (node (node (node (lf 122891) (lf 3359103) (lf 122891) (lf 122891)) (node (lf 132504104607913) (lf 9150395795362336374814) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 8781641079862801956934) (lf 1761367) (lf 1761367)) (lf 16712114357)) (node (node (lf 85232590831888008332066826) (lf 1008913529518686238) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 16577052686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12839492374438441811996) (lf 70927023824991)) (node (node (lf 1318945) (lf 1008913531800387648) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 84671925010446) (lf 4228341807) (lf 4228341807)) (lf 15906676963) (lf 3277089)) (node (node (lf 12550791341) (lf 900814493138354220) (lf 12550791341) (lf 12550791341)) (node (lf 1646665) (lf 14898937936) (lf 1646665) (lf 1646665)) (lf 1639370194860933164) (lf 3391829))) (node (node (node (lf 927837191354310790) (lf 109960827043851) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11363716799950966136882) (lf 9371846803936382615596) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15101255881) (lf 2023639)) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504365) (lf 13154312260) (lf 33539064504365) (lf 33539064504365)) (lf 69825364418591) (lf 70927023841401)) (node (node (lf 123705863954585) (lf 1144024269602144328) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356260913) (lf 108861986488346) (lf 35738356260913) (lf 35738356260913)) (lf 16040911075) (lf 3391797)) (node (node (lf 130304812916909) (lf 1008923973939626070) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794255) (lf 7231844330904412749838) (lf 1794255) (lf 1794255)) (lf 61030076833839) (lf 3211615))) (node (node (node (lf 14161240211) (lf 878296495538143256) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 9150593969139103825978) (lf 1515699) (lf 1515699)) (lf 1117010369560772760) (lf 16980599003)) (node (node (lf 18144022454295) (lf 900827139535339566) (lf 18144022454295) (lf 18144022454295)) (node (lf 95509714830349899919687724) (lf 16577708126) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 9371950412022486253726) (lf 3416479)) (node (node (lf 8265006124671624773776) (lf 131956428505099) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 10738466848) (lf 106115557105825) (lf 106115557105825)) (lf 16711983305) (lf 3522875)) (node (node (lf 97318524477583) (lf 8486313005409049673752) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770998018190) (lf 8191147090228696973344) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9372026984762097385646) (lf 3244397)))) (node (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 97318524526737) (lf 8412526031313100505116) (lf 97318524526737) (lf 97318524526737)) (node (lf 1745107) (lf 882808889648119868) (lf 1745107) (lf 1745107)) (lf 8121131109)) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 1144046261109768278) (lf 8120639513) (lf 8120639513)) (lf 14698569883) (lf 139105067180221)) (node (node (lf 87421577519247) (lf 954870335869190202) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 882808893070671932) (lf 103915996946589) (lf 103915996946589)) (lf 6913024035) (lf 3490073)) (node (node (lf 15503581351) (lf 1144052856904466556) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276696404162) (lf 120959433146436) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15906726115) (lf 3162443))) (node (node (node (lf 1215997189164187654) (lf 3277185) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8855301943827497320616) (lf 9297996769550045495326) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12618104419007622332438) (lf 999920072146010204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443547861)) (node (node (lf 102815008792731) (lf 1135014319085289502) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 12013797408) (lf 12685107355) (lf 12685107355)) (lf 139103053717661) (lf 69827243663423)) (node (node (lf 53328528793625) (lf 1116999922857476160) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 107761669537806) (lf 8523341871) (lf 8523341871)) (lf 1941733) (lf 3408169)) (node (node (lf 15704998060) (lf 963875883037933632) (lf 15704998060) (lf 15704998060)) (node (lf 5436416069) (lf 122060555403356) (lf 5436416069) (lf 5436416069)) (lf 139104396091621) (lf 3359063))) (node (node (node (lf 11812348046) (lf 123154966773771) (lf 11812348046) (lf 11812348046)) (node (lf 12685090997) (lf 9371846805035894243374) (lf 12685090997) (lf 12685090997)) (lf 15101239497) (lf 1693419988264583224)) (node (node (lf 1279072875734892573) (lf 878307491996762156) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 68723570860077) (lf 13288529990) (lf 68723570860077) (lf 68723570860077)) (lf 12913288357932668993566) (lf 70927023808577)) (node (node (lf 106113677893785) (lf 131955624009812) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567457) (lf 129752707727386) (lf 70922862567457) (lf 70922862567457)) (lf 15503777959) (lf 3522869)) (node (node (lf 34637904994319) (lf 1135030261064368224) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925339) (lf 8191237152325639897102) (lf 1925339) (lf 1925339)) (lf 1648378493627318318) (lf 3514795))) (node (node (node (lf 14295670941) (lf 900827138058944536) (lf 14295670941) (lf 14295670941)) (node (lf 2023609) (lf 1080987068756918336) (lf 2023609) (lf 2023609)) (lf 6376104027) (lf 17114816699)) (node (node (lf 34636831121423) (lf 131954482987054) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 16577822828) (lf 106115557187765) (lf 106115557187765)) (lf 53332690051105) (lf 3178761)) (node (node (lf 12148121769) (lf 1144037463741677664) (lf 12148121769) (lf 12148121769)) (node (lf 869299194305118368) (lf 11811815472) (lf 869299194305118368) (lf 869299194305118368)) (lf 16712081577) (lf 3375425)) (node (node (lf 16040452263) (lf 9297996766251510611992) (lf 16040452263) (lf 16040452263)) (node (lf 22549364817) (lf 990879885126402080) (lf 22549364817) (lf 22549364817)) (lf 16175194289) (lf 3162479))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (node (lf 131404458745999) (lf 1144046256949018648) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 990879887542419488) (lf 14698586323) (lf 14698586323)) (lf 1007735)) (node (node (lf 116560313417880) (lf 1116999920173121560) (lf 116560313417880) (lf 116560313417880)) (node (lf 9076653869361316282518) (lf 9371909869724328706120) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8255168603) (lf 70926889607277)) (node (node (lf 52228882882575) (lf 900827139937992756) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399665309) (lf 1048627) (lf 103916399665309) (lf 103916399665309)) (lf 53332555735073) (lf 3211535)) (node (node (lf 15302230184) (lf 1144039662764933220) (lf 15302230184) (lf 15302230184)) (node (lf 581699) (lf 11812208688) (lf 581699) (lf 581699)) (lf 1080990369708572840) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 1080987066340999196) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810645) (lf 8191345268403510935620) (lf 1810645) (lf 1810645)) (lf 8389566517)) (node (node (lf 1253527) (lf 1116999920441557020) (lf 1253527) (lf 1253527)) (node (lf 12953526441) (lf 1135043461646352504) (lf 12953526441) (lf 12953526441)) (lf 53332555767837) (lf 139104127525053)) (node (node (lf 122608365592719) (lf 131954483085370) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401632412) (lf 1112497972765573188) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 64328745918533) (lf 3326235)) (node (node (lf 1333096279248805926) (lf 963857191340261406) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 12027736542807803314182) (lf 13288210502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1958123) (lf 3178833))) (node (node (node (lf 96217938927759) (lf 107213659177000) (lf 96217938927759) (lf 96217938927759)) (node (lf 417827) (lf 9150593953745941037086) (lf 417827) (lf 417827)) (lf 14967038103) (lf 991351)) (node (node (lf 981871590655615122) (lf 900827139132686376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 11812134960) (lf 16845856923) (lf 16845856923)) (lf 9298154428528259072156) (lf 140204578693311)) (node (node (lf 53330676293657) (lf 1008916280780783688) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 129751902421006) (lf 12819325103) (lf 12819325103)) (lf 15906676933) (lf 3408175)) (node (node (lf 12685025453) (lf 1116998270368809024) (lf 12685025453) (lf 12685025453)) (node (lf 876635) (lf 130856782774366) (lf 876635) (lf 876635)) (lf 9298240007368016167116) (lf 3539287))) (node (node (node (lf 1812127763) (lf 16107307075) (lf 1812127763) (lf 1812127763)) (node (lf 16443220149) (lf 1080969475765305396) (lf 16443220149) (lf 16443220149)) (lf 16711852185) (lf 8523849851)) (node (node (lf 14832345243) (lf 1026927928967725100) (lf 14832345243) (lf 14832345243)) (node (lf 35738221912093) (lf 2023504) (lf 35738221912093) (lf 35738221912093)) (lf 140202699579551) (lf 70926620958785)) (node (node (lf 106113677861009) (lf 1026938375871692886) (lf 106113677861009) (lf 106113677861009)) (node (lf 96718788228421268288176160) (lf 107762877497376) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16175128777) (lf 3506487)) (node (node (lf 11142112670088899641358) (lf 6641530511643681980440) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 129757137707204) (lf 8781496940485470027802) (lf 129757137707204) (lf 129757137707204)) (lf 132507192058031) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 9150296715071022415900) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045637) (lf 891809488611885104) (lf 64327672045637) (lf 64327672045637)) (lf 2056439)) (node (node (lf 5838675991) (lf 878294296783290396) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 9371981927318366765128) (lf 3825639449) (lf 3825639449)) (lf 14967087323) (lf 70926889492573)) (node (node (lf 88521357615247) (lf 1035935128759353396) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021021) (lf 1071955127135223822) (lf 139100906021021) (lf 139100906021021)) (lf 123710025212065) (lf 3326223)) (node (node (lf 1368103) (lf 1144040762276560998) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 120958896275516) (lf 1859779) (lf 1859779)) (lf 1925227) (lf 3293509))) (node (node (node (lf 4899282969) (lf 3416479) (lf 4899282969) (lf 4899282969)) (node (lf 132504104607917) (lf 6862999530218191224862) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206597) (lf 999907975236288582) (lf 134705007206597) (lf 134705007206597)) (lf 16980582645)) (node (node (lf 12416458905) (lf 878307491057238046) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 9529876494) (lf 1531963) (lf 1531963)) (lf 12839366271999406669852) (lf 1139548160517701820)) (node (node (lf 8191210140627843104910) (lf 900827140743299136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 108863664291910) (lf 4362592315) (lf 4362592315)) (lf 15906676963) (lf 3440927)) (node (node (lf 1450153) (lf 1144001176435408926) (lf 1450153) (lf 1450153)) (node (lf 8486430125394151096454) (lf 130855172161606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68726792478821) (lf 3293521))) (node (node (node (lf 927828394321764486) (lf 107214464483380) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466515) (lf 6641611585233067819048) (lf 1466515) (lf 1466515)) (lf 14430150857) (lf 2040055)) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 16577429564) (lf 35738222026797) (lf 35738222026797)) (lf 53332690001951) (lf 1148555360443547838)) (node (node (lf 123705863954589) (lf 131954818703432) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325167) (lf 96767358402586) (lf 17114325167) (lf 17114325167)) (lf 13208400242012121219110) (lf 3309873)) (node (node (lf 15906349229) (lf 131954818285640) (lf 15906349229) (lf 15906349229)) (node (lf 1794253) (lf 15972958318) (lf 1794253) (lf 1794253)) (lf 9298226494919463764140) (lf 3293533))) (node (node (node (lf 1269907) (lf 139651064135806) (lf 1269907) (lf 1269907)) (node (lf 516119) (lf 1080969476167958586) (lf 516119) (lf 516119)) (lf 16711753881) (lf 114248139091603012690067514)) (node (node (lf 14832607389) (lf 1144021519279570988) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810909) (lf 14898937907) (lf 68723570810909) (lf 68723570810909)) (lf 9371954918371161194654) (lf 3162371)) (node (node (lf 7084274890716363292816) (lf 1144031966183538774) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691323553) (lf 122056528871456) (lf 106115691323553) (lf 106115691323553)) (lf 16712081637) (lf 3440955)) (node (node (lf 12819243183) (lf 8264852997332330070040) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 7231916398394055458848) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017710) (lf 3539303)))) (node (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (node (lf 1369129474381430824) (lf 8264925057125391384604) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1531287651155091524) (lf 7305793462074738245692) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 9224480056518695862450)) (node (node (lf 10671546515) (lf 900827138327379996) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 1080987070099095636) (lf 8120705081) (lf 8120705081)) (lf 14967070931) (lf 114852675792889672658288700)) (node (node (lf 105014166282383) (lf 1144021519816441908) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 98417028759584) (lf 106115557073053) (lf 106115557073053)) (lf 6913040483) (lf 3408153)) (node (node (lf 6912598055) (lf 139654084452478) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 12617515068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449960547) (lf 3227975))) (node (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 132503030800529) (lf 9297969747952281223198) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641470535) (lf 999920069864292432) (lf 52232641470535) (lf 52232641470535)) (lf 16980549861)) (node (node (lf 85232590957989897477251082) (lf 1026927928028200990) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104751532957909018) (lf 12013748250) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 139103322218709) (lf 70927023726687)) (node (node (lf 18144022470681) (lf 1026927930309902400) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 87970459942926) (lf 4228341791) (lf 4228341791)) (lf 15369789637) (lf 3326241)) (node (node (lf 12483674284) (lf 131953073455150) (lf 12483674284) (lf 12483674284)) (node (lf 44535120453701) (lf 15838576720) (lf 44535120453701) (lf 44535120453701)) (lf 1639378441399517228) (lf 3473749))) (node (node (node (lf 97317584773263) (lf 109964250185800) (lf 97317584773263) (lf 97317584773263)) (node (lf 11363716799950966136882) (lf 1144046258291195948) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16711950551) (lf 2039929)) (node (node (lf 51131384602653) (lf 1135014319756378152) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504349) (lf 16577495108) (lf 33539064504349) (lf 33539064504349)) (lf 12913288357932669026390) (lf 70927023841377)) (node (node (lf 106113677910161) (lf 963886881576763476) (lf 106113677910161) (lf 106113677910161)) (node (lf 70922862583841) (lf 10335420442) (lf 70922862583841) (lf 70922862583841)) (lf 15504007367) (lf 3424565)) (node (node (lf 15906349229) (lf 1144031962760986710) (lf 15906349229) (lf 15906349229)) (node (lf 1925327) (lf 8191075022739054264334) (lf 1925327) (lf 1925327)) (lf 69826438324271) (lf 3277151))) (node (node (node (lf 12147990675) (lf 878297595049787416) (lf 12147990675) (lf 12147990675)) (node (lf 1564857) (lf 9150620990736868098106) (lf 1564857) (lf 1564857)) (lf 1117015867253129368) (lf 16980598971)) (node (node (lf 18144022454287) (lf 954870335063883822) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919687708) (lf 15838576691) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1843297) (lf 3514795)) (node (node (lf 8265006124671624741008) (lf 131956429316192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115288670369) (lf 103365904662576) (lf 106115288670369) (lf 106115288670369)) (lf 16711983273) (lf 3195197)) (node (node (lf 105015240155279) (lf 9297969744653746339864) (lf 105015240155279) (lf 105015240155279)) (node (lf 184724396580936) (lf 8781442900588476366880) (lf 184724396580936) (lf 184724396580936)) (lf 9372022478413690945710) (lf 3260781)))) (node (node (node (node (lf 1543626759) (lf 3473785) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849709) (lf 8486313007608072929308) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330785989) (lf 8117459212916736180292) (lf 121510330785989) (lf 121510330785989)) (lf 8121131093)) (node (node (lf 2214797335) (lf 1026927927893983260) (lf 2214797335) (lf 2214797335)) (node (lf 12953526453) (lf 1117024664016584800) (lf 12953526453) (lf 12953526453)) (lf 16846119067) (lf 139105067049149)) (node (node (lf 105014032031887) (lf 963877535123947578) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 882808889044140092) (lf 139100905971885) (lf 139100905971885)) (lf 15504023779) (lf 3522841)) (node (node (lf 1035923583082487942) (lf 864774701003046936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1026937276964839618) (lf 122058944790596) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16846266603) (lf 3195211))) (node (node (node (lf 1215997190170861578) (lf 3309953) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8855234388183685070992) (lf 1080969474288910366) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104422856248573974) (lf 1071978765695696990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16443547829)) (node (node (lf 120409073885339) (lf 1144021518340046878) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845873339) (lf 10738393120) (lf 16845873339) (lf 16845873339)) (lf 9298167940976811344076) (lf 69826438225983)) (node (node (lf 53330676293663) (lf 1135014321366990912) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 108861181181966) (lf 12953575611) (lf 12953575611)) (lf 16443547845) (lf 3424553)) (node (node (lf 15704998062) (lf 1008911879311720512) (lf 15704998062) (lf 15704998062)) (node (lf 13490512069) (lf 129757136912476) (lf 13490512069) (lf 13490512069)) (lf 132507057823917) (lf 3408215))) (node (node (node (lf 96767761850510) (lf 123158389719136) (lf 96767761850510) (lf 96767761850510)) (node (lf 1515701) (lf 8264979113515059462196) (lf 1515701) (lf 1515701)) (lf 16711950549) (lf 1693423836756623416)) (node (node (lf 10805813403) (lf 900827139401121836) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 16577511494) (lf 68723570860061) (lf 68723570860061)) (lf 140202833862871) (lf 70927023611969)) (node (node (lf 123705863938201) (lf 1117009268907638868) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862534689) (lf 130852219371546) (lf 70922862534689) (lf 70922862534689)) (lf 9076870067985174806694) (lf 3359031)) (node (node (lf 61027123601455) (lf 1144037460319125600) (lf 61027123601455) (lf 61027123601455)) (node (lf 1053962173398220994) (lf 8781541969884674048014) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1648386740300103726) (lf 3375461))) (node (node (node (lf 98966516727954) (lf 954870333587488792) (lf 98966516727954) (lf 98966516727954)) (node (lf 1564851) (lf 1117024661869101120) (lf 1564851) (lf 1564851)) (lf 6241869907) (lf 16846250171)) (node (node (lf 52229017165839) (lf 1116999921649516590) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 15972810803) (lf 106115557187757) (lf 106115557187757)) (lf 70925010329681) (lf 3211529)) (node (node (lf 15369347241) (lf 1035953271707844708) (lf 15369347241) (lf 15369347241)) (node (lf 869299194305052832) (lf 120958090969136) (lf 869299194305052832) (lf 869299194305052832)) (lf 16174882985) (lf 3408193)) (node (node (lf 12819226767) (lf 9371846792941266337816) (lf 12819226767) (lf 12819226767)) (node (lf 184724396580936) (lf 999887084515360800) (lf 184724396580936) (lf 184724396580936)) (lf 16175177905) (lf 3211631))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 8781505959783715618958) (lf 6641539521041959993372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043744303020015894674) (lf 999887086797176864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 811091)) (node (node (lf 1237015) (lf 1135014318682636312) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1080987069293789256) (lf 1515577) (lf 1515577)) (lf 6376087579) (lf 70926889607261)) (node (node (lf 86441664369572614550798358) (lf 954870335466537012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 1466496) (lf 139100906021045) (lf 139100906021045)) (lf 70925010313249) (lf 3244303)) (node (node (lf 15302295720) (lf 131956831969382) (lf 15302295720) (lf 15302295720)) (node (lf 1614019) (lf 107764756545596) (lf 1614019) (lf 1614019)) (lf 1117019166727536808) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3277179) (lf 13355835527) (lf 13355835527)) (node (lf 132503030849681) (lf 9150611967044938924060) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 8707854102468317904964) (lf 16443416773) (lf 16443416773)) (lf 7852564565)) (node (node (lf 12416458905) (lf 1135014318951071772) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 1144050660901109880) (lf 12953526425) (lf 12953526425)) (lf 68725987057693) (lf 1139548161054703836)) (node (node (lf 7010483411371519295630) (lf 1116999922454822970) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298010295745849426076) (lf 107764152664132) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13134604257418382426180) (lf 3391773)) (node (node (lf 1384615) (lf 1008893187614048286) (lf 1384615) (lf 1384615)) (node (lf 127008023060679) (lf 120959567364166) (lf 127008023060679) (lf 127008023060679)) (lf 1925347) (lf 3211601))) (node (node (node (lf 113811198713999) (lf 107213927612460) (lf 113811198713999) (lf 113811198713999)) (node (lf 417811) (lf 9150611968144450551838) (lf 417811) (lf 417811)) (lf 14430036119) (lf 1040503)) (node (node (lf 981886983952629915) (lf 954870334661230632) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 16577331248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9298167940976408625308) (lf 140203773386943)) (node (node (lf 10625756967207516225564) (lf 1026930679290298440) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325087) (lf 130851414065166) (lf 12819325087) (lf 12819325087)) (lf 1892455) (lf 3440943)) (node (node (lf 15906250925) (lf 1135012668878323776) (lf 15906250925) (lf 15906250925)) (node (lf 1486246157188874250) (lf 14899216478) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 9298240007368016167084) (lf 3178845))) (node (node (node (lf 5570256915) (lf 16107724944) (lf 5570256915) (lf 5570256915)) (node (lf 2007221) (lf 9371846808334429126708) (lf 2007221) (lf 2007221)) (lf 16711950537) (lf 8389615675)) (node (node (lf 12684894365) (lf 131954482970668) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311917) (lf 14765416540) (lf 68723839311917) (lf 68723839311917)) (lf 140202699514015) (lf 14167680482238421270592)) (node (node (lf 123705863905425) (lf 131955758227542) (lf 123705863905425) (lf 123705863905425)) (node (lf 96718788228421268019740704) (lf 108862389141536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16175128745) (lf 3522871)) (node (node (lf 11142328850567662002214) (lf 6862891440528599253016) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972615) (lf 8117450182627737239578) (lf 14966972615) (lf 14966972615)) (lf 140203907735727) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 35737416622121) (lf 9297870667660967264284) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879364) (lf 990888681219424304) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056419)) (node (node (lf 2080563207) (lf 878300893853155356) (lf 2080563207) (lf 2080563207)) (node (lf 8120639541) (lf 1144046260170244168) (lf 8120639541) (lf 8120639541)) (lf 14832853203) (lf 70926889492541)) (node (node (lf 122606352326811) (lf 131954483036212) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 1112519959374577678) (lf 106115557138605) (lf 106115557138605)) (lf 15101321377) (lf 3358995)) (node (node (lf 2751782947) (lf 136355549569144) (lf 2751782947) (lf 2751782947)) (node (lf 1613893) (lf 122058407919676) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 3342661))) (node (node (node (lf 1188989885655072772) (lf 3473789) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 132503030833297) (lf 8264952079822667284510) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832804037) (lf 108860241739846) (lf 14832804037) (lf 14832804037)) (lf 16712114405)) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 67624193450011) (lf 12013649934) (lf 67624193450011) (lf 67624193450011)) (lf 12839492374438441861148) (lf 1139544861982818492)) (node (node (lf 8191210140627843072142) (lf 954870336271843392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592303) (lf 135802974240838) (lf 4362592303) (lf 4362592303)) (lf 15369789637) (lf 3490079)) (node (node (lf 1515689) (lf 864783497096069160) (lf 1515689) (lf 1515689)) (node (lf 8486466154191170060422) (lf 13288603718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792429613) (lf 3342673))) (node (node (node (lf 927837190414786694) (lf 107214867136570) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1482805) (lf 8486313014205142695976) (lf 1482805) (lf 1482805)) (lf 16711868629) (lf 2089207)) (node (node (lf 33537319477275) (lf 1035935127954047016) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 13153894451) (lf 35738222026781) (lf 35738222026781)) (lf 69825498701855) (lf 1148553160883421374)) (node (node (lf 88521357598865) (lf 1117002671837872200) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 103364428267546) (lf 17114325151) (lf 17114325151)) (lf 13208400238163494748198) (lf 3326257)) (node (node (lf 12685025453) (lf 1135017066924834888) (lf 12685025453) (lf 12685025453)) (node (lf 1925325) (lf 6936669404126758780942) (lf 1925325) (lf 1925325)) (lf 9298240007367613317292) (lf 3342685))) (node (node (node (lf 1728659) (lf 878287699444989976) (lf 1728659) (lf 1728659)) (node (lf 319511) (lf 9371846811632964010042) (lf 319511) (lf 319511)) (lf 1008923978503880856) (lf 17114833147)) (node (node (lf 990895282853224602) (lf 878300895061114926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570745373) (lf 14899634270) (lf 68723570745373) (lf 68723570745373)) (lf 9371954918371161129118) (lf 3195139)) (node (node (lf 8264866511433774596240) (lf 1026943873429831776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557171377) (lf 129753110380576) (lf 106115557171377) (lf 106115557171377)) (lf 16175112393) (lf 3473723)) (node (node (lf 11879702671) (lf 9297870665461944008728) (lf 11879702671) (lf 11879702671)) (node (lf 14966972559) (lf 792721500716531744) (lf 14966972559) (lf 14966972559)) (lf 8855513644349823500462) (lf 3178861)))) (node (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 1369129474381414440) (lf 6862999529118679597084) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832804051) (lf 8117450201319434911804) (lf 14832804051) (lf 14832804051)) (lf 2007157)) (node (node (lf 10671546503) (lf 954870333855924252) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 1080987070233313366) (lf 3825541145) (lf 3825541145)) (lf 16846151899) (lf 114852565098911132447113276)) (node (node (lf 122606352326799) (lf 878307492936286266) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 135800424103968) (lf 139101174472877) (lf 139101174472877)) (lf 7181475939) (lf 3424537)) (node (node (lf 11745435815) (lf 1135043458626453624) (lf 11745435815) (lf 11745435815)) (node (lf 954875284611965122) (lf 108864805060676) (lf 954875284611965122) (lf 954875284611965122)) (lf 8255299691) (lf 3293511))) (node (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 132504104607889) (lf 8486340030305348829214) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 120954869743696) (lf 52232641372183) (lf 52232641372183)) (lf 16980549845)) (node (node (lf 85232590957988797898440714) (lf 131954482855966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819341499) (lf 16577151002) (lf 12819341499) (lf 12819341499)) (lf 123709890928797) (lf 70927023726655)) (node (node (lf 35736342749213) (lf 1035935129564659776) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341883) (lf 96766553096206) (lf 8523341883) (lf 8523341883)) (lf 16443613413) (lf 3391779)) (node (node (lf 15704899756) (lf 900825488254632000) (lf 15704899756) (lf 15704899756)) (node (lf 4899528773) (lf 15972810832) (lf 4899528773) (lf 4899528773)) (lf 1639378441399468076) (lf 3490133))) (node (node (node (lf 96767761850510) (lf 116561319952468) (lf 96767761850510) (lf 96767761850510)) (node (lf 1387172460663054386) (lf 8486313017503677579310) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 15101255833) (lf 1693423836756623476)) (node (node (lf 1279055281669775386) (lf 1144021519011135528) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 68723570860085) (lf 13288128563) (lf 68723570860085) (lf 68723570860085)) (lf 12913153249393756520478) (lf 70927023841345)) (node (node (lf 123705863954577) (lf 1008922877850550356) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221944865) (lf 120956614574106) (lf 35738221944865) (lf 35738221944865)) (lf 16040911047) (lf 3473717)) (node (node (lf 1433647) (lf 131956428898400) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 720654014295048206) (lf 1794243) (lf 1794243)) (lf 69826438291503) (lf 3318163))) (node (node (node (lf 12147990681) (lf 878300893584719896) (lf 12147990681) (lf 12147990681)) (node (lf 1515687) (lf 9298276008120105762874) (lf 1515687) (lf 1515687)) (lf 1117015867118911640) (lf 17114816747)) (node (node (lf 52229017165851) (lf 1008913530592428078) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899919622172) (lf 15839158380) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 53332690051153) (lf 3547567)) (node (node (lf 8265006124671490523280) (lf 1117015865977405536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7121298999747529801888) (lf 107763951239216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15369576617) (lf 3326269)) (node (node (lf 131403519221903) (lf 8264979098121896673304) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396580936) (lf 7231970441589584003104) (lf 184724396580936) (lf 184724396580936)) (lf 16175194349) (lf 3309933)))) (node (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783081) (lf 9150395794262824747036) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 8707755023276515573828) (lf 14832804051) (lf 14832804051)) (lf 8121131061)) (node (node (lf 3825475609) (lf 1035935127148740636) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 1135039062526099552) (lf 12416622761) (lf 12416622761)) (lf 1810525) (lf 139104664527069)) (node (node (lf 122606218076303) (lf 1008913531397734458) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 990895278289027123) (lf 139100905971869) (lf 139100905971869)) (lf 1053968771944571074) (lf 3162395)) (node (node (lf 1384489) (lf 1134992877669023772) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 129755526299716) (lf 1630279) (lf 1630279)) (lf 1941739) (lf 3244363))) (node (node (node (lf 9961448981879698046982) (lf 107212585435160) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8855301943827363070096) (lf 9371846796239801221150) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14967038163) (lf 16443416757)) (node (node (lf 102815008776339) (lf 878300894658461736) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001394393243) (lf 16577200160) (lf 138001394393243) (lf 138001394393243)) (lf 8265136760400524181660) (lf 115457138711704186634747966)) (node (node (lf 35736342732825) (lf 1144021520621748288) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 9530114062) (lf 12953575599) (lf 12953575599)) (lf 2007269) (lf 3457321)) (node (node (lf 1417261) (lf 1026926277821235264) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 130856648556636) (lf 13490512069) (lf 13490512069)) (lf 139104396091565) (lf 3424599))) (node (node (node (lf 96767761850510) (lf 125357412974692) (lf 96767761850510) (lf 96767761850510)) (node (lf 16443187381) (lf 8486340042399976734772) (lf 16443187381) (lf 16443187381)) (lf 15101239449) (lf 2040053)) (node (node (lf 103914654638235) (lf 954870334929666092) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977645) (lf 655411) (lf 35738221977645) (lf 35738221977645)) (lf 123710025162911) (lf 70926889590881)) (node (node (lf 106113677893777) (lf 1135023667417153620) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862469153) (lf 10335813658) (lf 70922862469153) (lf 70922862469153)) (lf 16175128805) (lf 3408183)) (node (node (lf 61026184060943) (lf 136355549151352) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 999877191192526862) (lf 14832738501) (lf 14832738501)) (lf 1648386740300070958) (lf 3391845))) (node (node (node (lf 116558702772370) (lf 1008913529116033048) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564839) (lf 1135039060378615872) (lf 1564839) (lf 1564839)) (lf 8255152219) (lf 16846119099)) (node (node (lf 17044242358287) (lf 1135014320159031342) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187741) (lf 15973376110) (lf 106115557187741) (lf 106115557187741)) (lf 53332689952801) (lf 3227913)) (node (node (lf 15369412777) (lf 131956697751652) (lf 15369412777) (lf 15369412777)) (node (lf 869299194036617376) (lf 122057602613296) (lf 869299194036617376) (lf 869299194036617376)) (lf 16711753897) (lf 3440961)) (node (node (lf 16040583343) (lf 1080987066072563736) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1071944679627030560) (lf 5839167571) (lf 5839167571)) (lf 132507124990128) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p27032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe241d743ab87120eaa28fc38d0a3d0e761c3839c87370e1c1cd44498ca611226bac3f11ae936a60e58c82988319146204da780aa07bc086805107aa06da3ffc7ff0fab20043ea4da5838606da6d1c7870df936860e181849b3f06b40c24d6d892235b26cec521030933561c483bd19a9366e1f38cc29b330f241e984be82e7015408686ad02e60034038836d06ea012c6cbc1f30509200e3eb88028a5f14bc29e861488430f7c1c38421073936560e181ef036a06dc1ea85a9058e01426c9c58f1b231ad42ee4ced87de12342868cec9b1f07dc2f74d8d870e0f0c66a4d0387e2340a6c5c1d70bb5362633a81ba9b0f163c2ee4d8587da123428684ea991332240d247898f1216ca380c7790e01360e07086ac9b030ee41fc4d7f89fa0fea6bec38719a935ee2d281f1036d35e634984ae98bb09c43048c5d0ebd35de0d782849aeb0094101804e9ae70a7403e4d71854e01f26b7c11b050935b624786149a8f351c5b4476784e21e0c3b34d6b8e6212ba390c8250e411f262d381bc8e631cc43e4451d8b16162428e855c9ad318b43544b8d96c62d3c0688b8c98370e2c1ee4399870e0e6260bcc170d1a306a6b3c1bf1a3d35960de8c4b8496312a6b1c933127e1b6449d47cb8f9620043c54d619776034c5ac4d5f821a345a6aec6790d99356e34985b49ab307f414242c784960d1c1634d579aae033c06a8b569aaf2dac0698b4a9aab27244de86d91389354e28384ae9aa3092c1634d4f86ae084a6a6c5a90c291d3e3bc874e9017202c3044d4b840234426a4c35918011cbe3ed872e9a8f033c5aa4d439a8618526a2cd290f4d343e08f8d0e8fe31fc441287a684bf0a1412f86148f7f206c3df4d43871a169c1ee4d418b52169c30a4d278402349a39ac7790e6934fe2d185a10c2934f61ab81469a77109425e4c9b84ba0a123d9cc9b0f6534e630a84970b460f7269bc09b00fd34d615681ba8d8f1b1c2774d338c6e1852698c38d0c291dd641287749a5f13e42574d2d854a0de2695c25d01011cce40087329a5320943e44d278b4a17c2692c5a507b9348e24684ee9a4301840284d1f840234762d281b69a3703542574d19812231e268bc06d0d593456212807e9a270ab4688c5a50379343e0368d0d89320312685c6530c9e13ca684c6530c9e13a2683c5fb0bdd341607581769a0707dc0274cf3822e33ca680c24f030d33fe03f831101011c8e400872299fb097c0c34cfb80da01fa3e6c5b509e21f3267cc24d002533de6758c4899eb155c1df83ac99e708040294cf18d0616d2677c201009d1d363eb874c99db045c2754cd587be3352638c3e318e133ae0888115050930fe0c98c3e8fef14141fe44f18fae1fda276c4f107a613b2674c3d507b613aa64ac64f06923252366c64f0d990c2e18586750d511c0e38188230df51e8e3d183c699cf1e1c3d34ce586860de237fc8130dfd338e41287f099c315ec23a42b3848602c41594cdf84860aca419c83510653376140837e99b7058c1be4cd982be0df266bc7050f0f20943c34cd588420e5a669c79510261c1a668c7d110461e92667c649187d1d5640d87548ed320d43b44c99993209523a9c0a900fd1bce379875304a933362968614999702441ff843a9993329c12a4cc786421722662c64f09ba1b341408448993b327412a475b84860cd405886450536022c3ad4cc3888613aa20bc4170c29094e322828f04a53306054807c997f0d342f74cad8c6a32b265cc2a5068608cc1bc4c798c8a1874627865b0f7732e43dd4c5b834a09c462d87388eb7041c1388c790e591bde37b875a84ab090412a4cbd8c9e19bc3644cbb905a1eca3aec2710cb61d7465cc83510291cfe403873e996f16fc1c048199036206265ac6350d5532ce37a881e996319bc3544caf8e7e201c40e4cad8b761aa2655c29919531914120861f04a7196c1298ca7992e205a652c34f024d04b62128082825304a4140812c8e6320943984ca38c721aaa3c0c6f70f0132861a1837e8e2f206c38b4c9f8f821fa640387e8993b32640504c9b905a1c52404c71301411be637c88090c11326638a8c97905a1d4a64ac67b0d99324e37c875d04e11cf640d873c8fcb20d43f24c918142317e1388c5b0e251dee62f8c4e8c27184c14247198e7e201c38c471b8ef60d8237ac6f50e35323e125864f0cf61852646c3331917199c158c243056132263f288350e71321e41a87ba990b19bc3654c838b3e06da357c511015203a40bb46ad892603121c0c6af0c161ab21bec38104ea0df2552ca7d154a1b5c5534c81821e31fe03680c498fb0d0c3664c7b88860eaa3c4c7f30e8f204c3c4443d8c9610f20f4c1e904e21d1c63cc81b0ec10eb61c483ac8e93201c3a44c7783e217ba63ac29d06f531ce40087ca98e3167c1ee4c6f8b320f72636c6730d5531ae0108c6983be00ea633c49907b900ee019803a98cb07bc0274c63854e0dfa630c43918bf18243de8c5d905a202a3c8c8230f21316e41a875c98b3008401d4c57869e19bc6264c5590461c0a38fc8230e3d314e39088250e0931461968243059a0ac2627c3ff0871313632784e10d99312e1a4867b058d31261f88052827b0cc409e8366988f193c2f48c4583361572621c28904820b7c12941a9836206a41424c418c92192c54c4a59865a0cbc52c4c3f8a2a153232bc6450cad) (q (ReplayFast.packedGroup 6 0x36f43d24ead8a0a03d441a83f69d571c343d74ea98ebe1e9241ac8350f493a9e38087ae8ddf1bbc3874ea58f2a1ea2751cd4509653a861f784ea9d3f12043b14e9d8f520fd271cce3908713a6e24c812e8f471c343d14cd7802a0edc4168cd707293a6603582849d2f02ac03f4e958cea354203ac01300ea0622749c33303d13a46091804c9cf3125c73c4e8f892e0f72746c02100713a2e22383aa9a6f00541c98d37005d3a1e23f847d002a0edc1d1802f011a3a1a69bc4091a6d3a263b482b09d0f0e4c1ca83a3074a103428a8c609b6f0f0c6db4e73885239ca742c68d0a0e12ca32cc28f0cb13a0e26184bf0c6e19c430a4e818782209273fc0271cfb0e241e0880a869319ec1a486ca9c7f032c71f84f29cf70d1c0644e798b520f7273bc5db1ceb200c3854e73877a0e5a738c50b097939be1f185c89cdb04946904e6b8a8e1762734c48d18e1365e0268d97009d399e1c889349ccb17fc2c54e63840608141424e61883e16726acc1f91ab1397e09181250509365e1a58d969cbb163c3d14e5b81ca01b40644e5988f6135a695c09b1a551dce3b986089caf03dc24380b29cab02ac6954e53804a0a12728c52f073935be08e8d6e9c9f0fac1c48c708913122424584131c9b1edc3cd4e4b87fe145420985290f6b1f843da4e49832632244064e4787fe10e42098cbb0f79391607a882c9c870b041424e41885215041cd4e3f85820b143654e3d8be2157c2fa40a5815602941424e3b813e38e63b387c49c6f1ccc3844cfb81ca33ea71ac02b050938ce07880389c6303f401c4e2f887e101a716c41f080d10c61f1869f08621312715c59918cd38a600c802e9c4f16946334e25868a081a711c4f909550ebe2ad83ae9c4310cc20484729c3f07ac0db4e1d80fa18fc03f4e1b8cea0b1a70cc1bf0369385e19f83789c2b0fc46774e13884a02122cec59d0b37166c30a4e11874a075c2a385ee9c1f35b430a859d07b938361f88de98bee166429d8de88fa71d8c3e94e0b870e0f841ee4e098c5a1aaa703c49d058a0322702c19f0061380e0e385c89bab0f846ea4e01888237fe03784069bfb334c62c4de98aa637a26fdc1cb030937e624884931aa137de6278df583ae37ce2cf81c7036d37c624d86149bdf08046d44ded8a2a064c2a686271bd71f9c3eb85289bd30f8c2e28c1b8d3e1a646b68c1b0c29379e0cf81bf030937960868dac9bc707446cf467387c614dc2968d6d098612fc34c8416880b101433945f98b3207442fc4de1852e377e29480a10e3a1f8a69ac103007134ce2a28420904b0fa441240b79a6a02da339c6731a6537762a2839c9bb733342e64dd9809e052402946d1869219ec3684ccd8a6e33323b2c5290fc21d926ebc3c907aa17226eac5390731374e0268023050917e62fc85c89ba316642fb85c89b9f14ec0cf81849b9b07bc6d44dcb890202da6e4c53b0309371e2fe853b0b9137160eb8da89b870d146a84dc18c6e1aaa6dfc67f058d025e04a8097002536f662a80388e471c8c38480389b7732542fa4db98aae0ea229ac399072e106431d853498cf0fb46334db788520e5a6dac1d70075314e629803e9b67110c1d44da39b460e526d8c01918d136be40087e69b5b037463f4dab83da0a1240dc47b1035369e24080b49abf01b400948378ee620da693c5b5078a12ba67ac0dd19f504160828766999711ec3b14cc388f61d7a63dc71f090202dc004875e814f028c05382848aa714c42a9851e989f006401d4c3f87d6009c677483d87d6009c029483b879e06f241acc55105b006401c45358a6a18522acc559033920ae00280389053143424683ed09dd209e1e083ac904b155c1d64779804e1de2411c3eb004e013240dc3850ebd204e1f3848d19851d6e09a875a84a7187c12948118386369a363c3ed0d8d203e3258cca901b192461f480b87ce31ea2a7c6490a9d154632485508a9b19242a6439387060e4a1cac38307290ad612182b48873192c21c48078c96313a32ec6450cb9196632286588cb7191432d443b8c9610ea360c6470d811afe32386be817300d405c40b7806a02da05ac03501690e961c283a4816700d4059403d806600f2128c24104a1095e1208256807f00cc01f4039806600e21d1c38507451f6e06e8d5e8f070fc4693477987d233d23b9c7830ee51d063c187408e3b1e0c38e471190361c42378c7790de11dde3bc87768e4b1de4392470d8ef21c323b1c8250ec5002e412800a8f871f6c3e147b78fb61eda394c7db0e511f8640387e0900320b44054179905a05e2377c82d0ddd1f7e416882a8faf20b43ef476b905a1daa393c82d0e4d01a641a80688e8720d43a1472b906a1caa336c7d70cd91fee3eb883c8f3b20043ce47d1900220ea3cac8130f291d7e411875e8ddb208c37647a190461fea3cfc8230fa119b6414866c8f3b209c3364609902218223cdc80f0c111d964068608878f1e7c1e347638f3a0f1a3b0c7a1078d1d7e3cd83c684e31d9413847378ec609c2388c76104e11c3e3af827082f31cdc0bc40698e1e01a2377c71100d1002e377800a8de31bc400546ed8dda002a62cc03318b132163278c8498fb193c63e43b187120ec21d4c38907511b2632786c88da3193c36846cb8c9e1b2a203c38b080d0e5e1c383968d9f193c3674c458ca231122aec6510ab9310e3148c42875f) (ReplayFast.packedGroup 6 0x7446e34069848e01a20bcc24502f1094e12082529ef707347f54f73851e3f1a782c61f1ef53bee0e48f049daf070c76b4ee7860e3b9a779c28f1de538be1f88efa892b125471747898f120e522d0c59f1ee5147e2d3851e8aa716842a9500187aa172a7ffcffb07f13efe1f18fbe9ffb0d1410381a703093fee67383949cd30f9c1c48e689ff30cfc1034ff78b3e172a668c58f0bb5175623d84f70baa3df466884d89feb13e47884f0781563c1a405c3891015372e12382431b9532fe65f85ea9f5b01b47d64ff38a060fea378c3830066091c1228019077600541fc86f10f5d345e0728d169fe3006c7984fef87723daa7f6c48d1ce13fae2cf82b703713fa640c876c9fcf17cc26c4e6f8b3e39ba7f2c443078236e27f1c0271d01326e7ea8c9a9fc300647184fdf87ba34c61c58d309d3b1d1c74e45b38b6636027eec027082937762f785ed069e168c626439d8a7210a41ce4c81893232021cec3e1073936fe1f08ddc906b20d43fb40c1818236fa7edc1bf036d3f6627f83f6906f0edc78746bf80da032a335c44308dd17ce19b866b056220dc35f45ed8be60f542f64fd780da030a7eac3890056004a7e9c44509d53bde0f88ef68d2b199c34a4d578c5209525c6cd5717193f462668f629f9f12942094fcd85d609527e5c08d01413f2631282549f8f187c12a4fc58cce337a7e1c34d0d9d3f061a0837a9f7f1a942e54fbd90ba004a672c2a919c93eee21984e89f73066c10347ff8bbe1ffc26a47d98e1a1f627dbc31506f93ed61ac86910dcd3ece35186149f6309840c54faf821a037c7d6c2bb01853bfe0718efe9f573d1c2934fa9902e196a7d3c1890ae2060a7d2c259035e060a7d1cdbb1a213e8628283fa9f3f0f642fa4f9d8bce17fa7c7c01b07723e3a7cdc3eb004e208c1d580f10866135a7c7cf8f1b013e1601387ad1f0a200c1e285d89b670f9c6d94f939f2600ea7ccc4431ebd38fe2218499001a38fa6a2cd45095d3e5e1ec80129d533aa41fa4f1587123c5200ec01d01f200e26decdbd005d3e561c089ce9f271c2c40185dc835304540d44f9180320fe47c7cea700613e3624080f5016934161b98d04800b0014059410b80e2042c0624f8b84c2060a7c4c1c9036d209601388249a1f038c6874f8783aa167c7824f8587d61eb43d288030f3e136426a80f10866014c1d881d70a8e177a7c1c161029a208a7c0c05302ae013a7bfc1170886014c1d884ed03ae151c35885de9efb13dc1fd4ebf879a3afa7bdc28f04ad3de612183350ecd153e28a854e9a0f0fc40fb8d069eef03ec4164f75857606e27b9c1cb03753dc62c785970ec938460108c550f22384401d4f6f86ae085a6bcc48101a202ca3f8c0d509f611ec6bc45b38fe216ca7b6c01507760e4a6d7c5150b2636bc6674f178f2231540108f0f007210cc78b4f6b80360e927b4c78d09e216c27b3c53b0b8d180e08b8822882b0e241de880a8823105430184109ecb0a340504f638122201a1d7c02b075d38d60148e349ec3208432d4f5f891a0f9c2744d2d846234b27aec29719213ade75b802e9eb73aac1fd4f5980360edc0174f57834a32be657865a9eab39fc5d54f53846e0df2209c3ff08253d460d0875c8e07006441687031e613d3e28a8c5c9e9b009c1f583aa9e9702447234db987d236e27a4c2a706f53d1e32d87d7102d3d161dd83f69e873a941fc4f4184560df279fc10310593cf607680849e7712d431b86a69e7313841a786ce9e6f191414d808b0e213cd600c8dbd006104b6124824d0259368e00a8da31e613cce62585f49e630eec00a802e9e5f07ec0ff82849e5b1e941fc4f2b8f4a0fea744c667066a3a2440a4f2986960d1c6884f27884635b2792cce707f1196630f86589e471bdc4184f218ca2193c2f54f1f803200c278ec06b00f9281e5078a0705ae282274cc08500fe092474c43a788920e9c23b4f1b8b1e1d7a78cc0f10866136a78bc0f109d53c56013880a9e270a5c0504743834a079c3a18738898f00841d244c189820f342634f118d6a1362787c02107453c3624c810f09d53c2e2cf81ba8f9f1ddc3e747cb87261f2c2564f09876a1fda783c25b00f93c1615d81ba9e07006c1d14f0199ce0e4a77fc06d057603222e7c56d0309171e2e383cf0b9d3bf6046828d01421c4c38a8c87192e10e430182549bab0ef46ea4efb840a04540284ef9876a0fda77bc5a51b493bd633786a69de7187c32d4ef1867a3542777c16306220dea776c02707d6013a775c62305260b8e17182549dd30d342f38c849dcf19d46a883451b513b962f186ce9dc70cc41b14ee18116028276fc3f519a2135276ec3f91d5600ea76dc66f0d9934be23d8d2e8f4700cc08184870f4600e276cc48d07da0f7276bc5411b3d3b5627b83f49da71e946c04d9590223652768cea51b0112460e183db092612440db81bb03da3542767c50307e93b363c886ff1d0d3b2e3af87ef0b693b2667484e9069e1b2a763c09d1c8d3b1637f8d369d0f006c23d8e869d871cfc3ab4e7b9cf631fa75dc1a51d7614a2760c055022e05d20b9c0e102e53a862468ea09d7f0f6c2e44ebd81c2124c25f4ebb8fae1cea75cc0cd095d3ade75383f69d6b124c0644dbd9b7a1bea640c0dd1901378e29d8de28ce319342c1459b8b9e1724338859a9d6706b40e8823e9d630fbc08b804c9d5f))) (q (q (ReplayFast.packedGroup 6 0x1245b8832307f21eb440182130b1e018416181d70bb6151c1c187a503f207f40268b4f1bce209c5b34de78a8e00541fc87a70f0e0e542908f8f033e317633085ff0b052d3e55d82851ade365c5a5903716d90b0e1fc87a719c61e1c00a83950a421ea437f82c3036e40c41ea804e8587163c0df81c90b6a2d8c3478b728093096410980610646005402481d703fa07e4161858f07f21e9c3d687870e9a200c1ca8d4f0bb617742918b4f07d631725a7c32300920184109825903ae07f40fc82c307f21ea437f87ad0e9a353c3d38787002a0e542908de70b1e200c2ed8547104e2d3a6f3c015002e008c81880310392067c5659015030d3176324801507f21e9c3c383950a423db431387a50f220fbc79e8b8915922e3c35ecf8f1e06152c35c86bd086e068c1ff8c5c969f0c8c00a80610426096402481d703fa07e416183f90f4e1e1c1ca85210f5a1d346a787a50b1e0e0c0268de717122b2c7c78b4f033e09740c34de786460fe400a87a70f0e0e543e6c5211e790b0e3e6802707d6208c1618fd91cfa2f12161c7cd15fe1eb43a68d4f172607247d283c106520eaa024c01504b2084c03083231dda0fe43d387ad0f4a1ea43d787750f0e1d343c886ff0e6a3db41ca85210f9a0124690804b07a60f5400680170046009481881bd006206fc0e482ad033e061c12782c3171234dc1ab80cd05e10b0e12584091ed63c0c2a3843304ba099c28f84070585012600a83950a423bb40788de7001a005c0118025009240c401881c9033e061c1248f29171234dc12e8357019a39b40a384ff17513ca600a83950a4200c40cf8187049207242c7879107063dac69b825d050a415c5a7834f06ae353c2eb89c89bcf379c02747cd802a0fe43d38787072a14847b686270f521bfc3d2879116022bf45d68f8f1ed63c0c7f89061033e068440683ff013a1fac6d790490f8606145c98439037e1f326f3c3d107aa0fbc0de80bf002534ae40087e71019096610080611aea0fc4191804f1a42003400b80231e523444125828507f21e9c3d487870dfe3db479884091a5508563f288150cb5084e00a8b8116de2bd457c80610646418c5e483f90f4e1eb43c3874d072a14848328bab0712009c776882303ae07f40fc8af700260254142825917220d5c1098de7042909660e482590311419600a83f90f4e1e1c1ca83930c4e1ea437f87a50f221eb44018ff11ed63c0c2a4854b0a52027c04e83ff0fba1f8c3b38f71190e1be40ee85dd0d7210e2831c3f10ba22e040308323071e08042d28d1f009e3bb469081bd0392003c5d580c11a4a0f9424f9061802a36047c787a70f4a06843c3879107260e547b58f030c4e333c209905f8f6e1faa05cc6b10be9018e03180b88fa700d424387d309ad417618d8186a0b7120478d50599e4e0fd282bc341062a0dda82ac5051825414e2ff89cca0a32b0c6b78b4d206e397c5bf502b81c60322161c285058618525a7cd6f169e00d48158b8f024639b2827c0930509353e0e08d4ea09b004c0358d58a097013c1e883d507de004c0de804b017f025405f504983923e2a823c1c91a3d41166b78d16a087163c3c44d8b9b1620f279ec1c920153b2e1308f3c9937039468b806d0106046c08e8c9a86470c8c11f8d5b87760edc597423f87d608fa689c1c11ab50c8e1dd904115c20c8a05ccd13017112b624084ac8ff30e240138cf88eef163c76546ad85f216d43bb87f8895b03442564071812601c43565041876e2e9281fc35f0a02051a81ec68f177140ee01a84811f423c9e78d87a49aef069c6bb482589261312402c2bb039206d2351c4250d45135e07b848709ad1d2e02981d70e951f363f886930f991c3e3b5870e8e9f01b4071807c86470fac1d98027075a15542a383ab104a01845b48bb516f62edc4118eed0b1e02640eb81fd1ab239f4220812b0bb61ff44028ce30e9e06bc19181bf03822e2c77d82590b523c9c0c543238b6a084c341835106ae2e2c0e48259064539b61428d591cd940e62ec86b5177140de01a902a8d7f126435f4f278a7e185205fc347017e04aa398c0d509f61fc43988d3c8e97084c2ed87a10e951a8e79384bf0d4635b2793c4c31e4e130272dc4931cb540d6283903386b6051a0d5c1ab04ba062a818c0171c0a0612748c6bf01dd365e0118e908ce3015401388230222365a11fc6510ca6009c1d841f3821a031a0d4c1d10bfa14ec0d686710316092402a8dd7035207cc0fa8dd306ea06c411f41a980aa013c028823d004606a2701c59f1c0540be27084e508e1301e27b8503180d40b632883b09c1f0f8c7075001879240027fdcffb1fb140ae243875ea05317f47b35027890e03dc05a50258492092c1935023849a092c0645021812a024c03e4c3b89fe142461d501f876a0fe280ec3d31bc9406e2498efea03301b40718261010537c624e8df09b8706ec6e181b6a02f062480ac25d1ab1404e08f8d16a02313fc1fd500f9d3a0e4a7d6c0e7021a3eb2806c50907f5402e1308188a013110430a500787de045c0285005804a013a6e9cceb1ba50ca6329809905090c8e19180bb065119c63288670a0070a747e04ce7872a339c76a4535878614d263dc03518f53f3e3158fce9b470eec6d14feb851a3b827e6c6211f993e360688f8c9f8f186c32d4eb38bfa3aca6cac0551b293bbe14e8eee9b8f) (ReplayFast.packedGroup 6 0x10243d486ff19c61e94288848b00a60f241e983d5097a2b340db448b95de2bb45788af308121e441c18115022204345ac80351e36122c40087bd19e22ea41f583c11dda0eac1d6814f074f11042ad83a71bd719841424cf19e063fc404688068dd714441f7811719da12340298433088613bc0eb8f030d62361c5d64445802a0fe43d38787072a14847b687a90dfe1e943c885d1088a3f8c5d4801b0bd33e3c78183a51fe20234678444587e2144408b8ced091a342c02984330886111427786c7040617a478185e715b21baa035caf915ea39c45e1806b001a009c7268bab16b600d4243801507060fe43d387a50f0e1d8c3c88deb1eda0e5428b8f030c4e10d47b8406b9ce22f0c1fc87a70f0e3db420487a515ee2bec28883830fb603a4054878b16b602142608d9900fe40dc12e806b0b1a35640298e1b03793ca60708493021607cc0d990169d9716547b84e7199da10cc2218bab1cdb3d0c7814cf387de33ca726c10d1b05349e0e0877699df156467b4c618c9a11d23d8c58f0ec50c8e206840b18c10be65c5819f20910126024806116d20be419187b0987f0f047cd47b197662dec5db8bb90bfe0d7c35a878f9386278c3c6c3430d9d1ab61e09052864701241918bb516f60be45db858f002a1ab43c6878f09e21c0461f8031033e41245c581c1207a16d2356c04906462ed45bd82f9176e163c5b4801500c20e0c1ca83930a4214942918c3f1cfe2e943d88bb10d5a33bc37e8ce31e7a344c5c54cef806231ce0cf81868d5b093c1308b8b03820d5c34980d50d591ec65da858f15be2b8c24f850b18e61bf437d87911e0610cc1ff84131d421ec408f86f916aa122c01a876298e7127c1f78d9709922dec5da8b6915ca2b840178031013602740cf878b030e391c5c5825d1e061e5c3a68d4f03ae40147364c3f802e006c73e8ba48f9f106c693478b884a3b2a375c2851aee19842c142f980922da400a8bb500c20c8c3758bb305f21e343c5878f09e231cc3808cef0062067c3e78bb10fe241245c547cf805e026c5da84251d9639c45c58d671772148434785b685f30124375806106460be437d87910f9e30fc5d247cf8f9e3daa6ddc1c91e6634423e7c3f10a8e16941008dbb1a950be61918049002a2ed41ca85210dd62ecc5bd8b691e522ec47268031033e061c12782611716359c1ab86930fe203543e782f89e530c8c0248015072a148437580611c9a39c66ba83f115ca2b84018819f030e097482282011a2234840278347004604aa726c01700363a045d246eb87e201245bd8b69002a2b945708bb500c20c8c1c78e7107ca2ec4794878d0f0a1e3c3fd87910e0233bc017809f013a154c7f28ba51e0610cc3758e4d0a7e3eec20d8d3f0c2a125c36183dd09d2116c42a4fbb9a4e215c69c4e4d87e2365c6ba8ae515c23932375c4c918f22ee428386ea9e5301241f880611b2e35d400a8ae515c20c8c1ca83930a4210247f28ba50036393437d87911ed6151c2d282011cda34842fa8661015640ba738c3f100c2365c6ba8049002a2b945708323091a39c43c2878f0f221c0467784251a4e142c72685531fca14fc5d286151e061b0c7dd4cef87e233ba738c49f07e201846cb8d75009200545da8323072a0e4c2928e7099df005c6774e718a4213242e88ae515c23f945d2801b1c9a1bec3c88f031ed6104c72387b104de1f946674e4d87e200c40cf818704ba39b2644c80d0326027c6444e498f5236026f6c43f0c2937ae00d80150f4e1e943d487870f221bfc7b683951ed637b40184de7802a3e3a693c06f09291bae1af868d0dd533c64038c9f10192d3e7bc87c4959b06fc6784aab83823dba3d5c01b1a6d0b0e00d82c28f3b068410946bd806a416a35dc3ff1c9a104a344c1c10d26190e2c785b48a9b12343418e7086ef0704349833b81aa349a12cc5530c29084e28a8deb0a9901261918061009209ec14186430c9a193c11f8abf15f62b1c5558add002a36047c787a70f5a1e943d4819f03461e1c3a687910dfe3db41ca8f031fe2189c290808d030e0984566837706ae353c4e489c506763d42024c049002a2d845628ac104260c8c1c1825907d60fbc1f88b7916fe2e0c27f8fd91ff6163c80787ad0f4a1ea43d585250a463e3c81b840910061e4437f8b4d1ed63c0c7f881930d760ffc046809f0bba069480c873916ea324c37c83330d1212143ce4259809200545b08ac51582084c0308323070609645c1858f07f21e9c3d687a50f521e1c40187910dfe0e5429085230d7a005c012802700622de40cf8f6b0d76061c2ee825d03ae414469046bd87f21eb44018ac51582013c0eb85db0bba151c35d882716f11aee00a83f90f4e1e1c1ca8f6d0c4e1ea437f87a50f223e3c7818ff10a960ffc046809f034a1ce464986bb0df109660248ac51582084c03083230ba235d41008eed009e34845bc801704b20fe4161c0150f4e1e943d487870f221bfc7b683951ed63c0c018862703260ffc6d742598ba200541c18f8f1b021e9c3d287870f2241441ca8f6b050e3922024c21300c20c8c12c804915722af45b880150b1e0fe43d387ad0f4a1e1c40187911eda0e5431385230586075c2ed85dd1bce2d3c1f583ef16ce1af45b64de7842609640248b710b1e0c8c1fc87ad1006018416181d70bb62aec01180271ab2379c5b34b4f84b2)) (q (ReplayFast.packedGroup 6 0x1b0c28bc2851aee185429f8cfc892b097404243a784ba0aaa185c6530c9e13b2161c1c10d2616da12fc7a71da9096612d82aa83e7080480340638776018c5c0804903e62df400a825909ee11ec76a87a71a521e1c7b68395081214840548cf51e7a2d343e08b7484b32dfc12c8b8307f20e0c3d286bd19022d3212cc5d1002a0fe43d387a50f521e1c3c886ff1fc63db41ca840116f107ce5c0825f170607cc5bc80270b1e09645bf851107060fe43d387ad0f4a1e1c4019037104e3db45a685470812176c0eb85ec83e72e0412c8b7f04be2e0c2c78511002a0e0c1fc8f8f0f4e1e943d4819f0f0e1e4481b86ff1eda0e547818b4d1fe21024290843301c2124c0f9809b08e213040c2865f0615097e12f8fe316f1097e2e8825916fe2e045628ac107060fe416187a5206e1f6c5a6425999da10cc2218e6d16f108161008dbb1a3d035e074807e80d7081467b406380c6009c00b800f001a0124035825f071e0f9400a83f90f4e1ea469487870dfe3db40188f310812067c0d1809b04b2035c5d384f708f60e9c03f86931d71035e024806b071e0f9412f8063001a003c013801707f21ea437f8f31002a00c40cf81a304b217a406b4259802a0fe43d38787072a14847b684090a2e2ea456e8ad90dd6061c1f784951cf22eb413382588a2f0fe43d387871eda1ea437f87a50f2204cc781851719e10e9e5c480a901ce09840424063809201ac12f801507060fe43d387ad0f4a338c3c388031eda0e542048521074e018c06b87eb0b1e40dc40d8cc31a2620ec1e088638bfe252a41dcb5320322e2240dcba716ae209c08685471b151fae6948bbf09ee11ec0548cf51e7a2d745c987c18d26034c25740d7802a0fe43d38787072a14843d486ff0f4a1e443d687fb1006338c099838300363e3c78183a51fe2068c21b85470f82163c81b87eb09ee028440d8d130e2a1c9c06b85ff1142218c0b089728fd7067c5e085ff09fa364435a8583041e195437447c1802a16d41ca4063874e0fe43d387871eda17a47f183f108121c845d3847b040238546248dd9029e03c4086807f00c62d4a2f4c5d1002a0fe43d38787072a1ea437f87a50f2204cc00d8f8f1e060e947f881a3086e16d640687eb0dea02821d3c01507f21e9c3c383950a421eb44018ce3074e16d42f4858f0dd61f045dd8d131e7a2e3a3e0c3eb0a1e3dfa375c7a507062e9c5d486bd19022d4a2f4cbad1cfe2f122dac3f90f4e1e1c7b687a90dfe1e943c8801502663e3c7818ff119e2068c28bc08d0f8a111638e80a0874f00541fc87a70f0e0e547b687a90dfe1e943c885d1080233cc1d344018036100212fcbbd15ea2be400a81330706097c76a87a70f4a1e1c7b683950812189c20580a9088a2eac67a8b5b206e145c7f18f711791111600a87a70f0e0e547b686270f521bfc3d2879100363c0c1d28ff10062023428a81a31bbd097e5e18f55002a042e00d83f90f4e1e943d487870f221bfc7b68395074a189c67885150f821f84294406b809201ac0858015002e0fe43d486ff0062067c3d38787072a14840068e4d004e009401185112062061c124824f04be11142f485b5175917a62c78ab68b6b1e943c88f030c960e0c5ae8afd058640da222c1bf07f21ea437f8f3101361e9c3c38f6d081200541ca87a50f221dd4726851107060fc42a9844516a608042d281c9206e06f45c485ad055a0bcc1ac8bae888b3c0c1d284330a8e11bc238864d0af2197c3308d6d050a101c69f8cbe84bf06fc1fc87a70f0e3db420487ad1006338c726851104be11145d48bad07de045c246858f09de16d435886830392177425e8c4b03ae20ea222c3f90f521bfc79880150f4e1e1c1ca8f6d0c4e1e943c8849f1e060234723425f84920fe43d387871eda102400a83950f521bfc3d287910a2217441f8855308022ea456e8117091a125427786c70d86097a200c0150bd10e9e7f18ba88217144400a83f90f4e1eb43c38803072a14842008445074e075c375858f0bb6151c4138ab701c2124c811810b03e60d140d98185033e35dc7c78adc956f0e0c1fc87a5206e2b345a946eb802a1e9c3c383950a4214445818aff0dd63ca45ae46eb95fa2c0457f8b030f4e1e1c7b684090f4a0e0c81b82c3175a07f40fc83eb0782029c1d58477088e37aa1d3c40109920fe43d387871eda10243d28511070617b4375858f206e2ad455b8acd16a60fac1e08eed107a0eac1d6814f022a04441d34acd87060fe43d290370f4e1e1c7b684090f521bfc3c887ad0ff6200c00a8f8f1e063fc4219809b08e219545af84fd1b221ad410786e88dd71e9c3c38f6d081217b43d2838316ba2c0457e90370b1a0b0c0db8bad03920fac41e81bd1bb20b1c33a84c08bdb04340708d9900a5111620083f90f4e1e1c7b684090f4a1e4439082010889122e209905f101911161f884c90a2231240278dd901e20454086814f098211147f18b5300fe121c031444580363c0c1d284330a8e11bc23885791db617b2200c3f90f4e1e1c7b687a50f221eb44018383088a1bac5e2858f159a122c2008f1b0fb600d45ac4acd87f21eb440181d70bba176c2a38acd1752209e1f58826959b2bb457883f90f4e1e1c7b687a90dfe1e943c880151f1e3c0c7f88cf10a96068c04687c50ece1adc5e3448b8b1e00541fc87a70f0e0e542918f6d0c4e) (ReplayFast.packedGroup 6 0x30ee2828c3a986b141c61a4d39838a06da309c60d0c2534be74d80c8905703d44158d789a4f36246e1466b878219aa68fc1c70b9533ae2908cea99fb1a44697466b8a1e19aa28cc3db0989063e0c785191d7512ce34884b299ef01b406e807c99e707b47bd4cf189323bfa286c53b0a1933be74e839499d70f8c7014c9f8d4a0f8c2e64c7f8aea171a63bc59f010a3b9c0dd4c5d890e040c7884c2f81fa3a325afc4c71e1e3a3462c8195199e327c7e84b5b838607b411e45e98f0e17a2596c0e318fd2be6328864d0b112bd6124818295db169463b4acd85f60dea024c24900912ade17f807c817f070c6d281b52092060c1ec85a9068e354405f801304ba046c729494b9dfe0f6c7ba48a183de20f22acc0250ab120ee1dd83b7185d209634786428ffb0edc596430b80aa401c0fa850f022e0c2c758802507de1ff23a9c0dd00da1d4a40dc2991ead08e61a882388ffb029c6e983751d811fce2c681ef1b491fae02a87eb1b290fd627e83f48fd70dcc0f782388f93043c6cd47b38a421e5e0e18d9e8a630464275451f8a62147a3c1c3070375147e2aa851e8eef163c2d8411181d204423a7c58f0d1a16c23a5c0191b791b1e79383f88d6706b4824466d814e11d43308e348c833da41ca4603838606ea2f6c06d01ad17a61ca85178a423682286c1cf1f6113062048cf489133c041fc44858a7e18e40c544178846105a1d5c027075510d63468d52878f191c32485d8874f09843a742f98cbe099c215864085e7039441242bb837a1f246a642af879e3bea155c50d1a4507ce240848883bb018402741118a22109426040df8cc20aaa06bc0a9084a035a060c29b0cb5018e2cb84850ebd01462d481b68097023405087b30825012614e8284808f14241fe40438cc211d2020c04100c601245da804316f62edc0238b55021a163c5728ae12082009c1f58827107a151c2ad81d70bb61ff467181fd014e037c5c581c11a261d2c5d883510a2203840b84047806a163c1c19041004e39fc4138bb30a8e121c3b088032071010e03180411fc64102020c06316f62ed40248043176e163c02080470096075c0608b55021a04440068d831f5e2ec45c58d130fde1e84028411180c601245da8b7b00862edc02080470096075c0608b55021a407402640c18b1e0e0c01a84870ec61ff4028cd911771012e0248063176a2dec0218bb70082011c00a80c100a2012c1e9800d03ba163c1c18035090e40dc3f78785072610240888bb11a262e2c073875282230f4c1e485111b3212f407586831a4e2e2a060c06316f62ed4024801500862edc02080471dda2e942c78ae515c20e0c08a8111021a35dc5aa8035090e40dc3d887850f260e547b585210a8e0304012819c8183317467540478b1e0e0c5d983ef022e143c3019007174a075c0f98bb119022d5401a84810ebe02a43f7816f1a2617b2020c063176a010c5db858f009200545728ae10082009c1f5804703ae0f0441383ab0a8e111c2ed87fd0f0e0e5429081fd1ab235dc3308e64808f0fac013858f002a2b841c1883d1f02045408b810d029e2ecc5aa90370f0a0e4c20483c1104e11dc237855b0cc20ca2020c063176a2dec0218bb70b1e01245d2801b0082075c0228047055e03045aa82f91762037c5c58d130fe6037403682f281bf3bec15d80df07b6031a17cc7db00910abe0318bb500862edc0248bb30a1e07cc5d882af19022d52157c06300862edc5da8b7b0036163c00a8383006a12043d8875f0dfa1fbc0188d1305f107ce676848d086613bc78186b10f2e200c6c3404180c62ed45bd8049174a010c5db801b0b1e01040f9800d055e2d546c18bb1100a2e2c68987f301ba0bce37f87471a6d0abe00d858f002a2b7c5718383006a03045d982af176233b42198f030f261e1c3d88393072a14942918488855f00d424086c683e7018c5da8b7b00922e940218bb700a60f4c1f78bb3018207766f28b548183006c2c7801515be2b8c1c18035090e40dc3d886fb0f0a1e4c3fe8031072a3c0c0d181a10a4a148c21a8437177236440ee820b0ece1ddc34286088083163c00a8ae515c20e0c08a8117022204340208157029e35dc5d98b55006a121c81b87b10f0a1e4c1c98f031ed61024219854708e206743308cea80873f8c10080630092010c1f88051021a38540f9800f1c5e2b945708d751ba6198413c80a7071e169468881b703920abc16380c10c22349422483e50a2211d2157c3f10b4a344440d81b683e707cc024404380c601245da8b7b15ca2b841c78fe3174a17a45d983a7001a003c01180250086010428b801b0ba2005456f8ae3070600d4057848705e61d7c1e387610df61e143ca8031005e0e547818f6b03460684406808d0a4a148c21a87e7055e1fb2179c3f10b1a352c68f81c9055a06fc5c58c4b0f0617d471e85470ace061c5dc8f6b049e0d6434787930eea0bca2f4c55307e22b94570838f022e0804624800d001e17a41f287ea8a2f2d546c183e50aa60fc46a58d25058a0b0424d8516855f20043b38bb9055e1a14359866c9037072462587830aca17d21d3c063009208045728ae1189204540888155029e35dc6778661074d1fae05487cf1a721bae215826701011b1e1c187630ebe1bf43f787851a2634dc2f6c0e7171517a601280230a1e045c2a983f119da123421f84ef0d8e)))) (q (q (ReplayFast.packedGroup 6 0x110c4058d9b1ebe00a46524095992a0d3c094812f1aba02540644ec189720c641c04eb98b3e06e275bceef01013ac604984e1025514c622183e70152143c3e783c11cfa19ac6d984750856155433086151c6a125c2984e8f9d1a3aac77c45b98d3216e434f8fde9c871e1c7624d7d9e363caa554c34106f11f2628784990f91168e00d8e428847108c7f64535879a0e1c747853489db0f3c2d1436989d613b424b8e0e86cb064410581a48653065c194426986d209a41b242bb858a0aea552cd7d154a2aa45404eaf9fb23aac7184ea79c623aac8084dff881212aa6bec6b11bfd15661498d7c834f069c2ac42f98a7e0be274ec385206d301e2828c068ce308fc3384e7b80da39ea695c62b1a5501ce24d8072904f009c4134e9b83a240a258ac24d16293a0e3228f509b5f14946d74e7187b63a0a736c639030d17562ea803c9ccb1f4c6354e59989638f25afcc550f222d7a72bc0191d5e3d12729c4cd171d001e0198c550ebe001c718452d870a3c6a160c12105821afa055c52d015539361fc8ea71c51168e2d185349c870ee475b4e4186be2e52717c70b18b138b615685a09c371a343498b949c3307240dd4cd399a63c3a70ac2ff0375384e82e81849c1f179c1a686ca9bff2a946ff8aa98db62aa26ffc6d314fd2aa63708aa886530d2c1944deb843e0a9470b41b1893a06c26ecc04100b5360e0878d8286ef14147d087a71a52338c1bb4dbb81ea3a326cfc08b1ef23d826bec1391dc534ae14682569a43192428a8d2a99f331a475583fc8ce30fac3384b27849a2c9a64dced11fdd30e61a1833d0d0130de0eb8b8984962bde0e181b49597009c1f583ac957703a40548e12956b07440d6853b03151d561dd83f91d5636c215fc0e1057d16ce2cc83e31db10eae55a8af6849b0eac55a82090eaa01045688af7171216cc0eb8abb0392093456587ad0e9a353a5c4c2490a8206222d9c24b1c322e2457f8ab515ee0eac104875500822b440308eed15b237642d94b8996d61d52126c3ab04122ad43aa804115a20e1c12680131b02009c56c4b6b8496352a573c3f11a41162662385888b0700542c1453987c214e42e24ab5849616823fcc1cd0f13092c78543ab87561d5655d8aaf0f12092c55a87551cb61fe457348a181ea1fe641687d398aa1e947d047899c8a31547958509160d108607684208eab03c4125824d155e2ad407e80cb09322bba320c24b038e3c2a2cdc1d71a21156e12485410a9b06b40c343ab87562aea217c5c70d0612ba210c6a520490eae56187f904962b640e28aff03ee3442179c75504a90afe2499022817f0f8c2cd869f0b8d02ae29b8e0e8013101c05580bf00120afc1798ba71f421e9c6718c7b0a421d3c5d742f38b1e35f4217842107be0ecc29083f90f4e338c2a685b0857f2e5c157c3bb002a0fe46dd87a6801302fc055858f080e2ea480887a70f4a34a415f8b9705e62e9c3f88b8900122d4c1578db685e740443d2879f0f4e338c27f858f085e10841ef85210b621a0c1798b5301ee121c26c86b5175d0afe80887a70f0e0eec12cc0151b3d07d613b827f06f500260688008817f36f405580271cfa009c41381f50a8e1eb44018cd103ae20f4013823f071206b467c80be83eb0fe48069011077630aa055c407174a228405540098e3e40dc0048e56836301b415f902a81572e641c18ae1004e0fac11f858f1cfa209c1e08bb30ab60eac21984470c822d540fa8b6b015606c43308bb10f122e2c1b782588f1313ec3f887c70f3e1e2472c46418c821f4a5b5c42515c208fc64d48a1877a39023d9c63d0c291e863d087c68f1303c445046418a022ee2220cc3909f630da039c44100e507d66b7828503ea014a203ced7080e07146e68b6e880f37ac0e284070d66163c1dc8b6316ca2dac3498015035a36842908640880f1acc6f583b9038a1e240f781bf15762afc5b28015080d1e266f5858f077207145b280150f661e226f5c1c516d1377e35e87a49bb3148463d4dd38d220d6c3734d3f853634fa6e1c5170b6116ce2c785b29b7b150463d4047808e2f020e2ced7038931ee214826787860e6a0e2cdbd18f637341dc83850ba22e7c2c783f90f4e1e943c88f03086607bc13381c512962d4401a903b206e1ec45cd8b9d08f20fbc69c850b0b523b22133c3b907f21e943c88f0308661e9c671858f15a22b545c381c3035a099c0c28b9b0a421a4c2d84491904a2e8a133c1c3035a369424881830b52169c1338615083e37fa6decc7b1dae2e6263dc6b30bd231ea6ddc7871b3f1ecc1ca45e9802a0edc1fc8f8f0f4e067c2f44c7b9b9a2e2c00a83b715ca2b845da8d9f0b1e07bc0e181b51b4a2ec415683d90b52169c06a81ad030a060c290853f04ba0e5430a878500de31ec0098b55004a008c7214d9f802a0edc5728ae103de070c203cda5092216a42d381ad030a148429f83950c2a1e1420f806f080d14360d6850c9b2f12843214af5835a2bd26c5cccb04bd01ce0398e2c9b1313bc22584f2887f0f54285843f1d9135d63d387a50f521d7c3c38ecc8b07006c1da87a70f4a1ea43c387910dfe0e547f780310a42151c0cf8582880f101c3c884331e0535b6036902a886b120406884349353278c79c89a89ab30a640d247eb83861faa6a9c3d51b4935461f78d969a9b14445504d3f811a31e234ec69d1f65) (q (ReplayFast.packedGroup 6 0x19bc331813309921b0c32480c70bfe16ac2de85c1098609bc5098a0d144e287c4f481930a2a18a44ea87e30a5109be271826f148a3bfc500860f8116400a271c2dd05aa29aa137cb951716279428180b1148e28cc52586291d8a3c8c34b408f913e08dc1a18cb91cee0de413b85e10c1e19e433b8a3b0cde198c66c8f4102ca0554624828702d63394486878d1452132462480c70266130c4fc84e307de17fc10385bd0b0e0ecc137875b13d62e545ba808f13da1b7c4f7408f971602c48018be5179e27940478cf893d70b7416a89f493cb2e545c5850317c51d6e4f589e505ae094a137c2430c9209bc3ad8a07066a022c5018c93102a196c779861b1435280e0c98195142127560458f788eb7192450a8a0b143206547cd88151de509be137875b13aa28bc52082d51df9275651a89d484df09bc0c981951a1a29324fcc3dd13e7004403e489f846e0d0c66c8f4102aa312444f890d8bce344244fc237068639dc6728cb919b23d04099816502aa0de41438c4904ee178430786790cee28ec4fc866f0f1a13242ff85c1113e0f7427183ef040e27cc507890d14063bf454c49f3946227cc527490d941e32a244fc89f1312262c48682dd195128ee2f18ee50aba0e241f38a3987ba28a62e085fe941f0b5416b8a2893f7283c4fd4a2d99660282504ca2d1472282451d82ed19511f9e40687e7146f325c78245e1846e0d0c66c8f411c1e1b2c0aa8c490bc1283e36f82ed172917862f081bc940f283c5038c26946b0b546544a1d99923bca4eac9d5146927ce52b8a69143a27cc0c8875a93f328dc52f89f914ea3c560458d0d8c3e028438a8c9704ad28de51b8c498cf632546258e0f0d9634340068c4900b539de14e830f06f1350e73c8d428fb31f6426c45eb8b3217dc2f54ded88ee11bc32f8dec8967141c2594ca59b62077c73b4c6182fa06da352c65318c1146678a8ca486971a0c7fb4197832e0d2a218c6a51f7e10c428c45458a8a402a82bc53b2015414e54e8a9f0dc229ea68ec1c91a3941462cf81cd1f7d413e329865107510ebe288848d075d412e13c8275025d410e19e833f1a21410614e82a5030d40f61ec833d20730cfc0de502ba02a172a814c3050375402e0ea900a857b14fc15e8614a04b018442850238b7e24e280ec53b0b89405634d86a11a61403e1e285b09c4711ec3468e22a01307e4641500787721fda802c1950bae333a801c33519be041c397c72f0ee13fb60c8820f0349206632288191926205432e4819834220641b34f2587763c927f5cd270b953fa633382b29fbf0c541bd42678a82099a2d4c5411e79107e1da87850e8e3c5c3d484f51df10af62d482bd1c3101be03780ed04c2107c0414fbba0123d32730c675194510c61ed84311cc13bc6755901e9dc71a6c30a4c99826e3b8a33fc2950c3a04e464c8fea817b19fc05e8ef0900318741ff880086970d2c82742e38c4a0b8a24bc49709d13ece18890029d2b0c4c1bc4e858c4e34ac29587e10ead30de1868e9496233a8c65e85ca8ab7156c2cd8ad095870edc7b5459b8b362b82557c0190f45166e561859b15862abc00c83bb186e3b7257ac4091d09156e2ad8ac28b3707bc5c4454d962215340df8af48a9b2b847d983ab0b3615342908ad107760054821454d962209242a64fb38ab62c422cdc59b15fd2dae1dd8f909623166c1d585ab0bfd20663bf88190cb92c1e1ac835f16212bbe4368ad98db621a22cdcb6b15c22c1c55780190b3631543d283fb09fa2bbc6c08fe515b1166e125859b00751396272834f01321b3430884489f3f0eec00a801907f23b747268f910f4a064414b8c551f3e0d927d7c01907f23b747268f8f0f4a064414b8c55034a3e7e01c87391f370ce40458c929f2f0eec7264da38032368a77fca73016229125f9cfe90cb52fc65f98eff17e13dfe3408d309adb12646b64f758a7617fa28cc5191f7d3dc640a8f569ed30cfc111837e9ec30cfc112837e9eaf0a6432d4f5586660ac232bc61d0cad3d4627c81069e870f341e48341068613ca303c81d102e1f8465d852b0c0e103a0cdc26103353cce1e583d90b993cae0b4837e85670cd41594013913a004a794c3d11f3d3c9e14c83649e37082c5c84f1197160ee460a4eff89f613dc5f74d6182d20df20cdc19b01520df26accb7501a62d324eac2dd184d274e1e483cd09dd26964e989d5135a132c4d24d479ac22e3a4eac4cd099e2752657c1eb1f2e06f2613c6df1729305e1e583d7097d2e460c8881a96b706446ac82990c3a32ba0cdc19b045a089477f81b48a330f3c28c49dd9a8e2e2a0cdc0a90335274e4ee89d309a6269a114c229182e2e42114c6910d1e309a0cdc2291e920cfc77f819b16b508a67a4833f1dfe08a40da419b845606d2024c33f0ca2066c0244d2f824e34bc0614f0b87b206f2780c02520953bfe19e80a91e913b9e5cf81c1170d1d163b58744875f110c40583af1b3532fe0788dac875f04641d7466d997e3b6a24dc59f039616842e485cb0a8614cc69386751a62185424d83dc875f0ebc3364ed9814e010a3e9c0f50fa600e2768c09b08e93b363c2874718aa1e443d48e8d1e1e13341fb4ec98cea3b9c3544ec585aa355a751c6770d9139460cb820680a336940e18051079e169c2978e510c2a18fc0c44c6f87e231ba6aec5051d461fda652c50b091a) (ReplayFast.packedGroup 6 0x2c2432b8b5b102e2004194462b8c7e18cc42b886916b63b72302c26d170a003c1e88c6481bf029c06f426d977209b42acc387071220ec1dc8c2084db215409980a904da15f4433426d90aa21140d1883f071600441c486eb094621a432e8815102e207c4198c970dea3c147e580a1109a2164043826d01160924329844d0892210c69884c9205e198c360886c894715e4433442d9126245c16e893c883b09e466e4309891a0e1c216841d1a85032e00880c50612032a1b3c02101fa00e471b8d3c86c7035467e4353802a0eec673432996922ebc6fe883685cf0efc6dc42d98cde35a216ac4bb1b810ad6152823319410a86189829d044a385a128c8ff0dc223f210fc093069e13840958c951cb6144a0dac61d0cb5050e04583311925044614b8fc681770aa408881b50176296c19f821906fd02ee0da8111017627f4154814314a20a5c547856d0ac608b45458a8d06fa0dfc7db82fd061e0d045118a6f14ce28fc1218ec504de1d420dac1430369082e19f821f06fd06d61548111036a082c52980bb13fa294414b8a8f0ada3d842b18a8b14b62a341b282510a2a1cec54987d70c4216bc29442698c4a09a412a4251852e0c4c533825104d33b0c1b2420b93aa0df20dac2a113a208ac52982690592044405d89fd0552197c7e0837b147e0cf409a813b14de288c54482db152606d425c820a85430b24088837c84d30b2408880bb13fa0aa41be8fc106f6082451f833f0116296c0d68a51052e064405087190349082e16480ee836b03946368e90822302ec4fe82a90cbe193409989d102be05540b58111036a0b241058a6f04960cf433a83790d521aac2cf85fd038e0f8c33985c884170b2451f808b1446090c16a82d9066a02c45338a5302f608ac5288e17052e296c05081910e261da47cd8605056906d6088865f017627f44e88155147e022c0b58a8902be288c099820b172a09a453382a114de0cd405882e701420a5c528817b1bd606d2173c7130e2a1cac3938f5101b10a8633a8ec91a2e328a134c0bb13fa04cc4e88155147e022c14680a10e2a325c128420b81160c4c1808a6714de0a3405087130e2a1da464b89ea822302ec4fe89d102aa28fc045816b1512057c511813305522a4c253819714ce082c08882fb14de086e19a813d816219e2088c2a913a2057c5118a93041602ec4fe813302aa28fc045816b1512129c0888b21163e2a3c2bd823714a20a5c09e880884170b2417782dd14a629bc115833d06f1065e146862505da327209ec3791c2e0cac52d8191192502ee09e80bb0336299a05dc0bb02862944145846b15120aa4232837b08b22a0c1648a850c5609543ac87b71f9e104c51184a306322a4a05dc14314a20a2c2358a89067e0d0419e8a5b147e29bc0c8846508b202ec5418a851fa2192c5a741438af62a3a09ec16513a1036e0468f648177022c04889fd08b22a12022ca9114f20b9c5338659103a1cfc02280bb14a6036c14a807702f6288c52882cf13c9036e05d8a5305ce299c5488a7915121b9406d831d1729036e05d8a5315220b9c5338659102e1f7c53c8a890dca2a4c30c8b9506060c6c5378a23094e1a5205dc04515220b9c533865910421e0440b8727102a1da453c8a890dca0a5405d813d15262e5406d8a23060a29bc1968c8a81b7050c25380da827b02ec150824900ee288c0a18c9906c609a451f832f065a084452d8a6f14a227440cb8307029e2c4a05dc2e500ee288a022ca910cb220843c08a7915121b9414a832914a215640228a53042202ec09e8a3e808b15641948a51151229e44fe814515220b9c533865910421e043728295008a0d9c5c2832f14b6086c4e84045852a08241a9820b14b627440d98a6f04860b3c5118819011628fc022814900ad15661948a51151229e44fe81451522196441087810dca0a541b18269065e0cb410889e714b50ca65448a7913fa051454882e714ce19644108781103e1bd412486e5052a0a7c0bd8a5313da0d8c2ac832f147e296c194847493db0a5405d8ee1147d196653c8a890dca0a5432e42e7952229e454486e50cb228dc40b40bb85ce02ec5494347a04235da05dc2cd05ca29bc51180bb068e30da4f5c2550c020aca105c2990412082c1078a5313a229e418781811516186c73b837d06560cf41a0816514de28fc4fe824301163a0a4f4c4b9196d279e53781b314a527967f68a6f0366296a4eaca8f046e274244fc16b1e8119e644f8fc4811f023c2de86791c1e0f6c307490d8c9609c43e1843c913f1dc43adc72901b119de14d8fc68b8302c480145bd8b7a1702307c2fd037917061a186cb0cee1e3411b8e77011e0c5430785ff0b820f741f7805a8e2f1c5c05046c3851a3f22307c2370686031c4f945e18162183a273c23709ce023c02e84e30bce2b9a273c4e70b7b023c17e890c89cf0d0c11b80c7011e0c5473b86cb13e619dc33c82370f1a139c51c44e3839a17fa137c649032a3e6a063c16518c5023e11b83431cee3d041bc8ce519b204cc0b5816502aa0a1c62485e10cde023c0638a0904de297478a89f684df09bc50b8f1513cd09be13789fb13e109be0458d0d14c61864516865a818f29845398a2114ee129c1768fc90eb21ca406d408f913e178411b83431cee32e466c8f4102ca05546248379050e05ac672808f018e24343c640c78cf2))) (q (q (ReplayFast.packedGroup 6 0x178443f426b8396373c13545e5871a0e242f28c44905f02c45f047f9874211544984573925a1e0c2b987268fbb1e0c393857312991e0e2b7856d0cbd1a5632c89508cf3172c4cd86dd12f1172e37186d712f516e637186e5132d153e4f789970dca25e229bc31d0f05128e29d818684d7128c2d5814507a236a42e5826b0a6e193431687dd0b7211742278461075640546988a070cde19e424b86950a9e232a34ac38707a215ec2b585eb0d2a30645c786b5132916e62dc87dd8a761f7450481848fbb05ec44645b98c9a1f7431683870b7215ec2bf856b0ff220bc698866f132a25344c386dd074225d422a8966905f2c641ac8b1a8ff31fe480a47dd870e0e24591901514151a5616482cb1416246449183a1123916e6008854f119611ac040454f8dba234477488d68a6f09ac2e58da9028a0e341c485370a9e3ba4623834d0b023b6c264898f052a1b944ba8c5709ba22dc4b3809118f2116c4ad454f8a6e09ac2e58da9094616ac0a283d707960e341c383d10712153c2a685f70b7e311434a88d3130223a44c489990afa145436e894f12ee1f742dc901514160e844b48457089622144ae8e851222328c33a89f9124d1f761c383890ca62c941d089688d2b0a5436d8985131a186c28a8faa8a9f0f641e585c91406263a29bc26b0b9605142dd86950b96170c29b83d9071a0e2c293cc8f037509ae2e58da9105e05141ec83cb0716230c507888d04d6193c774866f0b921e24666426b927616ac49f89390db216ec2be8567126624d449689370c36145429387dd0fae1f9440b861b0cb609ac14d854f10f20e8422b8930941f20bc81185ca941b0e8449848cf93321b5c4cb45cb9b52233c2e581b30b41282e1c3838918160d6460a48cf9b5220bc2d58145071a0e2446188d5103227443718c4711a2232c46785f70af215b479c8fc3118a233445584c909ba188428a88c90a4e0e8404887dd190e10f2504c5bf11a1281e32683d907960e341e8867518363822501c6e10db6266c2df8994940305144f786e10dae3ce44cc49fd828a24f449d86d30dbe24fc79c893293f727ec604835f17ed27ee1ac835b17d927e61668f1091b3016c46c49f790d6279e3708868905f128c1ec882f054a279c41789f7039a172e1ec83cb0b9615c479949f7905e0a9425183d9207a0de44fac30111830c5c0dd488d87b20f2c2bd85750b9120be41788d10b7e16ec0c2482f8946051446a88d10bee20bc46986d30dbe235c46583430d961b3c79c86630cf6132426e88ab11822324048888d053a22fc16b8e891de522361a18ca106f204cc0b182c90b822232417c4a311a223542d583d90796158c2b682a9119e173446685150c42149c3f0882f13d60b2418a82fd111a23043338697094e12a4465845d118d27ce46882a5127127c60b0886893df1b84371897693db2214370887893d70f644f3ce1713aa0de24f2c00f07a2013c0aa805293ab0cf40de49d191aa1b5c46b49098c9e19bc69842e385120b8a478c3d907a20ad41528f610be90c9e65c82b502be0c9a46cc86b10d21b844284833929e2544369895284a30944478481990122352406c575030519ce339898a9013230c37088d28ce7262437089368cbf24b44a786e112a1128e0a285fd0cbe19cc3fc84a28ce70f641e581d30b96193432786730fbf26544c786db127119ce18086728cbf17f40a283d907ae0e1c1e8865f04f60a0c326864f1e422cac4ca898f0d6a1b6436d8b2912ea24e4685815906f51e6611588668f030f5c1e5846508d612f23a3c3d907ae0aa461c837a8e4f26444c786e112711b0636089748cbf17f41ec83cb0cbe347a38cc86b02c225e238ac3870712308c1dc8c1c8d83264436f898e8cbf08242ad865e8d2b265436d898e8cf3242436e89148cbf197c339c3d9038e06ea32fc5fd07960e2c33a8ccd1c0519764ca86d7132119660168886828b19641c38ba3002a0edc0a28521072a1d1c32e41458cb20e1c5d1801b076e00540a28185033e00c437f865d8f5236045dc465987122eba12cc2a50415071600780111f79032e1eb80ca828b07240a24199833215720a2c145038a19740e18b84838b09645b9414584b22ee41ec8387001e0f441c48ba316e62ebc1da8659038a2f3400a8d0303ee3d0411780531b1e17c42a384e51fde1e4c3cc87950f0e1c043d48f6d072a3fc477c87f71fb2189c04e81451c8e24c232cc25916e619645ca465d972a0964104835706fa01744284659970a0df41ab9024861b0c340dd4657a052060a315c7051c861c1a200ce67125d0b6e16d82cd05a223aa16dc8db05b624f2194c3d9037509b613688d905d624a2136c2d305ae23aa12cc32904da09645a480410a76100420fc19f1bf510061948389175e379c5dc4105802a3e440d081a3002a3c941c98395004236043788c9b1dba1e943d48649101a076c62a87910dfe10043f68105105909b601b825900b609b212cc32904da0e2402a8bb910762d2420f82588c0b3e6c39c81a48ab31bfc7244329870e2e8a136c387174609b45c283d90796371c19444a387b20f2c0e9902a865309b45dc85590c0a156c5e58389170a2ebc5a480211616005442a841f07260e5419485210cc606b40c38d310c56211220fc389175e0f5c1e88ecd083e2f1a194cb85035a211429183890652128c4344329960a) (ReplayFast.packedGroup 6 0x12e418f863919621a2a38cc9750e2b1b944c7468b8d1625ec36d89768d171b9436e89988cff09ac20882d9059608a425c817d028a195e4ca86dd12e91046326822905960e341c3838b01d62c9c34e440f88aa12dc4b3895b07fe103c3dc86f71dd611ac441431b92de1b944c0430d8db224fa0bec67f059605f418682c9036624d41358387173e0c6c48186290cae1dfc49d431b863e0c6c49e85af11b50c360d9817d126a08a424f82cb04d605141c3830d127a188433f8b9f0d1e16bc46d841112761b7c49984b7125e195c0bd88c30c0e3d5a32bc9351206061c7b985670eae24dc3f0888e88230c3411483d7079634ec1c38389028a06cc186893d04d619fc5cf868f182a158c2bc89370ff224b2186c17d0452127c16581b3097212ec499892f127206cc49a862704d60514186893b0db224fc303866f1de61aa431c8902861b24d43138563126e145429587b5082105f611482cb036609ac0a2817d061a12e431a86a9126619bc49f86d9127215b449d430d836624e40d9893d04d605141c6838707160e245cf868f0d16305458e853f0ae615c42b6855f118624ec49b86d30dbe0a640c983a1127e24cc4988c8f09ca115c519891682fb0b2c0d982c9061a0c8418d817d127a240c46186250516095464b88170cfe1dfc7ab893a861b0b2c0d983d9061a195c182c3051c31195e49e814507b2060c2ba893b0e4e1b4c49f8a3118c10c361ec830c84530b2c32b83d9036608a438c893c84530514135873d070e08a434181b3071a0e2c1c48a2712761c9c32286d30c321b7c5cf893f12661a3438a8e13101215cc29f855f0532323c49b891703260e8449884e508ae28ce4568d9f10f11c562be87151259289e1c3814504d608a433f877f8ada15ec709467f836624e232bc2cb070e0514135867f0452072432b473d870e0e2460f868d1839195e1c3814504d608a41ec8657070e0514135822907b21cf42ba902903111cf60a286e10d0606cc1ec87271466233a33fc3d90cfe0b2c38cc26b07020c36190830c8cff19fc16581b3028a1c9c2dc8719144e0e1c5bb835f16c916e60a289970db6266c0d9872707b228ca16dc8eb028a265c36d899b0c9e0a5432281b30e4e15342dc8979071a0e2c46a81850306084431e8d31191e157c33189290ce6090c19682db0326069439c873d0ed2324c3bf8cdf1eaa0d8412880f30bce3ce445d4a33836e28c61ec8e0f0cf606ea517c21d1f3928b600783d1009a013c2f38f388e3316e438c4a27845e21aa33fc2cb0cfe289c511c891145a288c0c34a2d82f601dc46a89910af21a52513c67f11220614511c57b132122462b68990911f1454295467f859609ac1ec83810c5a1a9c33a832103750b2e0d9826b028a224c165867f114a223c37186dd114e22a43168ef4911f19fc452889b111711ac008886f88ba01fa33fc2cb0366224c1358145052a1b8437286db114e226c45483811dea315c16486370c72222c44b888f0cfe21bc44885130992137468c88989123226c0b38840859706cc449814507ae0e341c3838b001e0f440088a23144e229437286db113622a445184b50c9e3ba462b866f0a9a225c02980c511161a746988c4b0c72224444782cb17c22f6433f80f510de21040b38bf6944f06cc4498a2304d605141c6838b0c9a289c44d86dd114622a42a6869d05b1289e0d988931446004425a846b00fd288e0a283d70796130c45384c50dc2117445241dd931e265436989908367077451181b304d605141c38381045226420eec1dd01d206cc4338a2303ba06cc135814507b20f5c1c3801102aa05946d6807f00fa0a7451388a3124a22dc0588beb17c21a3c4c88425070128a636c898e944f0cf44918378944707740d98a2307b238545138a1303b9289e1ec888c94470c3c18a83170f330514008807d010605a423286c083bb0f643cc81b70366077411188668f3307740d98798944318d47364a1f87b227d250dc31318e9284611589f893ab038c072837b1f820cf474841dd80220df40ee8fb7061e0bf44ea8d7106fd27561ec903883bb0f640ee837f067e06da0eec37d053a0a9c1ec8011156e06ea0d9c1b30022281c0ee8f61054e0a744ea8fb700f927560d98a07143e0df20eec1b3140e003c1e881dd03662754503837d028a285c7db830f062e01745084a03845a280a4eac1b307b20aa47b089d5045a06da4eac1b305523d841ec89d506fd27ae116837c8367286c0d982a9045a27ac2b6857b061e061a50dc3d9140606cc50f82a907b2385c0db41b38366286c50fc3d91c320bec7d34a1b83660f6450181b3143637ac70b829d0305286e0d98a1787b206da0d9c26b045a17fc50b89e50366352a50bca17045a016a50bc22d04d617fc50b8a1b070214440a2800f0022410c4348fbd06f21b64820886d0cde32b250dca17045a09ac0a285ff143624741a18cb90bce39dc1ec838d0716061c0de853f191d286e1c38b9f02d621ac50cc68f170d285e1878315142528562f381bc942700446604a11802221a443586d310da283e03e82a71941282e2708c949413004403e845f0105281e11683d9140708940db49f99ed206da4f7c14507b206dc0dd8f690bce0c04154891c9247088c6d2491d923a248c4bd86d312f1248e36c86df133524764cb89990daa25da446c2fb03751786459889b123e)) (q (ReplayFast.packedGroup 6 0x249c121832d026e22e41a78a010896138477285e712d219cc6208251011a0654648413781163fa438b876c810703340a286e30986153c0be82cb06a21c9c17486e102a622e409b8083066201e42288911070e25a412082891f92249c32580910ea2325c33d8c9519261cac3be8e0f099204241b081d904a1020e09b82e9019a0044041895d059e12a4493832d0279130e261846508d611b41818944898703340a2838d0716004470e807f08ba11842278679064a21fc6708963191e158c149813f1196192c046891f12e2064c0508243065a317a25bc7110eda32321c3c2e9019a0044488807d05123f243a887691fd222e40a9c34f02a63ac218dc34f18990c0e0968145064a255c2b6826b872225ba131c12d0aea15ec0d9c97f0722256a0bdc679127e24f436a893282cf195c49c412d896e09ac1ec812d060a059c131838082cf059c0bd80cd07ae0f2c008842500fe11ac25f412d8606051409681b302ce19742bd89d10af2266c36e897908d61a52181c145025a06cc18185ca836704b40d98145127e24f436a8303126504b60b3817b019a06cc135814507ae0f2c1c68387071600441c4812d063624f425b8633191e032448b83031266130c253873d17ce24e405885790ac622b4496893709ca283225bc16702f60334252c011081f020c232807c825b059c0bd80cd04d618b43378909025a1a9a18dc16702f60334135814507ae0f2c008830309860c942bd85630af2103c03f844f063610464438951005a2352207c17b019a0f5c1e584c302ce09ac0a283870712119422c831b12d6257c4a8897913160e842528c1c864b2644371897486371b8c39e8963128a0e844b8430382ce05ec066888a82ff1a2c6b1416782f603340d9814507b2059c393817f127624f436986df127e24cc165831b0cf6312c70781b70606282218dc17b019a06cc0bf814502ce24f449d86df12661b4c49f82cb04d60e1c3938b9f0d1a1a1434783d9063622b450a89fc8637245c06683d707960e1c05882b317ce1dc4262872901b204d4186c45f10f105fe0bd80cd028a059c2a78a0902f603340a281670a9e05f416581b30e4e09ac167817f064a28bc0be82cf1e1505fe0bd80cd028a059c2a7817d059606cc3938387001e0f440bf8f390bf6179c4fd8f8111b105fe1c3830d0dc2249c0bf88b8861b0e1c494817f11750b3e1c6838b1896099464742cb87ae00440648a0b018905f646786e10db6266a0b3c17d059e09ac182817b036605140b3822984520e020b3c2490c72242400880cd07ae03241ec82cb127e1b6449984b500fe098c4998387061a059c5b280cf16a1059e0b38850861b0e1c5c342cb849218e448483870db60b2c49542cf82f603340088083084a0b3a171c64f0cde153469842cf82f6033400880830c6e06cc13581450d4e2824337868b061a24ca0bfc2cf105d05f60bd80cd03660514008893b02fe05f425a808302f606cc49d826b05c60c1631c8675060e1aa2171c387124e0b2e1678b8704530f64131417d828a05ec0d9893b02fe033413583d9070205f479d867504c628220bec26b070205ec1ec817d0cea08a4131c31d037508a60668011010505f6135817b019a00440be86a682ff0334008868b12ee193c33787150a9a34c431b817d8c72020a0bdc1b3028a0f641e5838d070e0e2c165822902fa0c140bd8263097212ec345864f0cde0b8c4bb87150a9a3ba434e8d31144206b40bf42e3828a06cc165822902fa0c140bd826309721a2c337864f0976127c1c6838b052a1b944ba89570a9a187434e8cad0636181c32d42638e4e153c25b82631032061c0c187830abe19cc0c982e30dc2257c489861d10360d6412942e38e4e265c01689ed10d2057416dc22f00c1098e39385710ace19cc13187e30fae1bdc40b82db12220b8c4cb42db8dc23bcc489426384c61b844af89830a2a187429542639302265c310888e82ff27ec75e8d6482f705ec0a2817d060a09ac16582290eae153c0d98727070e0b6c31e8263030a10444358387028a0b2c0be8305036609ac11487570e4e153c0bd82db04c618f40c2841113cd05ee1358387028a0c14165822902fa1d5c5cf817f02f616e437089810b5e23a216dc26b070e051418281b3059608a40be87570e4e2e7c1c6838b10320a4420781810abe0b6c33986e10d0a064c46788e9191e084449381a50e721da4628440f8e4e384c20781848823058411789fa881f153c1c3851113f608bc4fb4305859609ac0a28387060a103c2088b9f0b9e149c16c8a191445149e208852708ce05f40a282cb081e173c18289e914461b5c4a9826b070e2e7c34783891e21149e20784110b9e0c140be8229059605141c3856d030e01dc2bc80e913f608bc29386dd10d9149e465887f005a2512208c30502fa08a4165826b028a104425c82d90cad104620782290366051420881870f021ee2208c14502fa1974182822905960f641c68387071618cc64780e90c0627ea207c17d028a0f641c6838b0af619fc32e840f02f618cc293440f828a15ec0be867f0aea08a424f82cb0f6a288c371840e860b0c140a282cb082208a40d98e130f021dfc3dcc7dd110618a601688d0860b0b2c3bf857502fa05141658411060a1ed451186e30452127c207c90f12ea25fc314840e8f6b20340c4430585960f641824757828a) (ReplayFast.packedGroup 6 0x64c10a856f10660edc34a886b0aa20a9c0b48f690bae23fa10ac997051e187c32d8817192e161c2348d2b110d08360a281090d62077409685710afa260c1c88832828704240a286b103ba04b42af814282fb05ac1bf414393060e442b2895082130514084814308ba04b4233846b129a220c0d985750c51050e4c886d512e904262bc856d0212260c09689510722257c2bd8465082104262b6854d02121ac40a286d5028625bc22e817d08d611740c6c0110101050e2bc81450daa050c0bd818d12ae119443f857b03cb00b4465418d8a9a0424358845d02fa11742b68c730af6231a0bdc94508ba25020a1c1450daa153408482a90d6204b42048391128a158c2bd8949118a05f4482814308aa250a0a1c28b0326051436a812d07222514310866507fe05ec37b8741028609540d2887b059208246b0417d8c9a0f641eb801108d618cc6988681067a3bbc03f417b8a2a191c3f68609200a090412188f3120a246411282fb1c2d050e146812d07221bdc38e8fcd0d86036c46e82c9026627aa084c6b1002604b40a2817b08ba24e4497856d08ce24d41c8892c802704b40a2835100261ac436b817b02fa1974233845d0ada020e4a8895f0722260a009c013133605140418351132e0a5408489830c36050c10a813c8287004c4cd81450106153c1a88997052a04244c1818d0cbe114c4b5861b0c8a3ce41a488bb12520cc412180910eba051439381430afa20620c6c997025a05141c8895f1f8e205441087e5190e04f479c88bb069224a40c6844b12d5063632280911ef205360a2838d071206342ae8673032a0e84128843d09923f0a09ec7270ba2179c2f182510ce606546674109829a05141a880830026266c393855f0ce6153c4cb8295021204f440c81430cbe0d342f38e0f0d9e3ce433d84c909ba22ec494896b0662090c1d08091121905360a283510106004c4cd8727132e042409e88190cbe04b4128820f029a23ac1c483bb076e21ac1178c0c829b0a547f682950e721d043b488210cb60e341c586010c2e3144647892882871c9c0c981910ce61794128413d828a15c43934109810605141a8856f0e4d020e0098891002604b40a2898301060c942338951072211744af40838026260c096857b0af223544a8839112be119432c4013828a1b8c04181090286004c0418109025a11740a6813d08ce17940f38455069a179c7078f390d9e198c33d84c908d615ec0f2815d0662087c463895910fa2554106891a843f0e44466897d11022594490820d8522064c04683a1048624320f2c8c51282251c43d89431232252414881930c46023432583ff04860cb47a7413d829a04b40d9813c829b05141a8838d071615d4317856108d615b432e895b11a2220c4c38455191e0a44324819312ce24941ff808d04860cb413887c308760e843ee4013810604240a2812d0026053422e820d03ca1974233856d03cd079609683d907a211545058f390636198c235846703ca15842b685ee83cb17440f2894d118a25044a389431232178c31183ff04860876690894883cb08741c881e511990876463802d10f90836233857b04c625320f3c953130a0e444b0414d828a1b8c0a14013810604240a286e30026050e192857b119605141928579128a0c0c232802d10fd004e0418109028615ec041810908ba050c009856d08ce04b42b1814d128e233423581e5805a22020a6c6210b5e05341c881e4829b2314479814d1291079647a88c712b2053610682910322145475d4143821205141c6838b0cba23ec45b845d08aa0cbc4ad89670c9605344bf85750c5e23442358c8f052206441078883124a04e412182d102861c6a0a6c12d072204f6233894c8027020c084812d001e0044233813d112a15b4009839108ba225a09ec0830212119c00783d100a604f40f288dd029a21520f2c45d025a079442b83910ada217a0f2c12d00be08bc2b6845d11ca0e4446f415d916a0e44457413d81060424233815d02c2215441f857b005a211209bc9490ace2312084c1450dc20d4400783d1114a1c9c2a7817d026e0424493867b1c1e014c09e88e913e221a40a6c22f00b904f61ec8fda821304dc0a283510dc2199c168813d13da04241448077122104260a281e70a9e090c156835102fa053445c83310e4e07947e184dd12d2024410f88e9043a0ac43b6871102120d7c2718b74843f0f640df81ba83cb079c2a7815d048622e419883510e4e0e341c4825110d20b6c474820d1eaa1db43b7876b0e921df41b081e5031a06542ae867283cb1c4407c81e483cf153c0ae88b9066205f41a887270ba2178c2f3867304a2065443482db11d208347aa874503cd04f6168866704860d440a286e10a9e05f40a6813711720cc439382930272022c09e8711040f04242f185e70ce606541284109831a0514393838d0712157433981950326094440c834d1f8608842648207006e042439782b0829b0514393838d07121924325867312d2178c2ae84dd04fe1b3a09ec1450dc204dc45c82d106621db46454137828a05f42a783510e4e0d3c50084e11dca179c3398251069e13840a286e11416249c50085e714b20e242728ee5188225a40a6821f028a1b840ca82d104862214149808d096d020e0a286e30dc20d4400880cd05d2130c393854f02fa0b2c041807d110a01fc1678293027e))))) (q (q (q (ReplayFast.packedGroup 6 0x21e401b82510ce6021c14d8333032a1d9c28981e91062127c10486970b560102103c38b071a0324009893f027a323c0628109127618640a286df126601dc44983d7079603c406c813510f2117c262851283bb0e2c1c680c9002624fc09e8c8f021224ec30c81450dbe24cc03b88930712139422b88ad01b204d443c413d80260314084893b0c32051436f893300ee224c064893f025a0f5c1e5860b0c7e18f418d892f098a24d445684a90722197c2298513126213247a5407780260514064893f00f624bc03b865f08a624c40ee860b0c7a0c6c49a88ad0122004c49d81450e4e032449f857d10320a6432d8c79102a13243f2813d0d91077649d865f08a624c432287270492193c1c6838b1a62323c3318917048615cc2be8565126a20643398515053220047d44077802601ec4978013025a0e4449a81dd00ee21e20eec1450e4e15c401688188213004c49c8579125a004c0f8857b038a21e2062c013018a042449c81dd03e315b449a812d08ca24bc1c8846d1259077649c856d126a04b443c81dd125e0e442bc892c83bb11842bd892d038b00b44614109818a04240b1801108ba05a403f4109818a03241eb838b07a20e24084828104fa0d0c1a0833d042a0dac4bd892b117a13bc3198449122a25b416b8e528213042406282a906f200440e283151cee103a0e2c0c502120f640dd81510f69042608480c9140e26541b680c50552003c00881c50d961b3c0ee8caf0c2507761eb83d102263f4a0e2c3d91af608640de8109828a0324503899506e6031409683d100220e246258c95069207c46c18aed1be604242b4894c82130424348868f076e30c2084c3bb171503160a280c5040e083408486df019207740e2420d846e05ac3604207818a05140098727040e17ec4fe4207802604240a286df1266081c0648013043624fa062c14502121b7c0648013018a24fc499820d0437143c64a420d828a042436f8013018a24cc106815710a1083600980c5028a042436f8933040f04cc06c816110a1036600988ad122e199c0a286df1266224c21682b301621db43b8872901b212a4497830d066a090c0648013127e0514393808b040e3cda062c14502121b7c09980c907ae003c0088197019a077448e86c11f7a0d0c0478155018e238c45980c510fe0bbc0ad891f0486199c19a8fe90bc21db42648f370f1a3b942f38971032a23da0eec1450dbe065c066813307ae00440ac816b02d20314433884310da20fc0ee815b109d0776045834310ce090c33382dd066a0acc2e0876d09923cdc3c68ee50bce21840ca884a832f065c0b1816b1081065e00780111136057c7de415b832e312a0a8c33d053a0bec1bc41098192004c1ec893b13320d0c084829d02a239dc446837882a3004c49d814504c609d43604109802624ec084815b04c6004c3cc893a82132444009893b02120bb40ee4109802624ec488827502120544361888483bb22940adc15f10d105460a286c112ee004c49d80c913320d0c09982a702a2056c1bc88b9114a129c0cb821b124d065e1ec819682130514009893b0192266413a86c106860f643a8876902122214153815102b60de445c88a51fd2249c0cbc67b05fa050e70781b6821303244cc83890212022c04688b909ca25a2084c01312762444099886902be065c45240c9802605143588109123a07740a186d312760834064827582d621a2064c1450da6098c064833d00220df41bf82ff1ae103260a286d31222199432383d907ae0044493833704c60df41948315114a032413a88d3054a3d840de4275883a0b5c312828b051223f40c8827506fe0d0445c82b305e61db213ac24104ea0a9c4428fc90ea23e6c13f8c9285130a2c16b8241067e17947b08989054e064c4428fc90ea21da464982b304ff023445c896909be04aa106c109002605140a186d312761ac40ee891d07b20a741068f61043e06f2131c23710d1087e14e833d1599083614e81450da60f64099815902d2058c45c8885114a022c1068927067a0bec5018378841b199416e82b3016217043b884d30e5225a406c84a9089625720a1c14502121ac448e8013002224f4106826308d2050c0b1807e8287051408486b103ba2474009893d028609fc188821f19b509fe13f814502121ac40ee8013127a050c14e8f61123a098c10683d70796003c1e88011098a144c22984f306823f041bf82fb046e013c697427f828a042435881dd002624f410f841c84c708344af8013127a050c0a281090d6207742a6891d025a20cc1c889830c7a0854777819b0443004403f420d8212004c49e81450d620774106821f846e21aa106c6b1028a04240ee854d002624f40a1863f042a247414e820d06fd08561ec83d705060cf47bf420d82d621aa0a1c109132e004c49e81450d620774489828f0c3e050c2b3898b0ae2260c7e38815102e1f9464b900511fe37ac1648254828723540a1895f0212244c009893d028a1ac40ee891d041a116c46a8983132e187c147891d0b0e3f1c2f2881d102e23fc39f8c971e4e0954475886b0592227a106c14312be04244cb89130c3e0a3c12081450d62077448e855f0ade262c41981930c8e117c225865b110e25ac40a808d07421f9464986b70aa1050e08489971226187c1478013127a051435881dd123a04b40a1898b0cb620543f2820d11aa) (q (ReplayFast.packedGroup 6 0xd0c0628013071a0e2430c894d01b204f41bd82c9031a234414c865b102a1da40ce858911f50676433822b11ce09a4646890f043e24920c6c077018a03244ca83430026253406c813d06f60f641058d38827b0a9c4f9802d1105036603b80c9132a0d0c062837d06fe0b24153829d1106243c049c1c51de5021e05d8077018a0324096854d010e0a9411982b50ace082c1bf8999131a24041a0833d042a191430c8195117a24ac2b881e70c7e24541478d9f0279021e05d8077018a03640c6809311a6021c30c8ca106fa0a1c153829d059221c40ee88be8127024c4a7829910aa08dc0478ca106fa066c46e829d059223cc13489048127157c1a1864f0a9a04b400781e9054e115c7b08ca1033a08dc142809310d2186422f8207190e3dc2103c3b710b2210c407885683d307a4442829704c60f64650837d03360a7416488fd122209a430788e883d3186414c81e9040e32841be829d041a196c40b8c9700c20b24361884c841b0b2414e887704d221cc273883e840f08dc016883e83d307a4112802d10e907a614c861919420df414e82c9033623bc0ee88748337328413b83d91c1e179c33d8ff90376139c516418d817601dc06280c9028a266441988d70c320a640cd8915031a24041128f6106fa0a9c164888903bb196c0e2c817192e1b0a0c6c0c9028a02ec41988d7033624544cc82990c3201dc0628191031a0a9c0e2837f06f608b4164826911d9071614c864506820cf445e892b08ae25b47ab80911ef220820cdc0c900ee066c0a940d981760324096814501b2079c41988d7005a04f622f888881b304f403b80c5017601841be82c901b20a744348253109904f6503807681b33d84650822d046e21a442288471096186478d40bb80ee0314064812d0552036422e80bb0ada119c0f38ca1046e04aa05dc0d908ba01dc154864d018a032409680bb0e8e0dec13e83431a6218bc23381e68177036423380d908ba01dc064812d027a02ec0f3857508d6063646b8153805a222209ec0c500ee036416482a9194204b40a9845d027a063410c812b01b201dc1a1880d1dde222a0c6c1cf047904f606280770552328406c845d025a0f5c1e5800f07a23da402c822b00a63ce42708ddd0a2615842628fb3031a07141c888dd11e6231409e8904838b23e446688e5027a242a0c6c8c711ea237c09e890682a711740968575046204ae42f88550722215a06cc0d9018a01dc064899505520d0c1bd812b08ca18c40a9838b071a323c1ec801100fa3f7c0dd415387160e343188c8f07b20c3c0dd412b81b204ac4a680c500ee0aa4064899519420d0c1bd8153039e15d47c54153836604b20a6c26b12ad04ae23680770552118406280c901b226541a1837b002204ac487831100fd04ae127818c81b301dc06280c9002204ac0a6824f02a602ec23680d882a70aa465082370af221520a6c077055205342bc8152825701dc15483b3025605340a9c56d0a9a193403b80c5019204b41ec83d703ce2454318821f1efd053603b80c51ec20f641a18ca11a720dea095c3b300ee0aa40628f610ada0324096812b08120e440f388f90686328415a837b045a2334164813d11c904ae1d98077055203147b0856d019204b4095846503ce23d41a18ca1056a0dec11688c70592237c09ec28b04d104ae03b82a9018a3d842a6864d019204f42bd8d3102561d1c444887510e20b24650828b04d208b4439413d876615b42a6864d025a0e34305863103ce37b463e412b80ee0aa406280c90af600b446b8ca1010f08dc42240778026021c49c81f110f201dc2bd81c480ef004c043893903e201dc008892d01b311840404087802601dc48186250482032449f814507160e24393893b0dbe0a3c4998087192a245c16b80d9126213942248457115a0a0443c86cf1dca09542f386730ea209bc12840d9828a004c064893f00ee240c312872712760a3c36f8933010e325448b82d70cce04ac06c89fd02a6179c057825106662fcc66f40d98256004c49d8145018a032449f807712061894393828f0dbe24cc0438c95122e0b5c06c865f025a22b422f892f072224d42af86730742203c3dd865a8257051400980c5019224fc03b89030c4a24ec14786df1266021c64a891705ae0364710892f084a144a084c1031695036622985131262127c22d892f04aa104c3db8758810f004c0a2893b0dbe24cc03b8903051e189412080c9127e132426e84e1126222b404880d9122e0b5c04388790212197c09e8807025504f6009893b051e1bcc3de412b88b624ba084c0131276090414780d9122e04243e1881f1de50426009893b012219140a28727019224fc21e83a1126e367c2f1814c81b30244009893b0c8a051439380c9127e0e341c5867b191e0d2470785d10bc609443398339032a1cdc13887e90f86333c40389350c7624ba043c013019224fc0a2893b0dbe24cc26e893109c222b404884c900ee240c147845f18f224ba03bc0c9002624fc3278145071a0e2c12481091276186436f893300ee224c09e8d31191e198c48b842d03ba24c404384c909c222b406c82b3012204d43b688790f7e117c403892e810f004c1c5838d019224fc09e8c8f122e090c0628109127618640a286df126601dc216864f049234c433182cb0c8a1c9c0968207115a27f41a78153025217442f385e30256) (ReplayFast.packedGroup 6 0xe341c5862d0c2a19d448c82070b7e405446e8211059a2dd2103c07712a219342a6838d071618b430a86751232090c331856d128e17fc2e885630439036e06d8078826f04dc2bd894e826f159c03c82350a9a01dc4a8812b128e04dc496816b054a0df4478837f0bfe0a0c80a41378c3601dc4a88145033e04dc03c82350a9a0a5436d865b12a6205440b8ee912121f9464b88f30c7206544828ccf1886174446e85bf0bfd04ae03c854d0c6a051448489530db624b406dc23702d60182043c12b12b901e64338079040e036c42b88670a9a021c31b8909044a2bbc0a2420788ba09d2095c94f0722260206dc409025a036c03c826908d6081c095426981b601e4134845504d6081c2048225025a051442f81e707221b6c4a7426b80f2021c1c583890cde3312103c225028a2b6443380870c6a081a134c0db0812219c03c827508e5036e112807908ce114c23480db05260a5444240db810e036c134863510bd09a61128867028a09a436d856f130109a6433854d010e24242b78984845b18d431c890a81b7219c2a6808701b621a4134822d121109a60a282250db621b2106c31d196d036e4348627044a219c0a28079010e196c40b881f192e32ec37a8c431aae0b241ad82e101b622640ee88e081b7219c043820d01b6127c65b887284c7331c5044241849218e430a420b8cde38220b1c6e5028901e60a28079041621440b1885c84671c6449c420b810e18b4105885c845b18e4426422580f22142105c07910a2021c36e8867040f0b8c43641638dca21a20a5c931099624fa060c26911ad01e60b18225045a0a741bc8163010e08b414e820b10da0894060885700f2081c0a5884107ae0e2c1e8838905020d0473d8d8902de210c22484b504822162116c2070296284a112ca1f010d081e043816307b205a64fa837c82c70824043812d0b36058c31b890910da05a44338233045a051436c85cf10d105a60b4885c833b28a44ba41978c5a24220b4c0c110ae052c04383d9079612d450483131b8e0e020a5c087029605a476085fd10cd05a60b4885c8297052c043831906f905a60b4814b010e0c640b184bb01de0c641eb814506fa275436c82a904c6263a0b4c08706320304436866f05aa215a0b1c0c110ad052e0a5886682b718dc484414b8296058c0438319019a03041eb83d110ae065c42182d500f612ec33a866f109a32dc427886d09de211c26782d3171d030613580870182056c43385d1010e19bc327838d071615342f1861510c218d4316863910be21a43f3884c818321b4433840904e22174096826b04ea21a4060856f0abe2154430819d032620543f283b7005a154441f85d7054e05a47b0884a81831024138885d025a217c09580c11096081c802856510c1081e060884b081209d4434826b010e1fb43f28741102a3c9c0da8847107e08b418b8d608183102413a88690c3a021c112833f0542081c426883f1a56329c0604275825a15b4233812a84e304b40a286d910d2219c2b68579025509ae204884510ce15c4096857d025509a613484cf115509a626484cb0132232212ac04116ed09461c6838b04921eca120c4d31a8d06661c68389033102661c583890132112210fc667065a0b441584013802601dc49e40c980ee03244cd421b899a25b210ccb870d262e6a06cc48f01b1085600a8f58841b1874209420b86863a52103c2a71e5507e60fc8f0084070a6c7e541e9860e3b220eec32113d106d614d81b4838b052c7d941a7855232820cec61d1ead066e285881282e7080c0d340bd85fe02f20adc343190901de3418076826b068c74141278b1e36ba06cc611087d032e1e78e70818b2be428e40098266002205dc3850f61025606a903481270afc0b9408790d601de03b81450176021c3608093046e0252049c093028a02ec04386c1123a01dc06283d906fa032c4f783490375032e0a280bb010e0256007801110d21b7c7de409380ee051405d8087123a0d0c36080c5002208b47db8e77141d021e0438469012601dc06280c90022049c06c837d012a087c55b40958192031403b8095024e222404980d906520df40788fb705fa032c45481351255049e04a80f1012602ec03b80c5024e0df40ad8fb709ce0bf4065883f109e04d4420415b818a01dc04980bb024e066c50b4127856a082411b822510d2211442586191721025604980bb00ee031404a812706860ad41658eef02b608b411b8869108a211c42682eb1955056e165837d03360bfc7854127812602ec03b80c50192266445e80d906820df41bf82c9053a094c48a4095812601dc06280c9025a004404a88bd0682036420e837f024e01046b98077018a0dfc13d837d012615341ec83d707960e2c7db82ff0d02376a06cc23710d902560498077018a02540ad819b1e15025611b88430bf63ce2049c08700ee0314064800f132a0d0c229819d0c8a259c06c82090126243c10f8eef124a228c165824308d2220c14d808d026a22dc79c84e10ba2025401b8d0303ee08c447d88d103223a4a09ac13501622d2a049c087012611a44414093833a03244ca8077018a0d0c0e2837b0592024a0e2c19d01b201dc06282a7053a0dbc441890f1de6205c64b86c305d6239c7a08866831b010402f413d87b20632043c087027a067605d898e831b08ac0db413d80ee032405d8087132a))) (q (q (ReplayFast.packedGroup 6 0x51401680b10af6021a058c0b1001d021e016805f011e0612016c05f011e003c2b6802d010e18b4484878905b100b6326831f005a1e2480a4087828a059c25c80870701023e0a2800f00f20c847a08125011e170c2b6838105b212e40b341258642051422e82d5097619bc65b8166811f01e41908f41001e18b40a2812b08020494484808f03ba05ea092cb070b35048e1dd83b718590316007864d0256004c09b8197101a06ca047c0c9028a04ac03c81e7029a1b740d9840106323d4a02fc05f011d00b640681cf005902c60b3845d02f5023e252800e80bf003c03c83d90546017c06480131422069a02fc00f0022021c02f8d150c9a09241c6838b0c66185433a822880bf003c1eb83cb08ca11ac25f805e810f01e41ec83cb1b8e018202fc00f0c9a09241c6838b0c661854337814502560e0418981670ada07c40a680538dba079a016c04100be01e2007c08f00f2003c1e88145010e1f7c0ce816b005a08c412c82a502fa0d04029805e805b023c043802d028a067403c87df02d603241ec83d1071202c41be82231c7a07d406240b1862e02c2043c02d011e032403c85bb0ae2021c1c080db045e3e2a06dcdd900f1021e043851101b6018403c40db811e032404384b9002200b406d8cad0cea3ad40a2812b00f208dc091851107762772091c8a9114a1b6c44940db81921534095838d07160e246ad869c810f00b404780c90ae215340a2807907b20f440bf82371eea021c71e827b0542385c0e4818281630c4c0c14087811e05140bf80c900f20e341c5821b0d3a0df40b28474805b023c0168211010e058c31b84b5005a023c03c83d907ae05143ef80b102c2055c5048dad041a07a40dd40b1811e00b40a287df0a9a021c0b18637071612d4095844b071a144c05885870ca2179430a86751e1502c61eb83d109e61f7c2a6838900f208d402f83bb076e04940918b2f1aed00b6047807907b20f44016816b01b6162c05882590be100b60478079005a059403c8145033a066611b8060805b04ac0cc808702c618dc047838d07161a940a2819d0a9a185433a822d110a087401688d2843b01e411b854d054a159c10e8f290bfe40541be89e500b508b60a2819d045a1b6443f8677102a1f940f282a50ace08744b8900511ed08b60a2819d111224ac14d867704862054116802d11ad08b64448079046e15341528567131a087479489010bfe09bc80a88bd068234b210ec07900223d84150815f00f9086e0a2821b033b06744ca421b80f20f5c1c6838b07a20e242a682370d3a0df40aa84ef089209e41408378842305fc0a24199811e26040a289850db61b6449a896f01b625fa0b4c16912f6086c45e416982d222cc26588b082d3133c269896282c7023c0644087811e0324095817b011e079c043807907b2058c2008237028a1b640a6816b02d1058e36d81448163162c0cc8580811f0874058808f02c6162c03c801304220d0c118817c844b0eec3fe421d811e058c0a1421180260a942c541638162023c32783d9079619bc0cb8163042218dc25a8f3b04c61aaa108c0b1011e05ee0d9812a82c7058c1a8808f046605120b1c64f0cde065c047816302f6243a0cbc38d071609020bdc0b1011e04ac0bd815b036505ee147861f0b36082413e82730496023c09583d9028a05ec46083788163023c32780b10cde081c128827304fa166c1048163121e0a3c0cb893906f20b2465441978162023c1a882070b3609f433781450d9a08cc1af850f162905ee13e866f04661b3462b84dd099222b449880910cb6205464383b70879058e047898e82871b040a240b180ee2644047c64f00f215340b18343046e031c0a2807702f6081c4438997011e244c14e815104a232841bc89290cc604cc0b5815502be0b244bc88bb114e022c05882b30b821dc427c875a811f01e42a68207011e0f640cb867b0285065e1278079011e01dc1368327195623520bdc16300ee01e411b8343018e05ec4438997130619dc40b8c97032e3c14489419780f2023c11b83d902a206ea0bdc07902c6023c1ec8ee9036d058e2a6812b02c6004c484815b040e18e4043840102f6065c1298906832f04ac0bd82950c2e0e4450e822c82f718e40cb8391120e0b7c170817b11bd065e11682df05c223940bdc1dd112e0e4444e41638a9a058c103801282c7058c095854d126a0e440bd892e82c715340958163032e05142a782078c6a24220cbc54d12de0e444ab817b82b6004a0b1c54d028a153c37289090c6e18d404341378a9a065a095c94d0a9a04dc095817b02c6065e0cb801282c704ac09b892d128a058c4a7417b925a25144a986dd028904de0958079026e04f40bd8343018e25342a689090c6e18b423b417b827a04dc09589450022254c4a681450db2253c2bd856d030e0c4c0c2837d01ae32da09ec079044604f403c412b8256253209bc07712a104ae09b88c502f6253c14c8079028a01dc4a8812b128e186c32d881d0e7e081c10885bf0bfe161c2f189530db624b418b889e8423253c46288dd1e4e23cc2f28586840f01e4113822f11e60d9446e417b918a01e42a684f5071a0e2c326846b0ada11540bd807710f6251c4a1862712a20a5c046864b07fe18b4484861512a6198c33a891904860cdc06d892d040e089c11788f311ba06443878c50840f01dc4a8864d0a9a) (ReplayFast.packedGroup 6 0x1f3c35f82c50a5d079634985051f421e9c6948ce3067507761c2850507f61e9c23d87af0e6a1e943cf872106ee034435e80f7204e40fc7f341cf8d26346a0e2c3b5003600542d18fef006232241ca41b999ae04ec6d141b38f2a20da03cc385002a168c7b680791c763d8a0d3cff3174506761ce8b9a82170054085419981aa12ca0cbc3ed1775060e1ab8e4080a7005478487a70f4a1414029417f8a122f020bec0351d3d014e1da87870726102c2068409072a14843c885ab070a006c0858f8f1936168c781819f0342020c2a38649013610cc06484c908f605f4029858508ce25cc03c8ecb0ec505f628980da81330fb40b240978b1e0084019838507f2051476e8d8b0f4e1e940f180bb18aa1e4423e8e8d0746024404c400f801e025a0bdc00f18dd05e60078e2a82d7003c82640ab801e02aa0b4c00f1a49059e0078e2680eb003c03a4165801e39e20b1c00f18cd05860078c7082bf003c1ee415d8f4a3df20adc2b703fa06e20aac24d1cbe2b9a0a9c3591361053e6038c04829b07547b3414b801e16ca0a4c5470be905166ef83f88287338c6e1414183be3b7209ec3ed0bee384209bc3f90f4e1e946948ce3096212bc5af85b6825b0d64373412b9fe61a442818d44824b1c8c6d341239de231aa088c59f1fd5041e33685ea811f2f5427e8bd68113022476b808e8183326c0ca83b91f1e393414b860481330444083408996ca0304047820916ce006c1dc8099024a101c59a8b6f157a2ae401983f919363ffc2448f8f1dba3e5c09187a70a96152429281e3052e100c04480bb03e61bba092c08f1dee2dc204cc0c1013101fe03f8e9a8247006c1dc83851b02326c7c78e4d0f4e064c14b800b034a146c0bc873a82231cb43df843882170ee47ff8489203e326c7c785150c4e1ea40c986ff1d760a5c10a40db88de15e423840c99ffe12243138212811f2d9c0478b61077236043d287a918aa1e4437f8f031b7a326c00d83b901822d947c7802f0082068c0468b3518d60312063c3b9070a0fe42c78d74818b16d47ff408f873a2d9c2d5808f018300545b2408f811e2d92058c015011d02665b385ab011f0ee480f8f8f1ffe122464d87a50f52189c28a87910dfe14a478182150fc6023414b844481070ee4085408187763ffa03fc3f10bee166455a81f70be219bc2868ca280fb003c6af407b81ba3f5a03cc245048e1bb203bc58f194900b600783491c4e3252009cf171e59003e096802d001e004a02fcef91d4a0e92029c58307ed004600a8f96801f01dc008802d001e265c230802d00bd003e016805312f2004432a800f00f215f423188d5110e15bc4c18111102e207c64b86f500fa01ec453844d0282080c4b5407d805a23544c1861b0532095c48940798caa0204029c01108ba116c007401186a200b403c8053068601f4008813d00fe05ac0be837d00ee0a744f982c9132e32ac4894081805a050a03fc011005a01f40a1401180a601e41ec8923068601e467280c7002101f6029802d00f20f5c2de823700ee01f42b68579010501f603b802d07b20f2c00789970afa15bc2e685ff0bce23544af88ff11d6187478d4053805a0322008c01119fd00b60168053010201f4047814480fb01f418c807902be04f41be407d80fa0204029802d002205140ce846108da01fa03ec02d0af201f4040805300f205140cc817e80fb0204029802d00f2051403e816508da05fa03ec1450102014c016801100fa0674230807e80fb00b40408053013205c403c8011046e016c4f282a100f902660a2807902aa023e0b3857902fd020601684670102116c234805300f200440a2807f02c2077404787de81030044040802d08d2116c03f408180a6051401684b900f20584233808107ae0f44229851309e607143ef831f070215f46e44081805a11a4008845b0101023e18b8f4080a7014c327866f032e00b404785770311023e029864f0cde065c0c14053805a014c2be856f0c9e19bc0cb8186810f2e9c2638b4080a7014c337802d010e18b416c86a7064211842338c16810f014c06d81450c9e19bc0cb802d00f20044104822b0b3608cc0ad84690101014e1e58053041217f42cd82071c05014e016808f0afa15fc04c805308d2021a04cc5ab0756056a047c64f0cde065c251408780f205141198343018d014e008864f0cde065c040402d811e003c016846b0022021c437800e805b0044007862d0c9a02c469883890256021c41d802d00f2014c091809902ce05940aa8169089e01fa04cc12b0712048c41d8087005a003c03c857b0ada02640aa8169089e05740f384cf0299026604c817108b205a204cc079029e026406081e510fd0306060814b0dba054a029c00f025601e41eb83d1092e13bc227815502ce15b402940b182560e24112408f801e017c316812b0712023a043c00f00be18b4016812b00f20e240af8161028a021c2b68167011f08944844087828a00b403c81610292057c007805f0c5a04ac1eb83d10712089448484ef024605a42278053829a014c200405f80260f5c016807902be05540b58165001e04ac1e8838900ee25e445d8221089e25ac27584cd024500b6007807900ee00b40648013034e08dc4c8402d80be003c03c83d9011e00b415489f8805b017c047800f0c5a0f641e5802d010e19bc09b85c9018a12ec3534087801e)) (q (ReplayFast.packedGroup 6 0x12420fecd8d03e30ee40f88041070a0fe43d38ce31b7a2e6c5bb81450d122d447d68b86832b218c0ca41f1808236f45cf405f80be16ac1ce80b11741079e29d81dd8396020e6d48ffd0b41017e6f1805f00360ee41ce853b0b56020c0a0855916ee005420f8030810702c459d405f8106017c2d580bb0441017e041839f011206a42d583ab1b1a017c12383b907f214ec6c683b90f4e1eb43d287a90f0e1e4437f8f6b1e06152421b812d00360ee42d580151eda0e547f880310c4e3782096c7fb044a2e8c35a84fd07c6072c2cf821b0b9a2e1c341812c8107020c1cf808903522e0c1dc839d022f03145d04083873e02240ee85ab01060e7429d83b9173a0fbc08b850f07f21e943c88f03086613ac0e58da906d23afa0eec39f011206a42d580b1073a14ec1dc8b9b16ee13dc76a87ad0ff62e8c35a8fb51e7a2e1a0e2c4ff0f3e121c07b8231206d06e601983b9070a326c6c087a518aa1e4462c8e8d1e06174c26684d11d51069e07586a2825f003c097419d8a22272a0cbc04116890656661815c82ff31543d281a682bf13f45d1413d88f613dc6a28f7c81f70ab475c404b802a006c6c08f8f09123ffc3d287a90346189c3c886ff1e06012c79840f9892a3a62064c2bd1e7903161fc87a50f223c0c64d87a90dfe00547f88f8f011a068c06240c1802a006c1dc83f91dba3ffc24480c10f4a2d7c74740bb8192326a043c1f717922e7c5c08123168901e629d900b000214ec0308089049a10941be8183137226fc313807900be142c4de8509179a2d245c28123174501e624f8079010e08941208b7e810f0ee44db89c30af215942be89c5138226bc2a481a31e8e14a203cc49f044207f40fa405f87de057a029c1d51f61000e2048b3920322cca000c0890006000402f8dbd0042014c2d587d307ca008401985050772401c41a8eaf0f4e1e9407c80fb0f0e31543c88c591e063fbc0ca864b00f22d440b38b9c80a700842e883b9200e02ec75787a5173e091c2cc813c800302240018fa10112017c00180531b7a000203fc58d02f900063d486ff0f4a1e443d387870a0a174403f8b3b077207147f883770002026c59c83a7166501fe77b85ab00822ddc1bb9047170d014e001805f011201fc5a283b900a616642fb8b3b0a7236fc34185450812357406a8b3880ff1e943c880890006017c2e8824d010e01fc57d8fef0176151c5cf84ed1a0d021e6de808700822e7a043cdef00bd011e1f281668007017c0018b4101120ee40bf804716820ee404480211d5e2eec1f685ab00662bac574824d0f4e1e943c38c550f2236ec62c801d1d1a3ddc0438f0316ae06540788433093213ac27a807903ce07c20bfc3b9177a16642fb817f0df61e140ce81f5002a3db40dc8627045d05fe62a8e11185e065a001c05f011209340018ef70b56010411b400387e2154c5758bbd0b3217dc0018b9b01e736fc70584050a71000e0bf81f480031fdc3d287910f4e1e1c3908d290a0a0e140688dcb090205f425681dd095e16442c985ad072a000400183a5074635e432480f3064502ee78487a90dfe1e943c887a70f0e0ed4282801b038a00547b68fef072a00c4206879c80bf022411a82391b7a092412b805f0b1e14141fd87ad10060f1c7328033018e06b40198e650b1e14141fd87ad10060f1c06380210fa608f43d28c551d1a03c43d380bb08f2338c6948b2d041a2e1c28b8232818f2ddc56080c6847b08345a8405f804214140198b0117420ed47848e8f00be3abc3d3823d0f49095e5df8253841a2e6a124c38516822d1c59d850520760fec59987a70f4a1ea469487870f221bfc03683b50a0a2ac4556801b1a6e3a1c07181cf167108f607c80fb0f0e31543c88c591e1e065403c4239846a08e4044839d17922ef45a28e651dae2e0211cc235011208e45a28b9f0042092211cc235011208e411e80210a76094c7328ea70f2e020c5bb425380422e84124c3b5048b3abc041423d80a62cea11ccbbf16822e6c0918b7d035a2ad474d85fd03a20164759823d067e286a11ac089046a08e41248dbd0b5609142038207173a163c28283850772401c3d387a51a521af40308b510fe2332c5c3885b10a6116c80c42499b7a09240fbc1f7173d0926126853b04922b54128c5a11b52072c0c48345030a0a7c6bb802302d5092611c80530111091e0418b9c847308d40448bbf177608e45de82410339064e00a8ffa819300541dc8f8f03260322120c4ff03e908d60448241046a36f42d58385048a081c004903b16ee2d441bb8d0f170d09162828ba11e12090e02087a70f4a1ea410487870f221bfc0e24241846a2efc11cc5ab040e08de6de8b9a846b36f4264808317422e7c203853b15aa09340308d511b52072c80b42338d26403c0e7423189b2163405c422f89fe0ed4714813b013a3a347238cd2845b052c5e5422b8f5a4032114cd17169908966998b76844334cc5d0421d8a1213fc5e3421b8b3e084e0e68c9e842334cc59d41f7840e2f220afc50b091a036668483e302be0f8c0fb80d881070054041420d8246163c1da83f90f5a200c1e380150de23eba103c4070081060e0c18b8506b62dd20fec50909fe30f20fbc69f0845036606c859c83eb006c1dc80151df2017c3d387a50f0e1e447b683950746189c72541f187ca059c7538b9c83d306fc11c41e798f6) (ReplayFast.packedGroup 6 0x2f14285848d1dba004c0eb8d5280d700c45c180010006009401083b51d5e2f14285848d203e3b7400984250f4e075c1e483d51b3212f47c481bd0eea06dc066868317260ab40df835705ed0096012804f9b1a0002012c04f070a00945a1800316760ed47ec87a500622d1c035858f206e2ccc3d486ff0f4e1e1c064406b809e2cec0018025168613fc000849f03e9013e012804f00d62e741c280311742163c00190110f4a40dc5a88133080e2b54000824d00c2109468b806d023a046c72a81f9050901ae2d58031000604cc1da8207178a13fc1218fd8809f00940188003026607dc0278ba1173a101c29d80311742000c0008ba3025a08aa027c0250006000424f821d03e900962648001093e000c0128b3b076a0fe43d387a50f521e1c3c886ff002a3db47818ff11ffe189c76340258002142c035848d0062000c099824d07de34240378ba1080e10941dc806107f21eb43d288030f223c0c2198ea109d21ac46c381d7009e00340128e551cbd01be2d585e9008101ae0188001093e000c099824d00d62d2459d850903e901ae285848d03ee0fbc06c4031800236341dc806b000600c40108eaf173a3bdc00180211d5e17440488b7e80633bdc037806b07f200c459d87a5040205cc1f8806b173a2b540008003026609341c2842500c2326c2a381c5009e2d440068e55208900c603f85d100822d0c1fc87a90dfe1e943c887a70f0e000424f8003003600540c98c9b1e063db40188525091501be035807f0002127c0018b9f04822f0a035c3b900d60fb405d406b87723bdc06083ed00fe0004001806b07f21e9c3d687a90eea1e1c3a686ff00de031459d8b3906ae353c55581c103ae067c0648b33019e169468882ad18960bc471e8d008193000403680e50f5503161f681330082359c8098ad5170e3dbc0b98d4f033e075c0aa85a51a22097472c818680df00040018133049a01bc8238ab30aa60322060c07f0002127c0018b9f03ea142411640bb80021234285801280ff00041f1853b0bf2000c099859904260df40c18def00ba17dc4e1407587c6124c0728d1702f6018e73d812e8003000c099839f0001012e323864b1dbd000e0258ef70005012e001839f0112018c03a804b00fe2ddc1da851101762dfc1f6848d002502ee03f806300ea2ddc0258021203e1e9462a8e8d1a6a02c6078822880ff000c2e8804b00fe02461da810480ff012c010803700ea018c001839f011214441dc8d8100b63b743d281d718aa1e446888e8d1e1e03c42198d85173a32544d2404b80ea01fc2d5804b00d7095459b404b877201d4031849f0096018c03a807f0b560e7c0448003008205cc56a8ad101522aec074842501ae097407c800d00d501d66c680638006174403183b9016201d45be8105173501d605880630006174403a8ac1158a03045bb40758162018c01b805b0772008400185d1073e022403a85ab1b02031464d8edd0f4e1e945678ad303ae07640ed8ce318aa1e442d28f891d1a3c0c5c38ee7043203c40488d1305860f1466781370fda02a4066876702da0a1c821837880eb0eac00185d100ea02ec5cf4075800616941dc839f011214ec2fb81cb1b52375c0fd81ff1c223c8405386fb0f0a1e947f98ba3002a3db4818840900ea03e2058c0630006154c2a083c304ce0e6420c8427077202c206dceab1ef902c61e783c900420fe476e87a503ae1e4468884c7191e0522031c0030ba20ee40318b37018a36f459d406380fe16ac00183f11b7a0f9464d85a50402151c6a585f5005a018a03fc0030ba201fc5a2839d01762cea03fc0031b7a37bc0cb8b9e80c70fc4102405f893a3792001c05f00fe08240018b0115fa0e7c0448d8d1742018c0608b4680c7018c769405f80062efc0018385073e022403f83b900be2d1c1048b0115fa030476b8ba080bf2bfc185805f04be2f1204bc4810f8101fe0018097076a01fa04bc003170636f408b407f9b7a2e82031c51116062bfc1858093178a2d743f98e9c80bf20440f78b5d00fe3692001c05f073e022400180c7012e0ee4058858f07f21eb440183c70f521bfc3d2879118aa1e9c3c382091b1a144400d8f030866018c76e8e8d041a06e40eb80f1173a33a46d240638f223c0c2198c9b0a9615241c28aad167600547b68ff11ffe3e3c204862707fe026c14b808d01b6069439c8c870df2324c40386630d720cac03186cb132502c676b8b9f0412042a04bc39f0112017c00180c70162163c1cf80891dae0ee41fc87a70f4a1ea43c386ff032a048c04b82531681025e1cf8089070a025c0a28c81166506561c281b9206e2cec5998ff11eda026c26041239686025c5dd40b19dae02c45cf40c7835a1faa001c05f073e02240f88003018e36341dc8123166e08345bb4123893e006c0a0804b80962cea063cb81168a048c6c68b9e80070ee40f881fd032a163c1fc87ad10060f1c0018b7d166e00cc063400387f21e9462a87a70f0e338c1c28c6b16822cec0a2868900063db20fecb45004207f20cac1f1070a006c0fe819516fa2cdc0a281b9169a32045bf419583e2006c0fe83f90f4a1e4478184330b1e15041c281411682051459983c3032a0e645a183c90a1e3c320fecb8102822d120f8c3b9008207f45cf83f90f4a1e443d38ce30b1e2ddc0f883851e0610cc6768b9d206e2d447d68b871dce)))) (q (q (ReplayFast.packedGroup 6 0x1fc03a85ab07562bcc7c38de507a60f3424d407f80ea2ecc03a807f17762e3c6a3808716b103060698087890204aa03fc0750042000c5dd859f039a056c36781cd2012167c0ad8af30b560eac0538b590902140c0008ff317521e9c01383eb1a5203cc330837101922a947c180c080eb01fc03a87db004101fe03a83e30222414403ac10500fe415c5c58359027a082435a80210006048c5d8807508f63ed434888391a5233f425580cd0812021c05480850692054454041238d6a2ec45c584f91f6a20e4694805f19f9045636885a0820b01fc0aa8b7a80f30fac01384fd0d6a1eb43d28f8510061e7c2a38d9107620f1403c407f800601fc3688ea31f8606f203fc07f027a13f435a801507760614244407f82f60084001807f07c6048c36786d11d461e3465e8fc3162204542e2883d000207540c081051829048e03f8123027901fe0bd84fd027a1ad4010800300fe1b3c7e18115107a000460e8ff30f5a1fec7da8f7b182901fe09e802109fa1ad4550800107f601fc5cb418582662a84547846908ce114c5028aa7153606d4659820280ff3e142a3807e82f705ec09e800302aa2ddc00a83bb07ea1e9c3c38f6d072a1024290818516fa0f8c0918ea3197a1712091c4fd024506161fa87a71a522dd467e87531ab105ee0c28b77002a0eec1fa87a70f0e05ec1ca4185835200820bcc2ef05ca1b9a09ec13d02ef000c5db413d8042000c82b8ba1027a0f8c58185ab075600040bc8bac827b2e4c5df8691002a0eec09e848901a610240bb417b8a42402a0bcc3eb093505de3a98b5c82e71b3c7e18f7a82c73d6c6d8414995421e3453d41238d6a3532064c0c902461b9436e8aa68247032454086d914f900860aa8003024616840e58da9068a394401085a10cea05248248cb481f703a42888abb0152097407d40f3878203cc08641499e7a05220aac15503a200820aac1ad024607442428ab50b4219d418386aa829f0e0c557412d8a0613f461241258b3e4072001cdef1dee000c29d8125025a16840e58da9029b05446f5818a812311fc048414b8776064a088c1cb022104de2838dd281db108407641098c22042203fc3eb00fd04d632586ba8263186c09a412f87be0c22076c0ed0861049e1e083ae8213183415d41078c92049a028c0331cb900c65c48050800700c40a585f7020e3bdc02d8003026e14ec5d7812f02920422018c003026e3bdc098805b0bee00c2098c107025f072c097400f801e04c2097c53b0bee3d9c6e88dd707c6082c2f5856b0309041e2fb81d50aa614ec2d583ab1bae04bc3e785f7000604dc77b805b020e00c65d780310215041e2fb814d0a7607546eb81070ad6053a083c5f70b32041a0a7c5f70a7607540a6818b060e16820a4c5a11cc20362082c3590209051628980c5139504de0928fe50bee0fa42cc8557020d04962fb812383963d9a062c0c50246049461a8bfc817702ec5ed8bf901ea2fa205dc0bb17a603dc5e8412f8b323c842e386a11dc504b618085a0818b03142208c00824b140427c8bfa8247142460384fd1805047627b8bc68237046c27c85031821046e60984fd181d045e5f884ff20a9043671a8e8b0509042e4e189df0db6278a084c9e113be1b844e1410594da299416b8a7e81f705bc554817681f310ac04240f38ca640b206cc1cb0311017e5c5805f176101d65d88075176503265508a9d0db629ea062cc3b029d028e00c8eae80ff009c5658453076101e621984d480df040c27b8e5680a7412c7e0404d83ae03ea011c26101ce028c78e40039dee000a00dc5012065000e0008ae515c2000c00d84990a76008c6b680e304c22cb402982b9068d008e000801b0006052c6408b6916f62e2c1ab817907c22e6403f84c900c22ee41be83b70a0e26f44db846708b6114c23489c5137226ec69f899c8037415c29d85f70b32072c69385c6800700045bd8bb300362da4001807f0bee14ec0378b5500462e2c0ea901901c60e9c0a680531d7e2ee473d845f08ca06bc1af837f1db601846aa402396d213ec23d85530bee2b845bd8ae50b3203541b38b3f07e203cc5cc817307e201b45708ae500c20edc00a87cb081239546b78ae7009a008c731406f8002006c5b48bb3000601fc27d847b0bee2dec07b80d100de2e2c0a68bb90d0635ac03c406f8002006c5b4800300fe03445d984fb16f60d9c06440038002006c5b48bb315c22b940018b5501ee166429d8e0d04260174094802506fa268202fc0d316a9006e2a985f700022b845728599073a02a45cc83b7002a006c0368cf50dd6102420d86150726017c3c2806f167d006e00080c51766415c5c5807f00362d540698e2d009e03266f78b3e818b00045708ae501d210942888d991bd103063418dff18ed02ee07e81088123141c34384ae810f043403d407f80022ec203cc35f0a0e051a03ac4f9177101be62a8e111d1a0f4c65f404f82060492018cc950b4100960128b8a805b00b46254025830635245f740218a7639ba009c0a9074d000e2cc83e302c601d2000c04f002600940008003077200841fc87a518aa3a346dd80f11a2e08f2010c031077200846f18b9e804300940108245000500c61dc8013004a0084018820d02822dda018c031000604cc1cf8079010d01ae62a87a5201a2e8a009c031174201ac00080310006009401083b51d5e) (q (ReplayFast.packedGroup 6 0xf9c1df904f077e0f7c1f3812f072d044610e8b6d09fa2dca035ccd5177901260358049010b00045bc4049809201ac5bb407b81ba02a403d816d02a233da024c06b02221de40248dd51fba0efc565854700c23bb40eb80848093127c6ea8048822b2e0c03c8b7e810b04547be8b7e80930efc7a684471fba2b2c1f580271b6e10a40548c7b079e2e142ff856108ee3e0c7c080851f8601245528537070104563d68803170633445c0411180d6045408e8110817313dc23d80b902b9047659b8b6100323a9c7f28b7e822304540888b37169a22845b04111822a2cdc5b080190a0a0fec75387a502222dfa06dcb37169a036c79f4115823a045459b8f7d0f4a006423d84f707d216941738557086602e662a879f007613540eb80b8823b016c6ea811509ee11ec59b8b83170200cc6be85ff10c904562ad810916fd001e62a80fd0baa001a088cc551c6603e2084c3bf07ce1054221850f209e00ac08481191db20432035ced700d5012e27b847b009504261f3850f0886366c6748534815b0dcc0b84043815a010a082c0f101f30f9c07c400788f6001a07cce3f1cf901f61f383c1209e14c2035c6b30ab603e459d8019020a2d9403e8dc500d600ea03ecef71742141400c8001172e2e1c56a849f173e08642c788a107f607947538b510f4e06fc5ce82c119c616c403e8521035638d2082c0190ab63bdc5d08105173e37140bf803a820b127c10c858f035a04140a187a6820b00045cb8ad51efa14c45ce40f99dee2e846ca8b65001237345cf40f780362e8a079c33d06821afa076c001174d034e281811c819f3cbc68e40bf870206c43534081870a020205dc26501f1028e02083bb01462cda031c0631a2d02ae00a8b6a80c7124c0728062810f0e0c00fc01f1b61020600f8c6a80eb0f5477d4053973a01045a1402583be334200fc70d00a1006e00d8bb3004a006c03a80530002007c043849301020df40c189c31752393c02e4087803e0f8c0888081a0a2007e03a80250a26014c284801e804b006c0128bb2807b00540404025804a08242ad801b173a071c5798015077600042448fff175210242908ebf1c0202fa012c01b1766014c03a8513018a006c0128b8f06b629ec4eb82231b510096001801b00ea0314289802500a6074c01e80e3144a1ac428980c50002275c5d480870446252a043ca7b019204fc4ff845908da3d3402c405380ea006c5b6402580ea144c062801b004a351c0778a24804b01d400d8b6d018a074c5d98b9d17762d640688481002a0eec7a28fff0f4e1484694842e8037006c03a8025010e014c0bb905103061ad400180610f1d014e6e6801b004a021c03a81c7000641445c58bb70d6a0d6c1f18b11167e03f402c89c900a626b2043c0250a0201d428980870246009400d808717162ec40bb86b50a0211ec06a8cfd0f8e1e7c26c80fd1b9a2cfa043c01b004a01d4289800302ee1ad42808173154100f60a48aa106a232f47e1905318fe08ea012c01b00ea000c5ff86b5007a021c828837d004a0454540408780ea006c01e9051038e0f8c58b8b15000639bc24d81250a863734088853307e61a640398614807b144c062800317fe1ad40a48aa10d9e1b4465e8fc314e22a7c1688f7b1715006e00d8075000600f4043820906be41441be80611385021e27e80890272082402e8b71166a1ad40ef89e31f8626d201ec01b041213f403a8513003f01844eb401b80ea006c0018b8316c21ad4055801f09fa00041fd807916f1007e5b08b3700ba021a00dc075017603cc00d80ed000604f200dc0bb00ea000c00d9051007a071c00f40ab89fa041200fc3e30d6a13f40018b1107f61eb43fd801f16720d6c1a586e6803f1ad407e801f01a60d6c564403d838e000c00d905116c60f8c58886b509fa2a8452a8abf166a022412683fb0f5a1e943fd879f02f231745158b4b097201cc2e390010155006e27e8b71168e0fec75380fd0f5e005c39a803d1726006c067807d16b900f6581803c81e72ddc0018075174203dc20384fd01e62e5a07bc00300ea02ec5d086b509fa2cec5b280fd20a22e1c1ad814901a61e3479c8a3c81a729240298a80817713f403a80030a2602ec095810901a6048c1648b830d6a2a840a486cf0da21e343648cbd01ed048e1be818314f5034e00180d317e9042627e813d0212048a09ec4fd011204e60798b70825713f45b28ba102131ad4082caa102921b3c368878d0d9232f41ad80f786aa0d3c538866320a603dc52140bb89fa02ec08286b51542052436786d10f1a1b2465e832b069e29c43318a9f20a6290c168810901ef03dc09c8cdf000227fc3b6845908ca1efc54b880f1529042604483c107762a1a082cb7109fa041205dc4fd049a2e8435a8aa10d9e1b247e1834f0c16290c08480ba82472dc4126812309fa2dc47a287a71a522efc1b18b928247074c0a585210b8e1a8434d800116062eb441383c10aaa3eea082cf450f4a31547f08b4681e70fec03cc3eb004e1ad427e807881db33ac0a540d38d6a13f4044802707d60fec03cc7a500f23e143cf81d70a8e20f478c83b0807b074c076401f89fa0fec3d2879f18aa000435a8ea701fa007400f8a49007a136426d904b1f82078c241864b08762a043e2835d0ecd021e07e89a880ff01744eb407580ea00843ed807507c6044482880758042) (ReplayFast.packedGroup 6 0x4476e81db0a2603140a28e5700fe15e4045813113b1012601e800700360824020800d005a01241c783e500020eec7f2808901da3ab4034404980022eb40588bbe805b00b4003801b009208246ec82090082003a016c007001a00641dd801b00920fe43d28c55007620b405581a3034200443788133000200f4016804b174d00b61dd83f90f4a315441680190076076c05581a30342004437881330116075c1c783e500aa0fa42d28d1d1a22155c01685f48097022c1dd80a10e263e6c0258af080ab2c046484049800e003400c801b041200041dd803d0a1e01246ec8edd00220fe40eb809b0f4a315441680f1033605bc5d680e101d616940de8c4b105101262878007001a0eec00c801b0412010401e80711dba00441fc81d701361e9462a882d01e2015402483ed0036001c104838f1bb20f940ba816f0b4a05a405e81bc809300040248c3280e300045d583ab1fca2cc4298400d8036001c1048041000200340c68071167a01041dd83c1139a17fc74085571b72005c03d808f01ee14245ef407b802a0eec1fe8cef13961ea429084550dfe38142c3407180f6001c104801b001a010401e80a30002048c285848d1a1209341e080710a3101ee0038209003600340c683bb01a601ec10483bb0109034e00382090036034a042cfe50d59003601e8007003608240208085001a2d1a007c51101d21abc21280a902de33ec1a0800e801b0364740800d01ad036610480d38082028e0008b3c810b001c00d820900822d0400d83bb000e02140518209008200041c78dd900a62cf41a985211e7a0f0470d8f948147006c0038209008200f400080a31fca2cf2051c00117ba2c345878530810b006c0038209032d00964058db3002e151c6348e75004901c6212849301ca01b473d8fd51d2e33ec0388284807b006c00382091bb2000410480410eaa2cf41dd82090ba21ab2013c59f005606ec7128c828037001c000801b0776000c5d683f90f521bfc01e8755167a16ac1d5852115ba00540e5903101b1006e04280270036001c10483bb0006016c5a3801901462f141e08eaf179a04945b840a3800600042d583ab0195020e1f585a11b5205841a28df8804f006c01e852104360214003803d0a421d54104805b01462ce42908209039616846d4814d02a62d2200dc0270036001c0df8209000614ec04140a3800606fc1048082812714ec0494027804e08fc2d583ab0a76036200dc03d0f9a021400180a3177e006c00180b187762dc45a388351d5a03c407e8b5d01f22f1200dc00704120eec2d583ab00060e3c5c9805b00fa0f044d98bcd00361a442df89ce8147021400387551682001c01e83bb07f21eb43a685210eaa02140518b351672107c7b740a3800e02141dd85ab07f21eb43fd875507562ce4559853101a62d0c5a486b51f69024e013823f01b1021601e8521004e08fc2d583ab01b101ee1e0814480df01bc76587630bba176c33485150ec901be32386490bbd0116405802b001a0f9c8278d6d01c60ae4783810c8017047c4114007806a011400383bb001617441fc87a518aa01bc00c80ab002220b476e8191052e0ce43a1406f80822cda005c04117062e040498b36800f01140058007006a01bc1dd83f90f4a31545bf8b371e7e02c4416406f808a00045bc80450006002c01a83bb170a04541fc400b800e01147348084800f011401a83bb00160184000806f022e2df45bf8b6116f211ec0518fd900061e945c1879f000e30fc59b406f808a002c000803516fa2d845bc807b00822e0459b806f1fca2e0a03dc045006a0eec0008b790006049c59b8ead106a04145a6400b808a00d45c2812b02362df45bf800b0082376406d8b3700f6395a005c045170a04cc01a85ab00062e0c1dd8ecf16fe00040058b7900f22cda095c045158e156c000853116f103666d480d904ba05aa093c0011cfe2de203dc0f100f5049627e819c82470fb41f38bdc81ef13fc04740cb96062eb4039850b033639f422183c1069e03c471a87030cc23b42049c58f07760fe43d68803078e1e9462a8019015600443788edd105a022c14b81e303c2316a037c033002a0eec1c1858f07f21b1c24486f10f4e1eb42508ce31006190c1e38f9e80d3059c5a9400b803200cc00a83bb07060fe47ff84890156004437887a70f4a1034205829718aa063c416803b00160ce404581e101421c4c649806900de2bc202ac015077612240088409013619aa024c01507760e0c0008bad15ae2b6c59e83f9006612243d386c71f3e338c6cb4045855e00d66de803516ed00e603c8d7e806b3bdc024855b1dae00e45cd8ba1006a2d940048b9f080e032c5cb40359b9a2e845cf805515aa0c2c2888b9d01262d44243803507660ee45cb8eed104e3d340eb8ba30a8e10cc35a84fd0ffd00d61858b9d090e00d45d08045172e0e140af9058808b0c2c5ce8055174219c477683c106ea19847e18ba30d6a011201cced70092156c01c40738a163e62010c5fd004100e65cd8b3b174201cc0008b970072032c5cf403996ca00045cb80190b1e3a9c5ce83c10a16110c0cd8db31ebe03c42a386b1007239d42ec407380e62cea065c5fd1cd203da039c51100022e5c56a8127173a04940708073024600045cb801915aa00ec0eb80ca824b2d4479f812398aa1e940af83fa8197147c0658da4823b))) (q (q (ReplayFast.packedGroup 6 0x14c00880010092163c014800502fa1c143e78019007606b40eb8da10a7e011a014c00300a60004024858f0062143c00b8db1010e1c1423c848100d6338c01c86b10d12043c277807500d100060008005990200e2000c04f006200642408029002a000c0298055009604cc24f806d0b2e165403e806700ca000408080430f0e0e4c206879b0dea001437d8c551bea00ea002c0191e3e3c4c0174001893e00c4240804f0a1e00a403e806500ce000c029806d0b2a165c05481c7002a02bc02a804b0266000403880050f0a0e4c206879b0dea3cd4789874a8003127c0188481009e00a403e806500ce000c029806d0b2a165c0e3859f1c3e0054057801100c2015402581330232044c14282870002001437d8785072610343cd86f5014238a2000c01100c20a141ba8015009a000203ec0a9038e167c70f8029002a0064057801100c2143c03e807f000201c41b98cf302260a14026cf3504b6067c026407f836e02cc0eb8c5280fb02a4057800300a60154025850f026603c408080ff00e2010c39080b680e30334056800080db00c40278019038e0e0c0be87051b6a320a021c7050dfa006401d8f1f005e07847ae40298022143c1d983b7004a110c73e8029008601c2027c00300c200c402783b700fa0092027c01700a636c43828787002a00dc1ca852103b900c600d850f000601b403080530212163c0128031002e01ac04086b109020f0c2a08039009e0e62018cc810032018408480250006014c03683850b1e00e40be8705002200ec0eb803080db0e74024406b8032077c7c9404f821e274a018c7cf0061011e6a08da4804711ec7fa4009807a01240048052802703f40418fe0800736f4001400f809201a434980d500da127c01a83810a0e0d6c4ed899f138e03cc7a48eb68007011c77b800f0f9e0fb400180370022018402d8553002603ec1f2816500d61852009c7cf000602a407380bb0f1618541f28098801f011c77b8003006e009c024801100c2016c007802d006a13e400980391e7e1c146948097004601a2009c02d0006012401a868d0022005c05480dd00da004c034838106b2276c4e381590dd6154c03f8dac808f006c00180151dee013c1c18033009200f40258055002e3f9401283b7008e00e407a8e4519ae3cd438287070a4a148c0d087870f2a0e4c561883707fe07cc0838762808f3f94012804700da017c072808480af1d2c38287070a4a02743c38056810b00641db862b1d1901ae1c082f880af0e4c72381b2809f000c01e802700ae3f84384873301fa013c77b806b002e40fc01a40579fc21c2c3a680fd006e013c77b805700da0124034801703821cc41ab803506fa00b410b868f1386271c0728e5b033e381c6568305030d013e04282c900320e0c2e88033004e012401e802d1c6203f423d84fb0e0a1c2469487630faa163426c8efb007200fc21a85f3009d021601e8425093e00641c1803700b2009c0248055006a017c41685010e121f5480d81290072268c4d387a309ae16442c98433026a187429289ab19ae119c6dc8024810713ec3ec407f9be2092c0614023804607247d280ce80f703c407a8b2d007100fe0688038800b1c7c002803e809b09ec02640718c8201c203ccfe501f1013613980de807f315438f803f009a02d2038c59f038e320c70f8daa80bf03c407a8d1700710006000805e80d700044ee406980022e2a030c00115c101560008ade80a700045db404b80022b8a024c001176900f60008b68807300045aa403580022ee2016c0011761009e0008bb2804b00045d2401b80022e6200bc00116f500460008ae4801b000459f400b8d1e20940f486e6800f0b1c15540019b7a001c0008b97000e00d400580111676005c006801b174100365ce8ba309fa0fec00687a480372cec00d80178032005c1d98fe5004a2e8200bc1411fca2e82008c011000e3f8c5d040118016001c01a80370b56082400b8007006e0042006cc551fca003200bc05300722e8a005c00b002e00045d54017873a001c0008b970017001c01a800b002e2e7c00c8027178600b45e483e90aae169466a82e7177a10cc05c402d803231a462a87a51efa01aa013c3ab023a2ef401381631fca2f22013c3ab0a0a04245b740179baa000c00b8ba100372e740af8162802f0f9c00180370412072c2d08da9004e0d140eb8fb9189e0eb462a83b31e59002e00585a90756005c0038b9e802f375400380931675002e003800b00062e7c3bc8b448017001c005801719aa2e7a00bc00b000e020c108400b8016005c5a28bc9177a2f0c7be80791795005e0058dd5000e2e8459d8b9d002e0fec003812d1852001c27b8c2a802f01e45d1400b801639fc5a240119cfe2cea005c007006a082400880611baa005c0058b3a802f072c2cf80ef171a349c4cf8b8717361a445d140118f92001c1ce8b8717362d440608ba2801b0fa42d28e810aae005c01d81d71f45001e01e801b000e0824006802d031a012400c80010022012c088805501123a9c5d4405587d2155c1e0807b0751012e5b88ea71789004600a83bb1e4a0e5400c80011dba1bc4055801107f2076c10787ad0f4a1fec62a882d01e2022c02583ed0a16066c0988d2301122ebc358813b0dd1012e1268001019501260038209003600b40c6800d002a0eec79283950032010402486f10156) (ReplayFast.packedGroup 5 0x15c41640079b1a0072002c005003a004c013850b003200442ad800f0b1e001c0eb81ed03d6029c00580eb06e6341401a8171044e044c7c982850d621984064400b800e075c00f80251c5e001400781c300d206b401a868f09e236743bb40078386004c01380110ab600742858af7036e19f41ea83cf0b4e105c0058ebd1896001a00fc01d0026009c007819b01e201cc35880050b1e20b43858803078239ac6d9401d800200b2009c001002600b46c6801a8027000c029800f070600642c787a3002613240008037005a018c01c40138002004c01685ed0071004e007858f029d003e0078048801714440d34001800a0004013800b02063cfc38487d5004600d2005c001004e002c01e847b000a00d435a8012801700e40008027000a002c0eb800f0092007400d8267081200d471187a11b250076002858f03ae0004013847b00660e0c3b088031b2600d2007c0370042000c01b81e680170004013847b000a000c24f80331b5201242c7800f002e06b44028da515ee3b5c03483db0da2006c3498383006a0e043b086b509f22a8c27887fb1b5a055c005400f8002009c23d8005006e08240ef805b1092007a002c00300a50006000803d006a003c0028cf11c8a00e2002c001000a01241ce801b0006014c01e87090e661c143908d290a0e0e0c02a804b19e200e401f848101ea12b47c6817d0122051c257840d081616543b9821e801f003c000803d006a141c0028049073a006c1c1800300a60154019803700d203541ad8691003a1c1438587091a521dd44018733033212bc206840b090200e4014801700ba0df40ef806f137d00a601a80690d22000401e835b01aa003c0028049038e025407886bf055a0bd41278188803b007400180531b62005a00ec0051bee0122007c0050a760122002c001000a003c012801b0006014c3e7801100c200f46db8c7b079a0f3c290852f0a7a00d42d5849f00661d3c3f787f50a5a1f44240803919e20b1405f80690d021ac409b400f803610a43e7801100c200dc22184151ce60ef402c802b1b660e6c2b0852f0abe11cc01a80a51e861b140854005800a120401c801100c2000401e800f004a110c03c8e7d078203c4090802b1c6a011441680a50cc201a43828473006a03546948af4801f0054000803700b20014240803908fa16ac001805300aa012c01e84c9076e00743c3839308124064007401d876e005400c86fd0e0a1e4c017801d18b23ddc41b809f03c238e2002c3830006014c2c780330ebe1f1c02887250e1a1c04000803d000a00e424c882d01e201ec03c8069004a073c09d8214800b0004415803c8003000c018838300c2)) (q (ReplayFast.packedGroup 2 0x3bdc00440038a760942000c01d000a003c6c6801b0002004c00180530096015400c858f03be3e4c6348015010e01dc35886690e0a1c1c03987870dfe1e5401283b7042a20dc2a48393072a02341ff85250ef5001600980268003005c00e801f004a001401e80070036017c01e8013001e000400a83b719ae) (ReplayFast.packedGroup 1 0x36f400d8005002201840018000800b00040208005018e0002002c005000300040064005800a373402440058b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27032 : (runProg 6 (evenMask 217) (s27032,get4 s27032 0) p27032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h18 h38 h39 h56 h70 h74 h82 h85 h104 h108 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s27032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1190 85),Z5039,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2070 57),(R (R Z7467 u104 104) u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4100,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1388 91),(R Z5749 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u37 Z2285 37),Z3155⟩,⟨⟨Z738,Z4420,Z738,Z738⟩,⟨Z1530,(R (R Z6095 u6 6) u70 70),Z1530,Z1530⟩,Z2445,Z3359⟩,⟨⟨(R u82 Z927 82),Z4684,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1658 u128 128),(R (R Z6979 u6 6) u70 70),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u116 Z2694 116),Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1234,Z5135,Z1234,Z1234⟩,⟨(R u108 Z2154 108),(R Z7740 u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4173 u56 56),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1423 91),(R Z5849 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2335,Z3202⟩,⟨⟨Z766,Z4492,Z766,Z766⟩,⟨Z1546,Z6511,Z1546,Z1546⟩,Z2541,Z3443⟩,⟨⟨(R u4 Z995 4),(R Z4773 u8 8),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1773,(R (R Z6999 u6 6) u70 70),Z1773,Z1773⟩,(R u101 Z2738 101),Z3668⟩⟩,⟨⟨⟨Z331,(R Z3980 u8 8),Z331,Z331⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5285,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2198 108),Z2998⟩,⟨⟨Z660,Z4268,Z660,Z660⟩,⟨(R u85 Z1487 85),(R (R Z6053 u6 6) u70 70),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2378,Z3234⟩,⟨⟨Z790,Z4556,Z790,Z790⟩,⟨(R u91 Z1585 91),(R (R Z6895 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 (R u82 Z2583 82) 116),Z3515⟩,⟨⟨Z1110,(R Z4854 u8 8),Z1110,Z1110⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R (R Z7026 u6 6) u70 70) u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2795,Z3721⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),(R Z4032 u8 8),(R (R (R Z405 u68 68) u70 70) u104 104),(R (R (R Z405 u68 68) u70 70) u104 104)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5595,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R u108 Z2263 108),(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z701,Z4340,Z701,Z701⟩,⟨Z1512,(R (R (R Z6070 u6 6) u70 70) u104 104),Z1512,Z1512⟩,Z2418,Z3277⟩,⟨⟨Z818,Z4620,Z818,Z818⟩,⟨Z1627,(R (R Z6934 u6 6) u70 70),Z1627,Z1627⟩,(R u116 Z2675 116),Z3575⟩,⟨⟨Z1167,(R (R Z4899 u8 8) u56 56),Z1167,Z1167⟩,⟨(R u101 Z1937 101),Z7343,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2834,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1201,Z5061,Z1201,Z1201⟩,⟨Z2117,Z7633,Z2117,Z2117⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z515 27),Z4120,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1395 27),Z5773,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 Z2294 37),Z3167⟩,⟨⟨Z749,Z4444,Z749,Z749⟩,⟨Z1534,(R (R (R Z6099 u6 6) u70 70) u128 128),Z1534,Z1534⟩,Z2455,Z3386⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4700,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6983 u6 6) u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2698 116),Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3871,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1238,Z5185,Z1238,Z1238⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7758 u128 128),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4188,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1427 91),(R Z5871 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2348,(R Z3206 u128 128)⟩,⟨⟨Z772,Z4508,Z772,Z772⟩,⟨Z1552,Z6552,Z1552,Z1552⟩,(R (R Z2563 u18 18) u52 52),Z3456⟩,⟨⟨(R u116 Z1022 116),(R (R Z4780 u8 8) u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1812,(R (R Z7004 u6 6) u70 70),Z1812,Z1812⟩,(R u101 (R u85 Z2746 85) 101),Z3691⟩⟩,⟨⟨⟨Z344,(R Z3995 u8 8),Z344,Z344⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5309 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2222,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4284,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,(R (R Z6057 u6 6) u70 70),Z1500,Z1500⟩,Z2382,(R Z3258 u128 128)⟩,⟨⟨Z805,Z4572,Z805,Z805⟩,⟨(R u91 Z1592 91),(R (R (R Z6900 u6 6) u70 70) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2606,Z3540⟩,⟨⟨(R u85 (R u82 Z1126 82) 85),(R Z4858 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R u101 Z1889 101),(R (R Z7034 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2802,Z3743⟩⟩,⟨⟨⟨(R Z429 u10 10),(R Z4040 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1363 27),Z5644,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2267 108),(R u57 Z3117 57)⟩,⟨⟨(R u74 Z710 74),Z4360,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1516,(R (R Z6079 u6 6) u70 70),Z1516,Z1516⟩,Z2429,(R Z3289 u56 56)⟩,⟨⟨Z822,Z4640,Z822,Z822⟩,⟨Z1632,(R (R (R Z6938 u6 6) u70 70) u104 104),Z1632,Z1632⟩,(R u116 Z2681 116),Z3589⟩,⟨⟨Z1173,Z4918,Z1173,Z1173⟩,⟨(R u101 Z1996 101),Z7357,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2850,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1212,Z5074,Z1212,Z1212⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z7662 u104 104),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z531 27),Z4144,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z5787,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u101 Z2310 101),Z3174⟩,⟨⟨Z755,Z4460,Z755,Z755⟩,⟨Z1538,Z6306,Z1538,Z1538⟩,(R u108 Z2474 108),Z3403⟩,⟨⟨(R u27 Z941 27),(R Z4716 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,(R (R Z6989 u6 6) u70 70),Z1726,Z1726⟩,(R u37 Z2706 37),Z3642⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3879,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1244,Z5242,Z1244,Z1244⟩,⟨(R u74 Z2162 74),Z7784,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2975 121)⟩,⟨⟨Z621,Z4224,Z621,Z621⟩,⟨(R Z1469 u21 21),(R (R Z6031 u6 6) u70 70),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2354 u38 38),Z3211⟩,⟨⟨Z776,Z4524,Z776,Z776⟩,⟨(R u27 Z1559 27),Z6704,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 (R u82 Z2571 82) 116),Z3470⟩,⟨⟨(R u116 Z1033 116),(R Z4802 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1817,(R (R (R Z7010 u6 6) u70 70) u104 104),Z1817,Z1817⟩,(R (R Z2774 u38 38) u56 56),Z3707⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4008 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5381,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,(R u108 Z2253 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z675,(R Z4300 u56 56),Z675,Z675⟩,⟨Z1504,(R (R Z6062 u6 6) u70 70),Z1504,Z1504⟩,Z2395,Z3263⟩,⟨⟨Z809,Z4584,Z809,Z809⟩,⟨Z1606,(R (R Z6922 u6 6) u70 70),Z1606,Z1606⟩,(R Z2619 u52 52),Z3563⟩,⟨⟨(R u82 Z1134 82),(R Z4867 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1894 101),Z7058,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2806,Z3750⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),(R Z5689 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2272 108),(R u121 Z3136 121)⟩,⟨⟨Z724,Z4380,Z724,Z724⟩,⟨Z1521,(R (R Z6083 u6 6) u70 70),Z1521,Z1521⟩,Z2433,Z3327⟩,⟨⟨Z826,Z4656,Z826,Z826⟩,⟨Z1644,(R (R Z6944 u6 6) u70 70),Z1644,Z1644⟩,(R u116 Z2686 116),Z3595⟩,⟨⟨(R u85 Z1178 85),Z4979,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2000 101),Z7428,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2856,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1229,Z5120,Z1229,Z1229⟩,⟨(R u108 Z2145 108),Z7695,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z557 91),Z4160,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z5829,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2317 101),Z3192⟩,⟨⟨Z760,Z4476,Z760,Z760⟩,⟨Z1542,Z6454,Z1542,Z1542⟩,(R u57 Z2497 57),Z3436⟩,⟨⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1761 u66 66),(R (R (R Z6993 u6 6) u70 70) u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u101 Z2729 101),Z3651⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z3888,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1248,Z5255,Z1248,Z1248⟩,⟨(R Z2193 u44 44),(R (R Z7811 u104 104) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z644,Z4244,Z644,Z644⟩,⟨Z1476,(R (R Z6041 u6 6) u70 70),Z1476,Z1476⟩,Z2371,Z3225⟩,⟨⟨Z783,(R Z4540 u56 56),Z783,Z783⟩,⟨(R u27 Z1570 27),(R (R Z6890 u6 6) u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2579 116),Z3508⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z4850 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z7015 u6 6) u70 70) u104 104) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2781,Z3715⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4020 u8 8),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u82 Z1344 82),Z5529,(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R u108 Z2259 108),(R Z3074 u52 52)⟩,⟨⟨(R Z694 u10 10),Z4324,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1508,(R (R Z6066 u6 6) u70 70),Z1508,Z1508⟩,(R Z2406 u39 39),Z3270⟩,⟨⟨Z813,Z4604,Z813,Z813⟩,⟨Z1621,(R (R Z6927 u6 6) u70 70),Z1621,Z1621⟩,(R u116 Z2627 116),Z3569⟩,⟨⟨Z1154,(R Z4886 u8 8),Z1154,Z1154⟩,⟨(R u101 Z1899 101),Z7118,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2827 u39 39) u56 56),Z3757⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4080,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1381 91),Z5716,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2276,(R u121 Z3143 121)⟩,⟨⟨Z729,Z4400,Z729,Z729⟩,⟨Z1526,(R (R Z6091 u6 6) u70 70),Z1526,Z1526⟩,Z2438,Z3341⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4668,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R Z1654 u128 128),(R (R Z6973 u6 6) u70 70),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u116 Z2690 116),Z3613⟩,⟨⟨(R u85 Z1186 85),Z4997,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z7448,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,Z2889,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1193,Z5048,Z1193,Z1193⟩,⟨(R u57 Z2074 57),Z7474,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4108 u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1389 91),Z5760,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u37 Z2287 37),Z3158⟩,⟨⟨Z739,Z4428,Z739,Z739⟩,⟨Z1531,(R (R Z6096 u6 6) u70 70),Z1531,Z1531⟩,Z2449,Z3382⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4688,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6980 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2695 116),Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1235,Z5156,Z1235,Z1235⟩,⟨(R u108 Z2155 108),(R Z7742 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z592 74),(R Z4176 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1424 91),Z5852,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2341,Z3203⟩,⟨⟨Z768,Z4496,Z768,Z768⟩,⟨Z1548,Z6534,Z1548,Z1548⟩,Z2547,Z3446⟩,⟨⟨(R u4 Z1006 4),(R Z4775 u8 8),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R Z1787 u39 39),(R (R (R Z7000 u6 6) u70 70) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u101 Z2740 101),Z3670⟩⟩,⟨⟨⟨Z332,(R Z3984 u8 8),Z332,Z332⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5294 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2201 108),Z2999⟩,⟨⟨(R Z665 u69 69),Z4272,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1488 85),(R (R Z6054 u6 6) u70 70),(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2379,Z3251⟩,⟨⟨Z793,Z4560,Z793,Z793⟩,⟨(R u91 Z1586 91),(R (R Z6896 u6 6) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u82 Z2585 82),Z3536⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R (R Z4855 u8 8) u56 56),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7028 u6 6) u70 70),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2797,Z3722⟩⟩,⟨⟨⟨Z406,(R (R Z4033 u8 8) u56 56),Z406,Z406⟩,⟨(R u82 Z1351 82),Z5596,(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u108 Z2264 108),Z3105⟩,⟨⟨(R u74 Z703 74),Z4344,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1513,(R (R (R Z6071 u6 6) u70 70) u104 104),Z1513,Z1513⟩,Z2425,Z3280⟩,⟨⟨Z819,Z4624,Z819,Z819⟩,⟨Z1629,(R (R Z6935 u6 6) u70 70),Z1629,Z1629⟩,(R u116 Z2678 116),Z3577⟩,⟨⟨Z1168,(R (R Z4900 u8 8) u56 56),Z1168,Z1168⟩,⟨(R u101 Z1939 101),Z7347,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2837,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,Z5066,Z1202,Z1202⟩,⟨Z2122,Z7643,Z2122,Z2122⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z518 27),Z4124,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z5778,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u37 Z2296 37),Z3169⟩,⟨⟨Z751,Z4448,Z751,Z751⟩,⟨Z1535,(R (R (R Z6100 u6 6) u70 70) u128 128),Z1535,Z1535⟩,(R u108 Z2462 108),Z3388⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4704,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2699 116),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1241,(R Z5189 u56 56),Z1241,Z1241⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7762 u128 128),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4192,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1446,(R (R Z5878 u6 6) u70 70),Z1446,Z1446⟩,(R Z2350 u38 38),(R Z3207 u128 128)⟩,⟨⟨Z773,Z4512,Z773,Z773⟩,⟨Z1553,Z6564,Z1553,Z1553⟩,(R (R Z2565 u18 18) u52 52),Z3460⟩,⟨⟨(R u82 Z1026 82),(R Z4781 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1813,(R (R Z7006 u6 6) u70 70),Z1813,Z1813⟩,Z2753,Z3692⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z3996 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5310,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2250 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z670 u69 69),Z4288,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,(R (R Z6058 u6 6) u70 70),Z1501,Z1501⟩,Z2388,(R Z3259 u128 128)⟩,⟨⟨Z806,(R Z4573 u56 56),Z806,Z806⟩,⟨(R u91 Z1596 91),(R (R Z6917 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2613,Z3545⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R Z4861 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 Z1890 101),(R (R (R Z7035 u6 6) u70 70) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2803,Z3746⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4044 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1364 27),Z5650,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u108 Z2268 108),(R u57 Z3118 57)⟩,⟨⟨Z713,Z4364,Z713,Z713⟩,⟨Z1518,(R (R Z6080 u6 6) u70 70),Z1518,Z1518⟩,Z2430,(R Z3290 u56 56)⟩,⟨⟨Z823,Z4644,Z823,Z823⟩,⟨Z1635,(R (R Z6940 u6 6) u70 70),Z1635,Z1635⟩,(R u116 Z2682 116),Z3591⟩,⟨⟨(R u85 Z1175 85),Z4919,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1997 101),Z7359,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2853,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3854,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5085,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7673,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z544 91),Z4148,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z5788,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2311 101),Z3178⟩,⟨⟨Z757,Z4464,Z757,Z757⟩,⟨Z1539,Z6308,Z1539,Z1539⟩,(R (R Z2485 u104 104) u128 128),Z3432⟩,⟨⟨(R u27 Z945 27),(R Z4717 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1734 u38 38),(R (R Z6990 u6 6) u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u37 Z2708 37),Z3644⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3880,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1245,Z5244,Z1245,Z1245⟩,⟨Z2170,Z7785,Z2170,Z2170⟩,(R u121 Z2976 121)⟩,⟨⟨Z640,Z4228,Z640,Z640⟩,⟨Z1470,(R (R Z6032 u6 6) u70 70),Z1470,Z1470⟩,(R Z2355 u38 38),Z3214⟩,⟨⟨Z777,Z4528,Z777,Z777⟩,⟨(R u27 Z1564 27),(R (R Z6885 u6 6) u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u82 Z2574 82),Z3472⟩,⟨⟨(R u85 Z1070 85),(R Z4803 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1818,(R (R (R Z7011 u6 6) u70 70) u104 104),Z1818,Z1818⟩,(R (R Z2776 u38 38) u56 56),Z3708⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4009 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1329 u18 18),Z5472,(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u108 Z2254 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨Z1505,(R (R Z6063 u6 6) u70 70),Z1505,Z1505⟩,Z2401,Z3265⟩,⟨⟨Z810,Z4588,Z810,Z810⟩,⟨Z1608,(R (R Z6923 u6 6) u70 70),Z1608,Z1608⟩,(R u116 Z2621 116),Z3564⟩,⟨⟨Z1136,(R Z4876 u8 8),Z1136,Z1136⟩,⟨(R u101 Z1895 101),Z7072,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2819,Z3752⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),Z5690,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2273 108),(R u121 Z3137 121)⟩,⟨⟨Z725,Z4384,Z725,Z725⟩,⟨Z1522,(R (R Z6084 u6 6) u70 70),Z1522,Z1522⟩,Z2434,Z3331⟩,⟨⟨Z827,(R Z4657 u56 56),Z827,Z827⟩,⟨Z1646,(R (R (R Z6945 u6 6) u70 70) u128 128),Z1646,Z1646⟩,(R u116 Z2687 116),Z3596⟩,⟨⟨Z1180,Z4986,Z1180,Z1180⟩,⟨(R Z2009 u104 104),Z7429,(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2857,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1230,Z5121,Z1230,Z1230⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7696 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,⟨(R u27 Z1404 27),(R Z5834 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2320 101),Z3193⟩,⟨⟨Z761,Z4480,Z761,Z761⟩,⟨Z1543,Z6494,Z1543,Z1543⟩,(R u57 Z2503 57),Z3437⟩,⟨⟨(R u91 Z980 91),Z4732,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1762 u66 66),(R (R Z6995 u6 6) u70 70),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u101 Z2732 101),Z3661⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z3890,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1249,Z5256,Z1249,Z1249⟩,⟨(R Z2194 u44 44),(R Z7836 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨(R u85 Z1481 85),(R (R Z6042 u6 6) u70 70),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2374,Z3226⟩,⟨⟨Z784,Z4544,Z784,Z784⟩,⟨(R u27 Z1571 27),(R (R Z6891 u6 6) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 (R u82 Z2580 82) 116),Z3509⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4851 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u4 Z1831 4),(R (R Z7022 u6 6) u70 70),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2790,Z3716⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),(R Z4021 u8 8),(R (R (R Z402 u68 68) u70 70) u104 104),(R (R (R Z402 u68 68) u70 70) u104 104)⟩,⟨(R u74 Z1345 74),Z5550,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u108 Z2260 108),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4328,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1509,(R (R Z6067 u6 6) u70 70),Z1509,Z1509⟩,(R Z2407 u39 39),Z3271⟩,⟨⟨Z815,(R Z4608 u56 56),Z815,Z815⟩,⟨Z1622,(R (R Z6929 u6 6) u70 70),Z1622,Z1622⟩,(R u116 Z2630 116),Z3570⟩,⟨⟨Z1156,(R Z4887 u8 8),Z1156,Z1156⟩,⟨(R u101 Z1901 101),Z7132,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2829 u39 39) u56 56),Z3763⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4084,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1382 91),(R Z5734 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z732,(R Z4408 u56 56),Z732,Z732⟩,⟨Z1527,(R (R Z6092 u6 6) u70 70),Z1527,Z1527⟩,Z2439,Z3351⟩,⟨⟨(R u82 Z920 82),Z4672,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1655 u128 128),(R (R (R Z6974 u6 6) u70 70) u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u116 Z2691 116),Z3614⟩,⟨⟨(R u85 Z1187 85),Z5000,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z7462 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,(R u116 Z2892 116),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1194,(R Z5053 u56 56),Z1194,Z1194⟩,⟨(R u121 Z2096 121),(R Z7478 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4112,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1393 91),Z5767,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 Z2290 37),Z3160⟩,⟨⟨Z742,Z4432,Z742,Z742⟩,⟨Z1532,(R (R (R Z6097 u6 6) u70 70) u128 128),Z1532,Z1532⟩,Z2450,Z3384⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4692,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6981 u6 6) u70 70) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2696 116),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z5174 u56 56),Z1236,Z1236⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7754,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4180,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1425 91),(R Z5869 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2342,Z3204⟩,⟨⟨Z770,(R Z4500 u56 56),Z770,Z770⟩,⟨Z1550,Z6536,Z1550,Z1550⟩,Z2558,Z3449⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R Z4776 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R Z1788 u39 39),(R (R (R Z7001 u6 6) u70 70) u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u101 (R u85 Z2742 85) 101),Z3689⟩⟩,⟨⟨⟨Z334,(R Z3988 u8 8),Z334,Z334⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5295,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2203 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z666 u69 69),Z4276,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),(R (R Z6055 u6 6) u70 70),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2380,Z3253⟩,⟨⟨Z796,Z4564,Z796,Z796⟩,⟨(R u91 Z1590 91),(R (R Z6898 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u82 Z2586 82),Z3538⟩,⟨⟨(R u85 Z1123 85),(R Z4856 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1885 37),(R (R Z7029 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2800,Z3724⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z4035 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u74 Z1352 74),(R Z5604 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u108 Z2265 108),(R u57 Z3106 57)⟩,⟨⟨(R u74 Z704 74),Z4348,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1514,(R (R (R Z6072 u6 6) u70 70) u104 104),Z1514,Z1514⟩,Z2427,Z3283⟩,⟨⟨Z820,Z4628,Z820,Z820⟩,⟨Z1630,(R (R Z6936 u6 6) u70 70),Z1630,Z1630⟩,(R u116 Z2679 116),Z3578⟩,⟨⟨(R Z1169 u21 21),Z4908,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7351,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,Z2839,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,Z5070,Z1203,Z1203⟩,⟨Z2134,(R Z7652 u104 104),Z2134,Z2134⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z522 27),Z4128,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z5782,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u101 Z2304 101),Z3172⟩,⟨⟨Z752,Z4452,Z752,Z752⟩,⟨Z1536,Z6162,Z1536,Z1536⟩,Z2465,Z3390⟩,⟨⟨Z936,Z4708,Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6986 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2700,Z3639⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3875,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1242,Z5235,Z1242,Z1242⟩,⟨Z2160,(R Z7771 u104 104),Z2160,Z2160⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 Z610 108),Z4212,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1447,(R (R Z6029 u6 6) u70 70),Z1447,Z1447⟩,(R Z2351 u38 38),(R Z3208 u128 128)⟩,⟨⟨Z774,Z4516,Z774,Z774⟩,⟨(R u27 Z1554 27),(R Z6570 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2568 116),Z3463⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),(R Z4783 u8 8),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1814,(R (R Z7007 u6 6) u70 70),Z1814,Z1814⟩,Z2758,Z3694⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4000 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5327,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2251 108),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨Z1502,(R (R Z6060 u6 6) u70 70),Z1502,Z1502⟩,Z2389,(R Z3260 u128 128)⟩,⟨⟨Z807,(R Z4576 u56 56),Z807,Z807⟩,⟨(R u91 Z1597 91),(R (R Z6920 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2616 u52 52),Z3550⟩,⟨⟨(R u85 Z1130 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1891 101),(R (R (R Z7036 u6 6) u70 70) u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2804,Z3747⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4048 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1372 27),(R Z5659 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u108 Z2269 108),Z3129⟩,⟨⟨(R u74 Z716 74),Z4368,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1519,(R (R Z6081 u6 6) u70 70),Z1519,Z1519⟩,Z2431,Z3317⟩,⟨⟨Z824,Z4648,Z824,Z824⟩,⟨Z1640,(R (R Z6941 u6 6) u70 70),Z1640,Z1640⟩,(R u116 Z2684 116),Z3593⟩,⟨⟨(R u85 Z1176 85),Z4930,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1998 101),Z7424,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2854,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5108,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7688,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z550 91),Z4152,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),(R Z5798 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2313 101),Z3181⟩,⟨⟨Z758,Z4468,Z758,Z758⟩,⟨Z1540,(R Z6318 u104 104),Z1540,Z1540⟩,(R u57 Z2490 57),Z3433⟩,⟨⟨(R u27 Z954 27),(R Z4720 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),(R (R (R Z6991 u6 6) u70 70) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u37 Z2712 37),Z3645⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3881,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1246,Z5245,Z1246,Z1246⟩,⟨Z2181,(R Z7803 u104 104),Z2181,Z2181⟩,(R u121 Z2977 121)⟩,⟨⟨Z642,Z4232,Z642,Z642⟩,⟨(R Z1473 u21 21),(R (R Z6038 u6 6) u70 70),(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2367,Z3219⟩,⟨⟨Z778,Z4532,Z778,Z778⟩,⟨(R u27 Z1565 27),(R (R Z6886 u6 6) u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u82 Z2577 82),Z3475⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z4822 u8 8) u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1819,(R (R (R Z7013 u6 6) u70 70) u104 104),Z1819,Z1819⟩,(R (R Z2777 u38 38) u56 56),Z3712⟩⟩,⟨⟨⟨Z387,(R Z4012 u8 8),Z387,Z387⟩,⟨(R Z1330 u10 10),(R Z5505 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u108 Z2255 108),Z3052⟩,⟨⟨Z687,Z4308,Z687,Z687⟩,⟨Z1506,(R (R Z6064 u6 6) u70 70),Z1506,Z1506⟩,(R Z2403 u39 39),Z3267⟩,⟨⟨Z811,Z4592,Z811,Z811⟩,⟨Z1616,(R (R (R Z6924 u6 6) u70 70) u104 104),Z1616,Z1616⟩,(R u116 Z2623 116),Z3566⟩,⟨⟨(R u82 Z1139 82),(R Z4882 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1896 101),Z7077,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2821,Z3754⟩⟩,⟨⟨⟨(R u74 Z491 74),Z4068,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1379 91),Z5699,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2274 108),(R u121 Z3138 121)⟩,⟨⟨Z726,Z4388,Z726,Z726⟩,⟨Z1523,(R (R Z6089 u6 6) u70 70),Z1523,Z1523⟩,Z2435,Z3337⟩,⟨⟨Z828,(R Z4660 u56 56),Z828,Z828⟩,⟨Z1649,(R (R Z6971 u6 6) u70 70),Z1649,Z1649⟩,(R u116 Z2688 116),Z3599⟩,⟨⟨Z1182,Z4989,Z1182,Z1182⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),Z7432,(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,Z2858,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1231,Z5122,Z1231,Z1231⟩,⟨Z2148,Z7735,Z2148,Z2148⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z570 4),Z4168,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨(R u91 Z1421 91),(R Z5847 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2322 101),Z3194⟩,⟨⟨Z764,Z4484,Z764,Z764⟩,⟨Z1544,Z6495,Z1544,Z1544⟩,(R u121 Z2516 121),Z3439⟩,⟨⟨(R Z985 u81 81),(R Z4740 u8 8),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1763 u66 66),(R (R Z6996 u6 6) u70 70),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u101 Z2734 101),Z3663⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z3891,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1250,(R Z5264 u56 56),Z1250,Z1250⟩,⟨(R Z2195 u44 44),(R Z7848 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z654,Z4252,Z654,Z654⟩,⟨(R u85 Z1482 85),(R (R Z6043 u6 6) u70 70),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2376,Z3231⟩,⟨⟨Z787,Z4548,Z787,Z787⟩,⟨(R u91 Z1580 91),(R (R Z6892 u6 6) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2581 116),Z3510⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4852 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u108 Z1846 108),(R (R Z7024 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2792,Z3718⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),(R Z4024 u8 8),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5591,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R u108 Z2261 108),(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u74 Z698 74),Z4332,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1510,(R (R Z6068 u6 6) u70 70),Z1510,Z1510⟩,Z2414,Z3274⟩,⟨⟨Z816,Z4612,Z816,Z816⟩,⟨Z1625,(R (R Z6930 u6 6) u70 70),Z1625,Z1625⟩,Z2646,Z3572⟩,⟨⟨Z1157,(R Z4888 u8 8),Z1157,Z1157⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7143,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z2830 u39 39) u56 56),Z3775⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),Z4088,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1383 91),(R Z5747 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨⟨Z733,Z4412,Z733,Z733⟩,⟨Z1528,(R (R Z6093 u6 6) u70 70),Z1528,Z1528⟩,Z2443,Z3352⟩,⟨⟨(R u82 Z922 82),Z4676,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1656 u128 128),(R (R Z6976 u6 6) u70 70),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u116 Z2692 116),Z3615⟩,⟨⟨(R u85 Z1188 85),Z5020,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7463 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u116 Z2898 116),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1199,Z5060,Z1199,Z1199⟩,⟨Z2112,(R Z7482 u128 128),Z2112,Z2112⟩,(R u57 Z2926 57)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,⟨Z1394,(R Z5770 u56 56),Z1394,Z1394⟩,(R u37 Z2291 37),Z3161⟩,⟨⟨Z747,Z4436,Z747,Z747⟩,⟨Z1533,(R (R (R Z6098 u6 6) u70 70) u128 128),Z1533,Z1533⟩,Z2451,Z3385⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z4696 u56 56),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6982 u6 6) u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2697 116),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3870,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1237,Z5180,Z1237,Z1237⟩,⟨(R u108 Z2157 108),Z7756,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z603 74),Z4184,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1426 91),(R Z5870 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2345,(R Z3205 u128 128)⟩,⟨⟨Z771,Z4504,Z771,Z771⟩,⟨Z1551,(R Z6538 u104 104),Z1551,Z1551⟩,(R Z2562 u52 52),Z3452⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),(R Z4777 u8 8),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1799,(R (R Z7003 u6 6) u70 70),Z1799,Z1799⟩,(R u101 (R u85 Z2745 85) 101),Z3690⟩⟩,⟨⟨⟨Z336,(R Z3992 u8 8),Z336,Z336⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5300,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2205 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z668 u69 69),Z4280,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1496,(R (R Z6056 u6 6) u70 70),Z1496,Z1496⟩,Z2381,Z3257⟩,⟨⟨(R Z801 u8 8),Z4568,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z6899 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2594,Z3539⟩,⟨⟨(R u85 Z1125 85),(R Z4857 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R Z7030 u6 6) u70 70) u128 128),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,Z2801,Z3742⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z4036 u8 8) u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5616,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,(R u108 Z2266 108),(R u57 Z3112 57)⟩,⟨⟨(R u74 Z709 74),(R Z4356 u56 56),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1515,(R (R Z6078 u6 6) u70 70),Z1515,Z1515⟩,Z2428,(R Z3288 u56 56)⟩,⟨⟨Z821,(R Z4636 u56 56),Z821,Z821⟩,⟨Z1631,(R (R Z6937 u6 6) u70 70),Z1631,Z1631⟩,(R u116 Z2680 116),Z3579⟩,⟨⟨(R Z1170 u21 21),Z4909,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1995 101),Z7356,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2841,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,Z5071,Z1206,Z1206⟩,⟨(R Z2138 u44 44),(R Z7661 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z529 27),Z4140,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1398 27),(R Z5785 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u101 Z2307 101),Z3173⟩,⟨⟨Z754,(R Z4456 u56 56),Z754,Z754⟩,⟨Z1537,Z6164,Z1537,Z1537⟩,(R u108 Z2468 108),Z3401⟩,⟨⟨(R u27 Z938 27),(R Z4712 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1712,(R (R Z6987 u6 6) u70 70),Z1712,Z1712⟩,(R u37 Z2703 37),Z3641⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3877,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨Z1243,Z5240,Z1243,Z1243⟩,⟨(R u74 Z2161 74),(R (R Z7775 u104 104) u128 128),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2974 121)⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨Z1463,(R (R Z6030 u6 6) u70 70),Z1463,Z1463⟩,(R Z2353 u38 38),(R Z3210 u128 128)⟩,⟨⟨Z775,Z4520,Z775,Z775⟩,⟨(R u27 Z1558 27),(R Z6572 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2570 116),Z3465⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),(R Z4788 u8 8),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1815,(R (R (R Z7008 u6 6) u70 70) u128 128),Z1815,Z1815⟩,Z2771,Z3696⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4004 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1307,Z5347,Z1307,Z1307⟩,(R u108 Z2252 108),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z674,Z4296,Z674,Z674⟩,⟨Z1503,(R (R Z6061 u6 6) u70 70),Z1503,Z1503⟩,Z2392,(R Z3262 u128 128)⟩,⟨⟨Z808,Z4580,Z808,Z808⟩,⟨(R u91 Z1598 91),(R (R Z6921 u6 6) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2618 u52 52),Z3551⟩,⟨⟨(R u82 Z1132 82),(R Z4866 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1892 101),Z7057,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2805,Z3749⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4052,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1374 27),Z5671,(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u108 Z2271 108),(R u121 Z3132 121)⟩,⟨⟨(R Z721 u70 70),Z4372,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1520,(R (R Z6082 u6 6) u70 70),Z1520,Z1520⟩,Z2432,Z3319⟩,⟨⟨Z825,Z4652,Z825,Z825⟩,⟨Z1643,(R (R Z6943 u6 6) u70 70),Z1643,Z1643⟩,(R u116 Z2685 116),Z3594⟩,⟨⟨(R u85 Z1177 85),Z4935,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1999 101),(R Z7426 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2855,Z3810⟩⟩⟩,⟨⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R (R Z1227 u8 8) u56 56),Z5115,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),Z7691,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2946⟩,⟨⟨(R u91 Z555 91),Z4156,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),(R Z5819 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2316 101),Z3183⟩,⟨⟨Z759,Z4472,Z759,Z759⟩,⟨Z1541,(R Z6320 u104 104),Z1541,Z1541⟩,(R u57 Z2493 57),Z3434⟩,⟨⟨(R u91 Z967 91),Z4724,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1760 u66 66),(R (R Z6992 u6 6) u70 70),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u37 Z2714 37),Z3649⟩⟩,⟨⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1247,Z5253,Z1247,Z1247⟩,⟨Z2188,(R (R Z7807 u104 104) u128 128),Z2188,Z2188⟩,(R u121 Z2978 121)⟩,⟨⟨Z643,(R Z4240 u56 56),Z643,Z643⟩,⟨(R u85 Z1475 85),(R (R Z6040 u6 6) u70 70),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2368,Z3220⟩,⟨⟨Z780,Z4536,Z780,Z780⟩,⟨(R u27 Z1566 27),(R (R Z6889 u6 6) u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2578 116),Z3479⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4849 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u4 Z1822 4),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R Z2779 u38 38) u56 56),Z3713⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),(R Z4016 u8 8),(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5516,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,(R u108 Z2256 108),(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4312,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1507,(R (R Z6065 u6 6) u70 70),Z1507,Z1507⟩,(R Z2404 u39 39),Z3268⟩,⟨⟨Z812,Z4596,Z812,Z812⟩,⟨Z1620,(R (R Z6926 u6 6) u70 70),Z1620,Z1620⟩,(R u116 Z2626 116),Z3568⟩,⟨⟨Z1148,(R (R Z4885 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u101 Z1898 101),(R Z7081 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2824,Z3756⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4072,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1380 91),Z5705,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2275 108),(R u121 Z3142 121)⟩,⟨⟨Z728,Z4396,Z728,Z728⟩,⟨Z1524,(R (R Z6090 u6 6) u70 70),Z1524,Z1524⟩,Z2437,Z3339⟩,⟨⟨Z829,Z4664,Z829,Z829⟩,⟨Z1653,(R (R Z6972 u6 6) u70 70),Z1653,Z1653⟩,(R u116 Z2689 116),Z3604⟩,⟨⟨Z1184,Z4995,Z1184,Z1184⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7434,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u116 Z2886 116),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1232,Z5124,Z1232,Z1232⟩,⟨(R u74 Z2150 74),Z7738,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z582 4),Z4172,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u91 Z1422 91),(R Z5848 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2329,Z3201⟩,⟨⟨Z765,Z4488,Z765,Z765⟩,⟨Z1545,Z6509,Z1545,Z1545⟩,(R Z2537 u81 81),Z3441⟩,⟨⟨Z989,(R Z4766 u8 8),Z989,Z989⟩,⟨Z1765,(R (R Z6998 u6 6) u70 70),Z1765,Z1765⟩,(R u101 (R u85 Z2736 85) 101),Z3665⟩⟩,⟨⟨⟨(R Z326 u39 39),(R Z3976 u8 8),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1253,Z5276,Z1253,Z1253⟩,(R u108 Z2197 108),(R u121 Z2982 121)⟩,⟨⟨Z656,Z4264,Z656,Z656⟩,⟨Z1483,(R (R Z6044 u6 6) u70 70),Z1483,Z1483⟩,Z2377,Z3233⟩,⟨⟨Z789,Z4552,Z789,Z789⟩,⟨(R u91 Z1584 91),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 (R u82 Z2582 82) 116),Z3512⟩,⟨⟨Z1095,(R Z4853 u8 8),Z1095,Z1095⟩,⟨(R u116 Z1847 116),(R (R Z7025 u6 6) u70 70),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2794,Z3719⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u104 104),(R Z4028 u8 8),(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u82 Z1348 82),Z5593,(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u108 Z2262 108),(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z700,Z4336,Z700,Z700⟩,⟨Z1511,(R (R (R Z6069 u6 6) u70 70) u104 104),Z1511,Z1511⟩,Z2415,Z3276⟩,⟨⟨Z817,Z4616,Z817,Z817⟩,⟨Z1626,(R (R (R Z6931 u6 6) u70 70) u128 128),Z1626,Z1626⟩,(R u116 Z2674 116),Z3574⟩,⟨⟨Z1158,(R (R Z4898 u8 8) u56 56),Z1158,Z1158⟩,⟨(R u101 Z1936 101),(R Z7166 u128 128),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R (R Z2831 u39 39) u56 56),Z3776⟩⟩,⟨⟨⟨(R u74 (R Z507 u66 66) 74),Z4096,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1387 91),(R Z5748 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨Z735,Z4416,Z735,Z735⟩,⟨Z1529,(R (R Z6094 u6 6) u70 70),Z1529,Z1529⟩,Z2444,Z3353⟩,⟨⟨(R u82 Z924 82),(R Z4680 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1657 u128 128),(R (R Z6977 u6 6) u70 70),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u116 Z2693 116),Z3616⟩,⟨⟨(R u85 Z1189 85),(R Z5038 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),(R Z7466 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z2909 u104 104) u128 128),Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27032 ok27032)
