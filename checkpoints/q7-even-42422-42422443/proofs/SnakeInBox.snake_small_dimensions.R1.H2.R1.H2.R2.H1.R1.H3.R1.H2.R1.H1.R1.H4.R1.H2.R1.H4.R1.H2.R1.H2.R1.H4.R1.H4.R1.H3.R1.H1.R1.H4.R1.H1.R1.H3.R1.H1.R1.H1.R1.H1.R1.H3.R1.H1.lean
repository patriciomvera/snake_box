import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 1116994971498381370) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115490054320) (lf 9372062976718496792620) (lf 106115490054320) (lf 106115490054320)) (node (lf 64328745918533) (lf 8781695095570539806740) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 5301985295) (lf 3277117) (lf 5301985295) (lf 5301985295)) (node (lf 59926403964965) (lf 1144039659006836836) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679555) (lf 1135043453861691488) (lf 1679555) (lf 1679555)) (node (lf 8121032745) (lf 7674737344151785357360) (lf 8121032745) (lf 8121032745))) (node (node (lf 10268893319) (lf 3424633) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804051) (lf 107762877497376) (lf 14832804051) (lf 14832804051)) (lf 7449944145)) (node (node (lf 52229017165839) (lf 810740301231980584) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064438813) (lf 9298275992726942973982) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817045) (lf 13288603718) (lf 53332555817045) (lf 53332555817045)) (lf 17114816747))) (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 1116999922857476160) (lf 6912548903) (lf 6912548903)) (node (lf 97926681079912863791333380) (lf 9298059832039456702516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 8117504229121800667168) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (node (lf 25841409253391) (lf 702645111196188696) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315628109) (lf 84671925010446) (lf 7315628109) (lf 7315628109)) (node (lf 1117020815994978472) (lf 8707800059272789360708) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10805780629) (lf 864774700667502616) (lf 10805780629) (lf 10805780629)) (node (lf 466967) (lf 7822284264148849655836) (lf 466967) (lf 466967)) (node (lf 9003002017000365523092) (lf 127554355527716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 111830139851395718072385586)) (node (node (lf 8191075032088930599054) (lf 1135014319756378152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187765) (lf 864783493874843688) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135028616763703452) (lf 129757942218856) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180253))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 1144024265844047944) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 9298276008120105762874) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029808136231) (lf 7305757420083579682852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719401) (lf 8486529178191163850776) (lf 3288719401) (lf 3288719401)) (node (lf 6375989263) (lf 87970862596116) (lf 6375989263) (lf 6375989263)) (node (lf 8389500973) (lf 8191345269503022563398) (lf 8389500973) (lf 8389500973))) (node (node (lf 8043618172539944263818) (lf 878296495806578716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 963856088607408156) (lf 12416622761) (lf 12416622761)) (node (lf 16711868629) (lf 107763951239216) (lf 16711868629) (lf 16711868629)) (lf 7852564533)) (node (node (lf 88521357631641) (lf 1144008872681259052) (lf 88521357631641) (lf 88521357631641)) (node (lf 103915996946589) (lf 1144006672785342504) (lf 103915996946589) (lf 103915996946589)) (node (lf 139652943790294) (lf 8707745986390446866446) (lf 139652943790294) (lf 139652943790294)) (lf 69826438225983))) (node (node (node (lf 204807) (lf 3440943) (lf 204807) (lf 204807)) (node (lf 8560118009301034123428) (lf 1144031962425442390) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 1117002666804510792) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274597) (lf 1062939680603734052) (lf 7047274597) (lf 7047274597))) (node (node (lf 99516071190661) (lf 3178861) (lf 99516071190661) (lf 99516071190661)) (node (lf 864788446912544936) (lf 8412471988117571960860) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107586579) (lf 10335109146) (lf 6107586579) (lf 6107586579)) (node (lf 8523735147) (lf 1062970466929311836) (lf 8523735147) (lf 8523735147))) (node (node (lf 121506840682651) (lf 1035935127148740636) (lf 121506840682651) (lf 121506840682651)) (node (lf 94902964506261946789871642) (lf 6641584558137745408030) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8255152219) (lf 130854501072956) (lf 8255152219) (lf 8255152219)) (lf 974935)) (node (node (lf 29140078370853) (lf 98965375418420) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 9297996777246626889772) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 846758097832984596) (lf 6913040483) (lf 6913040483)) (lf 70927023611969)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 1144016569262653498) (lf 125905424130181) (lf 125905424130181)) (node (lf 1597507) (lf 9298113871936450363438) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 8191291202118238208026) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 86871016292486) (lf 3408193) (lf 86871016292486) (lf 86871016292486)) (node (lf 59927477755949) (lf 1135033563021803622) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 9298276031209849946212) (lf 1794243) (lf 1794243)) (node (lf 136904835916005) (lf 8781695110963702595632) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 134702859493557) (lf 6862999529118679597084) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330785941) (lf 122056528871456) (lf 121510330785941) (lf 121510330785941)) (lf 8657936489)) (node (node (lf 86441664369572614550798358) (lf 900812293779554344) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221977629) (lf 7379472340983537303592) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057693) (lf 129756331606096) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099))) (node (node (node (lf 1335435) (lf 3293461) (lf 1335435) (lf 1335435)) (node (lf 11342766243) (lf 1144021520621748288) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172896167502018) (lf 9298023806540972556346) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134705543946405) (lf 936836692013875232) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (node (lf 61026049810447) (lf 8412471985918548705304) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738501) (lf 96766553096206) (lf 14832738501) (lf 14832738501)) (node (lf 7315742763) (lf 8781641078763290329156) (lf 7315742763) (lf 7315742763))) (node (node (lf 1269787) (lf 107212585041944) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 7822320292945868685340) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672278) (lf 11811553322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056419)) (node (node (lf 999886538786652302) (lf 878304193461829676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665325) (lf 8486403086197690269736) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826911) (lf 15838740588) (lf 1826911) (lf 1826911)) (lf 139104664527037))) (node (node (node (lf 107763146588293) (lf 3227941) (lf 107763146588293) (lf 107763146588293)) (node (lf 3825541157) (lf 1026937272601968724) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1135012667535917120) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 7674728330355460833316) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 46732801155093) (lf 3244383) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 711654509474201628) (lf 3288703017) (lf 3288703017)) (node (lf 663629) (lf 103364025614356) (lf 663629) (lf 663629)) (node (lf 139104127590605) (lf 8781641085360360095824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143888236565) (lf 878304192388087836) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 1026906483659112476) (lf 12953526425) (lf 12953526425)) (node (lf 16711868569) (lf 122057602613296) (lf 16711868569) (lf 16711868569)) (lf 16712114389)) (node (node (lf 864779649745649816) (lf 1026916381881040942) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 9298275998224501112872) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051153) (lf 8707854072781503954958) (lf 53332690051153) (lf 53332690051153)) (lf 17114808558))) (node (node (node (lf 598057) (lf 3473717) (lf 598057) (lf 598057)) (node (lf 1044936280432255140) (lf 126456924258400) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 15638077641) (lf 9150611991234194735176) (lf 15638077641) (lf 15638077641)) (node (lf 7047274569) (lf 936856480001851434) (lf 7047274569) (lf 7047274569))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105564995944616) (lf 9371702679952213475356) (lf 105564995944616) (lf 105564995944616)) (node (lf 14295916691) (lf 108861986488346) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 1071984263253835880) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 103914654638229) (lf 1135014318951071772) (lf 103914654638229) (lf 103914654638229)) (node (lf 12617998490) (lf 9297915704756752678942) (lf 12617998490) (lf 12617998490)) (node (lf 8255135771) (lf 120959433146436) (lf 8255135771) (lf 8255135771)) (lf 13872496543863466164280)) (node (node (lf 88253503491431971867082756) (lf 1116991672963498036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567473) (lf 7896107278036934131756) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504007331) (lf 8560136008302017871892) (lf 15504007331) (lf 15504007331)) (lf 8658067553)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 954868683447631936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 7379535397975390371892) (lf 1630403) (lf 1630403)) (node (lf 130307497681093) (lf 8560027928508030550048) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 270351) (lf 3195205) (lf 270351) (lf 270351)) (node (lf 130304812916909) (lf 1135043458626453624) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925259) (lf 10737836064) (lf 1925259) (lf 1925259)) (node (lf 136904835915945) (lf 8707746011679214305340) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 134702859460757) (lf 9297969746852769595420) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832803989) (lf 10738466848) (lf 14832803989) (lf 14832803989)) (lf 8657936433)) (node (node (lf 88521357582479) (lf 107213658783784) (lf 88521357582479) (lf 88521357582479)) (node (lf 33538661785629) (lf 783718700582027304) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121531399715726917660) (lf 127558113624156) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 68727731888189))) (node (node (node (lf 1597603) (lf 3490073) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 1026930675532202056) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 9371846811632964010042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003056068993060733092) (lf 8560289137286418513952) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403094675) (lf 3342675) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221927) (lf 7084360455804573614104) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 114358739402766) (lf 5436465223) (lf 5436465223)) (node (lf 15906726115) (lf 1044942874280263748) (lf 15906726115) (lf 15906726115))) (node (node (lf 85232590831888008332066826) (lf 1134990678310223896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 9298059818845317169180) (lf 4362543157) (lf 4362543157)) (node (lf 14967038151) (lf 13959299114) (lf 14967038151) (lf 14967038151)) (lf 2007157)) (node (node (lf 2214846489) (lf 94567328907308) (lf 2214846489) (lf 2214846489)) (node (lf 139100906021037) (lf 8412670153098246389800) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 6936669404126758780942) (lf 69825498701855) (lf 69825498701855)) (lf 1139548161054703804))) (node (node (node (lf 1543626759) (lf 3457321) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824421) (lf 1135023667417153620) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 9372081002112122585152) (lf 5436416071) (lf 5436416071)) (node (lf 131407143526599) (lf 8781532974780047196196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980732527781374738436) (lf 3440993) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477609) (lf 6346436651858344083484) (lf 4362477609) (lf 4362477609)) (node (lf 794705) (lf 120956211920916) (lf 794705) (lf 794705)) (node (lf 1135037413930598604) (lf 999913475076243536) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 51129237069845) (lf 900805696709787676) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 1144000075715575836) (lf 16711622809) (lf 16711622809)) (node (lf 16711753881) (lf 11812208688) (lf 16711753881) (lf 16711753881)) (lf 16980549813)) (node (node (lf 105563922088088) (lf 1116999921649516590) (lf 105563922088088) (lf 105563922088088)) (node (lf 9298023808193998979228) (lf 6862999537914772619308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332689952801) (lf 8117261028144852451348) (lf 53332689952801) (lf 53332689952801)) (lf 8658083965))) (node (node (node (lf 122891) (lf 3424567) (lf 122891) (lf 122891)) (node (lf 90068884532267570048622602) (lf 138551552344160) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 630795) (lf 1026937269984690260) (lf 630795) (lf 630795)) (node (lf 57731273269289) (lf 114357799878698) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 7084324429206577840156) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 127553684439066) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139654017663150)) (node (node (lf 846764701413228692) (lf 963857191004717086) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548349) (lf 9297933719155262193694) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 130855037943876) (lf 14832853147) (lf 14832853147)) (lf 136905574121656)) (node (node (lf 88255274414894044026257412) (lf 1144013270727770164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 9298113870836938735660) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731139264581) (lf 8117504222524730900500) (lf 57731139264581) (lf 57731139264581)) (lf 8658034753)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1026926277485690944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 864790090944610356) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 8781532972581023940640) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5436219407) (lf 3342661) (lf 5436219407) (lf 5436219407)) (node (lf 129754989985965) (lf 6198808653873847435288) (lf 129754989985965) (lf 129754989985965)) (node (lf 6241787981) (lf 15972810803) (lf 6241787981) (lf 6241787981)) (node (lf 136904835670185) (lf 8560181070686570725444) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520954929301) (lf 109964249595915) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098981675520925844) (lf 7822257242551085383708) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134705007206597) (lf 107763145932836) (lf 134705007206597) (lf 134705007206597)) (lf 8657707057)) (node (node (lf 122606218076311) (lf 1035935127954047016) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899919687708) (lf 837761896110571560) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 121510330736797) (lf 127558247841886) (lf 121510330736797) (lf 121510330736797)) (lf 68727329235005))) (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 15503515783) (lf 1117002668079775816) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 1144016568389992506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273482311) (lf 1071944680835235872) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (node (lf 130853696299174) (lf 900803494800850968) (lf 130853696299174) (lf 130853696299174)) (node (lf 6375989319) (lf 129751902421006) (lf 6375989319) (lf 6375989319)) (node (lf 1126030764565946594) (lf 8560226107782356140102) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 102814874558611) (lf 711654512359882780) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543129) (lf 8412670146501176623132) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 15838576682) (lf 118211661586583) (lf 118211661586583)) (lf 8121131061)) (node (node (lf 4362346525) (lf 1116987274916986924) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472885) (lf 9298122875837170237480) (lf 139101174472885) (lf 139101174472885)) (node (lf 105784551419033653416149022) (lf 8707601871202370748430) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1139544861982818492))) (node (node (node (lf 11208351879) (lf 3260715) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289445) (lf 117660831187030) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047094345) (lf 9298113886230101524552) (lf 7047094345) (lf 7047094345)) (node (lf 1044962122311188646) (lf 8707800041680603316260) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 99516071190675) (lf 3457381) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 7379454319987958022172) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712332) (lf 130851816718356) (lf 1712332) (lf 1712332)) (node (lf 9298226494919463764140) (lf 1071971069114302544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 51131384602653) (lf 85771235885084) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064422427) (lf 9150620974244193681436) (lf 33539064422427) (lf 33539064422427)) (node (lf 136353804779672) (lf 120958896275516) (lf 136353804779672) (lf 136353804779672)) (lf 9298276040562678857908)) (node (node (lf 11208532131) (lf 878307492533633076) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 7084387488397454164012) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 8117306064141126238228) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808609))) (node (node (node (lf 1269899) (lf 3440955) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 1117018061242564708) (lf 26941055131685) (lf 26941055131685)) (node (lf 745539) (lf 9298276023513268551766) (lf 745539) (lf 745539)) (node (lf 66527500738633) (lf 8560172052492199690288) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5838659603) (lf 3539315) (lf 5838659603) (lf 5838659603)) (node (lf 64325524299813) (lf 774704904257503260) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672045637) (lf 90170691190816) (lf 64327672045637) (lf 64327672045637)) (lf 8657952877)) (node (node (lf 990895282853224596) (lf 1116979578335592478) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723839311931) (lf 9298122870339612098590) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 122059079008326) (lf 14698569883) (lf 14698569883)) (lf 17114833147)) (node (node (lf 125905424130211) (lf 102263910301754) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557171377) (lf 1116987273641721900) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430971973) (lf 8707854076080038838292) (lf 59930430971973) (lf 59930430971973)) (lf 3195139))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 1116999922454822970) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115490054304) (lf 9372080991117006307372) (lf 106115490054304) (lf 106115490054304)) (node (lf 59930162274341) (lf 1071938083765469204) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 81605370723245044522893318) (lf 3326269) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59927477723179) (lf 1144039662764933220) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794253) (lf 1144050653250650208) (lf 1794253) (lf 1794253)) (node (lf 7047028777) (lf 8560181059691454447664) (lf 7047028777) (lf 7047028777))) (node (node (lf 14429659287) (lf 3449251) (lf 14429659287) (lf 14429659287)) (node (lf 93091568007182266614972436) (lf 783712103512260636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916741) (lf 108862389141536) (lf 14295916741) (lf 14295916741)) (lf 7449944113)) (node (node (lf 52231030448159) (lf 837761898996252712) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860077) (lf 9372080983420424912926) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 120960238452816) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731))) (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 3154436131) (lf 1135012668542779456) (lf 3154436131) (lf 3154436131)) (node (lf 97926681115941660810297348) (lf 1135006070466150452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134706081079493) (lf 8191291205416773091360) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 61026049810471) (lf 8486204919017992585240) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432133) (lf 87970459942926) (lf 14027432133) (lf 14027432133)) (node (lf 1925227) (lf 8781587035567761784900) (lf 1925227) (lf 1925227))) (node (node (lf 12416393365) (lf 900803497686532120) (lf 12416393365) (lf 12416393365)) (node (lf 516135) (lf 864776896805077020) (lf 516135) (lf 516135)) (node (lf 1761367) (lf 129753378816036) (lf 1761367) (lf 1761367)) (lf 2056437)) (node (node (lf 999887088878043286) (lf 1144006673658003496) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115557187757) (lf 7822320299542938452008) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135028616763637916) (lf 130857453863016) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 139105067180221))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 1144024269602144328) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 900825485033406528) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 8117414159328276348964) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46731190509587) (lf 3342685) (lf 46731190509587) (lf 46731190509587)) (node (lf 401455) (lf 6198817663272125448220) (lf 401455) (lf 401455)) (node (lf 7449731087) (lf 90169885884436) (lf 7449731087) (lf 7449731087)) (node (lf 68726792429613) (lf 8707854103567829532742) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 8043618171440365453450) (lf 783712106397941788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 9150548916650155622428) (lf 12416622745) (lf 12416622745)) (node (lf 14430150809) (lf 108863462883376) (lf 14430150809) (lf 14430150809)) (lf 7852433461)) (node (node (lf 106113677910173) (lf 1144021519279570988) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 8486529186987256873000) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610177982622) (lf 8781532962685419290638) (lf 122610177982622) (lf 122610177982622)) (lf 115457138711704186634747966))) (node (node (node (lf 2751668231) (lf 3375413) (lf 2751668231) (lf 2751668231)) (node (lf 1044931881915957412) (lf 125353654517856) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638012103) (lf 1135017065582428232) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 936845484885409834) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136316053) (lf 3244397) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409704) (lf 8486258964412544385052) (lf 97318457409704) (lf 97318457409704)) (node (lf 102157552558725185994768402) (lf 96767358402586) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523735143) (lf 8781713150650979549278) (lf 8523735143) (lf 8523735143))) (node (node (lf 103914386186389) (lf 1116978478823964700) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665770) (lf 756691605259616286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869851) (lf 12617515068) (lf 6241869851) (lf 6241869851)) (lf 2039929)) (node (node (lf 55528357437477) (lf 98962489499700) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341871) (lf 864785692898099244) (lf 8523341871) (lf 8523341871)) (node (lf 7181475939) (lf 990873288056324116) (lf 7181475939) (lf 7181475939)) (lf 8658067577)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 99517413499013) (lf 1144021520219095098) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9298122879135705120814) (lf 565315) (lf 565315)) (node (lf 130307766132963) (lf 936833393478991898) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 95667109314694) (lf 3440961) (lf 95667109314694) (lf 95667109314694)) (node (lf 59927477723173) (lf 1144040758518464614) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925315) (lf 9372081032898448162936) (lf 1925315) (lf 1925315)) (node (lf 128108608659657) (lf 7305793462074738245692) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14429708439) (lf 3219847) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 7084360458003596869660) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 127554087092256) (lf 117112149942421) (lf 117112149942421)) (lf 7315726417)) (node (node (lf 88521357615255) (lf 900827139132686376) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311925) (lf 774711501327269928) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 130855843250256) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026))) (node (node (node (lf 1597579) (lf 3375385) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 954873081494143048) (lf 11745435815) (lf 11745435815)) (node (lf 7822338331541218279556) (lf 900822186498523194) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229124) (lf 8191345248612301635616) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5570256915) (lf 3260747) (lf 5570256915) (lf 5570256915)) (node (lf 91277957943850287122169894) (lf 8486258962213521129496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480325) (lf 103363622961166) (lf 15906480325) (lf 15906480325)) (node (lf 7449960491) (lf 8560289157077627813956) (lf 7449960491) (lf 7449960491))) (node (node (lf 32437673631771) (lf 1026904287253135384) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 900805693824106524) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248573974) (lf 12616957994) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056403)) (node (node (lf 1318945) (lf 864785695783780396) (lf 1318945) (lf 1318945)) (node (lf 103916399665309) (lf 9150485872852442087464) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690034775) (lf 15972958318) (lf 53332690034775) (lf 53332690034775)) (lf 139104664395965))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 7046766629) (lf 1117009265149542484) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453701) (lf 1144019866924875840) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 8117450188125295378468) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46731190509573) (lf 3277151) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362477613) (lf 9150296715071022415900) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 107762072190996) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590573) (lf 990906275821486160) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 33537319477275) (lf 864776899690758172) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 1035913683048071196) (lf 16711688377) (lf 16711688377)) (node (lf 16711852233) (lf 127555160834096) (lf 16711852233) (lf 16711852233)) (lf 16712114357)) (node (node (lf 88521290514584) (lf 1026927929101942830) (lf 88521290514584) (lf 88521290514584)) (node (lf 9298023808194401697964) (lf 9372062974519473537064) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 990869991937769486) (lf 70925010329693) (lf 70925010329693)) (lf 17114808542))) (node (node (node (lf 4899282969) (lf 3506485) (lf 4899282969) (lf 4899282969)) (node (lf 32438747504683) (lf 136348770959456) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249747652) (lf 9150620998433449492552) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274537) (lf 1071964470836232234) (lf 7047274537) (lf 7047274537))) (node (node (lf 7822230220957885309074) (lf 3375473) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 6420241642551826022428) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 114359544709146) (lf 14698602707) (lf 14698602707)) (lf 140203773452463)) (node (node (lf 121506840682645) (lf 1144000076588236828) (lf 121506840682645) (lf 121506840682645)) (node (lf 16778756283) (lf 7379472335485979164702) (lf 16778756283) (lf 16778756283)) (node (lf 14967087323) (lf 122058944790596) (lf 14967087323) (lf 14967087323)) (lf 16712114409)) (node (node (lf 88255274414894044227608610) (lf 1116999922052169780) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862567457) (lf 900814489917128748) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772442787) (lf 7674728321559367811092) (lf 15772442787) (lf 15772442787)) (lf 8658067521)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 954870336271843392) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 837768493180338228) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 1044923081459843104) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 401423) (lf 3227973) (lf 401423) (lf 401423)) (node (lf 130304812884133) (lf 1144050654123114616) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173263921290) (lf 10738393120) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 128108608430249) (lf 8781532987974186729532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2214797333) (lf 3441021) (lf 2214797333) (lf 2214797333)) (node (lf 134702322458773) (lf 9371756723147742019612) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 11006197796) (lf 16443416773) (lf 16443416773)) (lf 7315529777)) (node (node (lf 122606352326807) (lf 1026913083346157608) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810925) (lf 8412499016312405999656) (lf 68723570810925) (lf 68723570810925)) (node (lf 105181121517887267174711324) (lf 129757136912476) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70926889492573))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1026930679290298440) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 999887086797176864) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161191059) (lf 3490133) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 7379535382582227583000) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376005711) (lf 120955809267726) (lf 6376005711) (lf 6376005711)) (node (lf 16846266603) (lf 8781713136357328388164) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590957989897477251082) (lf 1135014318682636312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 9371846795140289593372) (lf 3825639465) (lf 3825639465)) (node (lf 14967038103) (lf 14764703786) (lf 14967038103) (lf 14967038103)) (lf 8389599349)) (node (node (lf 53330676293663) (lf 107213927219244) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 9298113868637915480104) (lf 139100906021021) (lf 139100906021021)) (node (lf 52232909938719) (lf 7231862345302922264590) (lf 52232909938719) (lf 52232909938719)) (lf 1139548161054572732))) (node (node (node (lf 2617368583) (lf 3162411) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 1144030862913814612) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028807) (lf 954873078608461896) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 882795695508586532) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371656237074) (lf 3473761) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 401449) (lf 6420223628153316507676) (lf 401449) (lf 401449)) (node (lf 14027423944) (lf 122055723565076) (lf 14027423944) (lf 14027423944)) (node (lf 1135037413930598572) (lf 8781695128555888640080) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 51131384569883) (lf 900827138327379996) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 9150611967044938924060) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136353804878024) (lf 107764756545596) (lf 136353804878024) (lf 136353804878024)) (lf 16443547861)) (node (node (lf 105563922071704) (lf 1135014320159031342) (lf 105563922071704) (lf 105563922071704)) (node (lf 4362592315) (lf 7084360466799689891884) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329633) (lf 6051252713483388846100) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841377))) (node (node (node (lf 221195) (lf 3522871) (lf 221195) (lf 221195)) (node (lf 90068884532266470469812234) (lf 139647305891936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 745551) (lf 1135023662652194900) (lf 745551) (lf 745551)) (node (lf 8121032805) (lf 127551939608618) (lf 8121032805) (lf 8121032805))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 7379472334386467536924) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 129752707727386) (lf 1744981) (lf 1744981)) (lf 139654017630382)) (node (node (lf 990879889489084564) (lf 86870747512862) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026805) (lf 9297942726354516951070) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070931) (lf 13154385988) (lf 14967070931) (lf 14967070931)) (lf 2056315)) (node (node (lf 88255274414894044227608580) (lf 1144021519816441908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268288241696) (lf 963864884700430380) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731139264549) (lf 8781587009179482718228) (lf 57731139264549) (lf 57731139264549)) (lf 70926620958785)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1026927930309902400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 9298023803242437673012) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 882793496485330976) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 401441) (lf 3162439) (lf 401441) (lf 401441)) (node (lf 129754989961380) (lf 6346382606463792283672) (lf 129754989961380) (lf 129754989961380)) (node (lf 7315529805) (lf 1048695) (lf 7315529805) (lf 7315529805)) (node (lf 1117020816129425576) (lf 8781541999571487998020) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10268893333) (lf 125353654517827) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476296204436) (lf 837755299040804892) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330671253) (lf 108862657576996) (lf 121510330671253) (lf 121510330671253)) (lf 13577299093589848621104)) (node (node (lf 122606218076303) (lf 1116985075893731368) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919622172) (lf 9150422822457658785832) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103053717661) (lf 129757271130206) (lf 139103053717661) (lf 139103053717661)) (lf 68726792364093))) (node (node (node (lf 565253) (lf 3293467) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 1117002671837872200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9150611983537613340730) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 936838887815594020) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 945840594210685075) (lf 3178845) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 130853629116558) (lf 1116976278525444120) (lf 130853629116558) (lf 130853629116558)) (node (lf 7449731143) (lf 130851414065166) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 8707800060372300988486) (lf 1941613) (lf 1941613))) (node (node (lf 102815008776339) (lf 878288799225069596) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120705081) (lf 8486457122796149047324) (lf 8120705081) (lf 8120705081)) (node (lf 122609976533143) (lf 15972810794) (lf 122609976533143) (lf 122609976533143)) (lf 8389566549)) (node (node (lf 6509830173) (lf 1116999921515298860) (lf 6509830173) (lf 6509830173)) (node (lf 106115557073053) (lf 1026913080728879144) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664121374) (lf 7231970431693979353102) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2089087))) (node (node (node (lf 13355835527) (lf 3309867) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 1026938372113596502) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512069) (lf 9298122893429356281928) (lf 13490512069) (lf 13490512069)) (node (lf 1071984270166769830) (lf 8560280132286187012132) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 99516339626131) (lf 3359079) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 7822176177757792567324) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712328) (lf 9933160468) (lf 1712328) (lf 1712328)) (node (lf 1135037413527748780) (lf 999920072146010204) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 51131384569877) (lf 107212853477404) (lf 51131384569877) (lf 51131384569877)) (node (lf 67624059232299) (lf 9298194926834138529820) (lf 67624059232299) (lf 67624059232299)) (node (lf 136353670561944) (lf 122058407919676) (lf 136353670561944) (lf 136353670561944)) (lf 991351)) (node (node (lf 15235063971) (lf 900818890849321012) (lf 15235063971) (lf 15235063971)) (node (lf 4228341807) (lf 7379535393577343860780) (lf 4228341807) (lf 4228341807)) (node (lf 70925010214945) (lf 8560027921910960783380) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577))) (node (node (node (lf 1171471) (lf 3506491) (lf 1171471) (lf 1171471)) (node (lf 33538393350187) (lf 1117018065000661092) (lf 33538393350187) (lf 33538393350187)) (node (lf 876611) (lf 9372081014206750490710) (lf 876611) (lf 876611)) (node (lf 66527500738601) (lf 8707746005082144538672) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5838725143) (lf 3252619) (lf 5838725143) (lf 5838725143)) (node (lf 64324987297813) (lf 8412490002516081475612) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 10737762336) (lf 51132995510293) (lf 51132995510293)) (lf 7449976913)) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 1144001175227203614) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 127556637229126) (lf 16846119067) (lf 16846119067)) (lf 16980599019)) (node (node (lf 99517413499043) (lf 107214866743354) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 1135001672419639340) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971941) (lf 990873290472652820) (lf 59930430971941) (lf 59930430971941)) (lf 3227907))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 1135009370007896122) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115489988768) (lf 9297996778346138517550) (lf 106115489988768) (lf 106115489988768)) (node (lf 64328208785445) (lf 6936714446720102334490) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 96217938911367) (lf 3350935) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538393350181) (lf 1117019160754192486) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925325) (lf 1144052852273938528) (lf 1925325) (lf 1925325)) (node (lf 66527500509225) (lf 8560226095687728234544) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671546515) (lf 3473785) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 9150368772665060474908) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916693) (lf 114359947362336) (lf 14295916693) (lf 14295916693)) (lf 8657952849)) (node (node (lf 52228882915343) (lf 864783496760524840) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 6641602578033813061672) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 122059750096976) (lf 53332555767837) (lf 53332555767837)) (lf 17114816699))) (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (node (lf 3154436103) (lf 1135014321366990912) (lf 3154436103) (lf 3154436103)) (node (lf 97926681115943859833552900) (lf 1144013269855109172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134706081079461) (lf 8707800039481580060704) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 34637770743823) (lf 6346436649659320827928) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832771277) (lf 90169483231246) (lf 14832771277) (lf 14832771277)) (node (lf 7449976939) (lf 8191345268403510935620) (lf 7449976939) (lf 7449976939))) (node (node (lf 12416458905) (lf 954846693215076376) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 9150449837458353291292) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641470535) (lf 130852890460196) (lf 52232641470535) (lf 52232641470535)) (lf 2007267)) (node (node (lf 999887088878043278) (lf 1144021519011135528) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 106115557187741) (lf 900812290893873192) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298154428528259072156) (lf 15570305128) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067049149))) (node (node (node (lf 13221666949) (lf 3178789) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 116557561462868) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 8486403099391829803072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214755541699262988326) (lf 8707709969688055742500) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 29139004497941) (lf 3162463) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605737) (lf 6346391615862070296604) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 9932455956) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 8781650087062056714310) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8043618172539877081226) (lf 878297595318222876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 9298122869240100470812) (lf 16711622837) (lf 16711622837)) (node (lf 16711868617) (lf 114361021104176) (lf 16711868617) (lf 16711868617)) (lf 16980582645)) (node (node (lf 106113677910169) (lf 900827139535339566) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 9150611973642008690728) (lf 139100905971869) (lf 139100905971869)) (node (lf 139652943790238) (lf 7674737325460087685134) (lf 139652943790238) (lf 139652943790238)) (lf 140204578824415))) (node (node (node (lf 335897) (lf 3391797) (lf 335897) (lf 335897)) (node (lf 1044936279962468516) (lf 125357412614240) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027399365) (lf 1144024264971386952) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 1044931877552914474) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136348821) (lf 3309933) (lf 117110136348821) (lf 117110136348821)) (node (lf 105564995961004) (lf 9150341751067296202780) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 103364428267546) (lf 14430150867) (lf 14430150867)) (node (lf 7449927727) (lf 1062971566440939614) (lf 7449927727) (lf 7449927727))) (node (node (lf 121506572230805) (lf 1116999920441557020) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 8412471989217083588638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087579) (lf 108864805060676) (lf 6376087579) (lf 6376087579)) (lf 13872528070710259515496)) (node (node (lf 55528894308389) (lf 107214464090164) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 8117360107336654782484) (lf 15504023779) (lf 15504023779)) (lf 70926889590881)))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 900825487919087680) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1135002771931267118) (lf 581699) (lf 581699)) (node (lf 128108474425541) (lf 8707854079378573721626) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 95668115988618) (lf 3547567) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915728511141) (lf 1144040762276560998) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 9529876494) (lf 1925339) (lf 1925339)) (node (lf 128108608659625) (lf 8117450201319434911804) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 103915996881045) (lf 7379508363183486566428) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804037) (lf 129753110380576) (lf 14832804037) (lf 14832804037)) (lf 7315726385)) (node (node (lf 88521357615247) (lf 954855489308098600) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221912093) (lf 9297933724652820332584) (lf 35738221912093) (lf 35738221912093)) (node (lf 105181121531399715726983244) (lf 13959692368) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2072701))) (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 109960491696200) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 9150485882748046737466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 8560280130087163756576) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 82814444134824463330082835) (lf 3293515) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122137102) (lf 9297933715856727310360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 107761669537806) (lf 15906611405) (lf 15906611405)) (node (lf 8255266859) (lf 999906878006476868) (lf 8255266859) (lf 8255266859))) (node (node (lf 50031738707987) (lf 1116976279800709144) (lf 50031738707987) (lf 50031738707987)) (node (lf 12349390998) (lf 8486403079600620503068) (lf 12349390998) (lf 12349390998)) (node (lf 14967038163) (lf 13153894442) (lf 14967038163) (lf 14967038163)) (lf 1859795)) (node (node (lf 2214846493) (lf 878307491996762156) (lf 2214846493) (lf 2214846493)) (node (lf 139100906021045) (lf 9371846801737359360040) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701911) (lf 6936642382528994508814) (lf 69825498701911) (lf 69825498701911)) (lf 139104127525053))) (node (node (node (lf 122887) (lf 3309861) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 1117009268907638868) (lf 7046832169) (lf 7046832169)) (node (lf 57729259987013) (lf 9298276011418640646208) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 8560172045895129923620) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477613) (lf 9297870667660967264284) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 108861583835156) (lf 6510223433) (lf 6510223433)) (node (lf 130307497500845) (lf 8707863116264642429008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 51129505521691) (lf 878307490923020316) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 1116978477548699676) (lf 12416524441) (lf 12416524441)) (node (lf 14295834777) (lf 129754184122416) (lf 14295834777) (lf 14295834777)) (lf 16980549861)) (node (node (lf 864779649745649816) (lf 1035935128356700206) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401632412) (lf 9372080988917983051816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051105) (lf 8707908115977032499214) (lf 53332690051105) (lf 53332690051105)) (lf 17114710238))) (node (node (node (lf 9740205152083657146372) (lf 3359031) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 90067113590792198824411146) (lf 136352529055840) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745549) (lf 9371981927318366765128) (lf 745549) (lf 745549)) (node (lf 66527500755017) (lf 936857579513495594) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 6641602571436743295004) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 120956614574106) (lf 14430134419) (lf 14430134419)) (lf 139654017663206)) (node (node (lf 121508719763613) (lf 1144021518205829148) (lf 121508719763613) (lf 121508719763613)) (node (lf 137451571470490) (lf 774706003769131038) (lf 137451571470490) (lf 137451571470490)) (node (lf 14832853203) (lf 127556503011396) (lf 14832853203) (lf 14832853203)) (lf 16712114361)) (node (node (lf 88255274378863047984037892) (lf 1135006071473012788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862534689) (lf 8486403088396713525292) (lf 70922862534689) (lf 70922862534689)) (node (lf 8634112179769926238370) (lf 882786899415564308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889394241)))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 105562445185088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 9297996781644673400884) (lf 1859779) (lf 1859779)) (node (lf 125909316706469) (lf 8191201133424225517600) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 663567) (lf 3260741) (lf 663567) (lf 663567)) (node (lf 103365905588388) (lf 1144050657881211000) (lf 103365905588388) (lf 103365905588388)) (node (lf 1679437) (lf 13959299123) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 882808889648119868) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3825410069) (lf 3383707) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163456660) (lf 7084387479601361141788) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14295802005) (lf 96768029491236) (lf 14295802005) (lf 14295802005)) (lf 8657903697)) (node (node (lf 122606352326799) (lf 1026927928699289640) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810909) (lf 7379508369780556333096) (lf 68723570810909) (lf 68723570810909)) (node (lf 105181121531399715324264476) (lf 130856648556636) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 70926889492541))) (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 11745419399) (lf 1035937874786959432) (lf 11745419399) (lf 11745419399)) (node (lf 56630687899719) (lf 1116994970223116346) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041038983332) (lf 8781695102167609573408) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 7822284261949826400280) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747535) (lf 122055320911886) (lf 7449747535) (lf 7449747535)) (node (lf 16040943843) (lf 1062957272789778500) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957988797898440714) (lf 1143997877564981272) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 7896161312436369653788) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 14898937898) (lf 14430036119) (lf 14430036119)) (lf 8121131109)) (node (node (lf 35736342732825) (lf 1026915282369413164) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 963862685677174824) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364418591) (lf 7674584203072756809742) (lf 69825364418591) (lf 69825364418591)) (lf 1139548160517701820))) (node (node (node (lf 4764852231) (lf 3195179) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289447) (lf 1144030866671910996) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436416069) (lf 8486457146985404858440) (lf 5436416069) (lf 5436416069)) (node (lf 1071984270166999238) (lf 7674737337554715590692) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532529) (lf 6862945485923151052828) (lf 532529) (lf 532529)) (node (lf 14027423944) (lf 127553281785876) (lf 14027423944) (lf 14027423944)) (node (lf 1067481769849749676) (lf 1044949471350030416) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 33537319477269) (lf 954848892238331932) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 9298185919634883772444) (lf 1531963) (lf 1531963)) (node (lf 117661972889752) (lf 108864268189756) (lf 117661972889752) (lf 117661972889752)) (lf 16443547829)) (node (node (lf 2885984291) (lf 1144021519413788718) (lf 2885984291) (lf 2885984291)) (node (lf 4362592303) (lf 7379508371979579588652) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 720657312829931540) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841345))) (node (node (node (lf 352267) (lf 3359035) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 139651063988320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 876623) (lf 9298185950421209350228) (lf 876623) (lf 876623)) (node (lf 7047258185) (lf 7231970450385677025328) (lf 7047258185) (lf 7047258185))) (node (node (lf 2080579607) (lf 3473779) (lf 2080579607) (lf 2080579607)) (node (lf 33538930286613) (lf 7822194192156302082076) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 130852219371546) (lf 51132995625029) (lf 51132995625029)) (lf 1144045712696983726)) (node (node (lf 990895282853224602) (lf 107212987695134) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026797) (lf 9297996769550045495326) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846151899) (lf 114362497499206) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 95119098552483) (lf 864793392365174842) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288176160) (lf 9150548925446248644652) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 59930162520133) (lf 936830094944108564) (lf 59930162520133) (lf 59930162520133)) (lf 8657838145)))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 900818887963639860) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 134705812644037) (lf 8560181050895361425440) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 663585) (lf 3211591) (lf 663585) (lf 663585)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 6241755205) (lf 846758101792555028) (lf 6241755205) (lf 6241755205)) (node (lf 1049465172316979368) (lf 891820486949388356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805780631) (lf 756688309610414104) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675319459988) (lf 9150422815860589019164) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206549) (lf 114360215797796) (lf 134705007206549) (lf 134705007206549)) (lf 13577380159482652917808)) (node (node (lf 122606218043535) (lf 1116999921246863400) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714816837451367415836) (lf 9297996775047603634216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1135028616763703500) (lf 130856782774366) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 114852675792889672658288700))) (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1135017066589290568) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 9298185936127558189114) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273252903) (lf 7674638258362913259556) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1220629) (lf 3195229) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1134990677303361560) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 9530507278) (lf 5302181903) (lf 5302181903)) (node (lf 8389501029) (lf 8781587036667273412678) (lf 8389501029) (lf 8389501029))) (node (node (lf 6862900449933387776138) (lf 756690508633669660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 9150539909450900865052) (lf 8120639529) (lf 8120639529)) (node (lf 999917328870719638) (lf 1048618) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389566517)) (node (node (lf 6509830169) (lf 1135001673426501676) (lf 6509830169) (lf 6509830169)) (node (lf 139101174472877) (lf 1116985074618466344) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612319) (lf 8117414147233648443406) (lf 140202699612319) (lf 140202699612319)) (lf 70927023726687))) (node (node (node (lf 13355901063) (lf 3326251) (lf 13355901063) (lf 13355901063)) (node (lf 128105521225897) (lf 1117010364661170262) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147973) (lf 1026930672914923592) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071983720075411622) (lf 8560289139485441769508) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516339658901) (lf 3408231) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 7895963154052764991516) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 87971265249306) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1044956068419797084) (lf 1957999) (lf 1957999))) (node (node (lf 88521223397525) (lf 1026906486276390940) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 9298275991627431346204) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 127555966140476) (lf 1794139) (lf 1794139)) (lf 1040503)) (node (node (lf 124255955353763) (lf 900827139937992756) (lf 124255955353763) (lf 124255955353763)) (node (lf 4228341791) (lf 837764095133827116) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600452128) (lf 8707601874500905631764) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8658083937))) (node (node (node (lf 3154370575) (lf 3178813) (lf 3154370575) (lf 3154370575)) (node (lf 59926672416811) (lf 1135032459752079460) (lf 59926672416811) (lf 59926672416811)) (node (lf 876635) (lf 1135032458745249888) (lf 876635) (lf 876635)) (node (lf 57731139051561) (lf 8781532981377116962864) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893331) (lf 3375481) (lf 10268893331) (lf 10268893331)) (node (lf 93089501971846011145191444) (lf 9150359765465805717532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 96767761055776) (lf 64327135043605) (lf 64327135043605)) (lf 7449976881)) (node (node (lf 34636831121435) (lf 1144001176099864606) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504349) (lf 9298185920734395400222) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675162) (lf 129755660517446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 125906229436579) (lf 1026922978950807610) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557105825) (lf 1144008871808598060) (lf 106115557105825) (lf 106115557105825)) (node (lf 64328477483045) (lf 8560289130689348747284) (lf 64328477483045) (lf 64328477483045)) (lf 3260675))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 1135014320964337722) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115221553312) (lf 954858784957300782) (lf 106115221553312) (lf 106115221553312)) (node (lf 107598678076773038304280644) (lf 7674728324857902694426) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 783713206178758790) (lf 3375425) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59926672416805) (lf 1117019164512288870) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679499) (lf 9150621013826612281444) (lf 1679499) (lf 1679499)) (node (lf 108807751456828358694338600) (lf 8781587024572645507120) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14429642899) (lf 3506553) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447573) (lf 9297942725255005323292) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785989) (lf 120957017227296) (lf 121510330785989) (lf 121510330785989)) (lf 8657952817)) (node (node (lf 86440483642843358226989070) (lf 878307491728326696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738221977645) (lf 6862963506918730334248) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057741) (lf 127557308317776) (lf 68725987057741) (lf 68725987057741)) (lf 16846250171))) (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 1144019867797536832) (lf 6912598055) (lf 6912598055)) (node (lf 125908377247941) (lf 864793389479493690) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 8781587015776552484896) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (node (lf 61027123585067) (lf 6641584554839210524696) (lf 61027123585067) (lf 61027123585067)) (node (lf 15906513101) (lf 9529802766) (lf 15906513101) (lf 15906513101)) (node (lf 8255283307) (lf 8707854102468317904964) (lf 8255283307) (lf 8255283307))) (node (node (lf 828750302635278484) (lf 83572212629528) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515687) (lf 9371810766343270563868) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 11006902308) (lf 52232641372183) (lf 52232641372183)) (lf 2007251)) (node (node (lf 999887088878010510) (lf 837764098019508268) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 139101174472891) (lf 8412616109902717845544) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616360984732) (lf 130857722298476) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 139104664527069))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 116561319559252) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 1116998268757999680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777123) (lf 8781496945983028166692) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46731190542357) (lf 3211615) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703017) (lf 7895918118056491204636) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 96766955749396) (lf 6510223437) (lf 6510223437)) (node (lf 139104127639781) (lf 8191345275000580702288) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1286173) (lf 837755301926486044) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 9371909845535072895004) (lf 12953526441) (lf 12953526441)) (node (lf 14430052505) (lf 120958090969136) (lf 14430052505) (lf 14430052505)) (lf 16712114405)) (node (node (lf 106113677893785) (lf 107214061436974) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 9150620980841263448104) (lf 139100905906333) (lf 139100905906333)) (node (lf 139652943757470) (lf 8191246159524894654478) (lf 139652943757470) (lf 139652943757470)) (lf 140204511707358))) (node (node (node (lf 598041) (lf 3424565) (lf 598041) (lf 598041)) (node (lf 1044936280432255142) (lf 126453166162016) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15638012101) (lf 8486529204579442917448) (lf 15638012101) (lf 15638012101)) (node (lf 8121032807) (lf 936852081955274794) (lf 8121032807) (lf 8121032807))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105564995961000) (lf 9297915703657241051164) (lf 105564995961000) (lf 105564995961000)) (node (lf 14698586323) (lf 107762474844186) (lf 14698586323) (lf 14698586323)) (node (lf 8523735087) (lf 1062977063999078504) (lf 8523735087) (lf 8523735087))) (node (node (lf 121508719730843) (lf 1134992877333479452) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 9150341752166807830558) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107586587) (lf 114362363281476) (lf 6107586587) (lf 6107586587)) (lf 13872528070710259515448)) (node (node (lf 55528894341157) (lf 1026919680415924276) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862583841) (lf 9371810775139363586092) (lf 70922862583841) (lf 70922862583841)) (node (lf 15772475619) (lf 7305757411287486660628) (lf 15772475619) (lf 15772475619)) (lf 70926889590849)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 900827140743299136) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 7084387492795500675124) (lf 1614019) (lf 1614019)) (node (lf 128108474425509) (lf 8191093047033168429088) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 783713206178758790) (lf 3178821) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304007577765) (lf 1135043454868357240) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794187) (lf 9530433550) (lf 1794187) (lf 1794187)) (node (lf 136904835915977) (lf 8560172059089269456956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 810733701276532764) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 130852622024736) (lf 16443482325) (lf 16443482325)) (lf 8657936465)) (node (node (lf 122606352326811) (lf 92368305651752) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311917) (lf 9371720700947792756776) (lf 68723839311917) (lf 68723839311917)) (node (lf 105180088500219139439820828) (lf 122060555403356) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 70926889607261))) (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 109964249792584) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 9298059835337991585850) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8707908163813707907236) (lf 990879887542419488) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 9371720692151699734552) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815684) (lf 108861181181966) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040960235) (lf 8707908145663846449220) (lf 16040960235) (lf 16040960235))) (node (node (lf 85231410240267290920763402) (lf 1116999920173121560) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 9150485866255372320796) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 13288128554) (lf 14430134471) (lf 14430134471)) (lf 137455329886418)) (node (node (lf 53328528793629) (lf 900827139401121836) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399599773) (lf 954855486422417448) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690001951) (lf 5903651735997144842254) (lf 53332690001951) (lf 53332690001951)) (lf 1139548161054703836))) (node (node (node (lf 581639) (lf 3326245) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 1135023663659057236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4899528773) (lf 9372062987713613070400) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 8707745998485074772004) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 401453) (lf 9371657643955939688476) (lf 401453) (lf 401453)) (node (lf 663625) (lf 114359142055956) (lf 663625) (lf 663625)) (node (lf 139104127393965) (lf 8781650092559614853200) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 33537051025429) (lf 900805692213133323) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622825) (lf 1134992876326617116) (lf 16711622825) (lf 16711622825)) (node (lf 16711852185) (lf 130853695766576) (lf 16711852185) (lf 16711852185)) (lf 16980549845)) (node (node (lf 105563922088092) (lf 1116988374428614702) (lf 105563922088092) (lf 105563922088092)) (node (lf 9298010295745849426076) (lf 783720899605282860) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329681) (lf 6936669407425293664276) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841401))) (node (node (node (lf 1138699) (lf 3408183) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 138547794247776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876621) (lf 9298276015816687157320) (lf 876621) (lf 876621)) (node (lf 66527500754985) (lf 1071971067906097194) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 6862963500321660567580) (lf 417811) (lf 417811)) (node (lf 14698569875) (lf 122056126218266) (lf 14698569875) (lf 14698569875)) (lf 131407344877742)) (node (node (lf 121508719730837) (lf 756691608145297438) (lf 121508719730837) (lf 121508719730837)) (node (lf 16778748058) (lf 9150359766565317345310) (lf 16778748058) (lf 16778748058)) (node (lf 16846135515) (lf 129755526299716) (lf 16846135515) (lf 16846135515)) (lf 16712016057)) (node (node (lf 88255274414891845003001860) (lf 1135014320561684532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96716463925156082222497824) (lf 954857685445673004) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 891794098670321684) (lf 1876069) (lf 1876069)) (lf 8658034785)))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 107215269396544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 134706081112293) (lf 8560172043696106668064) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5436088335) (lf 3293509) (lf 5436088335) (lf 5436088335)) (node (lf 129754184655012) (lf 1144052856904466556) (lf 129754184655012) (lf 129754184655012)) (node (lf 5436448837) (lf 13959618640) (lf 5436448837) (lf 5436448837)) (node (lf 136904835899561) (lf 7674737355146901635140) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10330428900450345598996) (lf 3473791) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098981675520925860) (lf 7379535384781250838556) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416725) (lf 103365099356196) (lf 16443416725) (lf 16443416725)) (lf 8657903665)) (node (node (lf 87421577519247) (lf 1035920282600914984) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 7379535391378320605224) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766869) (lf 14764998748) (lf 139103053766869) (lf 139103053766869)) (lf 70926889361469))) (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 1035937878545055816) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 1135009369001033786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1044923083070963744) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3408215) (lf 14161207443) (lf 14161207443)) (node (lf 96768768655502) (lf 864774697781821464) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436465167) (lf 127552879132686) (lf 5436465167) (lf 5436465167)) (node (lf 16846282987) (lf 8191291226307494019142) (lf 16846282987) (lf 16846282987))) (node (node (lf 102815008792731) (lf 1144021517937393688) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 954848889352650780) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 15570108458) (lf 122609976631495) (lf 122609976631495)) (lf 8121131093)) (node (node (lf 53328528777241) (lf 1026927928967725100) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138589) (lf 9150548923247225389096) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664186958) (lf 8560027918612425900046) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9335178535360133824700))) (node (node (node (lf 10134610055) (lf 3244331) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 117657073090646) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047028805) (lf 9150539933640156676168) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999206) (lf 8117504231320823922724) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 83418980840616371656237060) (lf 3391845) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524526761) (lf 7084306414808068325404) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027423944) (lf 129752305074196) (lf 14027423944) (lf 14027423944)) (node (lf 1135037413930401964) (lf 8781713142954398154832) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51129505521685) (lf 963856091493089308) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638710399019) (lf 9371972895929856196636) (lf 34638710399019) (lf 34638710399019)) (node (lf 136353804877976) (lf 114361826410556) (lf 136353804877976) (lf 136353804877976)) (lf 16443416757)) (node (node (lf 2886000675) (lf 864790093830291508) (lf 2886000675) (lf 2886000675)) (node (lf 4362592287) (lf 9297969755648862617644) (lf 4362592287) (lf 4362592287)) (node (lf 53332555735073) (lf 7231862348601457147924) (lf 53332555735073) (lf 53332555735073)) (lf 8658083961))) (node (node (node (lf 1171595) (lf 3391803) (lf 1171595) (lf 1171595)) (node (lf 1417261) (lf 1035953271707844708) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 9298185951520720978006) (lf 647179) (lf 647179)) (node (lf 7047258153) (lf 7674728336952530599984) (lf 7047258153) (lf 7047258153))) (node (node (lf 5838675991) (lf 3506547) (lf 5838675991) (lf 5838675991)) (node (lf 33538661720085) (lf 7895981168451274506268) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995624981) (lf 10335813658) (lf 51132995624981) (lf 51132995624981)) (lf 7449976937)) (node (node (lf 990895282651873428) (lf 1026907585788018718) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738222026781) (lf 9298059819944828796958) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 120959567364166) (lf 14967070875) (lf 14967070875)) (lf 8523833403)) (node (node (lf 99517145063587) (lf 900822189384204346) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268019740704) (lf 9298122878036193493036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 55531981545509) (lf 8560280123490093989908) (lf 55531981545509) (lf 55531981545509)) (lf 3162371)))) (node (node (node (node (lf 1138823) (lf 3490067) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 1116998270033264704) (lf 3154452519) (lf 3154452519)) (node (lf 97926090784102505085681668) (lf 8486403092794760036404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644005) (lf 891800695740088352) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 663601) (lf 3227975) (lf 663601) (lf 663601)) (node (lf 61026184060971) (lf 7379400274593406222360) (lf 61026184060971) (lf 61026184060971)) (node (lf 7315497029) (lf 81373390077966) (lf 7315497029) (lf 7315497029)) (node (lf 1117020816129196200) (lf 8560226106682844512324) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 101715631349909) (lf 810731505138958360) (lf 101715631349909) (lf 101715631349909)) (node (lf 516153) (lf 9297996768450533867548) (lf 516153) (lf 516153)) (node (lf 134704470204565) (lf 122056797306916) (lf 134704470204565) (lf 134704470204565)) (lf 1007699)) (node (node (lf 720663361889681550) (lf 1134999474403246120) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 95509714830349899516968988) (lf 7379562412976084877352) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 995415378645057692) (lf 14899216478) (lf 995415378645057692) (lf 995415378645057692)) (lf 114852565098911132447113276))) (node (node (node (lf 4630683653) (lf 3408159) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 1135017070347386952) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789314) (lf 9298194943326812946490) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61029808365639) (lf 8707655926492527198244) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 29138736029715) (lf 3244381) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719405) (lf 1143997876692320280) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 84672327663636) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 936857582734803014) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043492070650799079562) (lf 774704907143184412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 9298113862040845713436) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 103365904662576) (lf 14430150857) (lf 14430150857)) (lf 7852564565)) (node (node (lf 53330676293657) (lf 1135014320024813612) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 1134999473396383784) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 8560172033800502018062) (lf 140202699579551) (lf 140202699579551)) (lf 69827243663455))) (node (node (node (lf 13356032135) (lf 3408175) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173604) (lf 1135024763170685014) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399367) (lf 1035937872303882312) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1044925282094219300) (lf 1908841) (lf 1908841))) (node (node (lf 117108525703317) (lf 3309929) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544936) (lf 756690505747988508) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839151123) (lf 90170288537626) (lf 5839151123) (lf 5839151123)) (node (lf 7449960551) (lf 8781713149551467921500) (lf 7449960551) (lf 7449960551))) (node (node (lf 103914654638235) (lf 1026927927893983260) (lf 103914654638235) (lf 103914654638235)) (node (lf 67623924883483) (lf 9372062967922403770396) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376104027) (lf 129754989428796) (lf 6376104027) (lf 6376104027)) (lf 974951)) (node (node (lf 1351717) (lf 963869285632622644) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 9150422824656682041388) (lf 8523341883) (lf 8523341883)) (node (lf 12987084341976450596896) (lf 738671711339446292) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658083905))) (node (node (node (lf 5301854223) (lf 3244349) (lf 5301854223) (lf 5301854223)) (node (lf 33538124898341) (lf 1135032463510175844) (lf 33538124898341) (lf 33538124898341)) (node (lf 99740291233317385855844362) (lf 1144039658134208608) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8121032777) (lf 882802292578353200) (lf 8121032777) (lf 8121032777))) (node (node (lf 10671562903) (lf 3408249) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 9297933718055750565916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 103364830920736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8657952873)) (node (node (lf 52229017165851) (lf 774711497837576203) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 9298194927933650157598) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 130855172161606) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 99517413531813) (lf 1026927929907249210) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 9298185928430976794668) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 999880489727410196) (lf 57731139018789) (lf 57731139018789)) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p29289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec53549219eb6374248fc48f090e01e40b98171078a167248ec2431e7522d62f2862a905f240c417486380d624b23c7c24314d61d5c3f487dd1ec22a3c549833f07721de418c85110f65090e0de824307ce27843c7877106961fd44eb478f8e8a1fa44f645f18e8e277c193877087cf1d2c1a28770848700a41788017037a22d43b88747042e1d243a2873111a6247c1f382430fd2293a121c1bd11a6247c45a87710e621d1c3a2874900520bc400b821707ce090c243802b08621c8c2f887e914f917c6243848f0b3a148c0f289db0be2154451e87d31eca29022f8c1e506660bc4013801701da17c43f489308be30bac3b080f701920c0c6ec88630b96202c51843e7890e123c2ce802b002e10c419982f105d61d840138a4514c629bc26e81e513b628b42a880ed124e03241818dd91bb6375c431878f0be223c2121c02b090e005c218833305e20bac3b08027123a24845228a6314de07941c582ff10ca201441689db145a15440768f4f01ee03246ed811707ce090a490c91d0056121c00b843106661fb44918a7d03ca24847a78551147a276e33e84191c99248617580f7019206fc1818a2b022d2476243848f0b3a00ac00b843105e2009c5088a151432288c0f285831c961064506855101da3d3c0648dd8916b234c19982f1123e1d8429181bd091e01e403b8027002e0ca41a5835113b6152c076891d142228544908743019203dc52f89f51bfa289c6f187790f9616a42e18ef7033e22d40d5880b1056045a6f1ca110e862854247848700f2167451185831bee37446f1835d048537f63b08523091e1eec2d683df0b82090c6fe4a5f80f20dbc3bf878514461f4c513491d80ca2472478c80b11e21c82518c8b51ded28ae4c2882c93bf179432c49db86a23d4446949a3911226164888864924b1e143e5424386660bac12582431e0a0c0a48fc1bd123e26143b848db922a236a491ca4f0fda284248fc8d30e96248c4ef85450a92276c035891e924700a43a580170e8e085c3a4874511a606f42478487004e28ac2a285490b3a03b47b5892313462492491c92303ca24ac0358a309247297c49589311246160c33e8e5a94bf03246ec85831eed28ae3a28a5f0fd2295a4d1c06b1455261646980651309267e3ef8a72930b0d441a58921123b1fd449348d3837a266c4c787f50fd226144cf876b869617763a28770837b197c7ae899b0ed6268c7bc891d090e13644c78f490fea1fa40de84d1057a26144cf87790f961f242d486dd1a0a0ff43d987b10afe1aec2ee871b11a623b647788ec9ef315244c787f50fd226144cf8f738ef23d9679687ca9347268c3ee898e9ebb3d747b28f6995261f745354f678fea1f745134f659eca15447b387dd1ed13d9e0348a409ecb019449a87dd124d3d767af8f491ef63dcc7b38f570922123c0158029004e1dbc3b5868f0d2a152c2a285ed09e23da43f48f7908063d7417183bd1ec93d76247807900ee3d742e1819f06561cbc3e282ba9ef312442478487004e007c1fe8f7905b21b547be81c30b86043c7b74f7d891e121c2cf87b51ec93de62488029003e1bbc11d87cd1ef20cb27bdcf731ea13de6013801f0a66064c0874f7780d628f27bac7790e5d3dce7b38f730aa2151c5358f2d0fd21f2c3bc8a8e9ee73d9c7a285491e5a1f2c3bc8f690fd201a451e4a6794ae299c21a8a2c9e5b123c03c8077005600a400f80170b863cb40e2819e9ee31d5418d4f5180ca3d427b7c7cd1edb0ac41964f6b924e01ac5164f679ec23d9c3fa8f6980d201945168551124d3d9e0348065141a15444904f6580ca24c27b1c7790f5e0a443d94f61943e1fd45354f5f890e3d627aec07900ee009c00f87cd034a0ac4087832c9eb733040a68cd09eb311a426b4831901220c27abc06512593d563c2872e9ea711542288d649e731d7c2f08f389ea301a44914f4f924e24c43f689209e9b34546948f4b850235321b1c2ed06c53d2603b8f319e623d1e04a80931a893d164cd806914713d0e6528f41812a347279fc91511693cf63bc87c89e7701a44cd4f39886a191279bc12102d6074a781c1d90475328e44a882791d2209a443c571027d1ee60c5832c8f6b1ee439187b486db1dfc1b643f79946027465843d587aa0fdc1928f03110d18d611985e90cad18be31787250c693cd63a9862a9e670d3413348df8a621102400c80111bd3cc6658809f1951238e471889391f6224a430c347080114ae3b0852a855b0ab41928861120621c2221c41108853cbe5498a6b0fc2287a134c347069a0742131c263064e09a2796c0ff01fa170c24780329e5701dc0454f29846e3c9e2f2865684df01d41374f259212214a791c40b093e17e401d84209e4323a44604f1f8816180c2104f1d8816127c301804108413c6e3a6872e90b7200442d4f198d5e124a78bc041081610840f88f15912e2136466884c9e2715cc3974f118d5e1b5242ac90b10a93c3e40b88449df33be442a4f0d8aee124a785c5290e4222dc784c91111e53c1e422889b9212226a407c8471216203a782c32510c63c0e48a886c9e03129c26b4eff851e1b5240bc909102d3bf648488329df720d477cc90b1031212647d88489def13742944ef5845e0cb2779c1f9041200ca778c6eb1ddf08dc32e4eed8cc219dc5e34eeb84ba095419646438bc2190a3b2c75b0ec9) (ReplayFast.packedGroup 6 0x1afc72241bd8e9e06f42cd87b30f6a1de44058865920e3da2405c0df0922121c1a7854b0ee21a5c26986d5100b06fc14a82dd0f1f3d9c4cf8a14837f09647a441bd8e9e01e41b680df092200ac01481bd037e1de43d9850105fa28044f4896306fa0f5e535848709b213446ab42fd869e1dc434886970bda1cba0dfc0df004e005c0df8f2f069e152c2a785410ee2039c34882fd0fba1f7c50a41bf81be00ac00f8347037e3da42a5854f0a821dc4220869105fa1f744fc89e112b2249c533837d018a379a17ec01f0056110450489f112d62984520893515160df406284351bcd06fe013801701ce153c7b441bd8e9e06f40df87b2837b14040de81bf8ef2241a0dec74f04821ec448380df068e124424387c908020b6c16e86ef0daa179439740df81be1fbc402878f05fa037c4c781bf07ae0d247b98547080628b41b883bd07721a144d881bd13c106fe0df80de900b037c4058805037d202e243880b07fa13647a4486389aa3d22405c2fd038e037c40587ef12b1202e17e878f01be202c7b9890690170d7417e81c5038e1e3c0908851091e121c2a185470b3e135440588631e91202e03c898f131a26044b7880b1305218e3c7848705fa071c24785430b3e1ed42a384d510c60484428811d024a037c3b18681120a1b2c3508d9110ca3352483c7ef07ad24163da8491090e00a400b82e304221b543a687b30e5218c419682370d3d24060ad8cec8f1f1e3c06f4863890e00ac00b85430a8e10aa0d0c86303410c06175830091a71de43e3486d8fe2252a435c0951965219603c807702a2328404a8cea90c701e449880790292055c676485187720cfc418c751063120b64778850905701e43c2836e901703342c2812b1ba12026445880792062402402c7ef01bd1fb629685c28f1f1f8c3f78a6e87df1d343d943d78fae29ca1d9c831120d0bf617e80de86bb01e41b442fd8fde249c032898e858b2144477890484870cfc18c42418fde06fe3f88a14837b0cf43ad82eb0e7207840d9c76905fe06be4c288fe81bf01e40148017037a234c121878f13d20bac19980df0afe06bc12081b314d606fc288859b0a1a05c454783710e7a1fb450f83bb074a26e41088a0103c21dd417f8867100e244c3cf86bb0d8618bc53c41bf94d624b44f4848f090e01e40148027002e292c076859d019205c41df83c7143e26e410881bf03c2374a0d9c8d304861e3c4f480df035e0904247848700f206cc16281710a221672162c0df0366090c3c789e9151e234c0d78241037a123c2438029002e0b144dc821103c229ac2ce87ed0a86153450f8a390d063cb470885d31cb90b160d783bb0486247c0d9c8d304861e3c4f480df035e090419982eb00f201dc2cd8a6b14961d0c17e8371077e0ecc1e38a1f140226e41e981e1058a0bfc432880511120fbc0d989da85fb090c06f81af11a61e3c4f4824100f205c41b6812314020bf41b98403143d0bf61218079035e234c3c789e901be09040b880bd0b36292c3a1857f06660bac180886b101222cc27f84dd14622972120c33305d601e40d5816d14d63d5c0e081c712f2287c3f683d705a22a3c2cd836d149628043a1837307de2224402886505fe077c0f081e5137229e4365829a835f037c46982430f1e27a419981bd091e121c4b18863035e06ac2cf85a313da24b40628241123a2194402882d022e03dc035892314b909064f480c506660bac03c836d14020df46f48c9d1bc2373c341835d147214fc52e80f7022e20ac416880b100a21b4432832504820bf24f6c0df090e123c2cf8243144d218e0138017036f144407741af8486258c03c807710c629ac0db81af125a276e4bc89d781fe067a431c24312c6037c3c789e9037a3304015801f019a0314525892d0a1a150c2a684411472340c685844d1a01037e121807913b6037c0b98963034229ac43189319a0e24860a88cdc90c701e42ec89ec834301e449840df9242090c46989d71472037c46982430f1e276c490886313d2123c03c8077004e005c4b180e70a86046c5358a5d1ec23dcc51185c115260db40d085ad140225e41be81af1c29288e52e8a6b13d2123c03c80770052005c1de89b9042207847b985c1152606842d68979035e383a431ca8f0fd229aa06fc0df10c5275e49088d3048615347ab492193b6234c121878f13d20ccc03c8027002e292c51e8a23151e24840778175077e3d82490c07902e6258c06689d71241288e4f48a4b0e860bac03c8027002e288c0b98175017a03b41b88547060229ac52e886b0b06137440488b309fd28f61218f449447292c4f48027002e258c07780cd0b1624824edc2431446276c518c5471e89276e51182431ec229ac0e381c512c6276c2c28a4b144f15347a24a2384863d5c46949238a7e28e248ec37106660bac17e830103c21cf44dc8a8f077a074a3c7c24300f224744b189230f1e05dc1e283b7123f2a3c50f87ed14d51e3e4918243123a258c3c7848f090e247c0b6859d0ea20c6419f8f6094230cfc201492391a6090c48e892312c527d63a887b2924703747ab491d828e1e3c24784870b3e090c3c78a4b123a248a4f6c14919d9248603c8920923b090c3c78a4b13ae090c48e8a3911a60194496854713b607147b049db94ba29ac24789790b8616bc6c749239246275e2c28a6a92633d6c65f49239a0e)) (q (ReplayFast.packedGroup 6 0x2296454847e90e3229c23f486f915a11fa40fc8a508fd0c964388324903b21bc19240ad903e02b23fec81d0159004e3fe80128ff31fe400948039006004a3ffc7ff00251fee3fd80128fef1fdc00941bb869e06ea4b7c40f12dd17c634485f0910f01e4443414180f2050209ec0790279050e03c8142828b01e40a24f2388ae3c8a223c411088d10fe208843e811f01dc047413f80f204fa278c41309e110ae207842a888b10442224441882211022f6c4150bd910a620784288863103c218442f881e10ba216c40f0859022603b80889303103c79d48e9881e2602465c8e911953d3e329823a9e8b0cb408f830b01cd3cee02384a90a3218a42184e678ade399a4e0c4a91381021e03b818d110e073c01080b507fe021c797c2af06593c26306861d0e5d3c16254840f0a1a10c2762c2b30ddd3a560218214902b221440a4e918e9a1ec2746c40f09521434023842a936311a42ac4477864a1c84784886e856b11dc23989b08437096c19642138436006c109408b80ee016415a808a9cdb065c1964e678ada1cba51eca3d097212ec7674e5d9dde1a6a545ca8b1a09223642d883a90e70c944468872906b242c41a4e5b805a03b272cc7111b19395620784a308552a3e03b857703362a3a726ccff19ca05346ac4e4b8406098a722c4130925389620780470859385674687931d29384613e8d2a934701e44d14e0f942e28a43ec8a209183230447488949bfb15ac2cf49b9894a26e26f4c34703a52a3e547813e9bcf363c0a98cee979b1e0c3e54bc988d2136a52fcbc9177e1f645e6485394be214a6f1c48309b1378607681769bb7376c0a5815919d9376e683815319b9376639486b70cb21bd26ebc5d90b21374e13d8d389ba30bc40764833906603444848820937315ac4dc4dcf839e072c1a4840091e723cc3904c9d9c160d647384a9380460852547c0210111210e46a88429517052c6754a6b86b234c2411c90b1045299e08881d0904b23ec41248d1900e2342531c83314bf242444748b9920622e252ec56b0b45294e24986b70d6a1cba046c077011926c64d8835910b220e40994a4b842e2906185832c947b28c475e84bf1d6d28c625a84b31d89289e0b5859e9447129426a4a1f805e124a50ac77f06d528462498a0d882a1cba504c3590735280609281d093e3172c2c849ed894a13624f4c51b01d127863c2836a936311dc23a89b093b73c9447049cf89e6164a440c8e911012706286859e937314442cf48bd921622f24d8c35904e126ae2b585c4934f01e40588886934702c42bb813e933f05b40e9483991d220e24c7c1210a2a03a24c6c28d05bd260e0ca85c293030114254851b085525e60c8832c91cb088432148cd919a23924b7c047085d25ae24685c2929703744a1c343063124fe09081d2926b01e403b8931865206a2457c8af08fd204647d8810925b3d24493c48709b1248e4918947070624fa491c385072e269a48fc93900fa250a1b2c2ed02560d9248ec2ed06c9245603c80770652067a489c9a307e1241e1a78770920b15940c281309123242c44848679206219a43ac91510e9218e11786588f1f009c00b812101d109864b187d712d506f6305872e83670d3c2ee41a183421e3c00f80df034209041a787450ee21a643488443005612440dd8487002e10b47af80771e7a1bbc11582b704b20b5c36a81bd036626c43fa89aa837b28343fa8a2c83673d4c6b38d89089e39541408e6c8343037c1a381b30e9a06ec0de83bf04c221943a683b9077e0d1c24880770056009c00f80170ef21f2c79e880b0dde08bc34685e513be237c298845b1ee618ac13380e70f5a0ff40d0480b84560b6c15b426192b21fbc4b141bb8d2e1dc20d9c0df037a09847af865f090e12441de86d5002e0ee40148219074e0dc40dd880b036629ac4f48a7903ce1afc2688e5883671fbc4fc89e114c60bb439c81b2901726e43f789b08377037c0de8261090e1a642698f49090e098434c84d30d2212441de86d5002e0ee40148219077e0ff416d86ef1e7a202c0dd89b114c61afc0f38d2283771f744b58a41099606ec6824261890e12441de86d5002e0ee40148219077e0d1c431826107fa13642ee89050fde26c453186bf0ce63682482ca6b1372258c53c81bb09a21afc7124863892208ac11786ef1e7a241c2ee8f68901727843ee89f0900b14c42e143d78a021cba0d9c1e70eb60cdc0d942fd890e218a0dfc12101cd06f606f81bd06821d4418b820703fe0c64248848f090e1b543da85110b3e05ac0df8a11048106fe24383e70d32134c0df41bd81be1244247802b0052009c0de83d7069e1d143b886990d2e0bf424384d3100a202a17ec7450ef20bf4278852d0f95202e00b8487005610ac03c836d092200a436a82190f6224143bc87dd13822a045208a0913e2294c1bd86bf08323a421ebc07906da037c2438241068e0f5c5358a0113d2100416e82db1372273c26c837b04d6134473343d781be09041a381bd0052005c489840105ba08641eb424184823d821ebc1bd00f20db44058913140227a44dc837b07ad244e3a680df0922123c24389070fe21fbc3bc8a150f66167c1a387c90802100c16d81c70dde156c2ab822f0d1a10ec4ef480b920a1fbc24384910daa28044f48a79101626e2482c48709221b544fc89e114c626c4405c1e706f6) (ReplayFast.packedGroup 6 0x1702137c1d7044e09ba416c82d10d142560ca81d0a127066c2e1408782c2021a848cd610e0a358a847c56b0b85423624686d4a11705842b8859e9ebb12342cf451f8a3e3d72844c5710285421e092811d0659421623f8f210b19420e0ae818f14613fb636d86d50ef63fb2840c25920ff0a3c174507782c241da83ec6191e2141ee0ca8088a0f30a740465077831e073a283c6b30d621464283872ea0eb02942b18f7c91cf213c4734dd191661a9482548478ffa20723fcc8470ff207bc0508dd0a0e7189c7825071942a0512837c627051e10c47d986d4a0db07540f642df9402016416f506b8ac621c27dac0a51f6941a60ca8902a0cf06542e242df92060acc4bc83ff04ae0b7a529c41114a5214e02088531e3d41962bb81a69e3f127c78f50639032224420f5021a042124a830c6af0de1268e0cd89a2a08b1d54822505f815e0cb282ecfb90269416e28a84670855410603986a9115e20f442e9040a0b33c540f650578066036c10c42ad87b60ab27efc4bb1fbd41567d58420833b0674044505391221082820d041026141462ba85732069413e020860308494136354881ea097227c45250498a6a1102823c3e70aad41161068316a0871aa4438502f8a2a40ba81ec49d207a107a820c00d04dd40fe24e84fb11ae40f646090249043214c21041e18fee2034410806d03c2033a47ac46311e940ee208846311bd40560529014a0731e143e448d7807e235a77cc2a91df140de2bd85792069407e0cd85770112124c010901f028940d630886230e5d40ce790847ea0631434817c45b085528463d08fef142140b63a6862ca05712fc40f4f2f9e5e3caa814c5091fdd409e0ce832ca04b17347d7502382ca02c40a150218286407e3c3836aa03b15ac2ce501b885610b43068fb0a0330cb43b786a0a02f07f4019501582fe159409850138d5609ba808c05700b20cb27ffc4ab1ffd28f602384830af615e42928430916712ec51e44ff8ace15a427f88b31151403e022900d89561454215500b8046085a08dc12302360cb2804c043062d401e2088f1891f3059447c500580be0cb2801c52d09e1147625687a70a3a1692800c6af1e1b01e47864fff8c4e3bfa7fec22b05713fee2e5858c9ff3216c3ff4ff78c961a727fac64f08893fce073875701d13fc628880ea9fdf1acc7f6c6b10e5d3fae07380e90eae0c5a7f4c75506393f9e14e8fe58c6e1bba7f1c78d0b193d9e35581d51ecd3f86733872f0d66124a7e8c0770d5e186c7e84fdf8d5621c27eec871118d3f6e20784ab09253e9625d8fa49fb3277c3774fd78a5e13c274ac4ab1d293f5629780b309e13f4e01682149d2b189c71240f19d2a0c62075c0f1003203aa7e8c9051f8d3f3e09281d29f9b1e843974fcb8af21cba7e4c9030566022c0c889791dd60ffc1734fc7895a1b44722c7a70f42399c722872e9ed306347b44fc5895a185c3058e670b46167c3d083d69dff1abc77f498f808a263a414c85b1051235e24e88d69f8713ec0684fc18bfe108246bc4fb083d229e0238627086106f630b81bc8c13182446b88a69f7f022402b832c9f7b14542184fbb8f1a164a7cec4ab1f393ee641c847e9f6f095c1744fb58aca22bc41e81309f671acc3588fb18a06144c3974faf8abe163a7d6c53b021d3e962ff844d1f493eae44d888e9f5314d40874fa78bfe115c2104fa5884218ec447889b08713e8e10a8fa183b20aea7cfc61b0da93e7631386d49f371d3c3d94f99913620327cbc4ab0c321b527c3cf871f2b02940a881309f270cb47c8c105021200ca7c7c0a502613e360a18f8b942a168a77cc0831df209ba7c4c7530a413e1e53184f69f0b0754137443f8c9610fa7c1c88f0ac6207a7c0c54308813dfe298843e9efb1aa4401c1d5100622ba7bdc55f1ef309bc7bbc85d115d3dce2318442920b076c4824f6b918a23727b4c15d14613d9e154826e9ecb157c4574f6183b200ca7afc56302653d76285872e9eb70114218462982ba23e2292c6150c521cba27bc4fb0849138e27b8525014e138a7abc7471ea71a242f2862c9e8b010c7a24f4b9dfa158c7a581309ea33bf42b181351e97003c40f4f3b8ac63bde0528134947b18ec21c4a31816204fa500c2b31e55244677582e6921f064c196490b88ba23a2484c119023e0cb2482c60f0c8e17b2481c2b3011923ee02d808e91f302c407448f78c9a08ea47ac64b088523ce02d808891df0cb4472c3ff14012366039890491ab1d7c47247c384f23d2a136c07504d909ce03a82728c871d7c32146458ebe191220fc40b083d09d603a827484e301d413844238816108a212c40b08491076205841c8843102c210436185da0d82294c7610a511d9e3b08ef68eb71d6c3b347698eb61da23aec75d0f8504be039812e826b01cc09a413380e604ca21cc40d087104c6039813085ff0bac17f430385d60c0a041c071010510de2068436910b28f42588a30864b240c1924803910a200a441c88511052176442885c909f2214427483d910a20f2438c90b10e11fe648587f8908f242c42340ad91aa02b2459c8d51165235e47788d8918b244447947fd92221ff2458c911121d22b648888d690ef244443b47fb91f61fea44fc8fb113d207e484881e8fef24243fb48ab92122312390c8f90e4122a647b8720914f23d439044e39162138a23fc8ab08fd))) (q (q (ReplayFast.packedGroup 6 0x6e44458889105e22c46b183c3075229f44fe835f025625dc39d8a490eae06d419d8a79068a153c2a0831b1256296c05e833901ed06d60d581b5122a45a20dcc2bd03720fd2037c07919ed014603c8cf7057a0cc41f888891162222c403886705d634f48b689b5123601bc03b8d63197a326c693829100a236a417d895d075e0f1c4fe8a7d06be1cf43ce83010942158c052803d1efa12dc4938d8c85f7051c17d8301221203340628a791492153c49542fb85e2005c01387390e860bec53c8a4919b645be2a780e681ef03dc08b516d9a7a09dc24884870daa45b46938da90052005c13b8219042a01e413e82831aa2358c67b8251061a336c3608a7d078a25740a881491b2e34448438478a2db0a046d4516b86de0f3a8b4c1011255459e42687fea2cb27f44158a80a2c70cfc6d7c751062d05c606e8170835b01e403b829705360b641d183bb139227f44ae916312ee01f40d6812b1b5d458e03c8077033e03fc032892aa2c30a0468649d780f201dc4eb515f812a32aa8aec73922113d8e3a28f62a0eb00f483a426d9e4a3bf4138826d08fa003409a433b8e660cea4f4c017004e27a2029c3410eaa081c18d405180a2014c192515b868a0c628acc3450e960c5a8abc491090e0a3c36b486d90da258a537c491090e0d040ff829b062e1d543a886d0948b2554537858b1489202603c8171101205da527c7ad0dad202606e848f090e0d0c0b6831910121d5c2ce495592aa16142c48a4e92ab25542c18966a2ab224c45249718b5a16c44b85153869610028a8c45f09b53bee0c288d91df6437a8a7c3bb080945363d5872ea2970c1412d8210a29314d4329832ca247158c1ac9137001a448a8a3c0b1204111ee1f4847aa15f1aac857514582f602328a1c05b11e611040bd85230b7145061a18314a20f14c488350d38932434a7a8c07306b21aac7a8513f8566428a549c015152544f62f286549f333e64036499f8222072223dc797073511e61fe899e801f11e4007847b226e0d6489dc83b2273216c139513786b2054c09a5135816a062c09f5133861a0842898c6250c261cba846c4832119191611085e10c8944be1de87b4a25b19442214a1f80f215ec1b38a1e9c4b128c712512b8d5e12b484d9129979a124a893c2150426076c187c30f0e5d449603986a905060d6423f886f1072216c09a800d21753c7e0208f1f112e216c4668603093e075414086a91e2e42ec36282f106aa1e341e751239dfa3c94099826d20f305ec83c4f6b8076115485f4db788ce14346db46439ed6190a86cc52321b144860278438a23f399c2ce511d883e23042c6511ba10e074288cc7250a41445e30d86d2a22b06344795113817213c2888c45f09a9443e0ca88f2a21b104422d88dea2170fe47db42ad855a09ca1f9c33507e51d9e07d8766a2130cdc3ad4ff580be3fd2802c05d2009402607580b10e960d1480480e8a20f15ac2e04e5b805a006c0764c178086396c10c4b21849e0b143b44ab18cf21da254ec1a30652100a063cb21153a031c0628c16953b2ac454e4ab58822124a558cab1019a2ad2882c05b0881078e0f181e5073d287e50f8142a017005480550e78692100a0d7c1af0605373625484309b830dac0a14dbf805a085a6dcc4bd086d2c8654e8b0b01922c826dbc4a9085136ce3d687ab0c552f4e5e98db31b6e17e46dc4bd397a617fc3018dcc97a737042fd8dbe975714941c6c04708610e261c683910702303a1bec38906ee2bb41b98af086ef0e241bb837d17a52ea68738bab0cce2ea2881c28f213d440624f84971b1143fe670828319e50e265778bd107122f6287ecd3f050634a287dc27f1a712f8687d8be517ae0dcc5f050fba1f62f641bf8bd2a1f70de41c58bd0a1df03fc0d4410181c643ba07ec10101fa00ca74bc4591d2d43e642681e8a1ef359c04c8caca1eb108478acf1503e543ce3058e66a1e3041c01950ef8eae0c6a876cd210c063682875cd87092e35b2874c50f1ccd437e02a84bd01053a5e22b84531d2d317662e867717490e561ca837d185d437686f90dca1cf1a043358c6a978f19a433f8683178d439602180e6a1c702bc07350e18d16277a82fc04320be03a286fc67f0d0619d45e250dda1ba19dc3408c68a1bb2eac3398ba6a1b714f421d855aa1b305ec2e150d79122235a86ac5630b21434e2af84b310e1410e03a90428b4f015421c45a18b42120c2d3501f8336407c0128088a1a328540a150cf8f7a16ea866c34d04c9432e1fe82e4886f015421b50c98aee063c2e14f959e7603541bf859291871e6c2c942b58ac63e52040c8c10b2501fe040807f0569220e44188c2a18f0d64457885d04e1431608f83ff03a5430e20f88c10b1d43060c68088a17f125c20f50bd860e039a85dc6a904e542e60278436a16f15947c746db8e6a1d92369c6d3090a1b6a85ac2370cad42ce2bb8140846300cc118832c8ef71dec3be8492a01b011422d900ca16300540118218a15f0a7c13850ad8abe126443750ab881e12a424950a98e721da2853c77712391cee39d858b0f39429676580951b95428e02d8f2aa14303ec2d7852a90131d444a543f38192045a19dc7e706761d6c40483f2a13f1abc36b509d8ef21f2a4f8c55f13e1426e2b58492a0e7011c8394dd1881a374284cc4f11fd93ebe2e48faea12f13c47f748698f92) (ReplayFast.packedGroup 6 0x48763b78352a3e7048428891f2a43712e48b652198c6e290290bc16d0b41485619f832ca42717fc3b34ee389663b8a908c76f0ab13d2e2b18f4aa41f016c221920da14608dc8d24307860e03aa4cfc99f00d942be1ac90aea41746d40a25209832a023a8fac76f0d3539668fa8d451cb23622903c517062603b2902c6eb0d35480e46b88c123f948062a681d2a3ff022401080e7067e07228fec56309f605442c751fb861603aa8fcc08b067e25e214fc29f0d5607547bc51778bfe09e48bb51f5813e47d28fbc5d51aa147d66a6870f1aa1413603a904ca3e705ac07451f1824247be0b4830d01d547b63b7832ca3d706e418c87510b4147a60b491e787f6074a8f2cdaf01d5478e24f842111c7238c36251e1805a43927e1c6a50976207a785c4f909ea3c2a651c8d719463f0a8d3d171234d477e2319142a3ab14148ea495d808625728eec29d0de5448e0a99122a3b7194c22351d982960d648b151d78162068a8eac0b31f793f967f291208307060c2dd502b80ea40aa8e9c05b0a62111a8e8c7c50f15473e07791cd805a08628b8c09f013a33f246ec07322e1235646288dd11a9472e24185c090a7214c8df46f58c6e1eec37a51c980e63ed28e3c54d0b393f060208fc0a38b058c0a151c381fe0cb28e0c16f0b3d46fe35482811f0946f673689a6a377158c0a99124a3731c2c37d8e88a35b158c8d651b7805a08424aec07702ca269c05880ef032e25727e1c14d0076044c0528fc2a267066c89981449f1f05247c748e78d5241b447386c4a36b27842e24ebb889e3aea10dc253043546ce05a8144a36315c42d251af8c9a3c0a419c113123605240528832919b233436251ad82964492812c157204946ae058816321c9409627d9024a35315c40a051a79a0a026c6a2516d80e645b282dc57720b5469615c90a2a3470a7485151a188aa361c2268d748f5743a42cf87ab1ccd43a62d190e90b4142a62b890a8a04715c48115017841e405a8cfc21310a20ba27e9c0191fa5467612b830b0425466e0bc905b02e9067602b819ca333023c0108144a32f0c340b4919587fa0f428c9c483091a1b5a8c8c0591e5d463e02d88f303223cba8c6c18d028146061479180a31713445ee4f8b831a15c40b08f8b0281462646b8a63056946068c09187855e46164bc918387fe097417451819e560b8c02b8eeaa2ff0a448bec7ad0da545ee2df85569c6717242ea8e32a2f317fc8bbc1d50ecd45d61488a4ea02707548094fe1895a3f828b9c4bb217145c6259916d8aca207a815c55f0d5640aa8b4c04f1c99459612b905c9c13158c2af8e08a2c715940bf8132a28f041407f90e48ba317442ed8edaa26f066c044488782c20634443913380420222884c0b102c6010c18680ee9f9715ec7e550cf891a168a856c483091a1b62854c07702ca451a853c1950119420e00e8031042141761828212a0b702c40a250598eaa0c5a7dfc3cb02be0dba4bcc9791f7d042615986af1d8a280417182e5011a04241a38ef4a09f042c1964137879604dc1e8503f85c60b941a38264a03712b43d6816d14b93f7e1ff82e89f5b0c34109476780821d9a7a8c1531ea13e1e233901a9e9700fc7c3438980e63d2a1bbc38906ed3e9e25990ac9f4b01d47ef4f9f80823e92271c40d09c510de25e8436978f158c89b4a45828e2912007c011001d2ac639a8ab097532f1c5d447fd80723e9a3c3c05d1f590bbe1478f9e815b0bbc056466585de1ff227bc03f09ed17ae2f587868b4f12f42d346458cca1912818c04520b540be24f904ea02b0cdc854500387be429a7dec57320053d86022902e9e77054479d48d58cca235279fc3b922c504061a18100920b1ad448241bb8e8e06ea787c6ab04e5293e2568a4e81e303c41094e4d889a22ca6e8c44f0841326e2b881610b45238647086c48b73157c2dc47878f0e1ae2540c5cb219d29f609190bc91bf104446f4a79921242f252dc043226529264138012934f05944d34a41896211448904a198ae2059c2d24a0d82ae40fa4fec18f0aee057c09f49e7900e21e24e4c44b1e3926d625384d893270364019443f8a62118c21f497780b623d24aec3f1148124b62af85909257016c81d49278826283248dc14920292456787906c921b016c88648a7881a157c25c881e9117114c6e84889808a3ef2433c577210520be30c8db6905715c40b089c0901312ac453479d895240c23b3d059084110de22784368e7b05040a280b102f11cee29885548947128c23284d68c5b114c4594533838a439a1d8c3b11429109e03983590d5641721fac0b102790fc6208805f1ec10f4e31884ab0c590f0629985c28753109c31584ad0a410d7e3ba879c867705446c9433980f20bee6ed8e4c85d716bc3b341b98eae038c4a141b581ba20220d6c511063103de79f890c80df042c0d4405180a2068453e806f0fa22a02037c92d00ee014406f806f1016272441589fd034229f4248848705ba26d436c86c104d634e2037c051034229f43f58a1880a301dc65e805101263542028d16d136a01441468d6322da26d4028828d00f201bc1b489fc80df34f41ac806e80a334f403c805106e20d744fe835919ed01468b689b500a2286416e89931ac60a441fe81ac80a301441e983d922c901468b689b500a2279c07b895d0782358a07bc06f00a2279c69e916d136a)) (q (ReplayFast.packedGroup 6 0x8fc279863f0a4605f440e84f1118a1dcc39743578a2246c2153d2bb1a62355c9448ceb15160d64787885710b2227c41c91730266458c291817b211e3612151c0bd1aae325c64a804f089e010425d840d1a624aec03a86ab03aa0d5c21088210ece225c44782a70546092442d889b0fee207c7879173025a138407c884686af1aac03a80bd192e32542278041097610342f786050bee4a2467583591e1e215c42d889310de13fc20f41e38f5a05bc14884ad22fa45d48c9860b0c2e122c2d285091fc1029e6b380a71a0a078c027844f199e4acc6c192b519463e7c6758d870aee066c547819d226604e477592a4865f1e346eb41e39a0a355c2278041199e360c089815505ee13ec92588d683c315dc0cd813e814f359c4298d89014e34143d68291095a013c2278041081a01dc698807503aa333c08988b31b0e45f48ba91930bde182c30b848b1fc2078c2368357065e33ac052814903c10d5e0ea8075009e0104206835719d602943fd883710ae3e3c83c901286af1eb4256832f8a0228620f1c04f089e1034210888f11361fdc8b980a10a464a62053cd051aae013c227804109761034698807503aa09fc6678c95192e044c0aa82f71166361c19780a519d615c40f1841b03e221144258f251136209c78790132242035c1aa835706b60a8c31f84fd014d106e17b80410c0a17dc20d8a491052035a0f1cd31199e1034020804f1aae01d40ea8113065e029467585711166361c17b8155192e325413f84ad089e3c5c30285f71492215c42c8811104a220403680d709e636342ce83eb0f1a078a524c2f704fe3c3c809835506ae0d6c15180a6865f292496540a78142029c0518145118a065c40e8eeb065e092418a8127154d3e6607c922090a73e6442992dd1a394afe5e48d2090a73e6425d92bf089e4b7c4298f1ca5c30d6478752bf9f3212ec2278f1d111e226c89086e5257d222e02784bb11154b7e7918fab22d14b760278bc91a4239347d58f2290a7223c44d91210dca214c96dcbc91a6d4b6600682749f334b5c6b348b388a6013c1258f9911654b5e5e492d58dee35b283ac4a100ea41d2969c33d049d24b681588bb12594b464468ef6a59f126c6b348cf907a233a1c4c38911754b269648d18a59b1cac3d852cb807a055417b80cea5930a046964f0f83aa3c3a89dc565029e0d640ea86ab04fe44ec77b52c7999600f468c52c5850241b292fc28324bd4b0e3548d3aa583214c69d52bf90a634c295ecd2f04fe355295dcd3104fe355a95cc835118e16ea410c0411042404a95bc0411a3938ce2eb8e32a56b34146678d85141a360a7bdc07503aa1aac7bd52b3892e12746c152b1896a12cc6ce52af8e2a36aa956cd5d0296342a78acfc10bfe3c5292dc18d24b548b6256922ca4ff0a4493f52ab8d661f2293fc16f24fd4aa682c8daf0da54a9e0a2813f02be0daa916c7ad245945363d2914ca54b051409f83a5075e0ba22e8c5d70ba13b1e2ec8ec6a5470a6c17152a195f22b142d78af6a53f142405980e8a39f0c3402191cea53b04bc099800d08fa09ca7afc07d1ebd4a6e94b8fd2a0cb41940a1493f82d224fa94cc50109e120162b58804a52f095c128832ca39f108420f85ef09e6473a94ac45f0e754a4e2b18592a4eb235c44a882709f64624052817b14ce03428c5c3592315467e147919e80c708c411a832c800f07a40038063019d467e12c861b233e445a84cc0b102ba050a3dcc7b9027d3fb67f680b3213111d6256829102de1eb48bf917524fe464c3599275226111ce2398475026b04d40068272a5230a4436987a91fd9289e2b58a26a51f11a4780528d82d20ff40e9528b8f2e27c2944c4ad204645fc1b58a150d661b42943cf6d0ddd4a1624685a4a507141427852818f2e165293fc7ad22fe45d48c986b10a3a18c293ec0b102ba039a927c169249d426684690989f5b186c7d6527ba11a15e40de5279824203aa93bc7ad095a1b6293ac5090b4949ce5e087df1741477631b91dc9463058c518527180ae4992937c421083e17bc2798043051a0c340b791cea4db3bac171526b849641b2525c0430046015c525526987f20b9a80cceeb2031499e2528f58a363408c50a91b0a4cb485410b526387aa0e7a930c059235d497e1ac90bb001a04ba92ec455089e3afa92dc15f03913b5637d8ed4953f2b640328a9ea4b3196492bc7290f9549060ae9240a4ab3b543848ed2a2cb0a348b25095a0f6016484a4b21867a2c8284ad08712f20ffc84a52538c06478a72fc6030bf2397a928c18f1009493e1fe893ea49b0964919524b912a209c06b4ed58dee1be476a52498e561eba923c29d21bd3e0e7c188d6a48b05ac91352438c0617e469051e1861a47828f2c12102d614448f29226a48302c47a251e1a3c2296a91fd09d0de13fde2318ff69f5b0a347d6523d89e618a2919c3fd2465452680284412292110a07fc0ff03a548ee80288de81ff03fc0e75197851a465a91cc3591ebd48de7e58144a46b05ec86f5233851a0ba230fc61f0ea2084a918c48109b10f5e28783d6a45f1e4c6eb522d8ae2059c2d151ab861a46aa8d8c165236124b62e6892ca4570d6413644ff8ac613fa914c02d1e8946a60b091a8918713ec2af88c2a3af02bc8eb52278a221682912c1cf24470e9c50a5221815a22a290fc12102d616840e68f3f01d5) (ReplayFast.packedGroup 6 0x342c6c8815719a92f562768107017504d641e885d02692a9e02d8442949305ac0908ff0943300545004a119dfa3d7c13649a79136169a4d1c28f04b2186c10948e988c623a248dc7ad242d23a6325869e918b091c8bb48bf8d5e12b484d40098956186422e842c800f002400344718c3211c245bc293079522a625586190da122867fc90ba90ff0bdc13f8bd4854712ac22e82a290a712b4803484785661abc377482d8aee44ca414c6171fc120767918d90902302c41b391c490030d64734464188ba19022f3c5e70cad1fe676585cd1da1190631086408f83055c6b44665905a0bfa2f5c49f259d0eae29783aa89ff12ac8184475814e13fc23a45959cda0232285d055217111d60538d048837185c87940a7813a029a1f6c0450a2a119c217431584fe3e12053cd310836029c18a83ed0b2a12ac0228075009e103468e803903aa11d42858d871112092c23688b30bde227408885150ff1142e25580450c3210c4285929088eb0c54053841b07da34742ca84ab2576222401c85ef0c32361c2368f0724d50fb66b383578c4e12ac44441b788ce23a2053c09d014d05f63cb8590814f34c404e817d082e0c540db80a71a3906de3558075036e106c95981f1051a360c01d844f097610346c3846d113a224443891cf0ac6058c67541f184b23eb20dbc28d082e06dc3d6911708e906de01d844f220249bc447889b22d205bc186828d0086361c12c8a5b005a06da0bec31502fa0d5c04e81f11a390d5e04e8d57062a05f43558075097610349598d8302b20d5c1f685eb1b0a199467583590ac621bc23f842710b620e4006813320f209d2332c19b0aee46d482d45eb881a157c4968fa50f1a227488b91691b0d0fb66c181592566010c355803b089e105c25d840d0dba01dc6c484af25be0a0c3cd91ad1b0e24b48f18ceb04b236142f7819b0aee085482d80310bd6124a1abcd571b06056495984170976103403b828f1b1212bc3cd892d1b0a46b480f8cea82fb02741ab8417062a3474429817c86af355c3e0831500ee0fb424a910106ae33ac54583591022440424a844f082e458c41b889f22d245cc875852304b2445c30d861f0a223fb21f6c3ed1aae0c543328a8b0cca355c35580750976103403b8d8919d60d6440088119b0a15ac256851123aa40743d38a108f8302743e048018aca3ee48b147c18f7e36241478d1d082e029a3dfc09d07d9199602180b1134e05940cb851101de0c2c8c891bc8307075403a81828b2b029c72444dfa496107a18ac4df062a361c37f8d8c875702e494c4315862a0eac26f85948c5b0d0c8f545958dba10cc332841a875f214417043ab862a096426f8ccf1a0a360c2ca8d67089e4ad46518ceb0aee2a3c89b913302f2005401183ab075e08422cac4df1b060c548cf8d891a0a333c2338d310c4209646c68047085e13cc25086ab00ea055c01b8113097610343c985d9125a16548428d85117e158c412862d19d51e460238f048c5b011c4b784f301ae0bc431646878a5a21a2332c259051e186c88b84ad22fa084c36a875110a20c6435882e1068a3972320c047095210b2316c217004644da26fc4df013a138226fc09d0c5a137a31fc577212518b68cf83148c0b226c90c869a8a13011c255906e8a0718846db44fd88ce1a8218ac4fd062a105c053809d09ff1c146884315862a13f668e809d19f10e7e1538fb31f2d0c560f1839f013a0c54270c7011a150c5604e84330dba0c5426fc6fb1a190c5666082a705f2143467f81791a0e0bdc0ad831488e3119c34e439f873e3412236c04f0c590e7e01c81e3199e044c4598d8708da0e7c17c841a873f4aec6678d5705ee360c0ab8d871b1a1e5c1f5839f10fe209406b86f909e60a9c6c4446d8a1a0a9c20dcd8907db1be46c6435b82fe246c2b292b8862b119c30c8315099e2c32197c0191f790c568ac831d062a0d0434d8725064e197217cc4ab0c320a9c2819290854f12ac23382a38c3210a211fc09d1a01078e680809d1acd060e05283590ff6215c78740ad84fe4b82053cd6710a6029c0f18d8903e234c414892b31b06341422780410976103403a86ab015a158c0a6881f111e22ec21085ef0da60cbc6c640ad83aa1aac03a8291009e4acc6c18c97192a341422780bd008212ec20686dd19d602c40b189a31b0a17342af902b1f4a2294447889d118e1fec210912122e603e426f80ad0bde18142fb86410da6423445481830f9a36348e287bf07da0e9c625418389be199445b881d0a521f042e6855f030507c66ab8d832566341405e84bb081a34c495d80750d5607c4447823f0ac60d64457885d1e1d08fe2278041083e13d421085f70c0a07543558075192e325425d840d19d608fc42b88a51e1e15742af8d8506aa44ca11fc07502b2013c206889f0ff645cc07c8665015a22dc45485290f2224b20f8cd310d5601d495d8d571b0612ec2068f252056207c7a88f0f1b0a157467583550336466c4d141e3814e359c429807702fa36240f1927e82fb3624682844f008210cc0be846b1b0e17fc31d824b22d222cc450811110021a1c28887630ab505f66ab8d3103aa4aec151847108da325c64a84ad009e113c02084bb081a0a9c2f7860b0c2e399c1ab8ceb15160d64787885710b22124449889f0ff620e40f881ed084644848b980a101f202ac09982f905e6)))) (q (q (q (ReplayFast.packedGroup 6 0xce42da8c3b10a232241c28d5f0e12358a5e9c343038e0374093433986720e361c6831692771c0495746758cc219d43398c6a871b094452b4339867217bc4768917071a257c90a49178bde19cc48b438d871a264a48fcd53050634b21c6c3390bde16d40e281c7071a12042418141123e24ea480c901197e054c6684901829e240248fc317068607ec10588ed242a08e44af891f006524ee18b81c50bde0d0c549808911da0b8c11b8f6d05751f3e3e78bc0923f0c6439380ba871b0c5c2f788ed242a08dc171828f0416071486e81b9071a071c19c865f06861364090891f0632214431687270e461c943e4865507e210ec05d90c917a624ec2d68c671d5a3b9476d91af1bfd319e37f87151d9d2f4e32f8d63226e357a49dc93b12c6364c2fc8d6892c7056c66c8705199d24ee66d8d971b5246bc6b943398bde0c5c32f81b90686121c24781b512760e3486e88ed06720c6442887230b4a13645229215123e1f244328d96923f194c2354339836a123c24381b90242167c19c4317868641648ac896311da06e479f8317090e450406e848f0b4a0d0c82c8f5b00a201dc32f82db05ba4aa45e9812100f201dc19c819f123d258e0dc8f3f062e121c8a080dd091e16941a1905900a2456477a80dd1276048419c493b92c619ec49e431792760c5a21ec43d0cd219fc643443d98d2199c63343178686197c132914106860c5c392915920b2197c47686590822437421e902106c524ee1a1914101ba03640708f3f22b241642da81b9127608a44af88ec93ff419409e495f846646f249dc0250902122424585a502863bb416d82dd1dea1b443778f2f0242067c49d89ff136e257c1c08d169277103c208865f1c0a2f4c6ed893b00fa2512776c8ed046e122c24086d12545245e4ce867714f523b64768eed122e321a8f5c58b0b12291a8dec23906c52d1e0488d00959f02446854097812e361a2dac5b521cd2b1e04e8d86858b4b4c39982c50ec916d609091bc8b63024c6a445ad8b5a16c45a085b516a116c62d885af168d16b65648ac70b5a2b3a8e7c0590111471602c82af011d46f61a183190e460daa8dccd41012632b287bd0f71a8146d62508d68a363135479851af8f36056c27d8b3ea35b2be457f858315e9264e1a1812690bf405c82c436381c2264a114c22d04510aae1ed82bf04d60aac1b1887710bd2ae65d280651571466e29185b8a2cf07548b3906ca2fb1adc24951778f2627c28b9c5ff04961d9a7fac5311e32237a7aec7bd0b963192513c511144d1b7e36f91209e333fd48029087242129ce0ff8a72845308a40194ef98f021f1a777c6a9227139ee205849d2055391e25386d69c8701dc78c41f382a239ea0f5c4851eb900160f9800503d539063558ef89c0b357c2fd8e431c0a391c72084a10ac601cc4454c2398460dcc624457d8e5a1ca42be49db807249aa362c6a903aa1b144ed8272978b01049294bc38e461ca431949178cd62f12476c6810cce19cc5e1471d8e3a1b74777475d8dce1c763ae871d11da245a810c2330bd2077233ec67d03ca34827f8c36906d602c42bd90209e6b14c40908463207615643b790049dcf1abc7ed4009808a0022467c57724a116e615a88cf0b71397e287901c982b015483a4c0f890a3fc2588c4e909ce050a584c7530a421cb479a4a73868236ba530cee71cbe3ac20d6c3450359295e1a0832c92fb1f7c642439192fa0dec1c98391163d25f64be8b09072e30524bec38307022c424b8c3930706303a4abc95714e6295c2da897292af25c453085af12f924e64ab89390b5e25621bac375071e0e1c60a4d179abe345c1408d2a962b12a458a5169848a09346904f8f8fb63e3a053c1ab014d458e1299260a26f1c3c92a5133881a486a885c49d23f943ce0219206a1db127490150d98a22487a84dc7132371424e12991ae906700dc419508f851a442a7d2c40d1f493d2e24e8f4a89c7157c271501f8c26407a181c74306050eae2bc83aa9ee7016c7b95079851e445a27bc49d09ed408603c90209efb01d47be4f7980ea3de282bc04320ad412e355904b08d941be3c08492916700e4459505b808a048428a8628a0ab120c2e1446188c2136a812c08b12f13f0e2068fc29053182c414501f83b63fe63288e489fe31adc7c34fed9402015c159926c9fc7027c6ab4247848e12748bb4eaf8c2a3ec2407c06d101e49aa408c045102139fe3c9879b1ac539ee01f92749cf339e47578eb50e2e39ea73ccfe31cf21c2473f4fe38e221c347584fb98906437c86c8db899171fc46454fad8fae1f7c3e88c4c99171fac6454f8f8f9e1f64624486185b6218272ace5521d93d7e2fd8d189cab17e42ff8d2284d324c4134481188ca145472a46e9893a40920b2c57102ca167a2f3c6e9046e179a304c57b1021178e2f186089ea314f42ab4f379e6e05ac5248f3f244d3c3e2798fe28bcb17942214f07a33642ca283c50721552c5628d8a26961744dc0cd88d580b20ae4046475f8336171219ac2330bd2196214fc279053d0c0e19a80c906050df63af85e111a90dde1be8377162a2c241ba8b0a962b0e1c1bd8b149e0b3c147838c470fbe320a783c7dd0fea313a782c7f10fde1f5c6254e6980860c3410c4e5d9ab233240a88ce4972339745c582bf1721397616082c7179d392635885ec9baf15042a584409947) (ReplayFast.packedGroup 6 0x40407181270a0215340e291a9017625540fb82051dea485424882290bda43a24aac3b515260ff40448a231e6124f6678893d1b2113a65ea80bb09d2154a49ec14d1a15234602883b9076a1b4a338c0590ce11ede6a5824b1a29183e8d6860f0cdd1e7e3f28731858e354233acd9702a2336a338c07704623caa218c4ab086119be5aa8b390b062d22307c6710c1e160c5a68b1b160619bc5a5460f96322cf43078b01167609ac3318e728ce32c1c5ad8b1f16ba19be1358663057e3992114c487090208a2248c491091608a21b2c3dd06c90d7e1c2835e80a30d0c02884008bbf23442ef463585322a4a316ccfd013e3412307cb370fca2cf22f4c95512b116d66ab84511d150c5e18b8670887b357c6e98d4c867313ec63942eb8ae21672162c675087908e611c85850b1231d211ccc710b1631f211acfe31a7d082e5d7858b177d07ee24185c48373379c6ad41b581120ada0cfc5e90c6a118c32e4171838a067a07bc05f23b501465dd817103f606d402882bd0b6a06e41a191410632214431681df0e621d2c3aa8127038a151c8439297043a4714105823504722d745658b4315fa2d4c5a68b1d0d861dd417583830b0603dc3cf423996422b545738ad115be0e0c3f28d62846b2cdc59e8adb167e1f94162420b83be0af416c828f04162cf4580821f15b5082e1058b0516ba2b2c5a98b4d00fa1af42c18dc88417082c10f8b070fc60b12105cae115ce2b7c35e87e30b063b820b8c20b038e05c2105c5b50416037429983f484170d0c1058126812f025c685420b86860c643a5872310a207ec0da85b5038a071c85987cb0a8e16b44cd8d9e83f716d41a1814703f6082c19c9141063208e43aa929704690ce63db820b84160144502812106710d8e6788d5d02a6364219cc1470c5a240211ac3f5027a3f4c8a0420b86863bac19c87550632416430781fd03f6082c0a381b90cde399c1719215046a0d8c240859e8cdf0d0c77583390eaa0c6406c81470b6a0d0c90a81210cdd0ce60da83390aa21a6a19ccb2903f7051c0fd8339024218b219cc5b505b207ec0e28339024224064808e5c8673051c8d4814107ea42cc241848d179a450426c86f1051e0ce449e815b2122355a49ecd831b2e1c3c6c94339999233444b18cda83f7051c2da83430672120c0fd814301b2049a0fdc2fb0672120416e820b028e06d402881b9068628142d0862d1b5e038410681fb0aa21a6c4af9264867324f417d8339028e06e42d0493d8686049c3dbc1470b6a0d0c06c8bd324290ce60a385b506861d446d78851051e036419c9023028615ec3db4339828e0d0c6d7828f0ea206e417d859f0efa1ec2105c20b091e121c0a381b90686167c19c8daf051e44ba19cc079091e121c0dc81470b3e0bec522812100f224046ac420b891e121c0a385b50372082c2d28339148a3562105c1b9091e121c03c8851028e167c5c941b5841606d424380510b6a0d0c4b9895109ae24f453789f8927b133c6ab83391b5e01a449e82591b0d27e6034893c92e7082c0da84870b6a06e426b848f090e01e42cf82fb038a37fc51689f912e6133c0958cea9bff37fc6ab8d630baa35626ffc07905f60484480421f843e2c826e5c3f72146321c644c09d1b121efc6c54c879a1e11d468143f787ee31ae04a80911a0931a6573806916612f4e1fa8bb1838a46440cf4b9382420bea5b2cb2b165e1f945984b59890a4a1257acaf516320e0c59f4a8b9516355a4a9ce551ad9082e1058bbb22811a7e77586a084172f4c3a8874b0eaa0c4c1a18bb10d3e31a40dc896f00a24a5c1058fd3051e36846b68d911aba46bc66a420b868606e40288bd30ea21d2c3aa831318d21a7c90a929709b62ec45c9820b05b20ac43698b588417076426d82e3041600cc5b28d9112a647ac51f4b93868616d45e983130ea21d2c5d881b900a231a434f8127038a04f490a84db002a08d45c94c6986862ec43164bd386860c645ddc12121cd2e4e90a8b651b2233c46ae815313312d9612883f105c6248c106842e96b3368476a8da28d3f0964350869f041a2ca2596c4551b0d2ca661d82e2940b4ab467849ff937a38546af49bd8f2e1e54753499b93361fa43e88b5093372d743f78b4e93332ca459885831655265e760844f1d49264e1ac8d3692cf0abc02c8f2a9247468474c84511d3d014632f83e700a119be17d919113fd19b633686810cce2b8a336cae50cd62d621c6c6d72326425a19cc923137a28141c08966862f0c5c336868515c50c5e56c866f165908e60e2899280a3265c4cd838d06720c5c1a182e303f6083402888ed242a08e45b28363172626645d8c1c7024d2e4e0e2812693330ce41c6899b062e265c171820d068623b40fd8051242a08e45b2836313320c625b2c681132926664cb8317071a0b8c19c820d242a47144cd899903720c4c316868117262ec45b28bbb00fa1fbc2c28dca93331a04570499793360e341a18c3b11da1d5418c80d9150a1a043338999132e217a4cdc38d17a630ec4cd88ec987708dc90a499b862e2f4c1c6865f06861d5418c80d91876266c542c2352429266e542866b1336267480b4a85950a2a1c80b4c3b9eda3ca25e9c38d17a630ec171419f93fe067a338cb2f15ca19c45ac4c6780d22b9261dc38d06720c5c1a1820d051e014453d8b5311da30ec4af832c9877)) (q (ReplayFast.packedGroup 6 0x3643aa83b5076e0e841dc83710a9a0bf415f8317067a0d84095842b030e2644241814109d2338c1188b9086c32d8c5b4836116cd061e1b883dd08562ed45df80fb0eea0d9443d8843030e01ec8d8442b87ba14a45dc8361176d0d7e3f28d96867b0d7c21a833d099a14ac342858316e204ac21545838eea1f943998b6d0ed2279c1b2452b96d62fac38f8be8899b0b1c6638d4702a2338c58881410a4215ec7574435886a0b1c6a3806918c21624637443597f22fd438f8b6e86bf354433a82c708560d7c5fc8bf50a562dba1afc33d06bd10ae5fd8bf70a562dc21afc7750e661d6c47e88ff10ea22c41b2835f0b122db218bc31708560b1c0348bda88572e645cd8b9d06c31f942c48d96862f354418b806917322e6c3f28b9c862f30ac61687e5185d0afe15f8acd15962b24561879f15890afe15f8af315b22d9439842bf98d2319c15f842b15ba2d043cf8af6857f0c5c1b08c3b0fca0afc6a8442b8e6601a456f84cd0fca16bc2ef876482030364102875500a20edc1d083b90686168408080e303fa083c093854d07fa07148d484e9086a1244155842a8a570f7429444359446485402c8f308857168c243901687b70f6c5728683165d0f6e340867f15b10d865a68adf0d0a2caa160cd4104fa34b215fc2c115a20afc56942c185820b1c57542ab8826103c24085a30a4108761b087ef0fd22d720b8cb59149d03863bb82aa81b301441028551076a05c406c83db09b63cc206cd21500a20ee410e80e3040a0ed43aa80d9061a152429580e1068619c21edc1bb05c50e3637787c882e305c402883b9076a08143aa821d01c6036418685490a5604841db85a101c215441a18231090e3cb452289d71b1e0e34215895717861f2a0b8c05107720ed41028755043a038c06c830d0a9214ac09083b70b4203842a8834302e20f6c21a8c3b150a08c422284871e5a254449c842b132d10d626d808d07ed0f6e02883b907420edc10287550aa20874071830d076a03642a4852b024203841b883430b0a17a426d823107ee441421a83da84632a14118452b881e1054240838d0c6510d63448f53201e248a1edc4cf12aa0b3c1ed8b4f16362c0c5a587750dca089c15543db87b60f8421a86691d023ae434b82e287c32cec2c18b5a87b72cd42c18b4482e301441d083b7043a03641a1921502e204844b98406843b0d0c10e8126864b00fc27b84fb24950c8e68087c119950c864908ced19a20524683421d8aa201440e2821d242908b63c18f12843b136c1fe91cf1e61086e6738d6902a2332a102c22d0a9e08b40718051068619bc116810101c608144688051076a0edc1d083b906e20d0c4cc81270a9a150c0d581c5043608741908323064a0d865a787e316990c965b2836100d20c9414e8d49214e3cc482a84d486c30b1c15f832586c21f94572832516090d865738b07064b08ac90a43239aa236a413e8d3c86430edc3ab85a90b5a1f343e5921501161cac7988e250a4108769508af915f62bfc5798afd0fca19e426685df0db5086e0d5821b0b12485410e832116da2f745f98bf902560f7417687750ec203ec1b2887910f60c94421833d030e2e2c03e822b179d0c86167831f9aa21e4c6a6421b863e2fec63e8c6319021cd433c921503be08741908d4b1642086c5df4321858e0afc5df822b18190c7e18f832102a2331c0499215239e327a18fc31f06460f741f08c2f188230cc61e8c051562485461d88fd045630fc46d8b9d086a1912191c323063e2df45c08b7716ea2de4558867907b623f45b988db18763ce45bf432190822df45c08b7116ee2dd45bc8679064221e4801891d06c22e0c3b9826b242a1f2c3e4883f16e50c8633c880711722ac436d8321067a172c5b4852b1dea10d45bf484190ee30bc6208c33187a03ec2d781891082201c45c8ab121420cf421a8b9d1dea30fa43bc52917ee31e463b8c5b0cf221dc43c887b100e210c55886db0642172c0c4487786ca400c1b0877318f609ac3e587c9242a302c41fd0b304564814678452981f616bc294471f8b5e04ac1ee80fb0a530624420883f117221dc294871f06c9266611680e3040a0d0c6a38127038a27e22c2c5851331248e74b8922845b08b44688a051cb108b611684da945b02746834921945a24846604a2d82ae053465f495982a2338a143cf4d050e25622c5c9f91a8d1616516858b0b0a318a516cc590b12314a4a9c069041519be1fe8126867737e419d8e0c845b15444688051076e0ee41a1822d07fa19bc11c8127061a281423484651caa254c7af8d6e940b01441fe8343024e03641db83a107ee48544b9cbb1238919be1168051076e0ff410283a10686049c06c9215176247146838091196508b6337820500a20ed41db83a107720d0c4b981c5045a27e690a860f8126473c659422d92aa0b1c1058ef5057e08b410d8f330456183c4fc8c0d0b0a30224fcc58b0b12301a116c26304be11a4115822d011e3cc24b9c66f040a01441da83b70772258c167895492c7026c683466f840a234402883b5076e0ee46a3895504721afc6a64239847219ba4aad1ad12c625545fd49638b1616245f7420b92c6082c2c4858315b5258e5d98bbf0b0a2b9a4afc7e50fa630024acc27d1a25082e1058ade92ab16145f84491891e12240194229a2c233e2102c051076e0e841dc83430b42) (ReplayFast.packedGroup 6 0x33c42b1875b01d203ac050830d1aba2f1c69b475b828e05a46ae87970b2217543ad4675824214440b5867490232cb422784a7222235ea3bec61b013e1d6e4da8d868e8702e489846c7831646ca275c0931a9d0e1e0498d4685930b24224887b008600d4313861b0f1a0e1c6c88cd51ada369427d84c7123a3662273c6ff1b29131e24e855f0b9644721c3c3870d9213621c3c627070e35cc31384458e2a359a1c3c91d0592112443d8043006a1e341c3871507b34acc6c28d83199e157c2e584fb22390e1e9598d9f1b1a336c2738d9686631c546a8415590221d6c0ac815519a10b363b489df0dd90b2630d82c9059a136c6c342cd859221ec0218035002a189c30d82cd012a027465b907b1a150b363c684c521d6364466a8d6d1b3213ec22a84c68593082436582cd098a0e1c164891d0662116404a809f07b217246a4844519690f663b28841046e022c1ec44e789f6131e2af85c92239111615982e285930b3422c82cd098a21d41078209002a184c30d81df0d961d34164913d09a21d92164c2c9216a428c1ecc2e31e610e1e166887b10ea083c1048035002a184c313861b03be1b2c3a6838707b2116416490b5012a428c65942c9975211143b2835f0a820b2449c8743172a19ac60f43d98bde116489e87651aee0f6431d8d9487b3290438084c7113a414c7544387859a21ec43a80350c4e1b1c2f786ed0c6e0cc422c8d69092e1084447889b148235da198c0170d8e1b242758ab50efa44c2166c2cd10f6136c6c142cd859a136c0218cce859b21ec021801d002e189c36386c90e9a0b3429084e709250bfe24e808109ed0b3626d88d085930b343358bed183e31b462282c906660bfa166cb89172a2e7c1668bad06620bfe3fa838707b2244c17f493998aa19ac5d148d1841224e427d8457174623443358c550be2007400b86c912421dec89849398c4e359a490c0150a5e110248ec01d002e1b1c36484930ef623f62b9913091b715d489848d197461a0462b48c987ae3ef245cc095196d21e643c8bfd0fae2fe2458c44f1af5142e6bd850b1ad921ee3a686c90d8e005c00e86131cce124a43cc7dd0fde300243ac01d002e184c36386c90e9a21d4894487785d23cc2275c017002a1104275900690eb08b424942cd97120b345cf48438cde12ac21648418cbe31744ef8764907f136c26c85452395089601b84fb093a115c8614223844a088c3fd48218ef21d143d8475d92b2351a1f1c3e305861d72408c75b1982056c683480799f609f467e475b99fe1d6c6ac475f8aee1d7a3f9c2db080d1f6e1db82428f873f742dd47c1878629ca3d5c34705ba10023cfd005088d023e808808e8767332c680814919cd045e80a83b3022d1dde19f83b50801014608c80508eeb08dc196477188be14c446f805f2476421c1a585588ed31bb411b86f08ecb2e943358c5e8eb7055c0ac8cc8866b0cd432c841500651cd619692971e0608cc1084287850e34e43e18d228e670dfc57644398b92157c25982b3087245142dd44398966232444f8439009628022d2c6711c8505c63d681708a3b15bc3bd85a482e3293c28e81708e6306540e6471f8a1a485a36dc979210e479a342d0e90f5614048a646839e1236da28cc4a90ada15bc78484290a32123473386490bda008c221467f990632143f38c4a834f0ca40d34301819a0c0233cc34d069e156233ace67095a4a7c7e685a48ce315b424788288cdf41447734669867e0d1c10b46458dae183e3d187a9124d17a62af87931ff5177e052856309f6235c44788951dfa209c7908f9487bb17fc83640dd81ba45020c4c3dd123a0624421887a8b5b157c25f90848b17407c7ea872e8b1318b404e8d448b0b0eec2014229845233ea2c1c62108ce25ba2a9cf3b14c613da2a3c573092514ae2958b25164e1f64591452b8a562d7c3f08b4c8a571f6c3f98b508a3b123428e90288a53129c78844e980be194c22144cd8d5e45d2232c5ef104110d605a929a88570acc8b1825914020b9c00a802324e10fce7958057252e0b8a1b2c2d305aa2b5a1b0c779213a3cf43d988bf0f610d7e1a5877086070c0c51583f2867b15d42e043398e96456a18dc74b068a0c6a192c10d21e10c5e07e805085fb3be446986d6859f113c89042c780ea1aac25d88ae857f159482542318d5e1bb2105c28303aa180c354849f1e3a2f1478b889706fe3bba102c78d139d061e3338a34825b3eb46458c50825706544d5412788be2a9a080c40d097a3052071c4f3210903662df810b0f961cac29e4053825a42ea028c051040a0d0c0298127061a03645028811136a2f2431740d980a20ed41db834300a6049c18680e302020ee406c8955059e33f47a6809d136a351206cc9631a8d014e02881c507fa040410283b70772048402980d90a86151c90a812b0b0a254c095c60f1a8d036609582050242014c1a18f7100a207141fe810101b20ed41db83b90222061c118820b15be2b941af8ae68463154c17885ef04620b1c6a88cc71a8e0c946a0880908ca35343878d448463255457c8afd06be2bfa0c3c0531ee20ff41da83b707420ee40c382311aa2365c1638954846308c4163895513f108c66638d4702a2338c09e90b3028202e46a4857b147a172c8988d41063e0ce20c3c20b0b1504ae102834302423dc4107805300a207141fe81ab0202))) (q (q (ReplayFast.packedGroup 6 0x17543828d71076225664b78957812a32b21d8c40f1aa6346413b848b1326255c4ca86f107620b5c4ac898703ca286a4cac9e112b2285a4c9c20d13ea45644aa4957841a255c4ec49739326122c24086d708261b540de877905de103c382899504621a244b98d1904fe34b24cac48b09021b5c36a82ef081e10447288e6b1d3609fc4b984510d2a26ba4c9c40f1aa525ce245848108261b544a98779037925be01282d91e5525ae4b58a6d0fc629c24b2c9690fc625924b5c7e90fde2a424b1ca2f0fd228fa4acc20d06e626a43ef87f114163d8c50149578fbe1fc44f98f6313d525563bc895092a7270c3eb89ba92a3383c49cc7df0fe22a5248cc7d713a9239e3ef87eb152d23464688a250fc62882468c7f10fd62a4243dc83510aa497a3f6c35925391e261a387f2841b48c4106465d845e1972106c20d0c7e36323b8c751042d18fe04e8d10881312047ac42bf932a1a0453d420d881e35cc1068789092e18fc3b88d512462103c2048025082236946c084b108d6246404a8cbd011241ec500818d1b3e34f46d582bf19ed083610687890eab025465e420d804a1dc46a88089032208340128f2b055e10542088a010cba3cbc77591f4841b1fb43b88d51082a103c3aa8633004a022412c8f2b055e064479783ff23060834419d08724391d560128f2b055e02240c887550e8e3cbc77583ff210e0d4a3f6c7711aa2122c24082ef1a4e1dc46a88025140236ac3b88d51004a3cac14e92311402104483d8885011206340c88789092e102469e8cf71b3e07543558f2f0aca460c13b8f788f1348c46c646458916120414886448ee348c43adc09f1b1918fe918840f082249742288e9c8b1b053c24e803f0bbd151e03b857522f9142e14088e689ef0ca4203442599d6333c0a88d82884734841458d5c836312a4286845b0851052603c857110a504be39392cc812f186c0978d990c4e35b420585ef0eb633540a48d9109ee223c24e84231a6e40ac6d184fb112a3c840d886e91a16157c3128613012e0a4c84f8483094e361c2e4910b0b1e33c40a38743027e063445c41b18abe1e342c685cb1b49052631384230c26186c6d986251cce12b42f7875b012e0f5c2ce412f8c3617bc31386250c261d6c2118097226205246788743025e23246c8412f8c36052467884230bde189c31286130eb6025c3a189fd124e44c469b8d0b025e35b403c819b158e129c2a390010362368c6bd844f0a15052630d85ef0c4e1894309875b0846025c8988573029205ec3f641b18a6e25aa0a4c61b0bde189c31286130eb6108c04b913119aa35b47a58d91095a36cc280901c825f2b3c65b4097852635b466a803f0e561acc3d18d3700ea04bc0a48d910a4213ec27b888f112a209c79081b11b3215d43c587c51b4a368c355842519e2154c6858ca30bb2025c91b80a10226034204bc079033632dc5238493094e025a2a9c15f031e42ca212c4fb093a00fc20580a50ac6442c0a880d5103e17642ea82f10976342c6c383cb0ee235ea0d8c8ab0d6639ec6d181b10f16120c84f41b18dd2342c2af84fb093a1eec3c18da50b96442c2c78cf1028e46340a08cb702f613042dd41498d660a4c527412f8f4633546b683550f121e141b38cf10aa63644256863f1a1620cc6cc887b203a04bc19e853f09a904be0a480a51ada00fc8758425111e225477e8827025e06c4068487b89e64072419c4ad106613cc88f48339066342a31fc16d11a1108e30d875b19aa189c6b686250bde357431f84231b2213dc447893919e201e44a8872b0d6615ec4a989e11a6e25546cc8e7b10f6368c3668a53059925560c785c492a7186c2f786271ada1d6c66a8d5d0846364449c8cf112a215ec359807909ee2254790815b09f6127431f86130c4a254c6cc818f246e00bc6d289131b0e129c24949538c3617bc3138d6d0eb633546ae84231b2213dc44a8f2102b612749458da492a3186c2f786271ada1d6c66a8d5d0846364449c8cf10e8613dc44a8f2102b613ec24e863f0c2618944da8d8706d648dc0c78faf1b3124e64c9855292271754940487b89ee2254790815b09f612742af858f05fe17243c68e471b0d108e31f86130c4a399c211816110f6234625687a10b4521ee3a18dc08847186c30986251cce35743ad8cd50c4e17bc67880a5029e264c43d872b0f42108c4478efd025e05ec49c8f551225108e66a84ad11a212b46b6803f084a108c875844909ad24e677e8ef70aca26ac6cc491390f61e84359861b1aba33c44c9875b19aa053c30986251cce12b43138d6d0bde1e2c4f690eb1b0e244c4478efd1dee15946cc87c51b4a24763828da2922700fc21288d189e6167243dc61b1aba33c44c9875b19aa053c30986250c4e17bc89889b5124e3354052887b111e3bf477b812f0aca05ec6cc84ad07ae2324296901d004e171c45f8f3c90f743ac6b6803f165a108231fc61b0c7d21d62ce80e50b451d6e30d875b0c7f342c4da8ac68a1735ec25d80750d5635ec6b6803b08161274210850b111e148c453881f1b32158c31f8cf09083129c8884811813e352a3bec0931a951d6e313861b1ada189430980430cea364424e8121007617bc6d288110efa10846a5888f112a3bf4790875b09e6141489888410f46465a420cd91093a35743cb84c71b32219c678836325251d6e6c880430c52) (ReplayFast.packedGroup 6 0x249c3a7859e8c0f0144106860714410eb63a8877f075a1ec207ac633041a1fc407a86330b6b181c10640f581ea18cc1d8820d0b6a208447bc7f50fbe29d2202c405041903d6319820d01ea10163f584048f8300c400e8973043103d607a8415082645322dac5b5080a18ca2dac5b50c6703d402883b1041a18cc3e08a248c6710542098a170fba1fbc5148a21229a208212ac7dd145106fe028869081eb03d402883b1041a00c400e81bf0f8228943da83c5078e095410882190e9a06ec319425580a21f0451283b10f6a0f1c12a89ac8f83083402883e8837f06fc2dac7eb0419166e02888d0837f03d402883b1041a00c400e81bf0b361ed41e283c70b6a08643a6863392aa1eba2dac3b10f6a0f1c106840f123e1fc44dd459b837e0144222c8d104190c8e20a840f064506fe0df8405841a1fd453843238e8e18ca0dfc20d0fbe06fa12ac40f123d06fe07a83b10f6a0f141e38031003a1d140df82190f5e1de420789c313e62a0c35f8404837f1054207862b0c661a5c84141178e8a1de43d740f580a2253410687f512b5014602880f504aa06fc1d8820d081e1ed44ff8a710fba2a5a028c1bf01ea0c8c028816b0672095424084d9076208342078969133103d6240832300a213640e381c3037e06ac222865f076208344b587b502d6166c428811714da2794494897501ea291a08bc40f0fde27ac49785b5149903d607a83370192045a12ac48109b20ec4106840f13320c8c0df9153076220841a5848100a213640e381c3088a0834244840f003a00bc12a9159099615042ce80ed13fe27bc538893314a216d626880c91bd5132e2448031004a00bc2e1810f1ede0cb477588f684ab06fc8a983b110420c8c02881c3088a08342458489081e00c400e802f04b227840a2825513fe47cc19c89f9042e0b64522425589021364538840f0fd2281c26887c080a306fc19183b1041a1224240840f003a00bc208825509b2293c02880e91fe6249c50e89e10ef2050c4b585a30a96258c2da89bd140e29c426587c0943b111410683b1090213642078999037e293c19f8401005e09541918051003a3fac12c848b0062104437686f1143a17c416c8214949f08341d8848109b2103c4cc8255037e007401780e701de28141a4854f0e9e1ec43bc8a1c948b1a243774a1d837e0ec41068a45080109562448255037e0ec424087b50b3e1d3c3d8844524ce1de442881bf07620834207899912d2291414c8a1c948b122c378840f05b2287648b887892d306fc24586f110c21bb41d8820d081e00c400e8411069617c4200821705b2247c4d987dd138509560df8323088a0ec410684890902103c018802512d60d2c26c8969133244d4196840104aa0ac447b41bf841a122401781bf076a0eec1d183bd028628144b442ab89121d2415549698912120420785a3043625a44f3c7e912b506fe19183fd0902103c01289e7149e0c8c00e802f037e0c8c1fe83b1091210542078413005e29141d38143058228744a04a4586460ff41d8820d148a103c1604a4f86460ff41d88489081e00bc1dc83a1076e050c5278a5305830b046b74a5389021054207894121d2086a527c3b907fa08341868287148b26fc51ec7e91365279e0e184d913cd28768a6821a940b083400e802f01ce03bc2a7896a8ee300c400e874d0ee1264e4c986f0864708341d8840f0646102422249f984b2420a4e7c06512650c8e4cc8323004a28041fb499993321c3c37c8ea293333a843828eb293270acc1fb440583ce393a1d9c6bd136d0c8e1068489081e007401784050646453c1da83a3077a050c203834b06920eca191c407080a11141d8820d006200741a58349067e452c4c982870645264e14389bf0fc626ea191c415081e0074209802f077e45344a080e70645259679583f6923f4b246b74917923e35ba33ec9a1147e29fc33e89ee857f245c15f43b381ce0ecc4b2498792d608321d8c3b105a62662456c74f0a4120061f48a248f83355c4008e068d2328942f0c20d07d31fa450b43b1876208344c989f9140a17843e0876f0e8a103c45686990d2228f44c389270ef208c41f48e930e0e39d21f4c40f07d23c0473b87051cf9261e115829304bd22b63fa89908f831784106860f8fe2181e3fa8a6c8bc328143078993041a122c2408413130e178451e8e0f0ef206f436a45e18c1e08342f08a290fba285a2f0c60f140a261c3e089d90d96286c3a089f9139e1aec20a84111de21de450e85e10c0e22b447f901514421d144934a058c1e264c1068a05148a2342502c60f140a0832522c48b09021a5c36849f9876227e420791b8944727e4798460f9326288c307820d09161204368869712d5183e51183470c1d28f624584810d2e1b52515d2311e61288e5158a230c1f0ec43078400945708341a5899d0fde2642511c20d13421fa44c84a05930e1fac4d04993939e264a4fcc0251e55279e04490f693af10542088a1d10c6261a4e7c20d0e2e266620783b11a81265e3f8820c932b1de449346318e8e18c24c5c46b1315264e2078d6c92e706ec108496f8fde29d21d8c3b1088b103c6b69231041a103c22249598ef20fba1d8c645081e10246b3848b090208344b983b10da2103c24587051ae2256446886891d8a255a4acc40f12b10ec6207820d12e6122c24082ef082a00ac72286cb1ad2)) (q (ReplayFast.packedGroup 6 0xcb40d483b384563caa1c6c24f1e610c062028690849f093c20a84110602197c431838d0812197c31984450cce0ecc51d4633890210443224409871a104420a824f0602197c4318481081218cc322c44909ae4682319c65f088a19841d98a32888b0ecc51b44098916120420a840f0c621d1c1018408871b104420a824f0602197c431848b0902103c1d984d7124628dc3338661147628cc1c6874705ae102636b862a871b28dc24084d70916103c0128f2b0dde2714372838d1d450ece20784110cf50c061808050871b02546e14301a4620c04204838d0766093c12c802505ae3cac7a1860300d629fa204c24f0766122c24083010da20094322844505b63cac20486328c8b103c6b744458916120418086d1088a135c2028644888b093c22283b28d7f321c04e8d88888b1a6422246458822283c2678eba8767122c24083010da236842458411082a093c43183b305ae1bbc18086bf14ee19144e546bf8822105412788630d7a2a2432289d287670c0424584810da236841c6c38d076626fa1c6c6c10d7e29fa180c24f0916120420a840f082210140358301144a2a5c16e82db0dae0e34431862b0dde1c8c3e4438d8916103c12c868d17860e32127c06b049d1d263728a8c8d0f103c2088923131519ee918846a8cc7354c3cd8d688c6732e404a8d888c6310542078630849f18cc54889a1047615444e742218cbe093c110806915121a3c51f46458dca368a319c763130d0fa62b683e88727056c1c9460784f642ba2f4c4a10bd10b1e20682c685130a2470845e1894245da1c7c38f12e10e0e3ef8c8a846715ac1c1419f8466067a2cfc49f2369166e255907c80d71e34035458582a249d2003c075209500060008006830709fc0c144df893a3e0a269c11f23fd100e77e9122853f01d414f43e98e561a1a1dbc03f09bd0eb60208f1487531274861439780b2292a1c9c4a111850e0e25291c086771284917431b824247a2155c75307510a1e04a8cb8847726840348a3e80d70834035896a819b0a346ae40c981223432035c23b0696033424080250192134c03587f312c901ae10680c9050e153c4b187e900d624a2143c20d0192258c066823b06960c041d68407080619142448481006216741438323051a06ec52d87c10e8e122420a8413005e3d543ed81430642279a143c051041a1fa407a8a468193154411d834b0a96033410684030062007401780c9050e0f9c1db83b50d321a54074821506350a1e3f489e481930bc4066823b0696083420384030c8a1224240801d005e167407687e9148e24a4064828723d61e4c4ad8585147a1f041918ddd03ce2992143cdf90d7a1c2453286951bed08ee20285e0819b101410683e90476261c1a58401019a083451e848b09021b5c244802f050e1f0418683a1076e166c0a1848b09021b5c10682ab0fd226cc4ad86c123d60cea066c48109b208ec4c3834b08020eec3bb8a050556122424085a3041a1fa44ad80cd23d637c438c8de48477083418083ad07fa261c1a58481072e1f243e6872306be3d642a08eeb065a0e0c2cf835f069601441068489090200c400e802508220b6414d823b0be21a3c10b8963063221d41c9459f89161204018802508221b5c36882d90be208ea2a0c4890997064c1e04397930e122c2408411072e0b6437785f10da2261c208848b072e0b6437785f100620b741fe834b0912120400e829b042e1d2c18c887509950e5e1fe898706960e0e1cb838289970144106848b0062007420882d905ba1bbc918829b0be20e4c10b89630d1e0f9a1d8c3fd13c10eb63f48a74872f122c24086d7130e01441068489006210443e083e70e960c6412c8bc901e221d434a896307270e4c3cb8795089e3b0a1c9c4551aad0e0e24584810dae0ff44c3834b060212240179159072627841c181c7038605141cb87490a820d7c2e184cb0f990e5e2448481003a00bc1cb438387fa0c0424584810dae261c8ac839313c212242d18a0507050e5e076859d02ed0e4e4e189f30726345a1c1c489005e050c1c18d17120225021c1c38312820e144d44383872e0e0c4a44301841a1f443ee8a7080d701ac4c841bf94862a0c20c8a54835b24dc0338a4281eb106453240cd93ca03345234051841a181c0df8051060203d40a38489082a103c209802f0e8a06b4493914d0759095647b8254875b1dfc0a18ccb1aa6053c67341ad86021d1402880f5028e0ec42458481081e1ed43d78a1f04350146028830101ea051c00e802f0cc5014607a814700a20ec41068489081e00bc33d83ad028606b43da83c3043618cc186891f135a1f844d941ad8cf60c043a580f5028e12242408415082645340d6859e8cf7083430381bf91ce06fa303c051041a181c20288008cc745bc0774607860216d63a289948b37122424085a286030c042da89970603014410688d100a22884303859b132a1d343a88a1b060219ec33189d68c0f01444a8820c8b3708342cd865f041a181c1808751132a24e4028820d0ea226543ec46338ea2265420783c3061a247c4e1430181ea051c00e802f060203bc28880f5028e007401780ef0e9e01441d8820d0f5e1de449c87d8860303d402883b1081e104c4cb89d9066e1ce431987b506e2405447f8985060222b45094633841a014407a86330fb328a43ec8a168c671de40a384890902) (ReplayFast.packedGroup 6 0xd8600e836081fb007407e4481803a217a222c01d1c8510e600e8ff0883b00748004419803a22fa20ac01d1051104e00e901688230074854440f803a3f82204c01d2255101600e877a87eb007482b43e3803a3c321efc01d1de50efe00e84928067007401943b59c6638ba1d7c293222d0e9e05b9130871b4234868437d84fe3d9a19ac01d095a390c338829521190cce046805703450c867e09213111e19ac4d3430f9e4a226c7c291dd0b4d014e02080528603020420e40dd863a456406e850f0ab50afe22590ec84df003c8dd426b908a3c941394229898a0afc35d862d07ee321c04582b31402015c114870b1a163fb414d832d04bf097493442298452131431683f7190e0afc124824f8e16342a124c621085508a6262862d07ee321c1278c9119260afc35d8095013e340c02784b108a21034680825f060233e44e48603112e223c426885b1136290485c8cfb045201d435481d5258a09bc3fb824901f209aa180c25f1a02131431683f705660c0467f828d07e50c0667d86a905061c2c685842b0bde478c3ca863e857f00746818451098a0c0431683f71a1a342c6438077108e0acc31b808d20c2290444e8891061e33e489582b320c21eec42386370d5e01dc15f8d071f8210e46808d090b7a3f6a187c28f07e50c066818451098a18b41fb8d0d190e095442382b31fda341c31b9061011a0a4452087bb02f633ec67f889d087220d4684819b19ba376c91c42ed8d56158c1ac8135058d0956423864704a90afe24c8d06855b0d5c8cf4297a04e023a10ac28f134641e412c821505660eba135c1d505021aa415691be84bf00ec6804255803a1abc03b84ad0b4a3f1a127c6dd098a321a10ac6af13460acc378877903e227d20edc2150426076c3ab872e81af05741fa40d3845e1a344ef4053893e1aa40ea8f1d112e223c42d881f00a61fda001c0d70006034a0dac327067e0d1c80581b480c70074031423b9e6225e42c44227803a2f3483787ca843f43744ef8ba88433117c882420d81de153407341ad84561bba07ac4690ed501466438d8b014e35d2018c49d125900be66b8cc504fa331a015c46b0ab50076106801d005e183c0158a16805f00c43a2801d132a095447b8a1680571fbc510402593da396200ec20d005600743ee8024803b00ac00e820d0a9e152c3ee892900ce28ba015c031003a1d3c4ca820d14ea1fbc54a854f0a9606b200ec20d003a00c452387dd0fde29542da8a4c804b1f5c536401d803a009401882d3005e00ac10687d712dd00ae39b8681047a3cf44ca820d0e9a1d443b887ef14ca27940f28d21240a087a012c02f003a0b4c918823d09e600c40128a6d09a200ac79e909d132a1d343a88771057e29ec4f581e51a4238f49028a0113a20b8c6da83bd00fa25ec299917a805700bc53684d1003a0b4c918823d006210542098a950fba0144015865f043203d478d86a080571054208802b0ca9086600e82d3246200bc5368a950fba00c411e84d100a21054209865f0d1629ec07a872f0ea21dc44f581bf83ca347207ac41508221dcc3bf83e3140627441ef871c80a32a5424586ed04762a1a017c01d00621d141068995005e1f740288a430aa2019449b405180d20072017c745132a1dac017841508261cbc3bf877314ea29a44fd86e305da014434a8069145d0146534876b047a1a7453285450e7e0df426e8a58805f014410684f3082217c434781bf0fba03d4517401d8062122c2408415004a1044106824f068e007401782db14021bc43778ef5213a218c34984d70a820fda017c34700621224012802f0802101c1df83a702860864115880b036a41ec0c88404843300c41a38401077a122c20a84110de21bbc3bc822f10c61a3410c825e803b00c479e801d044e3ff448c801d044e009414e8300844f1d8c20480311e7a0b7416d8953244624641908d3b04d61f5c505401d806213cc11382dd052e488c16e82db08123cf400e830f13a227544e681b30dc60964191c0e11ac10c3e2048f3d061e0c863738748852f01444dd81b30d321a5c14b430f9ac2038412c876b140609ac69d40e19a4a09fc69d401d8912105400e8413005e0dc41dc83fd077e45340778143064225144a4896112da03844a042279ffa1112070c6e3044e0382180cf2b14550a5e4db8419135d093e106824f134a264401887ef0b6a2672127c20d0fba264211dc6e31b1500c618092310902122c018823b076a1b5c1278e58843f29b410f89c6847700c419f823b049e48c472c423b8916120436890450dad08862628f30806300c44c341af8df6353a035c739035d00c6127803106e2454c1804031871a00c4841923100d500c62458481006201ac26b82210da20a5a015c48b003a00ac012802f08221da419a86ec84431a54318406b871a122c24082210da218c434a806b047508861c6824f081e1044191822108d6248c343830f0cf90886191806b04410c3e51989dd05a6079435e8e3e84430e344d089ef14fe0b4c199874103ca19941104031871a093c2408415081e00c400e82170e8e01ac4d082d31a7e0a4c315869509ae396214bc24f052d086620a8031003a104c1878218871b0e34127822b06021e241a38979056d11169188a2288131054208865c871b0094795923107190cde1948408835f0cdc0d7915c88130cac1334405804a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xedc0be804f1e86329c6558ca100ea13d427f8c9e82fb3f242288f43194e1cdc6558ca1196609fc1ac81530ac611cc65e88bb02f90ede09e8fc9001a10340278f43194e32ac650807509ea3cdc64f4399827a3f240068cb0827b04f48d34245813a08a209ec13d1e62022c484897923d23cc409e8245055b1cfc1b580d6848b3cc4045897906d20a54122809f1a7e338c68a8d2904fe462a122c2951aae351413d8ceb1a3a34c41228359170e0d1c16a8bd8827b0ab4798808b12f2112c1568f31031a0224010813d052a27841b5839904621c8c345831d076e06f404f8d3f08a2345443f8d28837b027c663413d827a05140af857b0af20a540de8398876f3cc4156818d011625e41db844b87f6049492d43b7999e3cc40448021052a355c2cd83990c2e182c18e923713c208c43458d1d1a62359c227887e87331b4c846907086c3056c27d83b6857f01d427a42ad9e621abc2068335055a027c6638d1519c634a46a3803d009e01cc05281d509320afc3fb8d411176119c2d286951a910b0e2258584855b3514798808b12f20cd420682ad07f6333c6758d1d1a62360c027803900e602940ea87fb106e0ad40bd911a855b05dc4808d57052a09ec16182d505a62bac578886115a1003603d800d0c360ab479883f7051e467c83c8259246642347e9815d21a10ab6006807b0d5e3cc41fb828f05de41e412c9233090e12b430f8361046218dc04a807b1e62268c17890790f1a42041f282ad097a359c6ab8ceb1b0629ac22781530732448444d887c801b025400644f5807a07541ac827f0ce2029433d417d8baa05f215fd1f7057d0036635800d0d5e3d1c8ba829107fa1af42cd91831ace164427a8ccf02d203fc7b645918522460c35e815f1eda13e689a857b24f513d66758d83089e07ca1dbc8d7076e225c03290f881ab15c47c6400d80f60fdc45f8f4700f600346b384ff1aae19f42388cea801b22fc6c18d571e8e4acc0068d1d01aa219c6c2855f02ba04a422780bd0082325464b82bd097a01c432f840d0d761b740908d3103aa09fc6c68797098e13cc27c84f5201203ac1788f170bde17dc2c8884503d208f434d8637224222742d388f111d61c6a2c8c055097a01c4206889b103e1fdc21b86ad1f3103566ab8ceb1a62158c0a9835904fe284443e88bb1b1a1e5c1cd87f50b21003668e8041199e056c27d82f7089e235c1db8897112a0194426882701aa00340f488e784fe34c245fc07b07ee3cdc45f48d194d633aa45fc07b0a02355c2c4c67d19d5085612a821488e31abc454861908ce1624468818b1dd61a7c45f84708b131abc4548619095640c4153846702f210b400c801b21a216242bd8fb08e7b0acc0cd857720c2278439e48d18c3212ac1538467085a006400d85890e9e3ec43bf92368cfb01cc2068d1d199e34c4658803d014a0d640ea827f0cf9230e1599061095a01dc11344739dfa3c9444d84732455220e0a98cea88f74a2c441847a8fdb20d442a87ec866b3f4419a40d7831a035a2a3c41b0a8d22fe32691ec90eb172c6c643af8ac600dc24e84fb089e177c46b8d57112a0ebc7908fba90e305a453e485f8e561c8c29047718ee23e6c40448298342037c725909e90430adc377480180f240dc1df47f3a52e0e5a3f0c49d242511ce239829d1fc919ce570867315c91f6e01984ef01751f66010813c84f709ec1428e3a8f8345a4742824b1c791e268b487b68ef7111400e88fc8ee70f7c10f45298d5e12ac03b82770ee614a484f82cd0cde42723b9cd1d04f234c228dc16b0242011c254851b253e27a42498baa8ee31abc1498f9c8e8304843a04763861a05a48724757919244c23a9c29324ed1d263e28dd88dbf32d436f8d98867b3ec43e2833c8e8f3ffc147810919591d0628a91ee8e7f15ec7b4473989e615520a0c15f06ce0502360c6c119e11cde24b84991ad1160600c8dbe8a8301d401d84991122169c7b585410b0221c238ed0d71139137635984dc8dc72274890433b88ce3a520a6c14d0ac60cea348c4970ff9169e2b085a68cbb40d42144165895a14440b2865c8b4b18642558467085a006c00b82a70a261abc2c485a5115104ae2b5807720d204ac9558fda8a1f1b8c65645018d5e1a5c25681610ae2422c7e285a30a02143c348471388ce156a373c6fb0e0a36a2371cfc91ae11b7e7e48d9c8daf3f246d546c190ce335235ec29121951a562e4855f0d291a76206881f11361b7a34bc4ad0f5a05b47e286d08d2b12ac30c88a91e1e10a2349cfb1054d1a463d090d10e5e00b42c4468d829e4492343c6b50d0919f602a86710cf71ffc23e91388baf175c1144671829e029403981d506b21fec41b8ef68ccb29241e192448cbb289c86c893123c919568fd905e8c8b44d4920463f824248f226ec575077d0bb60a982ec883715d435b83be866b12b43578255088a0cd420d84dc87d312b42f183e88c6720d442a929c8c6314f42aa460f8ad60efa0c1c03d0305178e3d38e5e87d30fa47f741af8e2606ba2dac6091e11169e35688708b4b10142a3400385ee000a2c4c6471c91151e78983be8a83125c21090bf0e7e13d42f1414b82962822299c07320d51476372827f202513763d686d089af0a443d1909e885710ac1fb401d803a151a249c01d0a39122e00e8f90891300747c94317803a0c5a192c01d0649) (ReplayFast.packedGroup 6 0xcc206bc09f1a81031614781088147028c0098f31095a3bfc10e80968147003421980131e623ffc49180a3211e0ff435e9233056208f404a8cad19663db406b80c5193d035e01d804f11ae0b0c44c8ca101ab20540af818b133d0316021830d02d2242487140a380263cc47ff8737001a10cc2358923012a32b46598ca7195600ec0518c9f018a32841ac836909a230aa062c043196632b439b8867196a32f42e4855f0f2e18fc88e40a389f6235c0ad88951e42244c65e403f8b96157c01ac4fb007e0ea2009c00d086600d404580a300260314131892308d625e41fd833f0f822e7c16a8d44818b004c051800d086611ac4918263052a03146ab87c1171209ec6a240c5813e0a5418782631a2a1edc694827f1711030618787b71a2a352c6948d410e6e07c2009c03501160354009816912f224248f34013806a035435780771fb61574051808b001a1034219833f0f8225e406b83fb1a8a333c6758d311a3a03042948073014a013c01b81d50ffe1fdc009884d101a20e40f4806d018a0444098817b03a10cfe051800d066b027c1988d4a85e31eb438f40d7831a022400a84ab12f220041fd842d0862153492d40d58956028c01a800d01aa0a5406b836905e2355c13187c11a8a09ec4688b8685e3028c18780350956035406b836901460a540068263013e1e2468a8d2919c609fc1ac8b8681af057421c80d681ab028c006803505e234746ab800d0f82013c14a82630d5e01dc7ed840d086635142948ccf1a6225fc17b84f5170a035467542f185e20c3e04f8d3e85e306f414a82630d5e01dc7ed855d081a013c04f80371a2a1edc69482f70ce209fc6718b8501ab40dc18e87512159028e01a808b001a10cc159884720d2496483040359e62003421986af0146248c06a82f122ea0a441fe86bd02d221dc14e82b104ca43341a081c901d60f441e4817b09e61e8c1b7927d006a09546588d6721be4acc83142f181aa028c00682f11aae3d0c21989231ace361c69885ff049609fc0ea87671e6e4aca178c00d0146035479b8433124602547a18cad196e329c6558737049607c206ac00d01461abc06a917505220ff435e8877053a0ac4866843312463d0c12a8cb1199e361c6b381b525663f040af888f0392205c91a425b9f7e465206ac00d0866028c491840d04b6355c658807100aa359c667803f1e86361c698858905ee17fc125827f21ea459c24a92b30142035212dc00d0866028c49184c91e8602546568cab193e32dc65382f7049609fc1d640a3801a12ac05188890c22096c14883fd0d7a05a426b88770562099486683410a3e03aa12dc00d0956028c44485ef008a096c6ab8f370a2a048431481ed9e86361c6988cb11b0633ac01c824b04fe07541ac815303da284442240a38956028c14884d71e22427c12d800d08661abc6c681a10cde1f2c166425b801a095645c821d812a045638a8cbc814712ac00682bd0d5e087405180c188a6361a051cd57035610347a18c97192a361c6678d3119621624027824b00720bdc03a827f03aa12f41f1882b03d236146c1884510962134427855f09c6056c792889b11561fdc4408f21102642e489080a300da18e431e811501820954237830f062a1eec03e85bb0b0e172c9314255902e157c25e8075114e163c2c986ad0b5e1e640418721054a21ca10ec451001a12ac20686af1e8602546558c9f196e329c027824b00720bdc03a827f03aa13d40f48ca1108a212c42683e310561fdc7908813196a32cc036855f0b9212640ad80c10b1d07c613f9178836b33ac6b38d83089a07ca0bec4ad01ab058406a413d80fa4a7207fc2471a61003607f861b001a10ac8d3400d81fe186c0069181011625e419a832904b60cec031813d08a2027c6a08d4702fa49040c681bd0112235c805888f067218120becd3f12f2096c1948ce30b1a331c021830b072e20cc10b8089038648a209ec0ff0676359c07f800d23020cd4045861b12f2096c09e818d011a02240da900b0686074209ec61b12f2096c031813d0086047c1858397042e022401690e5038620ca09ecd83120233ac1d78cce80c70a4c82e400d81fe186c0ef800d0cbe103435786bb1e620a3c177919f210241e44d18259230642342438495095a010c0f892230f1a27d47e982e300c61de436382310c6e32c42588451224222743a38c8d191e32ac6538cb3194222f42a0815321a903fe07f813d086609141fb82b3011a41840458a0100ae0cb477582e706920d2c19f8fed0522278400a802104aa01dc3578d8d02fa1cf45e6822702863f6c366814702f21a84076844909e6360c6828d671b0a4adc81e417d951605d454e85bd043a1b3c22240ff827a3f2400683991e8605f414886bd230600e47b680ff1942057c27c40ff8d7a0a448c186af1f923db48ba8cb30dba166c28783fd0586327c0b480fe82fb04f40be83b708e20edc0be8399027a3f24006865f0dba11447a187371956143c6598039194e075413f8361193e219c0ae86df0b92157c225911d05e213cc8c192a924f1112e3cb8cbc85e31abc7e48cb30dba197c43386df0abe02c40ae8cab194e09fc0ea8079223a13cc09080eb201232f41788f170bde112c3688483226a050c77589e10d361bc461d812c88971b3c20289f486c300e417b8360876f14040bec3990d5e04f47e4800d081a)) (q (ReplayFast.packedGroup 6 0x42c40778543041a110213dc2a505d10996132829484e709cc5f0838f18360dec614405d80da09ac02e82f304f504b67d6812d07061f8c62742f3850a099614786d3211a214413282e884f701b41358295016a01e413d82a584ae40141ef427b80da09ac05a827b051e0a8617482e307fe070c0e382b1200a3ea41964295851e1b4c846821304cb4a5c50a86c6816b0a3c00c802d016a099213dc26b00da1abc147901f04f618947e59135028627843b4832d252e3f7a02ec06d203e057402e4285851e1894103824305d109ee1c686d284e70f941ba8be084d744fc1fb405d8162010c147820501de039c10685430882008c02e8265a52e0842131d04f200a1102102c0b100f20c4c1858fcb21a2401420986d283e3031403641ef8ba20ed207fc7a90db1000642688250001035e0f78ba0806b056c01a40c183aa09fc1b040bf856608ec055406d8182347403680c1001a35d2036c0bf1e620b0c03640bf92ee01b2054cfcb200d01b6060806d0152359c06b84cd017e3cc206bc0c11aae239c06080ff196201346ab8d87049600e4054814919d601b46b384ad1e62035c6988d8506b215940c284c103e2053c8068cce83e31abc3198133103220ec041884d053a41b483085ef213a1b4207fc0c1015201b46b380bf895a0d72055d09d20c102a60548f31015203043e0826300da359c05584ab1a8a1abc22280bf234e022c698897907f623cc0bd90a3053a33ac2ae8d8301fe403421240ff84f200e41b28169199e0ad441d8efd109a216c45d906d1f0a17bc23780fe83df2efc3ea8bc0815703046a28d57050a3cc48d388f3031a34c40558cea83db05a453c40ab86b20a541b48b86815301b40608d67015209dc18780c10d5e12ac788880119d617bc6c18d85227e32c402684c1030a0fdc0f68d5709ae1af41fe836f053a0ac443b808304ca0d0440c83c9106a05a415a8cce815301b40608d67061e01b40608d670956361c12580391b0636142af913f1962013426083f7017e33ac0c280a905221af4788829d0bde34c448a8082815303046758cb1009a01c46c3824b0072325464b8d831aae054c69881ed03aa0d6400785fd0be628440998633108a20ec41b881903d2216c3fd808305e609cc05480ab05420a94356847681ff116c07f40bf88b602fa07fc4ab0da2081421440bf89561abc03c88011fb61b442168429002a1d3c22186511f9501b6060806d0292361c6758457017e35147988d31118a09e423785ff13b6211479291a31f0902fe12584cd1aae34c413f80bf08de09ea05fc04103aa0f741ac826a80db03046c18d8708ae01b407f8d4480db4acc0608d870ffa226440a888f112e213422b824b0bfe010420b840b227e32c4038804d00da0fdc0888d3103e207546ab81ef0fee02fc9468cce84f71ff444b884d0bfe276c69840c1801a030468d80c104f6030489f8f4286bb11142b7856d0751035e26686af083215ac1cb80270c4618441ae833f0f424742060c0d7001a08f406b800d018201dc20c88c305fd035e06080d70c9608c4204801f11e909563118611002e248420740d784aa0e6406084ad088a44fc2b7856d01ae0ea681a81b0873303041cc913f06690e667988039099a22e41258691112e02544268cab194e09fc1ee4397883200a401386af095a1b443d387a11ff20cfe464872e84f7027c68a423b8566111447d85bd20c104560bd8a668183030443580c104f644fc04f8d46818309ec08a805b0116280406089771021030604f809d0c5a23cc0c68ce3047605ec32f8459067e35040609189063606f219fc09f221e35242e484b311e60634671817b0956116c7b091052336331a183c169060d0456798827b012a045465b82c391ea0174161433182b64a2a187d10d08b6005400f884285874014775876f11d109ee006827b05860bfe04f8d42858700346bb82c31af241a412242c38abe172425986af05661bc43dd809d011a08a40bd818d02121af42dd8d2f19d209dc6aa88c702a61fb213dc00d047b025465741a38346022210ec00d0131055695e8d1a81ab13ec17f40a383261e1a04ccd75195e02646a14013896612dc6e3400d8026035400680c5234d003600991a7014603540458077001a10cc1598a0120c2015c1968155124608f4204821c847b0a441fc82e4843b355c0f8cd1d1b0e34c46c18d670496075413f87e082ab003406a808b0866211c32c872d140200544ef82b320c2023435780a300ee004c2558fdb111210b421886d1252216f42cb854d02aa05e46828ccf1b0a360c08985cd1541028e00980a281ab004c1fb40a388660912009c00d0146004c6c380d5018a35140dac7171b1903560098f310d5e03548ba84ad22063bfc00684331ffe11ac49180a31b1a28543d08d57036a33ac53589f70832427461587dd186106d63a1817c81ab003421980131e623ffc49180a31962361c02a81f1211e0ff435e92331eda08f406a8ccf0233010c18681690232438a06acd670076360c46b81b501aa22620f8c0a300263ffc6b3803b1b060034219846b1246355c0f880431b1a1e5c10e8ceb06d229ac6178121156601945cb9297036602bc61690f30fae1ecc3bc8c30843b219c6c2863f098d07c69598d83199e235c0ad85df111e33ac44d8db90a4636343cb90c907b1028e00680130146031419a418b813e) (ReplayFast.packedGroup 6 0x172081c173074a48da077c4e900da017484780afa00a412419640a380ba01b42418293203e028c3d487a30d9239a4016872f0a5e4a0a051c05d014605a48d380ef00da017414986d30d5e028c0b484870906069c1868043015e0fc4152811b14b60ba472d8023074a0fe40dc853f065a1e2c3cf810f0dd60fcc0d240ef80ba028c0b4806d05261b4c8d384e900da121c14980af054a296c011844105d20fe4131832d02063ea2051c06d00ba0a4c18680ef079e121c24181a70086407c35786d3014618943b483f101663d52077c05d00da0c3414986c90529028e357805d00da0c3414983d101460d8407740a380ba01b4149830d07a2028c05783f903e2069417941a7861a010c8d580b102c628c488483f1041a451c2a182631e8a44140d343658c4a407c3578547091e0d94898423580ee016c3ed844481df0d8c077421184e608d2077c04301de083487284e91e6608440118f8086cb14dc2e14205840a07da1b1c019236d0d861a380f2815301e4054413b8276355a1aec76906590d063b48266866b202c378415b8386056a131c4e904c50a16142839518220e1461043138fde1fd4626430f861e32043f88c48861f1fac3f487e3188d0b263e887e918950a8622c84551d610a165988b1706fe2c32132d0251e61098620081d284872fec5fc87e717c508b652f87cf177908161a080de83ef1d6c6a841db8a2e03aa0ecc67f1f1e32043ea8c46836b06d46118c36836b06d41c5837f184d06d66098379183106b619381d901e6085a0adc8f31e61050e0ca8f30827f1da415b86f080df1bac03784e5088d017602e83351a8a06d46c340ab8156355a079c33704ce3bd40d6406f8e9e3dd202ec05d00de01b41478109050a03ca09dcd8302b6333a079c28f03b61b4a02ec06f00da09ac14780af02420c2c802805d0276081c07280f305c504ee036830b200a048414780af00863bfc24383f507e207dc1968fa901cb070c174405d80da01bc185900504d6048414780af008601746ab901f040a03a41b48dd70156039420981b922ae251c3bc826119390396036830b200a0a3c05780431dfe121c01981f70626361a055c8831b0501be036826b051e0174072814300de05dc03c80b5054a0a82037c06d051e04246ab806f027e2854121837710162564830406f851e04240378a1504860ddc94b880b032602aa037c28f0d5e455c8c9813b06da01bc480413b93c20da409d8769054a3f7c3dc413f851e464c116813f1201090e14782c8845b0a3c8c9836d06d204fe05a813e82870394036826b051e042402e8d570da642341328213142a05dc94b8377101641841b0909c81cb01b4135828f00ba010c05780a301ca0484076814304ae0a9480291571bae06e43bc88651b19050e021821105d20b8c01183ff038603ca072c26b00da3ffc14780af00ba1b4c8ce90b104261e34128929706c6242460b84f31f52098c2248d671b0636146c6803b098d037e6c188751b0901be05a814280bb1abc036805d00de189406f8177008608b406d80e503fa252c1859005090212448ab858b0ef20f9c3b4832d0a6a155a116c06d00ba037c0bb804304d60a3c057822d07fe070c0e390051f523db439a422d80da0a3c02e80df02ee02bc037913f05d20a948ab81a10ea906e6282913081e73ea47b640df81be01b40378625227e0a3c121805d00da0da407980df120201bc312826b203e06e41ba929710c214ec0c99061045a170a0dcc06d051e06e2079c0df00da01bc312913f051e03cc121c207048621da06fc06d008601bc135830f03fa0a3c10380af06164014019913f01be1d52181c20705d103ce02e826b00de0c3c480806d035644fc1478fff03be0da41b2837503f2082494b886101e6418484e87cb22ae1cac07e8f8906ba0e4457a8aed06062a6a1bac28f06ea0b2636482c907de1014014821086eb0d741b6c39115fe1ccc577436592020ddc6b1887703f2082494b81bb10da122c07e81c8861f01b414780a3808602bc073820d09d22422037c26b00ba01b41478eff090e01bc18781770086467405783f101460cb21b1c251252e028e48480a2861f01bc036828f0da63bfc243826b06c61d4418782431f6e20c2187c043233a02bc1f8830f03263d121b1c06f00da0a3c846826b04264a5c1b0c53b0326170a0dcc37706b901be036828f0da644fc03781db03710d766b187151ab9076e3a882431062095c43b41b980ba01bc0bb806d051e1b4c1b6826b227e1abc7ff90b104264a5c84e86f105b60ddc29a8441012a11246de8dbb1b5a07cc6d8406f837201b4147919d00863bfc243826b00ba44fc057900507e20fd419689091f522424802828f038601bc13182e905ca111c0fb86eb1cb6152c0ed43418b9e17546c741db9e0a1d520dcc06d051e4674021805d0da60db477f8487227e0a54057900506820c3c1f88033037243bc13181f70caa152c28281db0ef2457c1ae85cf0b92365a1aec35d10f20e0461a8b990d020d8a1aed0a502a633da1a0c06d051e0a548ce804300ba3bfc243913f015e4014187803307e243bc13181f70caa152c1a083131b4a173c6cc4313862619ca1a0cadf00ca2a82189c6810cee2d4a14ac043239a0a52057c043004200b4057929704220c2c1968f6d1e9d0c3e02183f105e70cb480285350236043a14ac04321ca))) (q (q (ReplayFast.packedGroup 6 0xd2c86e41038d5e007c241806d059a1b343e291310a5a04244c191a681e7007c03680e501e603de3578361051e0b6c1288fd90da503ce00f806d001a043403786af003e12ac23584ad00da03940068625059a0d7c3e2809922620fdc6bd91d50a5a0ff407b90c912020f6a072c06f003e01b4357810300ee1064072846b09563ffc404862706ae107436c854d052605dc39891a681cb01b435780e500de040c00f800d0da60a3c14980b7028607fc0798201035a0d3c16286590e520dac6aa818b036a02fc75f4143801a007c03686d3051e02dc8d390dd07ce402c83d40e580da1894309806f020601dc00f86af0a8e0b3407286cd0f8a050c8d381950292081c83d8021254e0dbc45b82108293040c357806d0c2601dc03786250a8e1b3400f82cd0f8a039420c800d032a0524044902500420c2c1a18305254e05dc0e4414986c64a9c1b788b70291050e00f884701a60ba2081c06d003e003408686af028601b400f800d0406081c166809902b6040c1fb415b93c205261398d54821b0434369414380da007c0068877021b0a3c04c4107803e0872082c4ed014503fe35782cc80df01bc00f800d01fb0bfc6ba40ef88923a5449140b79d72027c741406f80da3ffc00f828f0d5e1b4c166862522ae0034084892308d61f2c39589251af602dc03783f707fa03bc07b80fd040e087c5d4823705c503f61428d5481ef071c2ac40ef8a7a0434083832b0ee501be6bd846b00de0ba410383cb1aa902de1af80fc81470c9429e406f84e6081c5d482e1046e087a00fc01f00de10fc325909d046101be00f86af00da186c83c864b12ee20841298ff6803f007c037841901463d22059c6690801028e00f806f0832009c256806d203e3bfc88186250f420cfa037c0a300de469a051c26b00df01b400f86af095a407c05187a70f423914733806f0e5d028e00f80a3095a01b477f80b3203e056c87440b380da028c059801f095a3bfc0a486af016e07fc19b820103ea292411a826903520d048a481d1213a2f348e340b7803e028c35784ad016e1e9c36840b780da1abc3a9901f1cce214c00b80290cea085c18c8943126a0742059c01f0d5e12b436a40a3803e028c0368625203e399c7a48852814701b431284ad203e1abc88187a11c8a399c898806f87ae009c7eb405d816e02cc0828ec71c45007e036805d05261abc03786d500da01bc00f80a30ef63cc2072c57311b501be00f91a700da0174037801f0146120c149901f0da61ea43d1872f0a6e0392037c01f234e01b4051801f00de1f148988537090603960a185c2817f1fa4189406f89061abc3b486f120ce0ada00fc05d01461abc036901f017e135c77f9103047644c431283650a6e15cc2a385c1004e007c278806f07ee0ff40c99297131902fe03680a300ba09ac2418293203e02fc36991650f521e8c397853701ee243c2e140bf8d5e0a4c80f86250d9202fc2a989fd06ce1d0a05fc483017e1da40fd85c1211e413a05fc3fd0f8a040c1b7872f040e0f3429b80e50b8502a652f87d30fca2f2a051c05d017e028c07780a901fe016c0b984f7034505ce1fd902481ff3cc405fc0a900da01740519103017e0ff41fb40b783de1fe471440a9815202dc0fb40ef80da0174149901f0d5e01e480385790af63f2c89880fe816f01b402e829301461abc36a80a900da017405180b70f4620a4898900709de3cc402d83df213a03ba082c5d30b963882077c20501dd02de051806d00ba0a4c84f40b38bb638cc2e78e2a815301b480f80a31dfe1894054805d09ae44c488180bf1ffe041405b81a5016601b414982e902e64a5c2478539250506961fb8755214a359c6fa81f31c150416082806d01463bfc02e84d72262090480384ef02e701b4149827a820b01b40518eff00ba0a4c07ec1bb05d1028e036805d05261abc05187a30d9203f41dc87cb04261da4378834705b6099a07ec0a3213a03f408291a6821f0f9c4838212820b017405187a90d5e1e8c036901f01fa1cbc3648483052604141a082131fa62a4c1e2852f08824804278410580ba028c03680fd0d92018c0d98f0503ed03f635780a30de20174364806d22ca17741598f0501771d546c640b58b92367a051c0a30906121c036805d0526407c35786d30c4a02d418281fd041e02ec1d08317200a00cc07e810504ca101a082c35f0f961cac1558557020e436c94340fd8d5e1da43c583a7065902ee08291a700ba01b414980a30da602d418281fd041e0414087901f124a0f9c1e6815f090e40143e580330e562f5415580bb01fa155a087c3e7021d0416036805d05261b4c18180b580da017414986af016a04141b080f307960d3c492810f825a07da082c0b5234e017405a810507f60992082c05d00da02d414983cb124a08140fb80efa4e60b4c6a28715102102de1508d8c816b01b402e82930da61abc051848701de095c08782a5252e401405a80b7020a05cc8988089079e0f443c28334821f01b4077825104ae017414986d303f20824357848707fa040c3788f6d091203f40e8410387fa0f2c3c2810281df01b402e82930da61abc05184ab01de3e2439581030f96264a081c3fd04b503be036805d05260d8c36986250d5e028c80f80ef021e0ba41fc835f034a040c1e78925132506960d280f72386155a0d2c10b08764a1a087c06d2466) (ReplayFast.packedGroup 6 0x133c2e7817d05ba13f415384670a9e2ae20bec46702850596028800d0e2a368c0b28f970d6620bc02886190da63e6c153416f9df2234c45440ff81fe25f462441658e0a1c54028800d05f2368a028c05102ca3612028c051003a469a028c1a502ca007402881a91aae0fac25685d3001a362c3de816f00ee06b40be8411199e044c62590e7157d06ce288895c835b00340d48d571b1606b41478ceb1a3a34c48ec888d015906b60d4800d1aae362c3de83eb095a174c00682fd18962a745bd817f19d506a614885d301c21ef425f922d19d603bc1ad8cce80a3059402880e103031c1c6a24051835200740d285d302ca003403681ad01c21bfc0c080511b06361c698855f097e102c03a86ab08fe232c2db852308c644120c0c5d31a6212fc20580750d56360c658855f03021f0a0d6c7bd1b1506a60b28d66834b00740b28d0483170bf45fe417d9df21f1c3c183be82e70af48d3416f803a0fda0b2c01d001a1c14020c09d1a1d007e2568f8a803b00746c2801d001a1c146ce401d80821c1c0b98041003e1bfc0be818b003a35146ab84ad08163e2c6c38d3119d600ec8c08d1d00023cdc667401d801a05bc0b2801c831705f40b98041003e062c0d28d450dfe361c8c08d831aae12fc24e855f081635d46988d1d089e069e0ea827f0d563de47d286e50dc5069602086ff02e6007c6a28d8703270a448c386bc831705f420580410dfe05cc00f8d871a8a12fc8c791812146460c14e827700da360c6988f7b1a39061e8c78291230505f66b381738e0a0106070809f001a01046c540e1801a362a020c01f001a061c070817d1ae2077c00f800d1ac2010479b8cd8808334ec020840b0002221c67a400185ee09fc2b2867106b2053c77b883b000220da070c00d02e635c402081df08aa365469d8d6101c21e5c26384fb19b2062c1568cf48317125c0a9928b080622ea0c3c01f001a1c546a7800d05221af415791851b4505f600f8173801a353c00687151a4a46046d1416582da1eb425690cf0d2d007e00f8f3082931aac694401f802e007c0b78165002e007c0b781491962013468e8ccf1ace01042058071001a362c6ab8d3103aa09fc15f8f6719d6215c0be80a10ff505c604a8cba82df12b43d6816d0522464c2d1401f80da005c00681491ace102c7a18d831962362c6c2855f02de355c00f8d3082df003414883fd0d7a21dc11582ba829300340a4401f8986075435582a904fe3de200ec01d003e3a143838ed2821f09dc0874017802e3cc2078c16b1492048418582608177118c0574017801a005c05d828f0c3609648c1861f24660b8c7d080f0817702ec006810d821a362c0adc6ff1b0d052604a87051975050e62187df18c9043638a891c802f005c83c8f3080db4acc39b8d66802f3cc405d80171b0e003437f8d8a802f0a3c00b86d2803f1bfc38b8e86803b1c640c587051d11005e38a8096801b01b400b801d003e003410a80fc821312841374107894246ea003c4bb000d036e03980da820b006408240ff8fd60b2207bc4ad0bc503ce3b08f0a81df05bc0b840e588c63fd2003c40d000d036e20584de81a70a0436240c588ba146205bc45722e502ce2618e408027004c75b84c11b89026624581a880df35540a98ce880c7160406d833880531274180401d801a007c11e8d74802f01bc036801709562024084800d003e01b400b8fff0131005e00f800d00de005c05b80770832031200bc06f016e1eb4256801d00da018c20c80170052034c77f80b281a71064013806f0f4201b43098756816f01b4006801f00de034c03b80ef01ca02da077c01f001a01bc06980c581de01b405bc01d018a1dac357846b016e0d8486e40ef8d9203fa069c00d003e034c04c40e58d5e184c31286c90a8d034e031800d003e01bc00e876b00da03bc2358d7b01a6437416282db04a2218c3a4872507ee0ff43d940d38d5e184c31286c90a8e28e434086671312034c51a4063801a007c04c806d051e0074006801f00de1abc2358d7b00c6043416d923e80c7007400f806f213a018c06982db0de5018e00f800d00de00740368d7b08d60a3c3b580e5043d007607b806f00da018c25580f300ee007420c877081e7018c0368fff020d018e07b800d003e01bc031841903423602031c143001a007c2358099016e01b400f806f01e603dc03190dd058a0cdc117886314ae1c9439487b30526423485891a724121bac833406387ce17740d9874500c6084c3d986cf0039050e00f800d1b02007c03680f3051e11ac0068d7b021a01bc0d982c51e0a1bac172410d84260f9c86e40f7801a007c03780f71b0206cc081d09d1e0903de08180f7001a007c037806d0956202404c810980ee111420285970ee1040e079800d003e040c23590dd1af5040e07b80f3001a007c037806d07ce17743a282130652018c1a886cf1b0206840838445080a11ac3d9856d0b2e18c207bd07f00d903ce006801f00de01b435786130c4e189436480f70a8e03cc0d980d301de11ac51c81871af503ce357806f0d9201b4309862501ee151c03b80f281ff1abc2228bcd059903de037909d003e03fa079c06f0d9621da072c2b105c501be03786af01ca03cc368877b00d903ce03680e522063cc2072c0e5003e01b407b80f3003e12ac235806d01ca01bc00681030da60a3c1498401016e)) (q (ReplayFast.packedGroup 6 0x3cdc415891b0e02348466a8d3719e2060c6ae412b898a04ac11e4165848a05940bb8da70e16368a0bbc1650df605e20b2c0dd02ca05dc2818d2482ef35fc02784b1081a369c24d80dd007242540db882b1b3a336467a80a50aca3df469d41658a061bec6be8d23081a013c6db81b71056183430e8cd719e6399c4e0816d1abe060c69c40dd82ee131406e8d8f02ca365a0bbc2631b2503762628d771b2a425423a40c5847602bc0bb80dd018905be25a8ee2818b05bc03b81ad018a098206ec17702de1aec06286fb0081031622e8aa70c92193c03b80c52156242c32084a9231e0ffc12e86b9080a1c7c2d180dd106505de1318d93145a09948c7911507fe403422d8fcf154e094c0bb4265a21e28b2131c6fb1b2909560c791a8847702bc11b886b012a32e4417820e846f1bec0b8421f8f3a116c12a81b082b705b40ad42158dce369a107ccb70e0232ea0fcc93b098a36640b28da482b7179434240af815e07e40ad41a593fa087a0adc0af1a8206940ad80af098a03f40d4820f042a338c2b184c5234e01dc24c84ab046e352483d84dd002a3e1c40880071a5108de671856300e6114425884990b921c046a582a709fe13cc103858f0d3a22ea107c1a9098a469c10782158df63532107c4ab031a1c046a584670c3210b400a808882b7056c0578d4082b702bc0d2815b03f313140068e5882b7056c0fc42078afe1d7466341f9a2e2426c88a8d4d00b641ec02d80770afe116c55391050a5e07e47ed857d216a3caa0fcc4ab0d663ecc32e41a5815e088205ac3fd03f1017e107805e815f081c0d28237016a02bc11d86fb04c6116c882852f0a6a243402d809d03460854686426388b644142918aa7121a1b742bf82530df623cc0bd9115096a098c2e48d9a84a7428c88a8077030e42d42f382528477116c882852f0a6a2a9c486805b0dba13140228515201a10bc11d8dcb034616d4794423ba31e049418342158956085494840af896a1b7404e90a3053a116c48680af19fe33ec7198d090d56157c8a188c710aa0c5437d8cf91d2a3432057c45b154e428c15780af0afe445484383ff047605dc0e942639b3633cc2dc8cd684c3027468642538afa3f6a10ac4ab0c46085211dc45b008a1454806842f1e52188414d9182846f13141fb86fb046d017e12d805e846f08ec05a8237012a32e465380750d56002464f8cab08ba3a5465282f7054613cc24c825b01c2144c65a88a9063a17243c689e30b59017e22d910d0a623dfc00a805f1e4e195c2168729090621a211dc6fb04a608ea12dc45d221a14c478c425385f20a1a120c6f71b3108762368533113902d610e86fb016a08ee38087051b4905e63808da0816b02d40bc421f8aee20b44f09066816b131423a909508ce087c228840d0dba12642bf86e7095613fc1538619067613cc289842d063a00543e690c1042e02d40bb890106d2253c5998b0d162e1c14370837f0b5a367a10fc2f90dcd05e62bf82410452175c11d821f1afa355427f82a7067633340bc85131a360bdc18e8b0e8483131484a8d7d047b35e40b28d8084770be46be421d8df6087411bc0950e0232da10ec467098a08f42288095197213fc153833b05f23d0c64f851319560c7417b84d1183908567f78800834b085410e8041034a085210fc1591aa9069615981a5043b0874118821e846b1c2c91982591b4507de0c681f684631c2c6d1822f8e1e1b5a10fc21f045742546ce421f9b4e087c9578da2843f16a426281650dad087610e80cd843e1c2c7e48903031a44fc6bd8cf11a6e12c408480cd05bd087e10e870b043a3f24481818d1402012c00a8021227e34846bd8cf11a6e10342588109204a41d46ae887119a908767e484c5001a3684262800d0e2a36a210ac0950429085e2628d6302ca356a0a0c14101721494146843513f908560b884c5001a32e4109c70f0ea9084614691e0841f116c27485311efe1944843833d0e750836440839c801f158c3558075015a09fc42d800f10dd082602d85350a62068a084c2830211081e10387051ae5081e6b88957040702741018d00840b35c437d8d6e840713140068fc91ade1c2c6b64081893a180c8178081112e11f44664081893a020481742018aee3c1a0fac14f0c0e15940fa40b58baa02d2078c0f11e6d07fe3da86090f5d07f6456874f249107ee1fd832c83f3063c0fbc15f039d076e18881da83eb0d6496841f19b2233c48c48cd483df17242af803483cf413444741c9a09a34a20dfc70b1a9506ee22990b88147156c051855883730e4c46088d68147139405141b582ba072a0c5c169131d06062508d82820b00b4082416f88b6428c0d88f29154d056e22e920e81bf037c0b281810369038635886b30d25037e028815b105e059406f805102ca056c07087bd001a05bc30c81b918fe062c148828f1aae06ec16e8f3f178206fc61241bb9e0a312c3a291590f6630943bf83731871062e0b2815b00a21864006816f037203843de84ab1f2e062c359833b0c3231fc17c89f5184a079c68e41b9a0f21b4c1488d5701c21ef463f8c8501fe1f8c3cb82dd1906395c5e0915903ca30920adc1b502ca056a0dac16501c106b60628507054506a604f8d4e82cb059400687190e0a353a0d2d0a304890596382816482fb00e40004165801a014438a8da302ca05bc38a8da30c32) (ReplayFast.packedGroup 6 0x754059418181263502000c001030102ae00080aa8277000409d423f8002382211ec001084908ee0008a8a846f000476b42358002355a118c001192908be0008d8a8457000464b422980023622110c0011c4d087e0008d04842f00046754215800234c2109c0011b19083e0008ecc840700046c141f980023b2a0f7c0011b09079e0008ed0837f00046f941bd8002333a0dcc0011be906ce0008ece835f000476441ad80023b620d3c0011c51067e0008e62832700047384187800239ba0bbc0011d7905be0008eb6829300046ba413d80023afa095c0011a3903be0008d6681d300046a240e58002361a071c001196103760498d42819b024c6a640af8002051c0b090b719d502b679e85c0813f1aa4071409d9dfa3c9409e826c80fb0d6414186a910aa21ec03e827081330d6409a40978b0624147d8409582d614440908f3700861e3c07481cb11f200b404c4087811200542694001813e000200fce7b1175007673d88bb0dd1003e354904d11c1000600f809d001e000420b84c519fa396400e8d508083223c0a4881e803f025404e800f098a33f46548e59032a429c00691cf0571003e04b800f0002010404e84c5010e003405788850452125c20b840b03f200348c080511b3e36ac69e8d2700ea1aac06e801f1ac602b467b40af810e131400681f9010e131424b841708160144262800d256234446cf8dab1a7a44548c781870d56428c67b9183042e0a7413b80cc810f027405784c5001a04aa020c097001e0004077809d082e1314020822901ca05bc235816f00ee115424b8d9b1afa36840438cf30aca05c46d38a010116409400a80231a72421c23c80a31abe0da41a78359156601945cb4171800e34e20b7cfc904290396020822901ca1c2c3878da4823f223c79140e58df608ba020c04101ca343424b840b110e44fc8c788f302de0c9c1ff908702f6074c0a38d9b19ae33cc69c8da70d564722072c04101ca047c68640e5808203946868887227e463c19381651abe366c6918cd719e634e489d8da681cb010479b8d0c808303940b88041049e125c2058887227e463c47992b1064e0ffc843817b03a6051c0bb8cd9258633d48e48d9c82ef1a94120817703071bdc6784177892e102c03988dd1f6a223c7918cd482e344fc37d81708083010c08f81b3227e01dc020411f8a22047a0b8c22f1a1d047e8c7816b023e47ea072c45501ca44fc44386fb092e102c9588d2519ea367478e8565020f079c69d40ef813a025c84a80e58452343489f86fb1a1d025e04b8001012a105c1098cb9098a014465e40cd80ea159486340978426003c00084c5012a0fdc2628cb9001a083c65c901b1956131400684ad0816197c0728caf009e025c6528f37193e329c10182bf194103060ea80b6815f4254114404180b623cc10481a30882111c0cf848a801f0004262800f001a00ec22a849700820acc04e8a01227e0234114817b031a06540d68fc9019a35f46cd8cf3096217242af918919ae02bc210888f113622ac8998a410b761a8c37a40af80ae17bc3f98e54808313140bb800f800202bc0838215001e010484a8417098a01446d5400f813a003c270909503f1003e04e8183096a102c007822919f601d435580c11c6634242af90d3118e477a060c2290cbe03ba007d181212a003c0c9911508aa125c20582ad02e201d435580c11cf6434c7d3888f113a216c46b8cc9199a330c28e8a408183347c6ad80c119a505c66958d3503de3312007c4c5082e01448c08171032612d422a84970816003c6778ce119d2337c672855f034d003e262841700a212d424b840b0ac6003c69e8fa5058e227442e8a410dca085c355856302a606a61ac92d9084d05c68c08455092e05c2007cd1b1a5e003c6aa41839a0e105c262909500a2365a0b8d18f2146118c8c1825d0ede0a7413b86a11a4e119469e4097851e32dc04b8259233e0b8c0218fa2820f05c404a8705197903f614782592076186c54940af8002115405780fd046e027411486fb1b2a35fc11584b1046a34ec6b08109037233d41568cd881fb02bc000840b046e1bec6ca80411a76443c88a918f256233d412b810724663582077d10f1256342a057c0af046e027411486fb046102be0008455046e428c14e86fb25823492000c0011a82000411080af01de13140068d4d234e022c812850d210e06fc3b7871281df02bc00080ef03521bec8398d4c81df02bc1108001098a06bc10f91a7035203f468a8d4d081a013c07781bd03063524286882b1236338c69f913b1a51060e80d88871a7e34a40c18ce2843f06bc10f8d4c815f00040578d4684430004110420582da37f2101c161031e42cc9128a5c815b02b42b28f7682f314342548f87065e1a0a000c001015e05e41018001015e255c0bcc179040a44fc12284c5001a280400a808b1f9212a42868dcd13be3b1424686b703d616740b68e90840b28b40d6c4c5001a364c7e4870b1b2105e62628177801a084c14340ef8a363cda062cefd1e4a497a000c00101de03120b2c16d0db504ae2568077220e13743e440ef847e13141029095003a35ca06ec3fd052205b48bf87ad23060f440778f70818b255c000c0af0476031406e8165048a41cc0958d7f1a4a103401c90950a1a3cdc4158d9d1236336467a8d61000234ea095d07302561034027850d105e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac1418359021204d425e8899029210fc0eb411982d2046494b82108057010c090816b149214448f9865500420ac412890931e060f9c329802a812b3d1c04a80ee813f1aa4143409588160034150801103de440411484c1013e085c2b282b7046a01ec04a80ab224a085215bc09f042e07bc260800d0452440400882a1009a0b8c10182130f260adc09582150c0600ec205805300d2142a105c6a90429027e0f784c1001a08a4880840b00220a84090807105b208d417182030abe1e6c10985cb013e04ac10582f38e120392105c00d04520b0c0a4844f0416085204fc00d0452010c314809f04290b8e03d809485b302c40ae800d0452440409087630256085414086a903aa02dc07282c30292113c78f8f1d0cca223c45382028467144411942a1968e09cc15040d386b2034a150c2a118d60b648a880911a1a342c6818f2308ae0b7e447889111360bca16ccbc918d50a8e2fc82de854309cc0488d0d043e342416c8d0b05463c8c44784c1093e102c2af82a085b32f2410f41d783ae08a2155c40b093a3d92137c81d1b2505466a68f231a9503562918738802309cc0088d6f002203260778bc91ada1c246b9407d9aca10346b4855f098201346969043103222740dd91210c6e1bbc376829d0562020c843817b0b5e07441fe82d9213a245c3318bfa8023004466b80d5019201f4008815113da364c46b888f1122226c26c8257044b45446be415188ae3682064c01119ae035403e8011019236846cd80cd0982115c02689ed1b26454426c855f11ae35f4242888f102e226c21b82cf0c6e1bbc14e82b1210e020c0bd85af0396051c11240d5979201f6114801181aa004403e815109b2454426d8cd5199a11240cfc19f1e4505465e480d5837a01f6137807d00220aac171857f0602117c29888df09d2233c06a85f908ae401484386790aaa15645848345174e402c12587091a4d03562bf8cf10ac6054480290870cf215542ac8b09068a369480587931caa0352180c3011e46223c44d889108ae136412b87091b010c0645888d7111e226c44882f31af50b8e8a882e31e46223c44d889108ae27b426c82571aed0b8e4f68d9085570044137807d0556454417188d7111e226c44880911a060bce12b84d885c7115c22780911c390aae04882a393da341a137c07d04cb0394384821283af3c8c072419983320f0203ecbc91cb22f2403e419f911e224444d825680fb01f40088c6b09f615fc24f843f0292084c227879311ae223c44a889b1e4210dc29190c9042e08f4949407d9792080c00886dd18d60b0c1098149089e12f4118822b0cbe127c01d840b009a085413286a9042e0294029812b04b248cc11a814f05060aac03e8359224a09bc30085f5113a15a42b381d70c860b3a008c19f19a6067c00882a319a2157c260849f08163354791888f209a33120cfc19f054636643848d9e833f067c151801105e60b8a0e4c0930abe130424f840b1a963c8c0e4888e85e7157c27d84c1093e102c26d844911ae223c44a904d1e4217a469e42e39b223c8c44784d922a235dc1798d3285472f240cf42a1a09a33ea0cfc1bd03de024c008819f0982127c20580e51e46223c101855f05c5067e00884c1093e102c03882a11a8e13ec2af8d510f26172c84286a9033d0a8626082a1093e102c101855f11ae0b8c44742a1889e0b0c0a44011812627b400880e903de052463582a10586039410a8f23112e21342fc82a302563c8c44784c1093e102c354916d042e41342ae8161226a17e4354803b252e48cc11a82ab04250a8622b82c301c900464f681bd089e12f421980e903de024410f801101ca11ac791888f11360b3c21b8637042a3bf425e849f08161aa4150904d22da04ac2ae85ab0b66085c0579135252e1d9217fcf2305fb0bcc44742e3a09a0852008c215089e07bc048821f097a127c205804d05fa0b8c10b8053002204ac926823485c707bc22784bd093e00ec2058c9b0ae20b8c40b889b209a0b3c21b86370b66437c14e909d0de50bf601d844f03de024410f849f09060bcc4478f1d02560b8c12c9233042e004411a42e382c244d477582e285e7121425e849f0816205c44d904d059e10dc31b85b3248e1bba171c21302c2127c4478f1d0842107c09585ef09e648cc2d090d1213a160442883391e090b8603c81670d0d0b7e35482aa827f427409f407f850601fc08441ed802a00840f6900485bb05044fe8553025602841aa81d5050209ba16dc727249105060c78140859b17ec1258281101d00461ac856505061304052814f11b2449441d80111ddd0ade1fe828d02320ada12bc485097a095c164cfe7059d0b1e1408bc4858b34a46a38d4319c634fc25e8108857717e48f1407980f215c41df42b7a52e0ba2156c27d04290aae141879523c50a962fd82a38502276a150c28103aa0c8214acf2102990a4e01c803719850a462bf800104510a1e301902f0516238a142c5fb0072092c28540538502014a06fc5a901bd09ee01d92c6820b15e48894027804e0412127c24f088909ce4da800c84e33c04006405380e6014a137c075114109b635292c284d705743224269a5b60852132c255031e41dc1d889aa84c7042411a42619afa3554697810919d105062bb814113f9095e40c889d1f71094e24e8f9e800704ec0018234849f129c006424584fe) (ReplayFast.packedGroup 6 0x83204ec40d009a01ec10b8f31067604ac27f81bd05f208d402fc2bf042900de114805f029211b444e8855012603a4050809d042e11b444e88350afe0ff449f81bd047a029415a8115006e11b444e882301a222cc27988090255028602f809301d202d40a4846d012603a444e8855013b08d410a837d0a1204aa04bc28f02560df410a407f81de2f2403f84a71ade001404ad2d51ae101fe00280ef1ae226d46b7807f08d24b5203fc4d501dd018e2af8a80808f17640ec404581ee3fba01cce4d089a1c72015cc89043d004e11784750291004668481b3014e05ba007c27f0255001600884a3001a08a47a3801100fe001402f8063042e052420684bd00aa003c10180010ac600e40318217002201fc002805f029201540078203097a025c0318217037a004403f800500be052402a800f0406027403f83fd00c6085c0de80a50022001402f814900aa003c11e82030ac6000425e840d002603940388047051a08543549043115e227441e813102f606ec29185c303a215cc2ba811d0a4a4a5c893400f80be0524206800d09522c54286901d037a081410a8235057e04ac4c087b1001e084a009c01100fe001402f806308ce05241098013012a011428a903107da048460784830ab6132c0154095840612f410b81bd012e0ff404a809d8256040410a409580f609641468876802712a4286901d02f2003e0d0841a800b0044009800f000a018c03f8203042e07bc2608095012e145422d8045085e04847b081690e82062c0ed8021225a0f4a04ac1ef00c6085c0c2800f040606f411e82b51dfa22ec2f08212802701fc04a80110026003c03182030002085c0a4823f081a015401cc039012f08d4084821480731d040c5812b0142085401c8f7c812b003c03180130129003e002801100fe12a4286800f008a29247b0812123e6009c823400f80fe00440f78063042e061400280e50a1a12a400681bd001e116c274879d03623a3400a812b0886056c12586511eae08d47f4902d0ab60bdc2d081c1219a2d82007c06300fe004410b81ef000a0854072814908a6103401b80a5009a13040c28565046208ac28684a9057a06ac038800f046a053c0be887b06b20a0c0988efb0256227404e8837044626043c881bb10fa18542938e670b3a1e341ce839b05ea1c241ea400f8a1a12a438f816d0f4a11e44e081110ada0b345d5812a800b0044031807f0586004c00280970a2a0fb42c18203000205242f78213025608fc2068793042a0a040074097802201fc161801300c6001404ac203094206f410b81ef029208f40c2840d04164722002c1b70a0636dc0de821703de04ac14985ef0c3a183405281851cce27040a380af02da20ec41b8235109a209414582f7019e019400240639e8e01fc04a8011001a08a402682130192233c0a4840d0aee063c82d85c50f8a432429681991056018c10a812b001a08a410182130f2606f401b800105ba0a0414282350f6a0a6c07282f717ae3c2419c869e80c7063c2bb85c50f8a432429681990282025c292929713c24a9c07290b300c6437204ac00d04523d1c04a81490586099204ac00d045202540f7801100fe416c0de821301860852064c46705e5030e3c985cb0abe128402a84bd081a01c4354904d210a22ec27985e10186032c7be812b0b060bca04ac01100fe20ac101407f98d6128c008407d94923cdc18680f080571dbc2f89286802701ec25e8012802300ac8a88273002200ac03e84d91792136c224807f019235ba03fc4951caa00ec210888f1122226c12b8d7b00df36043848d7c802301bc04a801100fa0a84015812100fe117c298873b09d23dfc13888df0ab2145c45a81ed24760d3c31a407f84e601bc00882a1005601f403d91b901a6219c03f80cd01260b12037c02b22a201ba069c16b137101fe11991f1070e13cc24e80dd0076113c16f841e80df01f4150802b012a0044433812113da13644da84db0232378c224836900fe01bc064407f8f6a33cc6c98d391b52357c0a983590f2e30dc58f87ef0fea310461485450386170a037c03b0022219c06981351aaa34bc674806f00fd04d625e819f0267357467881091a6d034e6c88d591a660a8c6cb407d81a601f413980cc81a7034c03e818081a701f4150801100f6025406985b103920e1a069c16b0a2249140f5813e812b2f24015407d854200ac008812113da26d48a8928d09b2378c242807d1a7235bc6cd8d931afa357c04a80d319e502562af84c102a60d640c28133106e20e444f881b04d501f600882a100562f248a884d9092a378c090928d136a27b403e80951a32198c69682851ad90256242809501a7057484c9135218a27841ae407d854200ac26c8485092a2f248a88de309b611240088121251a26d44f680d3012a35b403e8d6a812b121424a8095026a094413084bd021234d469b81851e46223c40b889b04d70b2486f42619af2130413042518f36102c6778cf119c243fc260855f0bf2003a09acd5b1aba355417f8d2a81a709ac84c89e10ed102566c7826f1aee0bf4699402b9e8e0a8404a801110ce003407791010452085c015812b0c0604d411a825104061e6c069821484a304845248511248a43648ac8f3f22f608467828212826b0a84927801080570044150809510ce085c006822901de048410a86a90056080c2b18119046a)) (q (ReplayFast.packedGroup 6 0x35cc1298d26807300e40898ded1bf6380c6ef82531bdd03de71b8edd1dd239cc0058eb0807338bc70d8dd51c6e38e401c8e1e81e303c46b940f389ce3642078cd710dfe35b2061ca6101e2030c73040f1a48617ec72940d781e2000a023c5d9008e154406b8065157e2af43ea8ab681e30acc17340e78006259c1598a0101c60b9c00a802309b6438433440e39d8a000a070caa300ca2b8a06ecb0b000501ee03d843c81b7201c68640d3800620b45478139000607840b3819b0aee482a03bc0770005021e069818d02ba021c81240d586364092069d0c1031a2352020c073008103460cd875f13c20802067cbfd0596312a066c9b5012608ba012c003212a41ec01290a700b20ae2012c025001a0332012cde3004a41ec00a8021032a033c0d29025024a072c0e891f907f63782067c1950b8614fc26d824f019b41a472c4025a0d201dc20c802481971d143d740c38bf617fc75a40a7905a40e43af40a59aba357c6b08d5525be354a050ce171c361bfc70c40038142000c23480c28007000c06580a50e12029a065c9b50141032639691188187136c050409fa20208a410a812b04261e5404f40b58abe0a7c10a40b380ee183a055c4150d3e0ae2001c003196d029e0018cbc814b000c65c40a18006038a04bc0e9055a08a2048c7bd097e174c1ad40838f7e05da007cd090f7e06ca002c021002a039a001c0050006025c007400393da000a002c003000a27b41174003800a000c6ca8003001e0244001808281231bdc6c840839792080a03dc28921f9013696f8d02801f01340018d9313da003a038c8b11ad901364da800f801e08a4109804d00bf037c0f7404d80e205ec00182030122087c2568005009a058464d908b04aa40e491185c70a860732026c07102f6000c101880502921034048821f03be43640de901b046a013402f821680e3000c1018091043e0014117803d203608d40268245042900f60f7802981be084a007c00f005208a403d8f310006080c002822f042600f437f80e4807b41cc25682ef07d20142018cbc91b4100a64da800313da364a007cf41136a348a005c40b0061000e002809100e2000c68780291b39000e005800f012201c4041803d01424b7c0019151014d028668580291b31020e68080291ad501c601e800b0942003c002800300e2157c0418d711ada222c8a88d648107157c260803d00161284002840b0106368c0838f228107102c2af84c1007a002c25080710d4a207c4478f230df2369203fc3290175018e6b8863b1ad9002e007800b1ade000c0058225093a002c0028da70006024468680291792366c6d0855f02e1010625085632066053201ecbc90005003e2518002801726d4001c07f008207bc001818509860134007800b0105003e03f804103de000c0c284c31036232c0318212800731ac03f80030256003c00bc0970451003e03d801680170aa410a4003842e085402081ef0abe01fc0ea8003046a00f40058277050208a410986ff00a20e7c072400b8d560aa42618f790016057c007403d8afe01b41488003046a01fc026803d04f203a417c80e501271bfc109403d82be0754007c07b016605ec79883fd039d000e0ea807f0d56077c02081ef098615fc0388371001e0df442b885d104a212415580ef20b606f401e82f703d2024c148824b01ca019415384f30005024e03f837d10b23c8402081ef0662084a03fc005045d015624e8dd0808300a463540378162058c53e832c805300a401b80a1045100de014807b1e6200a401b8005045e010410b8867037a233c0a4805500720394261849d081606ac2d48071089e235c44b888f1126216c40b889b086e467c095821505521aac0ea837d0106229413a80fb0ac20622020c041005200dc24e856300fe08542b18129000a08bc261849d081615fc03882a90d56036c45781bd10ba04849468235015606a203fc03b009a001411784c3081601c422784570292039479a80fd037a04ac05282150d56200a020cf47005300dc01d802900fe130c020928f08d2024c6a686a5016a350c22780c319c6219c8648cc70a46235c7d584368187127420580710ac614cc06d88a5113a331c4498db90242035420f40b59a9a1a9401b84c3093a102c03888cf1e6a338c1038cc70ac613ec40f88bb063e164a020c0290efa01fc0148037009a024c05a8ce30ac6010205ac867119e331c01c8d42808300a401b803b00fe115c04984c3093a102c03880b50082107a05ac029006e01fc049849d09e613ec66381211a52001c94a8d4280ff00a400284ea805300dc24e840b000a16a403889b51792454403f8c991afe368c6d384bd089e3c8c2fc888f1dfa226c21b82cf0a4618e48648cf50ac6207c35380291ac2493c1fe81f319b100a62b1879b02a600a407980fb01f204c203fd151179226d40268037093a01fc6be8da10072335c43380af99e6158c0b8407f898645445e48037093a102c35280a725be113c03f889d112214cc46b86c0814f1bdc6bd407f8d4a130c01b8bc925be113c21b8523219233c406d8cd5249e04ca01bc07f094600dc03f40a1800a027201bc005006e027611780978df2084a01bc005045e00dc11480e50956119c30c842d00320cec095825b029213fc0de80e10afe02742bb818f13fa051411a813b06aa0bdc7a3839f04ee025c36888590f1a) (ReplayFast.packedGroup 6 0x1aa402e812b1e6e00a4001800f04522114152804901c9017628d874104c6080a025c215000603bc00782290bd61034826888f03ae01267e4809c807b000c00b804b05660074005802d8666280200ec2150006005c012804b04260acc10f800f0452002c10b808b011a0a5c0bd801d04be0bca00ec23b046a0fac3ca82830296031443e4017800644fc0078017045d003e109800f004a017a007c213001a012c0058217001e000c006804b00b640ec06680e4801f087c006822f03de014404884ab1ec206f2005c01d00160034007802b8426039438482288053080c00088a6803b002c007810d042500664798002801f000c005800f1f92084c11780190df208a200cc00f004a002c01e400f800600640308003214601dc00184630016003c1d58f730c9e02ec3b7801900fe02ac0154019800625dc001800f056615c40148019213a1bcc32386f10d6e002c1eb808f009201743268e6d005a003400e83f9069204bc7a840498032488c00ec029003242740168f05003900b600182b3001e00a400c909d0de21adc242800b001a1d1417087b08033000c159808f003a006401684851d8a1934344868f203100b6016800e8033003c00c802d80f21ad435b83d705d5006600180290026002c159800f001a15c424284a90de23b140f189250f96193402e804901b20fe41a480190b32155a00cc235069242242d08019005a13cc2ac90e10cd2027a02ed199000500a6069800e802702fc187400f8006003c0cd89030025007600582128027003c001800b1256004a007c00b003a0174014800e80bb002c015801d80060074005805d001a0acc04780630de6193419683f9068e0d241a587b50022084a031c00300ee002c159800d0f96012411383f9095e000c7f6824905350046116806515761f8c55e400f8006002c0f38011001e3dcc23191050a6a0144327861920310076001800b003a25dc7b98463220a14d432787cd065a1dbc108401d8006002c00e813d08ea06b41598082803b002c02e80b1003a1f2c492876f0af6029c7b787cd0093000c3c08ec50c9a018a00ec00b003a0174024807502861a64032927280eb002c02e801d00ce012655b87df157d0076001800b01060acc15787cd023602e400e81ad035e08840c381bf1e0a037c03a81570a92154411b85e1220a128435488bb114e05da00ec0030016020c15987cd017211d402480030016020c15987cd01720abc08d8463220a14d42a490191e0a07e40d38193037200740f186190f7e36a205cc0030016079c0088f0508c6152488240b182060c3a041c08f12210126001800b190e04f406f80830091003e007820e811f000c1948197011d029e00181972365018e2ca800280c3002c009404b8026000a024c6bf000500c601880479b2a4b7c6bb400b89b611a400580b1007327b40798d9680631bdc7544027953e019c0348a98803f018c6b2401b9ae6360496f8daa8017000c07e8967065a00c45e4857f0162454426d8449014e1f34251800b136a006c39587230e5214f4315801f0f1a1ed40ff83f9211e07f401982e9004e0f1c1e18d211b32328c08880f71e0a1be43ef8351018e3802019c34d069e155a013c7b5211e09ec1fc878d05d209dc0788e550dee4b0c8f1401f8006128c4da801b0e462f24394862b01fa259c05891510cb6136c22484d9090a120c05387cd00161e2c1b38e7f0066007c94b8027021e23b200dcbc90162454426d84490946002c4da801b1cfe00cc0138037814a1bdc1418d3a8067369437c8da2804f03c4136803b0575007e14d801f122e0c8c07d92df02a9007e3178bfb18062ffc3ee80c28037000c4da80fd0afe029c2518bc901621f348a884db12ce196c196803101961364242800b07f2423c31780d1003636942bf87931e0a0d3c1a283510a961514082872f0bda396c6518047003d006e384862f0cb615fc061801b0472058c0248027069e0d4408380610071009e03b865b0afe23b41a68557004e14f439681dd0065006e03b865b0afe006c39680b90a0a07740248033809600ca00dc72f0a4217b400d803681a3000c2518bc9136a423c31783f909b645442bf80a701621f34184876d0eb204b42a683531b4a034409b82d700963caa068c0030112012e02580f881970b6c3da87af019614f41fc874f0e9a3c142ab8da5069a23b2058c003227e02c2053c0a7000500c6001818d11c9002e00589b5006102c600184d9090a2f244b382b30de2038c04686590336495a005c00312ce197c005913f056613640468485033602c2005c9ed136a002c77089b500161bfc76f40b18de24964071400b936a002c686800301fa259c0c688ee8017000c0688115094603f44da89671b5234e46b7832d242a00ec22b8a0d07f20d2466b8d5f020202c40ac84c7001613cc6d38a1901d903462bf81ab022a0464001882d151e0e940684115822a000c08c80a78336023415980a6823326d46cd41158006157c07e89b512ce136c251844908be13646b78d7d1a7212541968a0d000e335c6d3812314020acc08980150042058c85e411385ce0b9494b829a820f041c5558677158104465748b5703ca2c4a083c6610cd62aa2080c7970f26357a07ec00300ae065c04440fb9a42108c87d8d1681432e3c0328aae803f02847168e311c2638d424e801f13e103e66cb8d811b56))) (q (q (ReplayFast.packedGroup 6 0x1b4027804d0086008400080310abe12e424e840b00a6023c02f888e800f006c5e48029009e013400080310abe010c24e8021000e004a000c043009e013424e802100da004c03a80290002012c2b18007800e00b203ac06d002609cc029870900e901b65e4801a80bf4134016405b806e06d2027c9ed0035010e02784a3003500ae0d5808880130294021800900c20224012805100e90026015800900c1010e04480610056002401280510eb500ae015807d0126028c0a4801b01ca403403681e30086115c05340438086028c0068019011a017c04591d700b5028e04980a3201a0522053c12b118a085203ec01b013601f2052c093029101f603e821e81270224052809300c20d5c07740a5882e0184051c02500a2084a04fc02503dd024e79b801b01260094206843300c20034442822f00da07bc09580b50405024e04984ff00c1024e072801b012608bc006870d0451000600080dc80f7000403d40878002036a001c0030002021a04ec1f7000502660938002812f035400140958166000a048c001012d01f6000807c811f00040a8408d80024834001407780ee028a045d1d30005022600091a6810b0004160402f800200ba041c0010eed020636d800280ff43040014079a39e000a03ac0011aa101ce0008e7880e3409400140638002483c00140618002396202fc001234a000a02ec9790005016e03b83f080b3022c00140578002373a02ac0590005014e0008d4c809f00046a0404d8002351a025c00119c501260008406808f0004200404180020a6201ec00104cd00ee044800280733cac0014037831a000a019c191000500c60008d48805b000469440298002353a010c0011a85006e00080e8802700046a5400f800601641d9400b80ee089a000c0030002259c007800b04e60acc0098d390066128c6918d6f03aa2f2426c8da1207e125413b80b68017003c000800b044a26d4000400b801e00040058017936a369a005c0011792003c000800b136a3682005c00f0002002c00b8495094a129c0578d92802f1364000400f8002128c00084d90006003c4b38979003600045e4800109b6112435d800f002609b400b849513da002c01080a5007600e43cd80368037454400040178002136c22f80030002003c4f6801709b61124044817b002609b418d849500162f24010803d03e1005e00783ff002e049400182e7010a074200bc00300b6003c00083ff0026009412e834f0f9a3c1400d8da48027000c7e4913f004a259c26c848501c64964014400f80061aec00089670946003c3c68031005a0acc02689ed002e40fc2cf829704ee0a6c1fc80d7069e004c6d28d731a7a0304693402d8016000402484a3005a00f6384801a805b0004251800b009201344f6801d005a00f2018c00b00020124251803304da013400e89ed0b3e0084018802d9b4600b46bd40318002128c0058049006609b402689ed0b3e0084023800b000201242518033001e1e4c00d4021801635c46b28ce71ada35a420684bb0439003e001800b00020124251800f0d76259c010803304da013432d89ed0b3e01040ce84db08920cb494b908f02ea0bec052803b0cda00dc41f854b022e007c6b483e1006100ee6d18d3719e236446bd828305d900de01d86bb0bf200dc8f1404184823672019c0031402015c159800b0092259c00b84d9052e121494b80e68043000c00580010092128c35d896700820acc5008021002a01344f6903f002e1364025827705360a5c3a4848507f2038c06b8659069e00cc39284f301921ebc53e8013028e365c6b980811a4d01365e480008097000c159808d002e13642df848500510126001820904310106000803d007609b402086f7257e180c02491e3050209a2024c4a3179201c2020c26d1afe34ec692844f058d00f625192d71ae100c635d817505f61ed473f8b4e805300a4001402d88161a9400592df097633c46d280411b21003e0018001001616a4007805b11e6068c085821880530acc378400f80022f2400085a9002e002c251800f19d233d467892df19cd003e00185a90016003c14e83331e55003e2b280730002128c4f6859f0b52005c01686a5097e003c6bd8d6508164554791400f800216a400b84a313da167c2b2802d003a003c014402d9b4635fc69d8d71081a12e4826811e805312fc2b280730002128c2cf800b081a1bdc7e18d6d04d2364449e888f007624b482086c300a900766858d0f009a3402007c5a9002e003c00e817f1a210076005818319e9005e001800b056600b2007c001094616a4000800b012a27b400780311e461bdc44a8cf5052a343a007cd991a16368c6d28cf11b2224f435284bf02fe12841c485e08003005c0a4804f081a003c114800b042e00740f78565097200f401481bd000203bc2f5844f042a014c826812b111e075c12c92330d1a08d2000c0030016085c00b801d03de00f401481bd029212e4027840d001e08a410a86a90092080c000823d021241d48e48235025605ec919890304b23b5411740498006005c0a4801d03de00f40148215037a002c10b8565001e08a4024822f05662804812808b00ae05941ff8112809301dc28684a900922704249856d0d063b52024c50d0d52013c206814702da08d414182bf013204ac451858308da0392014c2150292002c10b85650972012c039800f0452) (ReplayFast.packedGroup 5 0xf402b834b006e010410d899a8083009400584a700810046004800d0006128c6b4800d004a070c01d8023038e00741dd80470696006400a807708d2000c02184a30022172c38b8eaa802300240068025038600ec01181c7003a0eec023834b0032005403b8469065200f43d58003094600442ab885f0f9608b401080651d1e1e5c55e40118a7a1cac3e58010807f01c43e6403d801226d43da401d801a004c01e800d0006010c012801d007e033c5f187cd213a0b440388243069e2e2a01fc7e9001a000c0218025003a00fc84e82d517c900fe16a8be6807b009400e803d07f60d2c1a38349007e0114024909d014101265c6806515590116004800d00060094251895f13fe129c005403f801a000c02182d3171500f6004800d0006009400e84a31ad235ac03885cb0f9a2ff2017c0091ad2339c0a98d528057004c006401d803a1eec43c401d8012003401587bb09460d2c024802500060174038800f00f2071401780f5003a01a46b88d691eba35aa017c00d06960124023805d00aa01fc03c81c3005e00d65e4835e805f1c8c3a5916a80571f743ef8be2803b2a940338b88803700dc00e400d803600343888228803b1f6403f400d803600340154013803a004a004c02f095a136400d800902e500ae383822e8013084c012800905e20142004c009136a00aa004c00913da027c0258d08801312b426c8035095a006c0068235045e002410f8c9b042e07d410a4035895a136400d875b01be003425681ef012a15ac056852d008900c600980298006007604d801c802f00f41a68de8800706ac0268013003a2f240018017136a1bf46d040178062000e00b8003179227b41398d910052364a00bc00313da3652001d151179200fc227849d009e005c1398d9b1b4201c4010802d1a72091c69180591abe010401a80bd00060c2c679836902a60d645e8847b170e01ac1a78bde806b357c2af8cd7006a172c6d4405984e601c41948059012e07ec66b809d00d9013e5e480290e22369201fcd7b1afe09cc037401d803a26d4686401d807e128c0278bc90039013e2308d0b00522104686404d804a00fc5e480251a1e00c4685403f84e62f2468680291a1500f6007803c805f27b4030402d805a014c0178025009900be04884a3010a00b40318da108ae013c6c9805300f6366c6d487071b4e017c043809700b202040178147007d017e016805e80db07cc679406397920242016c09100c64b6c031870d0059018e13e801280bf026c029404f93da0242026c09b010d012e012808880631c0c00940298e1a004a004c0090379008612680138002454400d400788be018a000c00704e6)) (q (ReplayFast.packedGroup 3 0x26c400b800a801f002400e800d0056001c090805b0006009425180470f5600bc1a5899b0386006401d8015004601dc234800b801600846b6400b815208b2004c007005600340018025003a24fc0054007801a004c00e800d004a000c0038009001700f4020800e80130024003800d0006009400e84a3013a086c005909d078e074c295855109b5002e00684a30006001c012800f0016129c5e48072801f002400684a31ad235ac2e580fe800f00240068003003a128c008803707f60e8c00d821b010201c402a832b001e01e401c8775038a001c0138469003e038201fc025007d00de0048011003a003400184a3008e) (q (ReplayFast.packedGroup 2 0x368a88002801700c400140099792000a002c0051ad9001e00280031ade00a402940058946000e109800d000626d40164003801a00740158009000a000c1de803c800b01041fd803e8007002400e800d010600ac0038121004a003c0b483fb039603ac0ed80050066141401c8775013214f401a80030946) (ReplayFast.packedGroup 0 0x1800b001a0004004870d0009000e00389b50005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29289 : (runProg 6 (evenMask 217) (s29289,get4 s29289 0) p29289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h56 h68 h70 h85 h89 h95 h103 h108 h112 h120 h123 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z4502,Z921,Z921⟩,⟨(R (R Z1654 u95 95) u128 128),Z5507,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2558,Z7288,Z2558,Z2558⟩⟩,⟨⟨(R u8 Z310 8),Z3602,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1102,Z4690,Z1102,Z1102⟩,⟨(R u101 Z1890 101),(R Z5850 u112 112),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2665 56),Z7652,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3860,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1330,Z5106,Z1330,Z1330⟩,⟨(R u108 Z2144 108),(R (R Z6936 u6 6) u70 70),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u56 Z2865 56)⟩,⟨⟨Z733,Z4262,Z733,Z733⟩,⟨Z1508,Z5310,Z1508,Z1508⟩,⟨Z2330,(R (R (R Z7008 u6 6) u70 70) u128 128),Z2330,Z2330⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z4544,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1735,Z5615,Z1735,Z1735⟩,⟨Z2583,Z7462,Z2583,Z2583⟩⟩,⟨⟨Z406,Z3649,Z406,Z406⟩,⟨Z1160,(R Z4914 u112 112),Z1160,Z1160⟩,⟨(R u37 Z1913 37),(R (R Z6885 u6 6) u70 70),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2699 u120 120),Z7745,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u108 Z604 108),Z4078,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1365 27),Z5139,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2168,(R (R Z6955 u6 6) u70 70),Z2168,Z2168⟩,(R u57 Z2929 57)⟩,⟨⟨Z772,Z4308,Z772,Z772⟩,⟨Z1527,(R Z5366 u112 112),Z1527,Z1527⟩,⟨(R Z2378 u112 112),(R (R Z7031 u6 6) u70 70),(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,Z4586,Z993,Z993⟩,⟨(R Z1813 u103 103),Z5705,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2613,Z7513,Z2613,Z2613⟩⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,⟨(R u8 Z1207 8),Z5042,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1973 37),(R (R Z6902 u6 6) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2768 56),Z7782,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z668,Z4132,Z668,Z668⟩,⟨(R u91 Z1422 91),(R Z5165 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2252 108),(R (R Z6972 u6 6) u70 70),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z804,Z4366,Z804,Z804⟩,⟨Z1543,(R Z5402 u112 112),Z1543,Z1543⟩,⟨(R (R Z2429 u103 103) u112 112),Z7134,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3231⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3539,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1037,Z4646,Z1037,Z1037⟩,⟨Z1850,(R Z5771 u112 112),Z1850,Z1850⟩,⟨(R u56 Z2648 56),(R Z7565 u128 128),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z499,Z3810,Z499,Z499⟩,⟨(R Z1249 u120 120),Z5082,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u57 Z2083 57),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u56 Z2808 56),(R Z7841 u128 128),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z701,Z4172,Z701,Z701⟩,⟨Z1468,Z5195,Z1468,Z1468⟩,⟨(R u37 Z2284 37),(R (R Z6990 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z894,(R Z4442 u112 112),Z894,Z894⟩,⟨(R u27 Z1570 27),Z5452,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),(R Z7216 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3337,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z4510,Z925,Z925⟩,⟨Z1659,Z5557,Z1659,Z1659⟩,⟨Z2563,Z7372,Z2563,Z2563⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3615,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1110,Z4704,Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z5860,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2675,Z7683,Z2675,Z2675⟩⟩,⟨⟨(R u91 Z555 91),Z3866,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1346,Z5115,Z1346,Z1346⟩,⟨Z2150,(R (R Z6941 u6 6) u70 70),Z2150,Z2150⟩,(R u56 Z2870 56)⟩,⟨⟨Z747,Z4274,Z747,Z747⟩,⟨Z1512,Z5317,Z1512,Z1512⟩,⟨Z2345,(R (R Z7013 u6 6) u70 70),Z2345,Z2345⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z964 91),Z4552,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1759,Z5661,Z1759,Z1759⟩,⟨Z2587,(R Z7467 u128 128),Z2587,Z2587⟩⟩,⟨⟨(R u1 Z417 1),Z3665,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1164,Z4946,Z1164,Z1164⟩,⟨(R u101 Z1936 101),(R (R Z6889 u6 6) u70 70),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2710 37),Z7757,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z618,(R Z4096 u112 112),Z618,Z618⟩,⟨(R u91 Z1381 91),Z5148,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2193 u44 44),(R (R (R Z6959 u6 6) u70 70) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z776 u95 95),Z4324,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1531,Z5377,Z1531,Z1531⟩,⟨Z2382,(R (R (R Z7035 u6 6) u70 70) u128 128),Z2382,Z2382⟩,Z3202⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3491,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u4 Z1003 4),Z4598,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1818,(R Z5736 u112 112),Z1818,Z1818⟩,⟨Z2623,Z7523,Z2623,Z2623⟩⟩,⟨⟨Z475,Z3753,Z475,Z475⟩,⟨(R u56 Z1214 56),(R Z5066 u112 112),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 (R u8 Z2027 8) 56),(R (R Z6906 u6 6) u70 70),(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨Z2796,Z7806,Z2796,Z2796⟩⟩,⟨⟨Z672,Z4144,Z672,Z672⟩,⟨(R u91 Z1426 91),(R Z5172 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2259 108),(R (R Z6977 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z824 u72 72),Z4398,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1547,Z5415,Z1547,Z1547⟩,⟨Z2437,Z7160,Z2437,Z2437⟩,(R (R (R Z3259 u95 95) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3568,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R Z1041 u68 68),(R Z4656 u112 112),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u108 Z1861 108),Z5776,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2653 56),(R Z7589 u85 85),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,⟨(R (R Z1253 u72 72) u120 120),Z5087,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u121 Z2100 121),(R (R Z6923 u6 6) u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2845,(R Z7851 u128 128),Z2845,Z2845⟩⟩,⟨⟨Z709,Z4184,Z709,Z709⟩,⟨(R (R (R Z1494 u85 85) u89 89) u95 95),Z5206,(R (R (R Z1494 u85 85) u89 89) u95 95),(R (R (R Z1494 u85 85) u89 89) u95 95)⟩,⟨(R u37 Z2296 37),(R (R Z6995 u6 6) u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3076 u44 44)⟩,⟨⟨Z904,Z4458,Z904,Z904⟩,⟨Z1621,Z5465,Z1621,Z1621⟩,⟨(R u121 Z2529 121),Z7244,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z930,Z4518,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5588,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2573,Z7407,Z2573,Z2573⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3633,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1136,Z4724,Z1136,Z1136⟩,⟨(R u101 Z1903 101),(R (R Z6041 u6 6) u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2682,Z7694,Z2682,Z2682⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨Z1352,Z5125,Z1352,Z1352⟩,⟨(R u108 Z2156 108),(R (R (R Z6945 u6 6) u70 70) u128 128),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u56 Z2874 56)⟩,⟨⟨Z755,(R Z4288 u112 112),Z755,Z755⟩,⟨Z1517,(R Z5333 u112 112),Z1517,Z1517⟩,⟨Z2353,(R (R Z7023 u6 6) u70 70),Z2353,Z2353⟩,Z3168⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3437,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z973 91),Z4566,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,Z5671,Z1763,Z1763⟩,⟨Z2591,Z7479,Z2591,Z2591⟩⟩,⟨⟨(R u65 Z437 65),Z3706,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1181,Z4980,Z1181,Z1181⟩,⟨(R u37 Z1959 37),(R (R Z6893 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2732 101),(R Z7765 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z640,Z4114,Z640,Z640⟩,⟨(R u27 Z1395 27),Z5155,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2201 108),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z2946⟩,⟨⟨(R u8 Z782 8),(R Z4342 u112 112),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1535,Z5384,Z1535,Z1535⟩,⟨Z2392,Z7057,Z2392,Z2392⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1016,Z4616,Z1016,Z1016⟩,⟨(R u4 Z1825 4),Z5752,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2632,Z7529,Z2632,Z2632⟩⟩,⟨⟨Z481,Z3760,Z481,Z481⟩,⟨(R u8 Z1218 8),Z5073,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u56 (R u8 Z2031 8) 56),(R (R Z6911 u6 6) u70 70),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R Z2800 u120 120),(R Z7811 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z678,Z4150,Z678,Z678⟩,⟨(R u91 Z1430 91),(R Z5177 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2269 108),(R (R (R Z6981 u6 6) u70 70) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4412,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1552,Z5431,Z1552,Z1552⟩,⟨Z2444,Z7182,Z2444,Z2444⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3575,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1066,(R Z4668 u112 112),Z1066,Z1066⟩,⟨(R u37 Z1877 37),(R Z5796 u112 112),(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨Z2657,(R (R Z7611 u85 85) u128 128),Z2657,Z2657⟩⟩,⟨⟨Z511,Z3833,Z511,Z511⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨Z2112,(R (R Z6928 u6 6) u70 70),Z2112,Z2112⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z718 u70 70),Z4222,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1500,Z5220,Z1500,Z1500⟩,⟨(R u101 Z2311 101),(R (R Z6999 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z908,Z4466,Z908,Z908⟩,⟨Z1628,Z5479,Z1628,Z1628⟩,⟨Z2544,Z7266,Z2544,Z2544⟩,(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4530,Z934,Z934⟩,⟨Z1726,(R Z5601 u112 112),Z1726,Z1726⟩,⟨Z2579,Z7451,Z2579,Z2579⟩⟩,⟨⟨(R u8 Z363 8),Z3641,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4905,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1907 37),(R (R Z6093 u6 6) u70 70),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2693,Z7737,Z2693,Z2693⟩⟩,⟨⟨Z592,Z3934,Z592,Z592⟩,⟨(R Z1356 u89 89),Z5129,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2160,(R (R Z6949 u6 6) u70 70),Z2160,Z2160⟩,(R u56 Z2879 56)⟩,⟨⟨Z763,Z4296,Z763,Z763⟩,⟨Z1523,(R Z5356 u112 112),Z1523,Z1523⟩,⟨Z2373,(R (R Z7027 u6 6) u70 70),Z2373,Z2373⟩,Z3177⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3446,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z982 91),Z4578,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1788,(R Z5692 u112 112),Z1788,Z1788⟩,⟨Z2597,(R Z7488 u128 128),Z2597,Z2597⟩⟩,⟨⟨(R u65 Z450 65),Z3719,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1196 u85 85) u95 95),(R Z5014 u112 112),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R u37 Z1969 37),(R (R Z6898 u6 6) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2748 u85 85),Z7772,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z650,Z4122,Z650,Z650⟩,⟨(R u27 Z1400 27),Z5159,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2211,(R (R (R Z6968 u6 6) u70 70) u85 85),Z2211,Z2211⟩,(R u57 Z2950 57)⟩,⟨⟨(R u8 Z791 8),Z4358,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1539,Z5395,Z1539,Z1539⟩,⟨Z2404,Z7092,Z2404,Z2404⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1028,(R Z4624 u112 112),Z1028,Z1028⟩,⟨(R u4 Z1837 4),Z5759,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2644 u123 123),Z7543,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z488,Z3780,Z488,Z488⟩,⟨Z1229,Z5078,Z1229,Z1229⟩,⟨(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R Z6915 u6 6) u70 70),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z2804,(R Z7817 u128 128),Z2804,Z2804⟩⟩,⟨⟨Z687,(R Z4162 u112 112),Z687,Z687⟩,⟨Z1455,Z5184,Z1455,Z1455⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6986 u6 6) u70 70),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z2998⟩,⟨⟨(R u65 Z859 65),Z4428,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z5443,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,Z7209,Z2451,Z2451⟩,Z3270⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3593,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1096,Z4682,Z1096,Z1096⟩,⟨(R u37 Z1882 37),Z5835,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2661,Z7648,Z2661,Z2661⟩⟩,⟨⟨(R u27 Z528 27),Z3841,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1325,(R Z5095 u112 112),Z1325,Z1325⟩,⟨Z2134,(R (R Z6932 u6 6) u70 70),Z2134,Z2134⟩,(R u56 Z2861 56)⟩,⟨⟨(R Z723 u70 70),Z4242,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1504,Z5290,Z1504,Z1504⟩,⟨(R u101 Z2320 101),(R (R Z7004 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z913,(R Z4486 u112 112),Z913,Z913⟩,⟨Z1643,(R Z5491 u112 112),Z1643,Z1643⟩,⟨Z2553,Z7280,Z2553,Z2553⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z4504,Z922,Z922⟩,⟨(R (R Z1655 u95 95) u128 128),Z5508,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2560,(R Z7292 u128 128),Z2560,Z2560⟩⟩,⟨⟨Z326,Z3604,Z326,Z326⟩,⟨Z1104,Z4692,Z1104,Z1104⟩,⟨(R u101 Z1891 101),(R Z5851 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2666 56),Z7656,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3861,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1331,(R Z5108 u112 112),Z1331,Z1331⟩,⟨(R u108 Z2145 108),(R (R Z6937 u6 6) u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u56 Z2866 56)⟩,⟨⟨Z734,Z4266,Z734,Z734⟩,⟨Z1509,Z5312,Z1509,Z1509⟩,⟨Z2341,(R (R Z7010 u6 6) u70 70),Z2341,Z2341⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z947 27),Z4546,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1736,(R Z5636 u112 112),Z1736,Z1736⟩,⟨Z2584,Z7463,Z2584,Z2584⟩⟩,⟨⟨(R u1 Z408 1),Z3651,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1161,Z4916,Z1161,Z1161⟩,⟨(R u101 Z1932 101),(R (R Z6886 u6 6) u70 70),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2700,Z7746,Z2700,Z2700⟩⟩,⟨⟨(R u108 Z607 108),Z4082,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1371 27),(R Z5141 u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2170,(R (R Z6956 u6 6) u70 70),Z2170,Z2170⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z773 u95 95),Z4310,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1528,Z5373,Z1528,Z1528⟩,⟨(R Z2379 u112 112),(R (R Z7032 u6 6) u70 70),(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z999 4),Z4588,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1814 u103 103),(R Z5710 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2616,Z7516,Z2616,Z2616⟩⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5057,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u37 Z1974 37),(R (R Z6903 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2771,Z7784,Z2771,Z2771⟩⟩,⟨⟨Z669,Z4134,Z669,Z669⟩,⟨(R u91 Z1423 91),Z5169,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2253 108),(R (R Z6973 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z806,Z4368,Z806,Z806⟩,⟨Z1544,Z5403,Z1544,Z1544⟩,⟨(R (R Z2430 u103 103) u112 112),Z7135,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3233⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3563,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1038 u68 68),(R Z4650 u112 112),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u108 Z1852 108),(R Z5772 u112 112),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2649,(R Z7570 u85 85),Z2649,Z2649⟩⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,⟨(R (R Z1250 u72 72) u120 120),Z5083,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2086,(R (R Z6920 u6 6) u70 70),Z2086,Z2086⟩,⟨(R u56 Z2811 56),Z7846,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z703,Z4178,Z703,Z703⟩,⟨Z1469,(R Z5201 u112 112),Z1469,Z1469⟩,⟨(R u37 Z2285 37),(R (R (R Z6991 u6 6) u70 70) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3052⟩,⟨⟨Z896,(R Z4443 u112 112),Z896,Z896⟩,⟨(R u27 Z1571 27),(R Z5457 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2493 57),(R Z7221 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,Z4512,Z926,Z926⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5564,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2568,(R Z7376 u128 128),Z2568,Z2568⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3616,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1113,Z4706,Z1113,Z1113⟩,⟨(R u101 Z1899 101),Z5872,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2676,Z7688,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z557 91),Z3868,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,Z5116,Z1347,Z1347⟩,⟨Z2152,(R (R Z6942 u6 6) u70 70),Z2152,Z2152⟩,(R u56 Z2871 56)⟩,⟨⟨Z751,Z4276,Z751,Z751⟩,⟨Z1513,(R Z5320 u112 112),Z1513,Z1513⟩,⟨Z2348,(R (R Z7014 u6 6) u70 70),Z2348,Z2348⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),Z4554,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1760,(R Z5665 u112 112),Z1760,Z1760⟩,⟨Z2588,Z7474,Z2588,Z2588⟩⟩,⟨⟨(R u1 Z424 1),Z3666,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1170,Z4947,Z1170,Z1170⟩,⟨(R u101 Z1937 101),(R (R Z6890 u6 6) u70 70),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2716 37),Z7759,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z621,Z4098,Z621,Z621⟩,⟨(R u91 Z1390 91),(R Z5150 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2195 u44 44),(R (R (R Z6960 u6 6) u70 70) u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2940 121)⟩,⟨⟨Z777,Z4326,Z777,Z777⟩,⟨Z1532,Z5379,Z1532,Z1532⟩,⟨Z2383,(R (R (R Z7036 u6 6) u70 70) u128 128),Z2383,Z2383⟩,Z3203⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨(R u4 Z1005 4),Z4610,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1819,(R Z5737 u112 112),Z1819,Z1819⟩,⟨Z2626,Z7525,Z2626,Z2626⟩⟩,⟨⟨Z477,Z3754,Z477,Z477⟩,⟨(R u8 Z1215 8),Z5070,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u56 Z2028 56),(R (R Z6907 u6 6) u70 70),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨Z2797,(R Z7807 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z674,Z4146,Z674,Z674⟩,⟨(R u91 Z1427 91),(R Z5173 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2263 108),(R (R Z6978 u6 6) u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4400,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨Z1548,Z5416,Z1548,Z1548⟩,⟨Z2438,(R Z7162 u128 128),Z2438,Z2438⟩,(R (R (R Z3260 u95 95) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3569,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1044,(R Z4662 u112 112),Z1044,Z1044⟩,⟨(R Z1867 u68 68),Z5780,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2654 56),(R Z7595 u85 85),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z508,Z3826,Z508,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5088,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6924 u6 6) u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2850⟩,⟨⟨Z710,Z4186,Z710,Z710⟩,⟨(R (R (R Z1495 u85 85) u89 89) u95 95),Z5212,(R (R (R Z1495 u85 85) u89 89) u95 95),(R (R (R Z1495 u85 85) u89 89) u95 95)⟩,⟨(R u101 Z2304 101),(R (R Z6996 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u108 Z3092 108)⟩,⟨⟨Z905,Z4460,Z905,Z905⟩,⟨Z1622,(R Z5466 u112 112),Z1622,Z1622⟩,⟨(R u121 Z2532 121),Z7249,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,Z4520,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5591 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2574,(R Z7419 u85 85),Z2574,Z2574⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3635,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1139,Z4726,Z1139,Z1139⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6043 u6 6) u70 70),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2683,Z7695,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z576 4),Z3876,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1353,Z5126,Z1353,Z1353⟩,⟨(R u108 Z2157 108),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u56 Z2875 56)⟩,⟨⟨Z757,Z4290,Z757,Z757⟩,⟨Z1518,Z5334,Z1518,Z1518⟩,⟨Z2354,(R (R Z7024 u6 6) u70 70),Z2354,Z2354⟩,Z3172⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z977 91),Z4568,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z5685,Z1765,Z1765⟩,⟨Z2592,(R Z7482 u128 128),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z441 65),Z3713,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,Z4992,Z1184,Z1184⟩,⟨(R u37 Z1960 37),(R (R Z6895 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2734 101),Z7766,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z642,Z4116,Z642,Z642⟩,⟨(R u27 Z1396 27),Z5156,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2203 108),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z787,(R Z4344 u112 112),Z787,Z787⟩,⟨Z1536,Z5388,Z1536,Z1536⟩,⟨Z2395,Z7085,Z2395,Z2395⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,Z4618,Z1019,Z1019⟩,⟨(R u4 Z1828 4),(R Z5754 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R Z7530 u128 128),Z2639,Z2639⟩⟩,⟨⟨Z482,Z3761,Z482,Z482⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5074,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R Z6912 u6 6) u70 70),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120)⟩,⟨(R Z2801 u120 120),Z7813,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,⟨Z1446,Z5180,Z1446,Z1446⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6982 u6 6) u70 70),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4416,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u27 Z1554 27),Z5432,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2445,Z7188,Z2445,Z2445⟩,Z3267⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3579,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1067,(R Z4670 u112 112),Z1067,Z1067⟩,⟨(R u37 Z1879 37),(R Z5800 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2658 56),(R (R Z7629 u85 85) u128 128),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨Z1318,Z5092,Z1318,Z1318⟩,⟨Z2117,(R (R Z6929 u6 6) u70 70),Z2117,Z2117⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R Z719 u70 70),(R Z4226 u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1501,Z5233,Z1501,Z1501⟩,⟨(R u101 Z2313 101),(R (R (R Z7000 u6 6) u70 70) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3105⟩,⟨⟨Z909,Z4468,Z909,Z909⟩,⟨Z1629,(R Z5481 u112 112),Z1629,Z1629⟩,⟨Z2545,Z7270,Z2545,Z2545⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4532,Z935,Z935⟩,⟨Z1729,Z5606,Z1729,Z1729⟩,⟨Z2580,(R Z7452 u128 128),Z2580,Z2580⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3642,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4906,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1908 37),(R (R (R Z6099 u6 6) u70 70) u128 128),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2695 u120 120),Z7739,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3951,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1357 u89 89),(R Z5131 u112 112),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2161,(R (R Z6950 u6 6) u70 70),Z2161,Z2161⟩,(R u56 Z2882 56)⟩,⟨⟨Z765,Z4302,Z765,Z765⟩,⟨Z1524,Z5360,Z1524,Z1524⟩,⟨Z2374,(R (R Z7028 u6 6) u70 70),Z2374,Z2374⟩,Z3178⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3447,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z985,Z4580,Z985,Z985⟩,⟨Z1799,Z5695,Z1799,Z1799⟩,⟨Z2600,(R Z7493 u85 85),Z2600,Z2600⟩⟩,⟨⟨(R Z455 u89 89),Z3742,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R Z1200 u85 85) u95 95),(R Z5039 u112 112),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u37 Z1970 37),(R (R Z6899 u6 6) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2753,Z7773,Z2753,Z2753⟩⟩,⟨⟨Z656,Z4124,Z656,Z656⟩,⟨(R u27 Z1401 27),Z5160,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2214,(R (R (R Z6969 u6 6) u70 70) u85 85),Z2214,Z2214⟩,(R u57 Z2952 57)⟩,⟨⟨(R u8 Z792 8),Z4360,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1540,(R Z5397 u112 112),Z1540,Z1540⟩,⟨Z2406,Z7118,Z2406,Z2406⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,Z4626,Z1030,Z1030⟩,⟨(R u108 Z1846 108),Z5766,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2645 u123 123),Z7553,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z491,Z3784,Z491,Z491⟩,⟨Z1232,Z5079,Z1232,Z1232⟩,⟨(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R Z6916 u6 6) u70 70) u128 128),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R Z2805 u120 120),(R Z7836 u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z690,(R Z4164 u112 112),Z690,Z690⟩,⟨Z1456,Z5185,Z1456,Z1456⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6987 u6 6) u70 70),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z866 65),Z4430,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1564 27),Z5444,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2455,Z7211,Z2455,Z2455⟩,Z3271⟩⟩,⟨⟨⟨Z300,Z3595,Z300,Z300⟩,⟨Z1097,Z4684,Z1097,Z1097⟩,⟨(R u37 Z1883 37),Z5837,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2662,Z7649,Z2662,Z2662⟩⟩,⟨⟨(R u27 Z531 27),Z3854,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1327,Z5096,Z1327,Z1327⟩,⟨Z2135,(R (R (R Z6933 u6 6) u70 70) u85 85),Z2135,Z2135⟩,(R u56 Z2862 56)⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨Z1505,(R Z5297 u112 112),Z1505,Z1505⟩,⟨(R u101 Z2322 101),(R (R Z7005 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z914,(R Z4488 u112 112),Z914,Z914⟩,⟨Z1644,(R Z5492 u112 112),Z1644,Z1644⟩,⟨Z2554,(R Z7282 u128 128),Z2554,Z2554⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z923,Z4506,Z923,Z923⟩,⟨(R (R Z1656 u95 95) u128 128),Z5530,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2561,Z7309,Z2561,Z2561⟩⟩,⟨⟨Z343,Z3613,Z343,Z343⟩,⟨Z1106,Z4698,Z1106,Z1106⟩,⟨(R u101 Z1892 101),(R Z5852 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2667,Z7663,Z2667,Z2667⟩⟩,⟨⟨(R u91 Z550 91),Z3862,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z5112,Z1344,Z1344⟩,⟨(R u108 Z2147 108),(R (R Z6938 u6 6) u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u56 Z2867 56)⟩,⟨⟨Z739,Z4270,Z739,Z739⟩,⟨Z1510,Z5314,Z1510,Z1510⟩,⟨Z2342,(R (R Z7011 u6 6) u70 70),Z2342,Z2342⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z953 27),Z4548,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1737,(R Z5637 u112 112),Z1737,Z1737⟩,⟨Z2585,Z7465,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z411 1),Z3661,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1162,Z4937,Z1162,Z1162⟩,⟨(R u101 Z1933 101),(R (R Z6887 u6 6) u70 70),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u37 Z2703 37),Z7754,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u108 Z610 108),Z4086,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),Z5145,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2181,(R (R Z6957 u6 6) u70 70),Z2181,Z2181⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z774 u95 95),Z4312,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1529,(R Z5375 u112 112),Z1529,Z1529⟩,⟨Z2380,(R (R (R Z7033 u6 6) u70 70) u128 128),Z2380,Z2380⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u4 Z1001 4),(R Z4594 u112 112),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1815,Z5712,Z1815,Z1815⟩,⟨Z2618,Z7519,Z2618,Z2618⟩⟩,⟨⟨Z471,Z3750,Z471,Z471⟩,⟨Z1212,Z5058,Z1212,Z1212⟩,⟨Z2011,(R (R (R Z6904 u6 6) u70 70) u85 85),Z2011,Z2011⟩,⟨Z2778,Z7789,Z2778,Z2778⟩⟩,⟨⟨Z670,Z4136,Z670,Z670⟩,⟨(R u91 Z1424 91),Z5170,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2257 108),(R (R Z6974 u6 6) u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z809,Z4384,Z809,Z809⟩,⟨Z1545,Z5405,Z1545,Z1545⟩,⟨(R (R Z2432 u103 103) u112 112),Z7137,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3251⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3564,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R Z1039 u68 68),(R Z4652 u112 112),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u108 Z1855 108),(R Z5773 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2651,(R Z7574 u85 85),Z2651,Z2651⟩⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,⟨(R (R Z1251 u72 72) u120 120),Z5085,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2093 121),(R (R Z6921 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2813 56),(R Z7847 u128 128),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z704,Z4180,Z704,Z704⟩,⟨Z1470,Z5202,Z1470,Z1470⟩,⟨(R u37 Z2291 37),(R (R Z6992 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3073 u44 44)⟩,⟨⟨Z898,(R Z4444 u112 112),Z898,Z898⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u121 Z2516 121),Z7232,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z927,Z4514,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5570 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2570,Z7385,Z2570,Z2570⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3620,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1132,Z4708,Z1132,Z1132⟩,⟨(R u101 Z1901 101),(R (R Z6029 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2677,Z7691,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z558 91),Z3873,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1350,Z5117,Z1350,Z1350⟩,⟨(R u108 Z2154 108),(R (R Z6943 u6 6) u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u56 Z2872 56)⟩,⟨⟨Z752,Z4278,Z752,Z752⟩,⟨Z1514,Z5325,Z1514,Z1514⟩,⟨Z2350,(R (R (R Z7015 u6 6) u70 70) u128 128),Z2350,Z2350⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),(R Z4562 u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1761,Z5669,Z1761,Z1761⟩,⟨Z2589,Z7475,Z2589,Z2589⟩⟩,⟨⟨Z429,Z3668,Z429,Z429⟩,⟨Z1173,Z4964,Z1173,Z1173⟩,⟨(R u101 Z1939 101),(R (R Z6891 u6 6) u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2720 37),(R Z7762 u128 128),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z637,Z4110,Z637,Z637⟩,⟨(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),Z5152,(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123)⟩,⟨(R u108 Z2197 108),(R (R (R Z6961 u6 6) u70 70) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u8 Z779 8),Z4328,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1533,Z5381,Z1533,Z1533⟩,⟨Z2388,Z7042,Z2388,Z2388⟩,Z3204⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3495,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z1008 4),Z4612,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1821,Z5750,Z1821,Z1821⟩,⟨Z2627,Z7527,Z2627,Z2627⟩⟩,⟨⟨Z478,Z3756,Z478,Z478⟩,⟨(R u56 Z1216 56),Z5071,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u8 Z2029 8),(R (R Z6908 u6 6) u70 70),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2798,Z7809,Z2798,Z2798⟩⟩,⟨⟨Z675,Z4148,Z675,Z675⟩,⟨(R u91 Z1428 91),(R Z5175 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2264 108),(R (R Z6979 u6 6) u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z826 u112 112),Z4404,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1550,Z5417,Z1550,Z1550⟩,⟨Z2439,Z7167,Z2439,Z2439⟩,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3572,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1063,(R Z4664 u112 112),Z1063,Z1063⟩,⟨(R u37 Z1875 37),Z5782,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2655,(R Z7597 u85 85),Z2655,Z2655⟩⟩,⟨⟨Z509,Z3829,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5089,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6926 u6 6) u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z713,Z4188,Z713,Z713⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5215 u112 112),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2307 101),(R (R Z6997 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z906,Z4462,Z906,Z906⟩,⟨Z1625,Z5468,Z1625,Z1625⟩,⟨Z2537,(R Z7256 u128 128),Z2537,Z2537⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z4526 u112 112),Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5596,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2577,Z7439,Z2577,Z2577⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3637,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4728,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1905,(R (R Z6069 u6 6) u70 70),Z1905,Z1905⟩,⟨Z2687,(R Z7696 u128 128),Z2687,Z2687⟩⟩,⟨⟨(R u4 Z579 4),Z3881,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R Z1354 u89 89),Z5127,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 Z2158 108),(R (R Z6947 u6 6) u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u56 Z2876 56)⟩,⟨⟨Z759,Z4292,Z759,Z759⟩,⟨Z1519,Z5342,Z1519,Z1519⟩,⟨Z2355,(R (R Z7025 u6 6) u70 70),Z2355,Z2355⟩,Z3173⟩⟩,⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨(R u91 Z979 91),Z4570,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1773,(R Z5690 u112 112),Z1773,Z1773⟩,⟨Z2593,Z7484,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z443 65),Z3716,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z5003,Z1193,Z1193⟩,⟨(R u37 Z1961 37),(R (R Z6896 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2738 101),(R Z7767 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z643,Z4118,Z643,Z643⟩,⟨(R u27 Z1397 27),Z5157,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2205 108),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z789,Z4346,Z789,Z789⟩,⟨Z1537,(R Z5390 u112 112),Z1537,Z1537⟩,⟨Z2401,Z7087,Z2401,Z2401⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3519,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1022,Z4620,Z1022,Z1022⟩,⟨(R u4 Z1831 4),Z5756,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2641 u123 123),Z7531,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5076,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R Z6913 u6 6) u70 70),(R (R (R Z2059 u72 72) u103 103) u112 112),(R (R (R Z2059 u72 72) u103 103) u112 112)⟩,⟨(R Z2802 u120 120),(R Z7814 u128 128),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z683,Z4154,Z683,Z683⟩,⟨Z1447,Z5181,Z1447,Z1447⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6983 u6 6) u70 70),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z836 1),Z4420,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1558 27),Z5433,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,(R Z7201 u128 128),Z2449,Z2449⟩,Z3268⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3589,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1068,(R Z4672 u112 112),Z1068,Z1068⟩,⟨(R u37 Z1880 37),Z5805,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2659 56),Z7633,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3839,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1319,Z5093,Z1319,Z1319⟩,⟨Z2122,(R (R Z6930 u6 6) u70 70),Z2122,Z2122⟩,(R Z2858 u103 103)⟩,⟨⟨(R Z721 u70 70),(R Z4228 u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1502,Z5256,Z1502,Z1502⟩,⟨(R u101 Z2316 101),(R (R Z7001 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z910,Z4470,Z910,Z910⟩,⟨Z1630,Z5485,Z1630,Z1630⟩,⟨Z2547,(R Z7271 u128 128),Z2547,Z2547⟩,(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨Z1733,(R Z5610 u112 112),Z1733,Z1733⟩,⟨Z2581,Z7457,Z2581,Z2581⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3644,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨(R u37 Z1910 37),Z6191,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2696 u120 120),(R Z7740 u128 128),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z4058,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1358 u89 89),Z5135,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2162,(R (R Z6951 u6 6) u70 70),Z2162,Z2162⟩,(R u56 Z2884 56)⟩,⟨⟨Z768,Z4304,Z768,Z768⟩,⟨Z1525,Z5361,Z1525,Z1525⟩,⟨(R Z2376 u112 112),(R (R Z7029 u6 6) u70 70),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4582,Z989,Z989⟩,⟨Z1801,Z5696,Z1801,Z1801⟩,⟨Z2604,Z7504,Z2604,Z2604⟩⟩,⟨⟨Z459,Z3743,Z459,Z459⟩,⟨Z1201,(R Z5040 u112 112),Z1201,Z1201⟩,⟨(R u37 Z1971 37),(R (R (R Z6900 u6 6) u70 70) u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2764 56),Z7774,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z665,Z4126,Z665,Z665⟩,⟨(R u27 Z1403 27),Z5162,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z6970 u6 6) u70 70) u85 85) u128 128),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u8 Z795 8),Z4362,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1541,(R Z5400 u112 112),Z1541,Z1541⟩,⟨Z2424,Z7122,Z2424,Z2424⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1033,Z4638,Z1033,Z1033⟩,⟨Z1847,(R Z5768 u112 112),Z1847,Z1847⟩,⟨(R Z2646 u123 123),Z7557,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z497,Z3786,Z497,Z497⟩,⟨Z1238,Z5080,Z1238,Z1238⟩,⟨(R u57 Z2067 57),(R (R Z6917 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,(R Z7839 u128 128),Z2806,Z2806⟩⟩,⟨⟨Z698,Z4166,Z698,Z698⟩,⟨Z1461,Z5190,Z1461,Z1461⟩,⟨Z2276,(R (R Z6988 u6 6) u70 70),Z2276,Z2276⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4432,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1565 27),(R Z5447 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2457 u44 44),Z7212,(R Z2457 u44 44),(R Z2457 u44 44)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3598,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1099,Z4686,Z1099,Z1099⟩,⟨(R u37 Z1885 37),(R Z5841 u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2663,Z7650,Z2663,Z2663⟩⟩,⟨⟨(R u91 Z541 91),Z3858,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1328,Z5099,Z1328,Z1328⟩,⟨Z2137,(R (R Z6934 u6 6) u70 70),Z2137,Z2137⟩,(R u56 Z2863 56)⟩,⟨⟨Z727,Z4250,Z727,Z727⟩,⟨Z1506,Z5301,Z1506,Z1506⟩,⟨Z2325,(R (R Z7006 u6 6) u70 70),Z2325,Z2325⟩,(R u121 Z3137 121)⟩,⟨⟨Z918,Z4490,Z918,Z918⟩,⟨Z1646,(R Z5493 u112 112),Z1646,Z1646⟩,⟨Z2556,Z7283,Z2556,Z2556⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z4508,Z924,Z924⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5552 u112 112),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2562,Z7354,Z2562,Z2562⟩⟩,⟨⟨(R Z347 u72 72),Z3614,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1108,Z4700,Z1108,Z1108⟩,⟨(R u101 Z1893 101),Z5854,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2671,Z7665,Z2671,Z2671⟩⟩,⟨⟨(R u91 Z554 91),Z3863,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1345,Z5113,Z1345,Z1345⟩,⟨Z2148,(R (R Z6940 u6 6) u70 70),Z2148,Z2148⟩,(R u56 Z2868 56)⟩,⟨⟨Z745,Z4272,Z745,Z745⟩,⟨Z1511,Z5315,Z1511,Z1511⟩,⟨Z2343,(R (R Z7012 u6 6) u70 70),Z2343,Z2343⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z954 27),Z4550,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1755,(R Z5656 u112 112),Z1755,Z1755⟩,⟨Z2586,Z7466,Z2586,Z2586⟩⟩,⟨⟨(R u1 Z415 1),Z3663,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1163,Z4939,Z1163,Z1163⟩,⟨(R u101 Z1934 101),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u37 Z2708 37),Z7756,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4094 u112 112),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1380 91),Z5147,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2188,(R (R (R Z6958 u6 6) u70 70) u128 128),Z2188,Z2188⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z775 u95 95),Z4322,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1530,Z5376,Z1530,Z1530⟩,⟨(R Z2381 u112 112),(R (R Z7034 u6 6) u70 70),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z4596 u112 112),Z1002,Z1002⟩,⟨(R Z1817 u103 103),(R Z5735 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2621,Z7520,Z2621,Z2621⟩⟩,⟨⟨Z472,Z3752,Z472,Z472⟩,⟨(R u8 Z1213 8),Z5065,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u56 Z2025 56),(R (R Z6905 u6 6) u70 70),(R u56 Z2025 56),(R u56 Z2025 56)⟩,⟨Z2784,Z7803,Z2784,Z2784⟩⟩,⟨⟨Z671,Z4142,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5171,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2258 108),(R (R Z6976 u6 6) u70 70),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z815,(R Z4396 u112 112),Z815,Z815⟩,⟨Z1546,Z5409,Z1546,Z1546⟩,⟨(R (R Z2433 u103 103) u112 112),Z7140,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3566,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R Z1040 u68 68),(R Z4654 u112 112),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u108 Z1858 108),Z5774,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2652 56),(R Z7580 u85 85),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,⟨(R (R Z1252 u72 72) u120 120),Z5086,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u121 Z2096 121),(R (R Z6922 u6 6) u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2815 56),(R Z7850 u128 128),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z707,Z4182,Z707,Z707⟩,⟨Z1483,Z5205,Z1483,Z1483⟩,⟨(R u37 Z2294 37),(R (R Z6993 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3075 u44 44)⟩,⟨⟨Z901,Z4446,Z901,Z901⟩,⟨Z1616,Z5463,Z1616,Z1616⟩,⟨(R u121 Z2525 121),Z7239,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z4516,Z929,Z929⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5587,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2571,Z7406,Z2571,Z2571⟩⟩,⟨⟨(R Z352 u103 103),Z3632,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1134,Z4722,Z1134,Z1134⟩,⟨(R u101 Z1902 101),(R (R Z6031 u6 6) u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2681,Z7693,Z2681,Z2681⟩⟩,⟨⟨Z560,Z3874,Z560,Z560⟩,⟨Z1351,(R Z5120 u112 112),Z1351,Z1351⟩,⟨(R u108 Z2155 108),(R (R Z6944 u6 6) u70 70),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u56 Z2873 56)⟩,⟨⟨Z754,(R Z4286 u112 112),Z754,Z754⟩,⟨Z1515,Z5326,Z1515,Z1515⟩,⟨Z2351,(R (R Z7022 u6 6) u70 70),Z2351,Z2351⟩,Z3161⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),(R Z4564 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨Z2590,(R Z7478 u128 128),Z2590,Z2590⟩⟩,⟨⟨(R u65 Z434 65),Z3670,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,Z4965,Z1180,Z1180⟩,⟨(R Z1957 u70 70),(R (R Z6892 u6 6) u70 70),(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u101 Z2729 101),Z7763,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z639,Z4112,Z639,Z639⟩,⟨Z1394,Z5154,Z1394,Z1394⟩,⟨(R u108 Z2198 108),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z781,Z4332,Z781,Z781⟩,⟨Z1534,(R Z5383 u112 112),Z1534,Z1534⟩,⟨Z2389,Z7053,Z2389,Z2389⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3496,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1011,Z4614,Z1011,Z1011⟩,⟨(R u4 Z1822 4),Z5751,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2630,Z7528,Z2630,Z2630⟩⟩,⟨⟨Z480,Z3757,Z480,Z480⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5072,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 (R u8 Z2030 8) 56),(R (R Z6909 u6 6) u70 70),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨Z2799,Z7810,Z2799,Z2799⟩⟩,⟨⟨Z677,Z4149,Z677,Z677⟩,⟨(R u91 Z1429 91),(R Z5176 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2265 108),(R (R Z6980 u6 6) u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4410,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1551,(R Z5424 u112 112),Z1551,Z1551⟩,⟨Z2443,Z7177,Z2443,Z2443⟩,Z3265⟩⟩,⟨⟨⟨Z194,Z3574,Z194,Z194⟩,⟨Z1065,(R Z4666 u112 112),Z1065,Z1065⟩,⟨(R u37 Z1876 37),Z5786,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2656,(R Z7610 u85 85),Z2656,Z2656⟩⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5090,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2109 121),(R (R Z6927 u6 6) u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z716,Z4190,Z716,Z716⟩,⟨(R (R (R Z1499 u85 85) u89 89) u95 95),Z5219,(R (R (R Z1499 u85 85) u89 89) u95 95),(R (R (R Z1499 u85 85) u89 89) u95 95)⟩,⟨(R u101 Z2310 101),(R (R Z6998 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u108 Z3098 108)⟩,⟨⟨Z907,Z4464,Z907,Z907⟩,⟨Z1627,(R Z5474 u112 112),Z1627,Z1627⟩,⟨Z2541,(R Z7264 u128 128),Z2541,Z2541⟩,(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,(R Z4528 u112 112),Z933,Z933⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨Z2578,Z7449,Z2578,Z2578⟩⟩,⟨⟨(R u8 Z362 8),Z3639,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4732,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1906 37),(R (R Z6071 u6 6) u70 70),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2688,Z7733,Z2688,Z2688⟩⟩,⟨⟨(R Z588 u44 44),Z3884,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1355 u89 89),Z5128,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2159 108),(R (R Z6948 u6 6) u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u56 Z2877 56)⟩,⟨⟨Z761,Z4294,Z761,Z761⟩,⟨Z1520,Z5353,Z1520,Z1520⟩,⟨Z2361,(R (R (R Z7026 u6 6) u70 70) u128 128),Z2361,Z2361⟩,Z3174⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3445,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z980 91),Z4572,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,(R Z5691 u112 112),Z1787,Z1787⟩,⟨Z2594,(R Z7485 u128 128),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z447 65),Z3718,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1195 u85 85) u95 95),(R Z5005 u112 112),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R u37 Z1962 37),(R (R Z6897 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2740 101),Z7771,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,⟨(R u27 Z1398 27),(R Z5158 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2207,(R (R (R Z6967 u6 6) u70 70) u85 85),Z2207,Z2207⟩,(R u57 Z2949 57)⟩,⟨⟨Z790,Z4348,Z790,Z790⟩,⟨Z1538,Z5394,Z1538,Z1538⟩,⟨Z2403,Z7091,Z2403,Z2403⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,(R Z4622 u112 112),Z1026,Z1026⟩,⟨(R u4 Z1834 4),Z5758,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2642 u123 123),Z7540,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z485,Z3776,Z485,Z485⟩,⟨Z1228,Z5077,Z1228,Z1228⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z6914 u6 6) u70 70),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R Z2803 u120 120),Z7815,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z684,Z4158,Z684,Z684⟩,⟨Z1449,Z5182,Z1449,Z1449⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6984 u6 6) u70 70),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u1 Z842 1),Z4426,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1559 27),Z5441,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2450,Z7205,Z2450,Z2450⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3591,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R u37 Z1881 37),Z5826,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 Z2660 56),Z7644,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3840,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1324,Z5094,Z1324,Z1324⟩,⟨Z2124,(R (R (R Z6931 u6 6) u70 70) u128 128),Z2124,Z2124⟩,(R u56 Z2860 56)⟩,⟨⟨(R Z722 u70 70),Z4230,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1503,Z5275,Z1503,Z1503⟩,⟨(R u101 Z2317 101),(R (R Z7003 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z911,Z4474,Z911,Z911⟩,⟨Z1631,Z5486,Z1631,Z1631⟩,⟨Z2551,Z7279,Z2551,Z2551⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3408,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z4542,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1734,Z5612,Z1734,Z1734⟩,⟨Z2582,(R Z7460 u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3645,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1152,Z4911,Z1152,Z1152⟩,⟨(R u37 Z1911 37),(R (R Z6884 u6 6) u70 70),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2698 u120 120),Z7744,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z603,Z4070,Z603,Z603⟩,⟨(R u27 Z1363 27),Z5136,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2163,(R (R Z6954 u6 6) u70 70),Z2163,Z2163⟩,(R u57 Z2924 57)⟩,⟨⟨(R Z771 u95 95),Z4306,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1526,Z5363,Z1526,Z1526⟩,⟨(R Z2377 u112 112),(R (R (R Z7030 u6 6) u70 70) u128 128),(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z992 4),Z4584,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R Z1812 u103 103),Z5700,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2606,Z7509,Z2606,Z2606⟩⟩,⟨⟨Z462,Z3745,Z462,Z462⟩,⟨(R u8 Z1204 8),(R Z5041 u112 112),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1972 37),(R (R Z6901 u6 6) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2766 56),(R Z7775 u128 128),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z666,Z4130,Z666,Z666⟩,⟨(R u91 Z1421 91),Z5163,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2251 108),(R (R Z6971 u6 6) u70 70),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z796,Z4364,Z796,Z796⟩,⟨Z1542,(R Z5401 u112 112),Z1542,Z1542⟩,⟨Z2427,Z7133,Z2427,Z2427⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u68 68),Z4642,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u108 Z1849 108),(R Z5769 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2647,(R Z7563 u128 128),Z2647,Z2647⟩⟩,⟨⟨Z498,Z3799,Z498,Z498⟩,⟨(R Z1248 u72 72),(R Z5081 u112 112),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2080 57),(R (R Z6918 u6 6) u70 70),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u56 Z2807 56),Z7840,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z700,Z4168,Z700,Z700⟩,⟨Z1467,Z5191,Z1467,Z1467⟩,⟨(R u37 Z2278 37),(R (R Z6989 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z883,Z4438,Z883,Z883⟩,⟨(R u27 Z1566 27),Z5451,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2460 u44 44),(R Z7214 u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3601,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1100,Z4688,Z1100,Z1100⟩,⟨(R u37 Z1888 37),(R Z5842 u112 112),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u56 Z2664 56),(R Z7651 u128 128),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3859,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1329,Z5100,Z1329,Z1329⟩,⟨(R Z2140 u44 44),(R (R Z6935 u6 6) u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u56 Z2864 56)⟩,⟨⟨Z728,Z4253,Z728,Z728⟩,⟨Z1507,Z5305,Z1507,Z1507⟩,⟨Z2329,(R (R Z7007 u6 6) u70 70),Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨Z920,Z4492,Z920,Z920⟩,⟨Z1649,Z5497,Z1649,Z1649⟩,⟨Z2557,(R Z7286 u128 128),Z2557,Z2557⟩,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29289 ok29289)
