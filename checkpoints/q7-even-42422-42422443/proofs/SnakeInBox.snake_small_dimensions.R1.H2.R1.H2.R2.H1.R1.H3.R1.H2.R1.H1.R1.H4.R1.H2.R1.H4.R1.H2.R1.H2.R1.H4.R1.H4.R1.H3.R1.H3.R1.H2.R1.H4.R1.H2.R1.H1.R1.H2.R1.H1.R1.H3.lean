import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34688 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8265105211006091182126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 90168208359460) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 87971265249306) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3318163) (lf 1812045835) (lf 1812045835)) (node (lf 1062944631225090188) (lf 15301640246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078722576) (lf 990906273875329104) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941675) (lf 7231979450987862016036) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 11677319173) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 125358956118106) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571270) (lf 82472901722126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958515) (lf 8560262135479863541828) (lf 958515) (lf 958515))) (node (node (lf 2214813719) (lf 16107233392) (lf 2214813719) (lf 2214813719)) (node (lf 1597507) (lf 1022407285298987028) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 104463537258516) (lf 8523604055) (lf 8523604055)) (lf 16712016089))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 9372062977818008420398) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 972868787232243750) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243881) (lf 127553684439066) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270128132100) (lf 3359083) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318524477583) (lf 119859250413626) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 15235514460) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693613) (lf 118758396592166) (lf 7315693613) (lf 7315693613))) (node (node (lf 83573018345606) (lf 12483338298) (lf 83573018345606) (lf 83573018345606)) (node (lf 2039989) (lf 139653010145376) (lf 2039989) (lf 2039989)) (node (lf 136903762043081) (lf 8191075022739054264334) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023603) (lf 118761215164496) (lf 2023603) (lf 2023603))) (node (node (lf 4228046863) (lf 11543167020) (lf 4228046863) (lf 4228046863)) (node (lf 125907571876035) (lf 1022407285433204758) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 8191048005539336503318) (lf 53332690018385) (lf 53332690018385)) (lf 140203773386943))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 3154468875) (lf 9371927873127721943092) (lf 3154468875) (lf 3154468875)) (node (lf 130306960629901) (lf 16845766704) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404841) (lf 7231979448788838760480) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 123158993305676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241804357) (lf 7674566187574735667212) (lf 6241804357) (lf 6241804357)) (node (lf 16175194343) (lf 972881979022753852) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253525) (lf 1117010364392734806) (lf 1253525) (lf 1253525)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 104463134605326) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16443547829)) (node (node (lf 15100813457) (lf 9371909854331165917228) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 1022407285701640218) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025113761) (lf 91269531746326) (lf 123710025113761) (lf 123710025113761)) (lf 3227913))) (node (node (node (lf 1253511) (lf 3424599) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624729743) (lf 15235268670) (lf 13624729743) (lf 13624729743)) (node (lf 909421) (lf 118757993938976) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 3473791) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 9371927891819419615318) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 8191345237617185357836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 7969930293024530235454) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805797013) (lf 15033491552) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 16845471756) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 82473304375316) (lf 6510321741) (lf 6510321741)) (lf 16712130775)) (node (node (lf 88255274414894044227608580) (lf 810743594062610478) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047159881) (lf 1022421579755667488) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 8117459187627968741398) (lf 1859779) (lf 1859779)) (lf 3490079)))) (node (node (node (node (lf 548875) (lf 3260721) (lf 548875) (lf 548875)) (node (lf 783718705347707014) (lf 8265123225404600696878) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1794251) (lf 1022438072698765348) (lf 1794251) (lf 1794251)) (node (lf 128108608413863) (lf 855768595756974106) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 1144046255204073526) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948557) (lf 15235416144) (lf 16174948557) (lf 16174948557)) (node (lf 1958059) (lf 107763145932836) (lf 1958059) (lf 1958059))) (node (node (lf 3556974613) (lf 12080685108) (lf 3556974613) (lf 3556974613)) (node (lf 12148056213) (lf 131956025983066) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061472918) (lf 7231817309306648477710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811091) (lf 122058944790596) (lf 811091) (lf 811091))) (node (node (lf 2214780943) (lf 16644104312) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 1022421578950361108) (lf 13356277955) (lf 13356277955)) (node (lf 15101321431) (lf 118757188632596) (lf 15101321431) (lf 15101321431)) (lf 1007707))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 12080037940) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 16845684774) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 90170691190816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11611021453) (lf 3506539) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 9371972912422530613306) (lf 105015105872015) (lf 105015105872015)) (node (lf 712787) (lf 16846143582) (lf 712787) (lf 712787)) (node (lf 16175177901) (lf 11811651632) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 1008918475777507404) (lf 1253401) (lf 1253401)) (node (lf 2039961) (lf 131956697071716) (lf 2039961) (lf 2039961)) (node (lf 1117015867454570696) (lf 90169483231246) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1859763) (lf 127557308317776) (lf 1859763) (lf 1859763))) (node (node (lf 10551960982613844508694) (lf 8855274919476792344620) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8412634141899923931268) (lf 1022431474689376278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555800609) (lf 6493974572352735019030) (lf 53332555800609) (lf 53332555800609)) (lf 1148555359906676926))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 8486529193584326639668) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 124809334456380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789388489) (lf 8191210140623480274976) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 125358016593996) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241853461) (lf 7674638245168773726220) (lf 6241853461) (lf 6241853461)) (node (lf 17114718439) (lf 13153894460) (lf 17114718439) (lf 17114718439))) (node (node (lf 1777817) (lf 1035947770123173978) (lf 1777817) (lf 1777817)) (node (lf 1126004372998013082) (lf 1022401787203895308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733439131) (lf 8117504219226196017166) (lf 121510733439131) (lf 121510733439131)) (lf 8121147495)) (node (node (lf 11208532131) (lf 8855446056262632734764) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 1130507970409906202) (lf 15503909063) (lf 15503909063)) (node (lf 123709622460577) (lf 96767089967126) (lf 123709622460577) (lf 123709622460577)) (lf 3195149))) (node (node (node (lf 1253509) (lf 3178841) (lf 1253509) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 1008908577555300406) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040845455) (lf 1022438074846249028) (lf 16040845455) (lf 16040845455)) (node (lf 1007727) (lf 122056528871456) (lf 1007727) (lf 1007727))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 9371954913417183887446) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 7231790287708884205582) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074449) (lf 8560262132181328658494) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832328853) (lf 1080989263955099748) (lf 14832328853) (lf 14832328853)) (node (lf 8523341879) (lf 1022405085873045518) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 87970862596116) (lf 15101305037) (lf 15101305037)) (lf 1144050661371723990)) (node (node (lf 99517413531813) (lf 1008901980485500974) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 1022431475360464928) (lf 15638012103) (lf 15638012103)) (node (lf 57731139018789) (lf 8191327228716233981974) (lf 57731139018789) (lf 57731139018789)) (lf 3457315)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 123156980039726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 16845668388) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 8191210137324945391642) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403045515) (lf 3424613) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 112162668904506) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079633) (lf 1022439175700070488) (lf 16175079633) (lf 16175079633)) (node (lf 2056363) (lf 96768163708966) (lf 2056363) (lf 2056363))) (node (node (lf 12147957909) (lf 126452897726518) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 8855464099248444571744) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 8191048001141289992206) (lf 8120901719) (lf 8120901719)) (node (lf 2023669) (lf 118760544075846) (lf 2023669) (lf 2023669))) (node (node (lf 6375612431) (lf 17046683655) (lf 6375612431) (lf 6375612431)) (node (lf 14161633475) (lf 990873288526495764) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 127553281785876) (lf 140202699612375) (lf 140202699612375)) (lf 2056379))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 8855355988668131672116) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 1022435874480783408) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487591464) (lf 7231871362397781671968) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 136351925076026) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 6493893502061884063756) (lf 14698602707) (lf 14698602707)) (node (lf 1080994217999302828) (lf 114361021104176) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2214797333) (lf 13691297868) (lf 2214797333) (lf 2214797333)) (node (lf 33539064487963) (lf 139653278580836) (lf 33539064487963) (lf 33539064487963)) (node (lf 9150593986187843141784) (lf 96766553096206) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131109) (lf 127557845188696) (lf 8121131109) (lf 8121131109))) (node (node (lf 6509830161) (lf 8265060173910305767468) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1022438071759241238) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 7969714098252183502870) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227907))) (node (node (node (lf 204817) (lf 3342673) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 9371972909123995729972) (lf 11745452171) (lf 11745452171)) (node (lf 14027415695) (lf 2056252) (lf 14027415695) (lf 14027415695)) (node (lf 136905372803273) (lf 107762877497376) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956877) (lf 3506553) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 9150666036628746534988) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711205908) (lf 9395732492) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 17114718383) (lf 14496235580) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627475) (lf 14630469639) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246464044) (lf 1022413881831981068) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029675162) (lf 8191345238716696985614) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523800663)) (node (node (lf 12013854883) (lf 9371972904725949218860) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1022439171539320858) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976446263456) (lf 7969849206241004863510) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326221))) (node (node (node (lf 1384593) (lf 3293529) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 1144026463994478646) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065159822) (lf 1022431477910601798) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 811051) (lf 7231871364596804927524) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 963865986829303854) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 6493929531958414721038) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 122058542137406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832377997) (lf 1144039658604183652) (lf 14832377997) (lf 14832377997)) (node (lf 17114325167) (lf 1022431474152505358) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 7231862348601457147924) (lf 69825498701915) (lf 69825498701915)) (lf 1693419988264583256)) (node (node (lf 8412490009117514285188) (lf 8264979110216524578862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 1130525562998865952) (lf 14564335817) (lf 14564335817)) (node (lf 130307766132933) (lf 8560289131788860375062) (lf 130307766132933) (lf 130307766132933)) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 126455514972206) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 1022421580158320678) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243941) (lf 114359544709146) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624369291) (lf 3408231) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 117660227125306) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 16846094424) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194661) (lf 104464745218086) (lf 7584194661) (lf 7584194661))) (node (node (lf 5838675991) (lf 1105974) (lf 5838675991) (lf 5838675991)) (node (lf 11437512780695877238806) (lf 9371981940512506298464) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297584074776) (lf 7010483402019495477262) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007219) (lf 127556637229126) (lf 2007219) (lf 2007219))) (node (node (lf 6375563287) (lf 9371756731943835041836) (lf 6375563287) (lf 6375563287)) (node (lf 6778593349) (lf 15234924564) (lf 6778593349) (lf 6778593349)) (node (lf 1843297) (lf 7231817313704694988822) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (node (lf 3020251171) (lf 117659824472116) (lf 3020251171) (lf 3020251171)) (node (lf 130306155323533) (lf 1044959919931719728) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608659657) (lf 8191147090228696973344) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 783705509597364358) (lf 3359091) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 117661435084876) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 5903633720499123699724) (lf 14698569875) (lf 14698569875)) (node (lf 7584210991) (lf 120958090969136) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 9372063008604333998182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 7969849201842958352398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 7852564533)) (node (node (lf 1319057) (lf 8043744281021662281772) (lf 1319057) (lf 1319057)) (node (lf 12027736550504451858438) (lf 15234940950) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123710025212113) (lf 87970996813846) (lf 123710025212113) (lf 123710025212113)) (lf 3547567))) (node (node (node (lf 598057) (lf 3473749) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 9371981916323250487348) (lf 1417261) (lf 1417261)) (node (lf 16040845521) (lf 1022435875420307518) (lf 16040845521) (lf 16040845521)) (node (lf 8855486620552901755048) (lf 8191291205416773091360) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 139651667968076) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 107761535320076) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913457) (lf 15570108476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14698373275) (lf 1026943869403299936) (lf 14698373275) (lf 14698373275)) (node (lf 34638576148527) (lf 1022438071088152588) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 127552879132686) (lf 1810525) (lf 1810525)) (lf 7986667575)) (node (node (lf 55528894341157) (lf 9372026947921477763116) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 1022407286104293408) (lf 5973286981) (lf 5973286981)) (node (lf 811075) (lf 104463671476246) (lf 811075) (lf 811075)) (lf 3227925))) (node (node (node (lf 1646761) (lf 3440987) (lf 1646761) (lf 1646761)) (node (lf 792728653582860428) (lf 1144031961552699446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1044959921408114758) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958125) (lf 96768029491236) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 1080959575597105157) (lf 10403111059) (lf 10403111059)) (node (lf 33538661834773) (lf 8412724223781565628506) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211661586583) (lf 7969669057857863204878) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919390896) (lf 7969930296323065118788) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120957017735316) (lf 15436128358) (lf 120957017735316) (lf 120957017735316)) (node (lf 1564833) (lf 15234875406) (lf 1564833) (lf 1564833)) (node (lf 8523620447) (lf 882786895388966932) (lf 8523620447) (lf 8523620447)) (lf 16712130777)) (node (node (lf 1368103) (lf 8265060175009817395246) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1022408385884373028) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229092) (lf 7231844337501482516506) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375405))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 8855401021365870575662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 1022424878559035428) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798918) (lf 90170288537626) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693858444) (lf 1144039658134208566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461164236816) (lf 1022438075651555408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958115) (lf 7969849213937586257956) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 11678031918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 8855473103149164445786) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 5903651735997144842254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 118760409858116) (lf 974947) (lf 974947))) (node (node (lf 2214813711) (lf 16643981317) (lf 2214813711) (lf 2214813711)) (node (lf 4765294659) (lf 1022408384810631188) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 8191237155624174780436) (lf 123710025195735) (lf 123710025195735)) (lf 1121531563521933528))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 139649654702126) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 1022438072832983078) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 6125057710773940551712) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121270329483268) (lf 3391851) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 123157785346106) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 16846127196) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315497005) (lf 122056931524646) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 12483354682) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711590057) (lf 9150621013826612281444) (lf 16711590057) (lf 16711590057)) (node (lf 136903762043033) (lf 8560009904213916385294) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056419) (lf 8191345275000580702288) (lf 2056419) (lf 2056419))) (node (node (lf 6375530511) (lf 1144008871808253996) (lf 6375530511) (lf 6375530511)) (node (lf 125907840311491) (lf 1022408384944848918) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 8559982887014198624278) (lf 53332690018337) (lf 53332690018337)) (lf 1148555360443678942))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 8855446060660679245876) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132676) (lf 124807723647036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915977) (lf 7674701306558673305632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 8486529206778466173004) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6241804309) (lf 87970325725196) (lf 6241804309) (lf 6241804309)) (node (lf 17114734831) (lf 1044939574134423612) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877013) (lf 14362386518) (lf 14563877013) (lf 14563877013)) (node (lf 102816351084699) (lf 1022395190134030348) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350227) (lf 7969876223440722624526) (lf 122610379350227) (lf 122610379350227)) (lf 136355885383860)) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 1022408385213284378) (lf 14430036163) (lf 14430036163)) (node (lf 123709890961617) (lf 7010555464011580047382) (lf 123709890961617) (lf 123709890961617)) (lf 3260681))) (node (node (node (lf 1384583) (lf 3473751) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 9372062981116543303732) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966939791) (lf 16845881406) (lf 14966939791) (lf 14966939791)) (node (lf 893003) (lf 8191345248612301635616) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3506559) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 8486511197877514797142) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 120955675049996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510795824) (lf 8117504245614475083838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797005) (lf 1035953267547095140) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 1022398488803180558) (lf 8523341883) (lf 8523341883)) (node (lf 123709890977997) (lf 84672327663636) (lf 123709890977997) (lf 123709890977997)) (lf 17114783975)) (node (node (lf 99517413499043) (lf 8855247898978539700270) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 1130507970812559392) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 108861718052886) (lf 1859747) (lf 1859747)) (lf 3211553)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 8855419035764380090414) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 1022439172210409508) (lf 1663115) (lf 1663115)) (node (lf 135805189808295) (lf 10335256602) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 16643981366) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 16846028880) (lf 14027432081) (lf 14027432081)) (node (lf 1859787) (lf 118758262374436) (lf 1859787) (lf 1859787))) (node (node (lf 10182836929063844724740) (lf 12080701492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16443154597) (lf 136354072559706) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 7674539167076483022862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 127556503011396) (lf 811059) (lf 811059))) (node (node (lf 4228128791) (lf 1144050653854679160) (lf 4228128791) (lf 4228128791)) (node (lf 13624713411) (lf 1022425976996937748) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 8191345242015231868948) (lf 140202833862871) (lf 140202833862871)) (lf 1007675))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384613) (lf 1144013269854765108) (lf 1384613) (lf 1384613)) (node (lf 112713566560397) (lf 124806381404208) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738601) (lf 6494001599448057430048) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758505101) (lf 3285391) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 126456320278586) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 745555) (lf 15571116136) (lf 745555) (lf 745555)) (node (lf 15906676941) (lf 104465416306736) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 1026932874287022156) (lf 1677910037) (lf 1677910037)) (node (lf 136351522816152) (lf 9372026978707803340900) (lf 136351522816152) (lf 136351522816152)) (node (lf 1008925627905540248) (lf 91268994875406) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1728691) (lf 8191345279398627213400) (lf 1728691) (lf 1728691))) (node (node (lf 10551960982613441822734) (lf 9150422824656682041388) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1026930679425286276) (lf 972859989528608790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555735073) (lf 720658407778156566) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 8855464075059188760628) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 124809468690492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388457) (lf 8560145022098342395936) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 8855473095452583051340) (lf 11879702697) (lf 11879702697)) (node (lf 5973254165) (lf 8191147079233580695564) (lf 5973254165) (lf 5973254165)) (node (lf 1958119) (lf 13288128572) (lf 1958119) (lf 1958119))) (node (node (lf 1269787) (lf 1080983766396960858) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 1022405085738827788) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 114358739402766) (lf 122610245066907) (lf 122610245066907)) (lf 8121147479)) (node (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1022425977399590938) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8302034753247350751392) (lf 855766396733718550) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244301))) (node (node (node (lf 1384581) (lf 3211609) (lf 1384581) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 12482723894) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065159878) (lf 1044959921273897028) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909387) (lf 127554087092256) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 95666571755566) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 8486529212276024311894) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 81373390077966) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507191877809) (lf 118760007204926) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832328845) (lf 1117018060974129252) (lf 14832328845) (lf 14832328845)) (node (lf 8523341871) (lf 1022408384407977998) (lf 8523341871) (lf 8523341871)) (node (lf 123160135155916) (lf 6125057704176870785044) (lf 123160135155916) (lf 123160135155916)) (lf 2039929)) (node (node (lf 125905692598437) (lf 1116988373153005614) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 1022435873407041568) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 118757322850326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 9371954891426951331886) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 1022413883576811558) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 8560145018799807512602) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476787339) (lf 3457381) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 9371864826031473524794) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206673) (lf 1044959922616074328) (lf 15101206673) (lf 15101206673)) (node (lf 1663147) (lf 855775192826740774) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 131950455947318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579116744491030) (lf 125359358771296) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769431) (lf 8559982882616152113166) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056437) (lf 8191345269503022563398) (lf 2056437) (lf 2056437))) (node (node (lf 6375858209) (lf 17046757502) (lf 6375858209) (lf 6375858209)) (node (lf 8338874188302428700867) (lf 1022438071625023508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 5903651740395191353366) (lf 17114587355) (lf 17114587355)) (lf 2089087))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 1908905) (lf 112162266251316) (lf 1908905) (lf 1908905)) (node (lf 114912724033677) (lf 990888681689284656) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205353373736) (lf 8560036935707285307424) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 139650460008506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 78074720927756) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 8117540266714912718896) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 13691314252) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 131956831289446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454455960) (lf 855761998687207438) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 991349) (lf 122060555403356) (lf 991349) (lf 991349))) (node (node (lf 1297089471455625232) (lf 9150503889449974857772) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027664485213765386246) (lf 1022439171270885398) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600452128) (lf 8117288050842128351254) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293443))) (node (node (node (lf 335889) (lf 3375445) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 8855473082258443518004) (lf 12550758563) (lf 12550758563)) (node (lf 14966988999) (lf 1022424880303865918) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803241) (lf 108862389141536) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10805715087) (lf 3187075) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833321) (lf 131955086458956) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262308438036) (lf 7969849200743446724620) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1958063) (lf 999920069864292412) (lf 1958063) (lf 1958063))) (node (node (lf 14698111123) (lf 14630838362) (lf 14698111123) (lf 14698111123)) (node (lf 173726931304500) (lf 124803965485068) (lf 173726931304500) (lf 173726931304500)) (node (lf 9224371956933029609626) (lf 120955809267726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8523800631)) (node (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 1130525562596212762) (lf 5973286983) (lf 5973286983)) (node (lf 1013430876934635680) (lf 8117423158830949711894) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162383))) (node (node (node (lf 1646737) (lf 3342681) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 981902372551442486) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065127054) (lf 1022435875957178438) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1007691) (lf 8560036937906308562980) (lf 1007691) (lf 1007691))) (node (node (lf 10403094675) (lf 981880385338818606) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 7010438366023221690382) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 127556100358206) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832279693) (lf 1144039658738401380) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866543) (lf 1022435872199081998) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338139) (lf 6494001592850987663380) (lf 6510338139) (lf 6510338139)) (lf 13872496543863466164312)) (node (node (lf 8412526037914533249156) (lf 8855274920576303972398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1044959918857977888) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132901) (lf 122055857782806) (lf 130307766132901) (lf 130307766132901)) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 131953073193006) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 1022425978204897318) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500755045) (lf 118757591285786) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 9371909862027747311674) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 1022439175968505948) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194637) (lf 108862791794726) (lf 7584194637) (lf 7584194637))) (node (node (lf 3691175955) (lf 139646432886791) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730988573316399126) (lf 131956428636256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 7231844330904412749838) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056439) (lf 8117540284307098763344) (lf 2056439) (lf 2056439))) (node (node (lf 4228079631) (lf 918828887084285996) (lf 4228079631) (lf 4228079631)) (node (lf 6778626117) (lf 16845537300) (lf 6778626117) (lf 6778626117)) (node (lf 53332690051161) (lf 7674539171474529533974) (lf 53332690051161) (lf 53332690051161)) (lf 14093884496544365527102))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 9371909858729212428340) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629957) (lf 11811971120) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108608659625) (lf 96767761055776) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 8265123241897275113548) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380672499858) (lf 82472767504396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735143) (lf 122057602613296) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253527) (lf 1035945570965700694) (lf 1253527) (lf 1253527)) (node (lf 94905178124557991190806554) (lf 139653412798566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 8117423154432903200782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 958517)) (node (node (lf 15100813457) (lf 8265105209906579554348) (lf 15100813457) (lf 15100813457)) (node (lf 13490512067) (lf 16845553686) (lf 13490512067) (lf 13490512067)) (node (lf 123710025212065) (lf 8191093041535610290198) (lf 123710025212065) (lf 123710025212065)) (lf 3383707))) (node (node (node (lf 79791760605869320014184452) (lf 3490133) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 9150666023434607001652) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966988943) (lf 1022439173955239998) (lf 14966988943) (lf 14966988943)) (node (lf 9150634525732254580904) (lf 114359947362336) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 8265123247394833252438) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 8191291194421656813580) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 7969876249829001691198) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 120409073868947) (lf 1035951068658057312) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 1022439170599796748) (lf 4228341815) (lf 4228341815)) (node (lf 6510321755) (lf 5903633724897170210836) (lf 6510321755) (lf 6510321755)) (lf 113039213253971785714155574)) (node (node (lf 88253503491431971867082756) (lf 136350985551916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 1022408385615937568) (lf 7047028805) (lf 7047028805)) (node (lf 811043) (lf 7969876227838769135638) (lf 811043) (lf 811043)) (lf 3277077))) (node (node (node (lf 7379454317793767374980) (lf 3473755) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 14630469686) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418129) (lf 15235334214) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941731) (lf 855774093315112996) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 1080959575597105159) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 8855446081551400173658) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 8117243010447808053262) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367650955440) (lf 8191291225207982391364) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120957017735308) (lf 15436144742) (lf 120957017735308) (lf 120957017735308)) (node (lf 12819243169) (lf 16845488142) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451415) (lf 972858889278554132) (lf 69825364451415) (lf 69825364451415)) (lf 136905641238745)) (node (node (lf 30239321546787) (lf 8855355985369596788782) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107537483) (lf 747687706351681572) (lf 6107537483) (lf 6107537483)) (node (lf 8707908163813707907236) (lf 7969714100451206758426) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941))))) (node (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 9150548926545760272430) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1022431475628900388) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 7010555466210603302938) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5033271307) (lf 3440993) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 15435874358) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1022439175163199568) (lf 14027432137) (lf 14027432137)) (node (lf 2056431) (lf 8117423166527531106340) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 11678048302) (lf 1220629) (lf 1220629)) (node (lf 12148170917) (lf 126458467762266) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061571222) (lf 6493947546356924235790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 8191345268403510935620) (lf 974931) (lf 974931))) (node (node (lf 4228128795) (lf 16644087928) (lf 4228128795) (lf 4228128795)) (node (lf 5570601027) (lf 1022413882368851988) (lf 5570601027) (lf 5570601027)) (node (lf 15101321435) (lf 107762072190996) (lf 15101321435) (lf 15101321435)) (lf 2056315))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 1384615) (lf 837768490630168628) (lf 1384615) (lf 1384615)) (node (lf 100344827939109294114897932) (lf 1044959919260631078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454227529) (lf 7231862355198526914592) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11610988683) (lf 3441003) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221903) (lf 9371954898024021098554) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 1044959923018727518) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177957) (lf 127554489745446) (lf 16175177957) (lf 16175177957))) (node (node (lf 117657945956486) (lf 963882479503720524) (lf 117657945956486) (lf 117657945956486)) (node (lf 16711590041) (lf 126459138850916) (lf 16711590041) (lf 16711590041)) (node (lf 136904298930377) (lf 87970459942926) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056403) (lf 120960238452816) (lf 2056403) (lf 2056403))) (node (node (lf 6375858199) (lf 7527109346167288709164) (lf 6375858199) (lf 6375858199)) (node (lf 125907840344261) (lf 1022413882503069718) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 84672461881366) (lf 53332689952801) (lf 53332689952801)) (lf 1148555360443678910))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 124808529051708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915945) (lf 7969849211738563002400) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731789) (lf 3309943) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 8855464088253328293964) (lf 11879702701) (lf 11879702701)) (node (lf 5570600981) (lf 8191093036038052151308) (lf 5570600981) (lf 5570600981)) (node (lf 1974511) (lf 12751192124) (lf 1974511) (lf 1974511))) (node (node (lf 1319065) (lf 14362402902) (lf 1319065) (lf 1319065)) (node (lf 1126004372998078634) (lf 1022398488668962828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610379350219) (lf 107761669537806) (lf 122610379350219) (lf 122610379350219)) (lf 2023543)) (node (node (lf 3422855203) (lf 119858310889516) (lf 3422855203) (lf 3422855203)) (node (lf 15503777987) (lf 1022413882771505178) (lf 15503777987) (lf 15503777987)) (node (lf 123709890961569) (lf 7969786155846221561878) (lf 123709890961569) (lf 123709890961569)) (lf 3293449))) (node (node (node (lf 1646727) (lf 3490135) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 139650057355316) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966907023) (lf 1022431477776384068) (lf 14966907023) (lf 14966907023)) (node (lf 892971) (lf 120957017227296) (lf 892971) (lf 892971))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 8855446079352376918102) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 122055186694156) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488242360368) (lf 114361960628286) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14832378011) (lf 1035953267681312868) (lf 14832378011) (lf 14832378011)) (node (lf 4228309039) (lf 1022399588314824718) (lf 4228309039) (lf 4228309039)) (node (lf 15101305051) (lf 7231844334202947633172) (lf 15101305051) (lf 15101305051)) (lf 17114783959)) (node (node (lf 125905692565667) (lf 98967723868206) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 1022424878290599968) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 8117504223624242528278) (lf 1876069) (lf 1876069)) (lf 3244321)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 1035920284480454790) (lf 119858445107246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 1044959919126413348) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394310) (lf 7674701303260138422298) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476770955) (lf 3375461) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 1144050653250650166) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 990910671921840216) (lf 15101206729) (lf 15101206729)) (node (lf 1859755) (lf 127554355527716) (lf 1859755) (lf 1859755))) (node (node (lf 10268876947) (lf 112159246352438) (lf 10268876947) (lf 10268876947)) (node (lf 16443154581) (lf 139652607492186) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 7969687072256372719630) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 8560226107782356140102) (lf 679987) (lf 679987))) (node (node (lf 6375612439) (lf 17046683653) (lf 6375612439) (lf 6375612439)) (node (lf 14161584323) (lf 1022431474555158548) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 120956211920916) (lf 17114603743) (lf 17114603743)) (lf 2089211))) (node (node (node (lf 106501) (lf 3277117) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 102266661453876) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849485) (lf 1022424879364341808) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642313) (lf 747685503100567584) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758734477) (lf 3375473) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 131953878499386) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 680003) (lf 16846225512) (lf 680003) (lf 680003)) (node (lf 15906676909) (lf 107763951239216) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 1035940073541779532) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 7010555459613533536270) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9224480056518695862450) (lf 120960775323736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1022435872735952918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332287299617) (lf 7010483406417541988374) (lf 53332287299617) (lf 53332287299617)) (lf 3162371))) (node (node (node (lf 1630343) (lf 3244369) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 9150611980239078457396) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 127558583386172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899593) (lf 104464342564896) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 11879702673) (lf 9150621000632472748108) (lf 11879702673) (lf 11879702673)) (node (lf 6241689621) (lf 96766418878476) (lf 6241689621) (lf 6241689621)) (node (lf 16040911023) (lf 13959299132) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107127819) (lf 14630469637) (lf 6107127819) (lf 6107127819)) (node (lf 9224227823600260169882) (lf 1022407284762116108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 8117540248023215046670) (lf 122610245001371) (lf 122610245001371)) (lf 8121147447)) (node (node (lf 12013838499) (lf 9371954890327439704108) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1022431474957811738) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764448) (lf 10066821142) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260685))) (node (node (node (lf 1646725) (lf 3227993) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 1144016568389681206) (lf 97318390292645) (lf 97318390292645)) (node (lf 999913480043151502) (lf 15235317828) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909355) (lf 747687702123823140) (lf 909355) (lf 909355))) (node (node (lf 1812127763) (lf 837765197262700590) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 125358687682646) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 5682272792713718054926) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856721) (lf 8191345265104976052286) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805747853) (lf 15301910628) (lf 10805747853) (lf 10805747853)) (node (lf 12819325103) (lf 1022413881966198798) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 738671706776043540) (lf 1826911) (lf 1826911)) (lf 13872496543863466164312)) (node (node (lf 125906229502117) (lf 11677384750) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1022438072430329888) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280612) (lf 8191345243114743496726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 125356003328046) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 792724802137096230) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 104463939911706) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624270987) (lf 3506533) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 8043744288718243676218) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948497) (lf 14496325720) (lf 16174948497) (lf 16174948497)) (node (lf 9224444023323630321834) (lf 11140562982) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 136348502523958) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 8855473106447699329120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967257) (lf 84671925010446) (lf 8120967257) (lf 8120967257)) (node (lf 2007267) (lf 120959567364166) (lf 2007267) (lf 2007267))) (node (node (lf 1812127759) (lf 95669054717996) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 1022439171136667668) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 6493947550754970746902) (lf 17114587351) (lf 17114587351)) (lf 14093884496544902529118))) (node (node (node (lf 1155205) (lf 3490115) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 8043744285419708792884) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 1022438073504071728) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404901) (lf 91270202834976) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 8486466156383682871372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 666609714691473420) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 118759067680816) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 981902375571374166) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 9372026979807314968678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 9529950222) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 127558113624156) (lf 8121131061) (lf 8121131061))) (node (node (lf 1319065) (lf 112161729380396) (lf 1319065) (lf 1319065)) (node (lf 12027736542807803314182) (lf 1044959918186889238) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738332016672) (lf 8191075027137100775446) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3416479))) (node (node (node (lf 598033) (lf 3391829) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 9150620987438333214772) (lf 12550758539) (lf 12550758539)) (node (lf 16040730823) (lf 1022431477373730878) (lf 16040730823) (lf 16040730823)) (node (lf 9150666052579048063176) (lf 7969930276531855818784) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456911) (lf 3219847) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 136353133035596) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 104463000387596) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 14764703804) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 1026943869269082208) (lf 12550627467) (lf 12550627467)) (node (lf 173726931304492) (lf 1022425976460066828) (lf 173726931304492) (lf 173726931304492)) (node (lf 9224362949183415074970) (lf 8560289127390813863950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 7986798679)) (node (node (lf 1351717) (lf 9371981911925203976236) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1044959918455324698) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 8191210135125922136086) (lf 827491) (lf 827491)) (lf 3178773))) (node (node (node (lf 1384601) (lf 3359067) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 1117010363385823286) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 1022438074980466758) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 614443) (lf 91270471270436) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 1008901983103090734) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 9372062999808240975958) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 7231799294908138962958) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 8117459212916736180292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87971266199692) (lf 1080990363466727526) (lf 87971266199692) (lf 87971266199692)) (node (lf 139650796044462) (lf 1022438071222370318) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701911) (lf 96766955749396) (lf 69825498701911) (lf 69825498701911)) (lf 1693419988130267224)) (node (node (lf 8412526040113556504708) (lf 102266258800686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 15235022880) (lf 15638143177) (lf 15638143177)) (node (lf 128108474179749) (lf 127553416003606) (lf 128108474179749) (lf 128108474179749)) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 9372026949020989390894) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1022431475763118118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642343) (lf 120956614574106) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155307) (lf 8265123232001670463546) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085556881) (lf 1044959922884509788) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194605) (lf 114360350015526) (lf 7584194605) (lf 7584194605))) (node (node (lf 5838921751) (lf 1080966174210916410) (lf 5838921751) (lf 5838921751)) (node (lf 1482921) (lf 136354475212896) (lf 1482921) (lf 1482921)) (node (lf 136904298930391) (lf 7969714093854136991758) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023651) (lf 8191327260602071187536) (lf 2023651) (lf 2023651))) (node (node (lf 6375563279) (lf 1008900880973873196) (lf 6375563279) (lf 6375563279)) (node (lf 97926681079912863791333380) (lf 1022401787874983958) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051153) (lf 7969687076654419230742) (lf 53332690051153) (lf 53332690051153)) (lf 115457101795695841518534718))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 3154468899) (lf 8265123228703135580212) (lf 3154468899) (lf 3154468899)) (node (lf 121509793800333) (lf 15235153968) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803303) (lf 855771894291857440) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688721) (lf 9150566957436944203852) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973368901) (lf 6125039685380314759180) (lf 5973368901) (lf 5973368901)) (node (lf 7449927727) (lf 127555160834096) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 136355548954736) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 8191210130727875624974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16712114405)) (node (node (lf 1843361) (lf 9150548925446248644652) (lf 1843361) (lf 1843361)) (node (lf 14430052551) (lf 1022405086678351898) (lf 14430052551) (lf 14430052551)) (node (lf 123710025179345) (lf 7010510428015306260502) (lf 123710025179345) (lf 123710025179345)) (lf 3178761))) (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 131953475846196) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040730767) (lf 1130525565012131902) (lf 16040730767) (lf 16040730767)) (node (lf 9150666052579047833768) (lf 8117540257918819696672) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 9150566962934502342742) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 114358605185036) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129454063665) (lf 107764890763326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868939) (lf 1080987064797626464) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705591) (lf 1044959917515800588) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555817037) (lf 7231799298206673846292) (lf 53332555817037) (lf 53332555817037)) (lf 17114800375)) (node (node (lf 88255274414891845003001860) (lf 9372062976718496792620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 1022413883174158368) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 8191237156723686408214) (lf 1876195) (lf 1876195)) (lf 3277079))) (node (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 15033172022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192721) (lf 16845946950) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056429) (lf 999889283538452516) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 1080959577141149742) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764785700) (lf 123159932829786) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804653068439) (lf 8191029986742780477454) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085497268139327664) (lf 8560226106682844512324) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120956615032972) (lf 1144040758250029158) (lf 120956615032972) (lf 120956615032972)) (node (lf 1450145) (lf 1022399588717477908) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 999880487445430292) (lf 6376087639) (lf 6376087639)) (lf 16712114409)) (node (node (lf 56628540203047) (lf 112161863598126) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 1022413883442593828) (lf 6107521035) (lf 6107521035)) (node (lf 9003056068993060733092) (lf 8117288053041151606810) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325))))) (node (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 117659421818926) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663171) (lf 1022435873675477028) (lf 1663171) (lf 1663171)) (node (lf 108203214782563297027211302) (lf 96767358402586) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3473761) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 16107044918) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206733) (lf 1044959922079203408) (lf 15101206733) (lf 15101206733)) (node (lf 1958091) (lf 104464611000356) (lf 1958091) (lf 1958091))) (node (node (lf 3556941843) (lf 1144009971924451374) (lf 3556941843) (lf 3556941843)) (node (lf 12148170901) (lf 9150666044325327929434) (lf 12148170901) (lf 12148170901)) (node (lf 9076770979996205891734) (lf 7010456380421731205134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974899) (lf 120959433146436) (lf 974899) (lf 974899))) (node (node (lf 6375612443) (lf 16643981319) (lf 6375612443) (lf 6375612443)) (node (lf 97322144410151951708749891) (lf 124804502355988) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202833862875) (lf 114359142055956) (lf 140202833862875) (lf 140202833862875)) (lf 1040507))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 1080962874132054068) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301387) (lf 15235072038) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454227497) (lf 8191093047033168429088) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13758472331) (lf 3457387) (lf 13758472331) (lf 13758472331)) (node (lf 105015105904783) (lf 125356808634426) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 15235530846) (lf 1728595) (lf 1728595)) (node (lf 16175177933) (lf 999895880608219184) (lf 16175177933) (lf 16175177933))) (node (node (lf 117657878806662) (lf 1008918475643289676) (lf 117657878806662) (lf 117657878806662)) (node (lf 2039977) (lf 9371981942711529554020) (lf 2039977) (lf 2039977)) (node (lf 136904298930329) (lf 8191093037137563779086) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859795) (lf 122059750096976) (lf 1859795) (lf 1859795))) (node (node (lf 6375858191) (lf 8043618180232095678508) (lf 6375858191) (lf 6375858191)) (node (lf 918844288368394372) (lf 1022425977131155478) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800657) (lf 6051252714582900473878) (lf 53332555800657) (lf 53332555800657)) (lf 1148555360443547838))) (node (node (node (lf 1171591) (lf 3490125) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 9371954894725486215220) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 124809065988156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803301) (lf 8117423164328507850784) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 9150611993433217990732) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241853509) (lf 90169349013516) (lf 6241853509) (lf 6241853509)) (node (lf 16175194287) (lf 972885277557686332) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563942553) (lf 1008926172224684122) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078618) (lf 1022399588180606988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610379350171) (lf 108861181181966) (lf 122610379350171) (lf 122610379350171)) (lf 8523817079)) (node (node (lf 87650737709102135901454371) (lf 9371927868729675431980) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127008023044291) (lf 1022421579353014298) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890896033) (lf 8191147084731138834454) (lf 123709890896033) (lf 123709890896033)) (lf 3326217))) (node (node (node (lf 1187973) (lf 3539287) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 918836583665713206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040648847) (lf 990899676805562436) (lf 16040648847) (lf 16040648847)) (node (lf 909411) (lf 8560289137286418513952) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 123159664394326) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 127552744914956) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312604388730732592) (lf 8117540274411494113342) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094669) (lf 1080989262411497479) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672815) (lf 1022401787338113038) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 7969714097152671875092) (lf 14832853197) (lf 14832853197)) (lf 16577781975)) (node (node (lf 125906229436579) (lf 918829986595913774) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 1022425977802244128) (lf 14564270279) (lf 14564270279)) (node (lf 59930430971941) (lf 114359276273686) (lf 59930430971941) (lf 59930430971941)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 8486511175887282241582) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 15235055652) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394278) (lf 7969849208440028119066) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624254603) (lf 3391845) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 17046683702) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948553) (lf 1022438076188426328) (lf 16174948553) (lf 16174948553)) (node (lf 2056395) (lf 7010555472807673069606) (lf 2056395) (lf 2056395))) (node (node (lf 12147925139) (lf 123154362794038) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 8486529217773582450784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288983) (lf 8117261024846317568014) (lf 6510288983) (lf 6510288983)) (node (lf 111830139851395718072385586) (lf 114362497499206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228128783) (lf 17046741118) (lf 4228128783) (lf 4228128783)) (node (lf 14161600707) (lf 1022435872601735188) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 122055723565076) (lf 14967070935) (lf 14967070935)) (lf 2056411))) (node (node (node (lf 172037) (lf 3309885) (lf 172037) (lf 172037)) (node (lf 1450153) (lf 9371783757939645825076) (lf 1450153) (lf 1450153)) (node (lf 121510062301381) (lf 1022431476434206768) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642281) (lf 7010510433512864399392) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 9372026955618059157562) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 5903597691702104670220) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 108863462883376) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893719) (lf 1117004866834595916) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 9372063007504822370404) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117012018962432152) (lf 8191147080333092323342) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2007157) (lf 122060286967896) (lf 2007157) (lf 2007157))) (node (node (lf 6509830169) (lf 9371783753541599313964) (lf 6509830169) (lf 6509830169)) (node (lf 1026932878649892996) (lf 990874388038123542) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944728738600517712) (lf 7231844335302459260950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139))) (node (node (node (lf 335879) (lf 3260753) (lf 335879) (lf 335879)) (node (lf 12550791339) (lf 125356405981236) (lf 12550791339) (lf 12550791339)) (node (lf 14966989003) (lf 1859644) (lf 14966989003) (lf 14966989003)) (node (lf 136904835899561) (lf 7969876233336327274528) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 126457528238156) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711205956) (lf 999876089398919180) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2089199) (lf 999917870841004092) (lf 2089199) (lf 2089199))) (node (node (lf 6107389979) (lf 14630821978) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 1022408384273760268) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 118756785979406) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8523800679)) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 1022438072027676698) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714698912) (lf 7674701301061115166742) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293453))) (node (node (node (lf 1253521) (lf 3277145) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 13690830902) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074081079438) (lf 16845930564) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811083) (lf 7010510435711887654948) (lf 811083) (lf 811083))) (node (node (lf 3422773267) (lf 918829990555516974) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 126458199326806) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 5903633721598635327502) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 120959030493246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832378005) (lf 15301927012) (lf 14832378005) (lf 14832378005)) (node (lf 17114325179) (lf 1022425976594284558) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 7010501419716539875348) (lf 53332690034775) (lf 53332690034775)) (lf 1693419988264583272)) (node (node (lf 6641602578041397330052) (lf 1144009971319881774) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 1022439171941974048) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 120956346138646) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 8855473078959908634670) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 124805710315558) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 107762474844186) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3359079) (lf 11476885643) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 8265105217603160948794) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 123709085556937) (lf 15235481688) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 7969849215037097885734) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 1089590) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 126458870415456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288921) (lf 6493974567954688507918) (lf 6510288921) (lf 6510288921)) (node (lf 2007251) (lf 122059079008326) (lf 2007251) (lf 2007251))) (node (node (lf 4228079639) (lf 98967589650476) (lf 4228079639) (lf 4228079639)) (node (lf 6778560579) (lf 1044959918052671508) (lf 6778560579) (lf 6778560579)) (node (lf 1144037465621479638) (lf 7010456384819777716246) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14093884496544902529086))) (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 8265105214304626065460) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301325) (lf 1022439173015715888) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835916005) (lf 7674638256163890004000) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11745222795) (lf 3539313) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 9150548943038434689100) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 8191345257408394657840) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 1008923973335646294) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 136354877866086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189211) (lf 7674701296663068655630) (lf 52233044189211) (lf 52233044189211)) (node (lf 958565) (lf 127558247841886) (lf 958565) (lf 958565))) (node (node (lf 15100813465) (lf 9371864818334892130348) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 10067140630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212121) (lf 8560009908611962896406) (lf 123710025212121) (lf 123710025212121)) (lf 3514795))) (node (node (node (lf 335897) (lf 3424597) (lf 335897) (lf 335897)) (node (lf 6862972516324592599178) (lf 126455917625396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027382927) (lf 972881979761164350) (lf 14027382927) (lf 14027382927)) (node (lf 9150666052579048063144) (lf 8117504229121800667168) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940559) (lf 3416479) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 9372062994310682837068) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 8191237151226128269324) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913489) (lf 14898937916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698111115) (lf 1026943867054456839) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 1022431474018287628) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 122055320911886) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 7986798647)) (node (node (lf 55528894308389) (lf 131952938975276) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 15234973722) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 8560145016600784257046) (lf 843875) (lf 843875)) (lf 3195157))) (node (node (node (lf 1646745) (lf 3391835) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 14362001462) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1022439174492110918) (lf 1712209) (lf 1712209)) (node (lf 109412288176133264657432618) (lf 8191147092427720228900) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 1035923580867362862) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 7674521152677973508110) (lf 122609976631447) (lf 122609976631447)) (node (lf 8892402629997261095088) (lf 8560181070686570725444) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 990879889287708812) (lf 1117019160485757030) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564849) (lf 1044959917650018318) (lf 1564849) (lf 1564849)) (node (lf 6510338135) (lf 855765297222090772) (lf 6510338135) (lf 6510338135)) (lf 16712130793)) (node (node (lf 8412526040113757855876) (lf 9371783754641110941742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8560262142083443769540) (lf 16845635616) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041039229124) (lf 7010483408616565243930) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309863)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 136351119769646) (lf 7046832169) (lf 7046832169)) (node (lf 100344237589254090412032012) (lf 1022435873809694758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454243913) (lf 122056126218266) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510351) (lf 8855419042361449857082) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 14764761180) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315693645) (lf 8117540261217354580006) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546404981246148614) (lf 1116994971229945914) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482905) (lf 9372063005305799114848) (lf 1482905) (lf 1482905)) (node (lf 123709622509721) (lf 8117288046444081840142) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023635) (lf 8560262142076933308496) (lf 2023635) (lf 2023635))) (node (node (lf 6375858203) (lf 1080958476085542956) (lf 6375858203) (lf 6375858203)) (node (lf 112713432342723) (lf 1022405086409916438) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690051105) (lf 8117261029244364079126) (lf 53332690051105) (lf 53332690051105)) (lf 140204310257855))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 119858847760436) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 11812167728) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 10737909792) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731791) (lf 3473779) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 119860458373196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973368853) (lf 6493974566855176880140) (lf 5973368853) (lf 5973368853)) (node (lf 8523735087) (lf 936853181466918972) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780629) (lf 1080981567373705302) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 139654083887216) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 8560145012202737745934) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 16712114357)) (node (node (lf 15100813465) (lf 117659287601196) (lf 15100813465) (lf 15100813465)) (node (lf 15503794375) (lf 1130491477735243802) (lf 15503794375) (lf 15503794375)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (lf 3211529))) (node (node (node (lf 1187975) (lf 3408215) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 9372026952319524274228) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966939847) (lf 12751495230) (lf 14966939847) (lf 14966939847)) (node (lf 9150666052578913616040) (lf 8191327234213792120864) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11879587985) (lf 3441023) (lf 11879587985) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 119861129461846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151174) (lf 118756651761676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992464) (lf 108864402407486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 981886983751221386) (lf 15033475168) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341807) (lf 15234859020) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 7969669061156398088212) (lf 6241869901) (lf 6241869901)) (lf 16712130791)) (node (node (lf 88255274414894044026257412) (lf 139649520484396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047094345) (lf 124805307662368) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 107762206408726) (lf 1892579) (lf 1892579)) (lf 3326231))) (node (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907596) (lf 1144037459110920246) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632368042000) (lf 1022435876628267088) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941707) (lf 11006345252) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 1116988374160179246) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950764785684) (lf 9371954915616207143002) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116066455) (lf 8559964868217642598414) (lf 135804116066455) (lf 135804116066455)) (node (lf 974965) (lf 114362363281476) (lf 974965) (lf 974965))) (node (node (lf 120957017686156) (lf 16107217008) (lf 120957017686156) (lf 120957017686156)) (node (lf 12752126112) (lf 1022405086275698708) (lf 12752126112) (lf 12752126112)) (node (lf 8523604059) (lf 9932603412) (lf 8523604059) (lf 8523604059)) (lf 16712114393)) (node (node (lf 88858040197222780681601030) (lf 9371864819434403758126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679563) (lf 124805576097828) (lf 1679563) (lf 1679563)) (node (lf 9003074083391570215076) (lf 8191075029336124031002) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p34688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea836d06d0a31421e293807a81bf051406f508591ae22ec3874c298e4641a424a87810de23e1464c8c410e4a1c6c34886850092011c025804d17762dec61482af18fa141c14584db11e11f5e46a87d6a1073e543df50818fca06ca83fd07f0ab6157c560507f95fa158455f507d827a048283dc3cb08e941e6251807aa0ef1d3c3ab8a8ea0eb0b941748a289033233440c50738ad605fa838c739117b233445e870e901f235c407506f918621b23e9c8d30fa541b643688c30fc93f163aa84df1f8a180a835c55f15b14186347868518213e5646a87c8995b051c06fc0df00f53046023804d08dd1c8e83190690e461c6c34286f50de6418411780e3182201ec7ca804d0c1e41ac4bd4c11807200ec6568c110bd231ba835ccad1852180463e5063a0d21c8c34287130652418c32386f50de617dc2fc822f01c600ec03d801b045e0c8416b81eea0c741a43429063045e194c37a50698e361a1438986510de6419e1f88782a0c70ca483183290d0a1be44b6896f092a01ea832c0e100f5418e4b6896f20a5418638d871302921e0a82fc395099d417624a86f88fdb1fb43df505b9042205a4b9c9730f8141664368973918621323f7c8c30fdd25c64b8897300f5415e06b807aa0ab052403d505385ba0b6c03d50518d8e0ac219bc33710521502827d0250aaa1a5425c84b704964136123802aa0970bcc1788404a0931e24174814f1ec614ec414c829106621fa823c78d0ec61b243d24f718f160d7444448759ee221d2810c75920410d161a287a490c32334430504587361072821c149045e4106071807aa07f20cc414503d858a0ab281dc2c5056140e640d889d916a22727dfc78b06ba3efa81bc78b05d20d6c199503587921832819c363066540c6257856f0a7140be3c5814f0ae614f2816c8830b6540ae0ac9006a05305647a850278e9e1aec3ca50258d161c9c2aa502388121a52810c11d0635407e3698694a03b1224237501b87fe110a7f1c3ef00f53cf63c88f3906963cf417882f31fc51f0e3e1805a9e731e44349825304aa3ce280cc4af09c1405e35386f2868b1c841a250158d6e1e52809c6c70df140464538676a01f1b0c3d1500d8d5210247f8500b8eca1e8a7f0c7910e560bc41798fe10aad40263c885510e560d32803c791049e0db41a45005849e1a52801c4870b9540063c8824f06e61b441a287210f553ff63578ffc9fff09247fec0ad04fd3fee46d88749ff31afc7c14f6f8f2205742078f6f1ff11e6e3c3879a9ff31e4412a815d06953fde36187a89feb04746ea48898ea61e623dbc7b711113fce07c81269b7b1adc7c1452d8a1e1382294c52900ee14b2284c36503fa36f2281c5090e3e140a3cbc6bf0f0e1d4c1b387969fe31b1434a4fef8816101c0154fed87921d9c30a847508d60aa406b80b89fd71e1c3a786bb0f2d181e2eb86069fd3177c36583c90ece18527f3c3ff1fa93d2e11382210bf13d1e2ef85e3041522867a587948f771eec45086769e7f177438c8f470012089c2fc487d90fa3cfc7c14fe58f6e21f243bc8d710ed3f8e2078fe082b702640ad8fe1881a00aa202c405080200aa7efc7950f6b1ed443b4fdd8c3218127e5cfcb11bd3f6e2f085e30055211645a88449fb33d044564fd78d3a3f2437087ff11b622b27eac6af1f353f4e255855f0a713f4635b8fcf8f0e1e5a7e6c0b108dd20162ee86ad1f351ee63dc88049f97233444d4fc9846e0ae414a4fc78d121a141a24f499e9219da7e2c89d116a218a7dbc79d1f6e0a527e1c67710f622d44534fc1815a0a027dfc2e906653ef611f82e906753eee25484de8f2b1e1c3ca4fb990ea236c4214803916a200a7dbc803116a23827dac2090d9a08327d9c0f102253ec602582090d9a00223e1c8ab0f853ebe01c8221039207ca07bc4b10aa103d607b80f50e593eb617583449f571c8439585009f531394276872c9f4f04042a584ba9f4b00dc0a0807a9f4707240f84fa19f361a543c7815e9f3f117c7ce83cb08a60e242214f9d87c60f942214f9b8f22092434a4f998d963e5e1ff86949f2b012c112807a9f2701341f4807a9f2339ac36e8e5a9f1f05b41874f8d86f20df475547ed91aa1fb2004c22100113e2e1bc8e988013012c0e4820c8007012c111820e80030024001800100b60ecc3de883b91a620ea7c4c78d0eba3e1a24bc49700f53e1e36883710f493e16193832900f53e0e3c3875306d21e727c0c8bd119a208a7adc78f0b0a3d6a7bfc06f0a553df6254850f09bd3dee36984749ef31d8429085009eef236c40f4f758f0e0ba43a9833b1eae1e5a7b9cf610b5d3dc646d88828f6b1ed446e4f6f8e56155a32bc6570aad3d463c88f509eab175439c86a11ea93db6175830e9ed7143c2d74f698bba17da7b3c78f080615527b2c3ed0f053d8e0a7833a9ec33d044414f5f874600aa7aec78f0962163c7adc4090a9d3d663c784b10b1e10242ab4f5791ba208646b88209eab07642f74f538f220d127a8c24906911c360a7823f0e1a14ea7a7c5150ee11c36386833a8e131e1c3cc88dd0f6a21dc1fd86a31e9a1c2429c4f4d8f0e1afc11b87971e9719dc46e8f4991ae228a7a3c2f104193d161c483e30e7a0eaa7a1c789029e0cda7a0c8db11b13cfe3db88e29e7b1554395834a9e7715842674f398aaa195e25b84b90055195632a80790cad) (ReplayFast.packedGroup 6 0x20721c3c88b070d2196445886490b7222c42d48479116211a3f0c88b0fc1224645a9010838f22d40e34881916a22ca439c8cd11952046466881090af233442b4839919a2242418c831107121464188872908320c44284835906221023adc8810eb520be440889e9017220441747f79102202a3fac8810fed1fce44087f28f5f23543d747ad91a61eb23f4c8d30fe91d6e462875a8e1f230438747c7917e1c3a3e2c8b90e1d19de4548676870f20d41c341c78fd2071a02dc7c700b51efe3e2805a8f7b1efc02d47b38f7a016a007c7b3001d1ec63d8800e8f5f1ebc00750c587361a7c39b842301360a040ea85ee9fbb1ad42eb8fdc86671e2c199433b8f160cea19ac78b06690ce63c583388f3b1e1c3ce453d8f1214f22a0c7890a8114e63c485388a771e2429d453f8f1214fa2f6c5d50bd917be2ea85ee85b31aa416c50998bc2426283ec04920f942363c6908c92e71e344b948a38bbe228a84ac4892129424e35390929fff1abc7ff4ff78f1a3fda807c78d201d402e3c6900a9f6308847d84fb580963ed27a5c5dd1e953ece01b8fb29fe701247f940f78f1e03da7d6c7911f593e8e1108fa29f0f1e347c3420980960822105c04b04150836025820c8423012c10843cb809a0f2a3d3c78d0f4d1e963c687a48f531e343d447a38f1a1e8a3d5c78d0f55083e025820e83e300e40f845538f1e154a2a8c78f0aa10d363c8834c8aaf1e3c2ab454f8f1e153a2aac78f0aa9074e2f181d2872717841c946158bbe1852091c0490245049e0248126824b012409240b9808e02e2057c035015d044e01b81128243012409045f98bba17e22fec5dd0bf9184e2ef86128c23177c308460f8bbe183a306c5df0c1907be01c81ee83ef00e40fb41f3807207ca0fac03903e90ea601d83a8874f00ec1d343ad80760eb21d5c03b07550ebe01d83ae868f1e441a343498f220d221a5c791069517ee2ee85fa8bff17742ff4df9807237e23c2c6a50f0940963c790249e8f012c7a34f4580763d12861c26304be331a3d6c7ad001d02560c18d30812702e404980950d29430602d810b0fae1efa85fcea50dba3a7285ecd590306388285dc5131bd50e3e1e585e1071e1cb285cc68d04aa094c39690b7896612d401550b59c7e3b342d68ed0a16705fc0bc808b015d42c638a871d0f0542be023804b055d42b63c4878b154142ae39e86470f0542a635081d904cd429e2bc857f15f942963c48787161940d63b086c50bbe18f481a50a3809a140a850c6bd0e9e1e7282ec5d50bae2c9216cc2d920b9427e3a7875115dd3d966a0828b1d3117de39e8f650bed427635f86bb143141ee011840b20f5426e84385d2a1330f9c1f68392a10f149484350978a46141a84ac6c507fe11c26fcc063003607ca68dcd1b1b5e06546fc4dfd9bfa36cc0ca8d1ea1271b1424486f8a0bb1b1482e50919e822232847c5d70d7a1d5c0fe86049cdb07640fe8e6ca0d3177c834508d8eba25ca845c8130ffb22d43fe50838d8a124423950698c7a1d7c45150638d8a124437c50618c7a40ce36086f49ce312bc2bd853a917715ec3ca481f8a8e057a036c4e70e590176036863d12f2185c01d878512da017436388bb11ce0b3c7c4898f20c23e0435d874f0f0e1a842ea87390bda223446d881f112e39c430281f9055a08d4127892105ca0d3c819506183b23e027e6c2f50e593ee63c5823f06b20cca7b5c2d7050539c61b68917124208ec1a78fbe9ad700dc01c8f6c97f70bf4449c893116a204a45dc03500720b24122827c80bb01b431e805d002a01ac481820b1ed63e04036863d12f21af430b803b0f0a25b42ea803700721ce448b875703fa0b8c5fd8e711ad6181444c88d7117613143874f6b9ed63e0619089089ed700ec3c2896d03b2239c16b8039006a0a0a744c6890df131f67c0870e98df16242e847ff91b61ffa614c5e919552eee10a8c249737016c84180a292e71b0c3d2406d80761e144b680390d8a1bd4379848912620e6c744803b0f0a25b4036873f1212076416b88e691b31b1424886f2914b1b1437a48a38d82183a036c72300da263c3ae86c30dea0ddc3d2406d8d8a1bcc23b84910912257c498806d0e8a1d7c3b0897912861aec2ba879511b2236c44185611ed501b601d878512da1b143798477092212243c188a300d201b429548a3914624c434f895f0f0e15841cd88a5129e0fec7e988a79f721072452c03b0b1e3c22451c57912bd20063b0851d0f051f2636382cf0de91e162ee873d0c8e17da391c7c9006a00e439190630d222004378827d091218f42ea878f0f1a1e143c889310d3e253c4c7892112f2239c1fd823b0d7619dc45388b510f612441fd895f0ae23f4a44dc8b5112520063e4803500761c8c31e861720c61e3c3c687850d1e1a143c886f9088e0adc2ea894f131e24844bc89310e9e1aec16b82cf0d3e0fec473890304760d8433b88a51146233446b889b100221b414c83b11f9921b635d86028f83230c3e0805a909712044b9805a8f9341a439186530d0a30a437c906320c218f436a87810f911fb602d87ed03b51f2664580df17ee03343b58c9907ba04d42d68481109a212c46188d510da1f2428c84d517760f2c1c48c6f00660e6c26584c71736328c7d2817301aa2d845bd807f013d2eee347868518fa136c5dd813b00f6035423750898276)) (q (ReplayFast.packedGroup 6 0x282e2ac8a871416474c85291d916122cfc57883690ea6047425791df10f23f9440c886111c6138c7c183b10cda1acc35f86bb11aa286c5998aad23b6297417191c320421cd40fc8b3d23c31d7c30a51df895e156429c83fb0ad22b4a8eec6bb2376237c7c1513f8e7a44fa8edc36d234d47662c48a0aa3af0db48eac2c506fd44b6124837f1ea60ca482787192259474e2c68a0aa3a30474270c51109c1473e28884cea3970bac1a54a0b941642945438b09167e0da43a991cb239b2cf444488df10e62c6c28a87330ee1472e54391c7167d472643f8fe5207e238c465866d1f05471e2ac91110642297243ec14f11aa14ec336887ca22312ac3a982e30e76470c8888538a38b07b42fc51118cd619bc8888f82a3871d4c43c8fe5117a238c3338f82a3833f2c84751bf8ece183a8dec75703fa423c81cd039062946ee2eb8757117946e61758346a36f09541a451b58c2e183a8d3c24f1f59374608e8dd0a21f21cc3b84b07815a1abc12282c504fd2c0e0c081851ba12bee0938ff301f60d1a505d1a7221e282a54fc2e92041282e8238b0315f62a1c8d78b070a2a46d45058f870eca14a4775835b231a2a7a8dac28506ca07f47758e99041e46ce03c80750a6546c60fe8e98a21f1e248d390470ab22a1c8d882e9029e468c50d8b331f1212ac2eb8757167a14ec399910ea363469c8238a8716362ab4599918d14360d940fe91af167a14542ca86cf0a520d1412982111d2d46be3ae91ad8d9e1e928d3d1a7161146ae89a84e0a35304743ac852d895214b280cc11d2031469e1b783710ab22a1c8d2ca1b155a468e11f84ab11a94686349827ea33f04743ac850f2031467608e87592031466e1748334a33304f4092519786ca0d6c4f95195895e464e11f88d4a3230894107518f8e221c647e387a4a31b1b441278344a3171d943d351898f6e23428c3c06f09494616204854ea30704e4090518186e21eaa8bfc7d70f7945f60f6917b8d5a17fa7b7cf6f1fc20d1a8bcc06f0a6545de2019158a2eb05648b5517384760b9419c51718ee245be4398822a2db09247a9516b8806159c2aa516985d61cb28b3c14b200d45967f288e30f31458e1248faca19b100c866514d8ebe45328b0c3c908d5457e1c683a6a2bb1d8c36487a2a2b70db487551598d5e02b4224515785c2455639d88bca2a73d0429c866b0f2945461cd869f0e6e12a4267885910a6226c42785eb09be453e30b83b10c19453631b913ca2973f9429d514982b20d2a89ec60d0c2619e43668f4b227a08228a3c6170a1a1db28a2c6cd0c19450e0e681eea283056479e513f8ebe18dc3c1850d064e137c1d8860d0c2619e47da913d839217e289dc1f90762185289cc69f0a1e1cdc25485610736133c20e9137908a216289ac8650e1d44ce39884af0a224122898c6c90ec60f9c897c3f50c1944b629286430f0544ae0c08dd8a253089c1045127a022140a892c4cb1b1d448e43b8538a24306f42e8511f877a3f5a88ec83100b5446e049846ea23321744634e539cc2394c26d8db88bef19342fb5117837a174a88ac6ab074a3da2889c78706c60b943ce9111a10a2372887cfe50e1d41261cd9048a21b024405c510b829214ba884c505220f03e4882c13b0241440e0a48532a20314443b850ff83823e1287ec2330cb143ee398861b0edd43e6124834aa1ef08cc32e50f590e621e2879c7f70f7d43c63df87f7058143be30d8f9f8d3e3e7a824c55f2092225a876c5690ba543ae1278f52a1d3159c2214f3b8736143c25487371e75439e24383ff08d543963ae87a2a1c70b34165807a916b15741fd88b4a19f157486750e186e2437e36887a8a1bb0b9419d50db8bd6436626790d790b6225286ac7651f0d431e20490c6a1a7237443b8896a1a314542ad85aea19f0fec29c50cd8ac6153a865c75d21931b3c2c687a2a18f15942a750a19a4a062c68050978eca16547db507b84621962827c2d505a201ea824c4cf10ae21e2818c0270241404607c81209fdb1ccc28a876c85871efc3fb82c29faf140c28084b502413f4e2c184b10a9d3f2611f833a9f8b08c432e4fc18eba3eda236c68708d93c4675086011e213ef61c483ca9f6f1b3c3d14fa79fca14e27cfc39b0bd53dd63d687b29ed714443b6489787f6225a7b1c6cb1fd92e6e0168b9a9e7f1e3c82743378f160cda738c7871f6d1c361af870c8127011c04948db802e41ea46bc5d71f8923561ad904891a70ae47eb46578f1e195a2fbc5dd0bed0d163c68344919b01347cf48cb8f163d8a462c35d1ee9230e3c390a090db175c43648c18d523daa06fc22f01bd22fe3c38e7091731d8484b48b58f1240c2459c04b1e7d22ae35c8fc891531abc7e0489f86b23ef2444c7871111225e3c48fd2911f13947d345eb8baa17aa085c02f0215180e2eb860283bf00c40ef41dd806207720edc03103b50e76019839c814300b4050409d805a027204fc02d013d028e01680a2823f010408f40b3807e02ca100c0430401080e021820283ff010c0ff41e1806207821dac04507690ede02283b6876701141d943b9808a0ee23ccc7870f3118162eb860490ab235c42a488b91ae223a3e2c8db0f89217646d8896909f236c42e481591b6205241bc8ab106d1fc645587f08f9b22ac3e6480991562022419c8ab109d1ec646187b08fb3230c3ec481d9066) (q (ReplayFast.packedGroup 6 0xf8c0048d591a96351469485a10bd2132c2638ceb1aa63ecc0b787410ba2255a305c60b00ee0492305c60b1a9e049c27c802701e233ac99592870e820eac5bd528780864a1c695532b808a351c7a28b7b89963512305c0451a8e13e409e83e70efe14ba27fc40908e113e60218d2b008a351c5bd8b790c1613e427f872d25260744995820d00ea0482995c0450792351a993c7e30fae042a305c0431a5601146a393270c162de45bd9329a526049a993c0431a5604ec0918025264b089410653238c12182c3c14fb3826e3eca990c1c903dd49062579240a63f0bc41298f52a2531854894860ca63b17fc1168f68a6371aac1d185fea54f1abc140415d82ba46da753c731254d39f63ae92fa999f333c73e82611d4d4c6606d80e3088d3cf60ac85671e794c5e069910ca62b1bbc37586949fc31cac7f053138d26094c12a8656a21f443c46f53118ba207047c28651261f0df437d52c587364b12986c2d70de94c2e1ff848922c14a7e94f88c6a613100c2a753078ece4442982c02503e54c0e360863d0de54c0646387708dfb414c37dc6fd0cf21bea97fc6a709361bca97ec72b0a86152c79c834ca5f70dbc3d252f985c61d643e252f787924854976850b0c2a41f4113802504114bd696986dea5e704ec09252f180de04827f0c557081e3f82977c4b10a014bb61e487670a0122ee3a888baa1031f0484052eb8d5a09fa974c6230ed93e662ef8f98a5cf3c248928f2ea5cb0e542f552e3a07e23947e752e18b0603da96fc58321994b7606382bf013a3e5440352dba54a1db296cc39521b54b5e7e7866d066512fe4088873117a0bfc25f8770a5ab1dbc969c87311614b463b3860ca59f1b0c80552cda4663f3a965d15f074e0e2428052c9913621ea963d2c308454b162f5841d2587211c44a52c18b0e1e8a95fc3ef075d4af617187c4a5770fbc1d452b9829e04746d252b790c222142d746ff8e021bfc40c8316a56b1adc34d84790dbd4ace11d8332a563072410452af890e406a950d2a111c14ab62c18500a557222c4575243a486237a954c6230bda4a943b752a78c4617aa952c88b11914a8e30c85eaa5432204370529f9e821e5294ecfd90f294a6e0ac84b122d5471635691c4a2231e4488852999396156c4e25297894a035c23a52959f320f2a949c0fd01f61cb28fdc3ff0da647ea948c0252305113633c8687088d1116226867f08894a3e220842d0d294a36178825306954a2e3008200a5131ab42fc484d909a11fa943c13b044a0caa7cbc3ab074e1aac7cb41ff8fd207fc14280b8a50b1a043498448a5070fcc25286e98dda1ba434a52818612044a933c78124ce49fe352865aa4fb170c37c47df8e8217fa239c8350fbd11b62368472a4f71b243d552798b5a3cba418c8310fa149de32e927580ea14c2939c0e3094949c603785309e233c44798526f886e12928bbc56722ed49b633c8687089126f628a850f137947ee35791faa4d7051c29852698dba3cda933c7810cb9499608e922f1bd5498e33f869304f5498621484390d29497e09b80f1024149761ff8448a4b722743e3524781a2491a92cc5f50755495e07f872ca4ab07340f952538b8614aa002c10b000a02723f9c7f30f9d494621783a6a49f03f4093524d87123ef431b83aa816701fc059524b8e061c2c7e78f570665492611481f2a45b3fbc9164fe380763f8a923c089015d49161ff856922b1490e439876ea4831d2c289856f09bd48fe3a6874b14ed48f63e288c69ae300bc01980311ae148ee1ee8c86a47331cc60f8601192548de2b385968c671efc417863294c71ccc39d8a629f971d3c7f58fcb10d948d6081802a853308fc14c4fbd87c63ef2919c87311bd076e0e181daa46309cc0f84a0b807600d4223452d941615942968b1aa3a71e6c7b085b28a5b282c2a38a87200e474c918875314362bc4905811d11be218429652318b1e282a8e9d1d3167d48be09c8124a45b1b2c34a522b832a3462914c2e32375474e2c991d2a437143c90d852ca44f08743e1522386de488a912c4a923a1488e1a383490e421a243d251c98d3e4722910c7cd0fb5290e1fd84229393290c58881d91391487e3a38798a31b0dcc8c6521d81f2048a90dc5b1109e220a90cc2e3062d485e08e83169e8708fc7a1520790fe3f9481f88e3240d39c635f8e70a42b1b2c3b383c90c19484e1fa865ea423076439c85eca41f0da4444520d85c622f2905c36b0f3148260a7920786c61e6c3cc866d0e0e0cea902c36b24071afc3cd520186be08fc46551ff848a09fa8fec245056147ee1228694a3f3053c19c51f783b20bf28fac6d106e61eaa8e4c39b0bdd471e0f6830ea2230bac85c8fac941715645438b0922222ab41ad82e9029e282c59f91a50a7a19d433588cb1eae3e0a8d2c2e906b64722505cb0922222ab40a78a8706b6282c8d28371230238443b28ff31fea2bc28d2c559234944465848789141615645438fc7167e471c2b48ad32222225c52e8fe523b647364718ff91435471e5438a0b1f8e2cfc1b48753161247345438fc7167e1e248e351f38d9e1ea28f8c1fd204147be7f78694a3db42e41a551eb890e0ffc8b0c6cb22c147a635591e78e823da28a6c73d229947963378538a3c712ac29d51df83fa0c528c5c36f23153f1e1b787a70f521c847e351d9811200aa8c0c6d12301) (ReplayFast.packedGroup 6 0x46962bf91a4a1f71d2487d41c78bb6071a1c3c5d9070d5076116941c9f8b0fcc7e253a1828e4e829cac22b27294e8e09b93a2a78708cc9e14609844e18220edc21503b53a9e34c8ea6a6bf19ec9af528182824a02059c0bd016548c6114923090db1d3c436489f8f16227a447c38d111d4e36068938ca563088495844f9807e13e25bdc3e316f550fe1f6882ea4f71d8c93d517d8e8245f2391c67d0e453ec60e48fb0a5c70d749718fbea87b08ec1ae8332a8771d8c8944099a4ae02640af540b85de502a825c405209605441a5504d815a17742018f3f08961a540a9815707464132a1cc75d201d4c6e3a081ed11524c6c125824700560bbc087830ea86f100c2b38552a86b4ed4306543390520ce2a18c7b50f3950be1fa8532a0ab08bc82a542d8d9a1842a15c3a9004602baa14c22903dd509e842881706294f561d393d5075550961f8852ea8471b4c8865421808204bc3e051e783de479c0f848318e7a17e202cc05900a6028c418839ca83f1b4c237541d8bea07ca7d1cfa326421d0488a541b81aa4432a0cc6890d2611d2a0bc6790d1209eaa0ac03b01ba10cc03d801d0751504e40487e6a8231d8428553df81ba4f7aa07c099012e1a52a06c0e109493f163788fc4a8170bb401554098d8a0ffc3538694a0b70ba418d905b0665501e3b28972a2d31e448b44f9ba1f23e6ca02c15502a23f6aa01c6a707fe4254a00c2a527ff035404953fd8f1a1b443d1871d0d2949c61158278856701cc93842ab85661a2415553fb8bae1ad43dd53f98b1a29f29fbc8e50f354fc609c93f1024612e42a753f583ca074a951c69925454fce80a8f610b694fc609c93ef81fa48742aa53ed896216442a753eb8fc2238a828c2cf20a14fa638f87170f054f9e3e1886f0a314f961d393b5071611aa9f1c3891f2d4f8635285f8a7bf10cc05753dd88660e9a9edd3930795495e0809256a7af01fc9eb53d98ec214ca9ebc0bd013d4f5635585f884e309c434a53d387ce01ea9e8c7790efe03d29e7c7d1279b210423f53cb906a016a9d8c081276113ae1f3814709d616fc29553c98f96027c9e3c411074d0a0e2e281470a6509e613c868105054f1641d83b288e7047c23983b6a64f16b499381b2a78705243c0832aa78308347da860c8c13182410653bf87060eca9dec3ef07554eee1f483caa77307bc4ab81f2a76f05243c083f50a5d419600c801307d64192836d06d03654ed61c483e3074d4ece1f6852aa763032420b809ea75f020404f53ad8eca16543d353ab87a20eca9d4c23300f54e9e32386a50de94e963f181b2a74703c409153a187e21724298539f8026006403d539d839a0bd29cdc011002e01ea185c30b060a1cb2002cf9500094e661c583a8a72f421444c8606a72b0c140f9430d82260c1c186872ca7271b2c307408f890e14a2046c08d011e1a5292cc3ef24b14c861109320876b0e0c30083b4a72304f490e538f88a2117434a538d8da64da2835d06b16194e2e35288d8a71311842338694854b0a7c15286948fe70374214808f015d028605087f303b5080e3fa8202a70f0eac0138112a70b00a401283ab00ee044a9c1c02903e503f627b80fd02454e0607c907c9eff01cc7bf537f88121552105c20b004202e29bec03307b21f0a928c3eb24a14dee5c1860117154de626d8bb4a6ef17b4445c88b11314dd664985a319494dce0488fdaa6bf1a349af5371817e2dc29afc28126c209fa643cb7f02662faa635c4170192028a568c3f10a652b2e2ef8acb07362b44566c61915992b2e311861b07362b2a526c5dd0bbe29265248a4d0c3a292a632cc6518d60f5c6434bbba6be2eec606536f85f6076a9b6c13502622e3a9b5c0d126d3022405c5367807200d41405365818a4d8e040809ca6c317742f1924894b7050c2994a5594b629529afc21d04322fe2632c3df07b631923f6c1c30fd94d7606280cd16ad00163eb8004a6b710f41d653598d061a2c235535786122c42969cc870b5a324a5b5c043007e2daa612d2d30dc1304e6098c39042e3092609c21f0432304a9a1c3e726854d569aa8beb17de16845f45355a6aa31fc2d18c84a6ab16b42d28c9098a705241f38532962b2e242658c5294b7186452d4b118bba178c99b4b0f96222c3c3118b149623186c30e8b10a6a73ddc4064be58bd22f929a8c0cb05854d3e38e87270a0e114c282533ba69a2fb499d8beaa69b4d342d685ab191d4d3664185a918fd4d2e33a853ea69317742f1822d03e5436e34f839b21b54d1e63684cb192d4d162b784af0a7520be2ee85e107551efe41787bea687177c2f084eb07954d0664b8c890b5a2fd299fc42f267b0fac1d442d385a608cc37a533b8b4e2fa299ac0372669201e1f580dd086612923d7c7af100d49be06e926ea1e743cc15f53399f5e0ab2833c71d0e2a0fcc8335337845607ca63bc7390bd20bf25d9cc771922136c5d9533581e6022c7ed53338bba177c03b80750cb14cc643f903f06694cb60ab815300554a1e35b87471f9d47163a091c4952f15ec2b88a96953b2a542ba8a9c89f3010427c8d0092af1ab47b4460b87ce14ba27cc4f9008a351c4ab860b1a8a3d145bd8741250d182e9968ceb008a351c30584f3265f132c6a7532d89f24cae1868fb296f70e241d54957808a351c30584f31a9e13ec6ab84f9008634ac1e083e907ca)))) (q (q (ReplayFast.packedGroup 6 0x2dec05580a7017211baaaacd3b1ba606247235553891255461ff8446aa9f09147fe4f9b85d609247cd88a903c6412aaa6c3eb075d552e0a794dcaa9321dca6e8ac0aa8f5364225437386e643aa95ec74d25795516364860caa870fb41d74703829e1c0aa75c4ab29d5550601d80390bfd079e2ee916905d612cc8f685f902aa079c85b487590ea225aa9fc617242954f60cc8316a0bf1ccc42b88730eea1dc430b870520be3da2824c4ab2091309635c8c24aa7712e48b544e189521382a9cc141022554de0ac824f239554d6422841caa671db426385eaaa6307e445155219ed65484267552f8d161cb2a96c3e127cd42e63b0873f05d642e48e5552b8eaa3f72a94c5652a1953a625494e8866719c43858332aa4f10242a955258bd20e72971d2e308d5548e3698470a42f1d6490b55218c2e0e547b44b15962a3162a8fc75f0c1954261cd9508aa0b172c0bc850d2a0912f63b684bd1d4d5476025804d0c29546e0a5853a897f1d3417184beaa33056424e551783fa22aaa8ad4dd030e225a302c6b50c3a1d24302551381d6042aa88c02f0066134aa87c61d0e921dbaa74c5d729d1003e3fa800eaa1b10242c285529f9b009c0148fcc84a30944126802aaa171cdc34d92ab1f3d54262698a43020b041404d8174aa0f518c3075505820a1342a81c6a10bd5540605692851ff94b0e9618a42a8eb1754a3a470f899e216c38754ff89621cb2521c55f148553f601483a326393dae3998f6aa2031ccc88054fb8952473aa5ec7332979408e3699022a9f30e6c75354f78da611aa7b5c74b1ed553d603b80750cbd4b1e1cd92c71d4d53ce311876d119e226c4408ea70dce0e5423b8442a1af1ccc1cd8ea721ae134aa78c69909561ccc1fd839b29263a9c0a58895108e216c21184d3013604140be5433a8665372a77c8230a7e53b633788bca9d7538ca6e546f8c1e51bc30a54e98eaa22f2a23c1150a15309634c8623184a511a8dac80311020a5437081f923694d9e2b480ad29624d9aa5ec5d70e9251c20e9c2ed03a51c0e25586b9047e1e2c34d94dd297a1c0c38594e2a9cf08d444854e581e6044aa71c78b10f221fc45e903f0ce20cea25fc733097d53861f683a6a9bf1ab40f2827aa9bb157ca504337829e0cdaa58c1b7022252c2a6dc78b029e52f62af83fb29794d9e357868924da4a9c9b381e9092d399e2c687a69a47399c69181a31b6d074e12381d2a9b319fc3498280a8e751cc0af54d7807200d413c54d582be03cc0bf54d38156029c05c54cd8d92183a3efc1f90c1d17e63ef94cd0bf153461c694cc89c31d2c27054cfa2fa4714a66c3ef074d532e243925ca993009c0af54c7a4ae057a8e3c741238d531610394c0a933157ca4c520d8e9a4832a61d3b50bf553063b388a2878f0f1c59d54bf81b602baa5ecfc3294152ee0b38280a973144457b54b783c60a02a5ac167061209e2a59cd1f1b66068c73154b18ad202b40bf54af832233c2989c1fd28f13f869898fe106953d7e3a08f5ea95b2cf4a55cb290c362ccaa54c623166d529e38f8556885710ac21f8694a84f175c3ab81fd284d526639b839b2932528625594a0a94b1d8428254a39136211486252a98d324aa2a50c3fb0a7d527e18b8815118d527634c862325563a9aa49c55f29254aae95586e0a9371f144465499a59217baa4bc679292b1a1c221438b87160eb2a49c7370d32188c255839b07f617ac964853ea9231ae4370548f8c6e52363af860ea91705fc06d90b29ebf1aac7b48f5f0bf14f369e6805aa9131cf431b914d0bf217f41f183890d560e9a880c74b2201521e0a18112a90b01341e3802aa90701e4297512f8a5e182c89754818c322cea42ec85d115951fe36982aca2371a243468693223540c603b9030964f18745934391872212ea804d0090d26154a7d5cfab20fa142aa3ec65d0bf151ee98e807907de07bc2fc54798e921ad430e860522321dbaa3bc445089200ec2025475a8e22322a39c023097551c63c484ab21093d7e0f38f5ea63b17fc98e81eea24722ec257857b22462372a37c3e90cbd51b616b946b8d521be2a34c23f05d2519e0fe9465862a0a54401881aa8c7185c3705461823a15f46f9519b85d2053c2578c7d23351546a2f932d0aa2154c25c840f0055517e25b840d0a9d517620180ad28b71abc225545980560134a1d41d383c6074a24ec2eb21f1125e24e8496a8af043c0bc54558d8a161423854538d52092413d54518c46513e9219286a5431adc34c92870c464a8281cc1fd2072513630d908ea89709143548694a48b121c92254498aca4502a23c7390c464f8a96fc4b125bd492635792a7249209fa96ad2d50dc14dde34c861926ee510aa22c36727c648cc9435079894241e2a21c619211d4ace172834f25654f8e3a6876ea72f175c9cb522d8bbe48b28f6c79123d93d8e2ef8f6281331a3c04c52e387c64f8a050c21501410c360a0830ca3a31d648e851c38f0e470a8eec78723b942e63c890b8871f01341c7470d8f161c3254ec75325c52a5e54b8a9ca4ef0fd493b524b8cce492a912c759244921f62bf887ca0931cdc82448d38d72234aa1ec2e9287950ee364943a9f4700e47d1541587d65052938c22f24e10ed61ed83b4a6df08549b742d38d520b4a945c2192515499e1fa9266a49b0fbc926452d8ada14b2a20c579241d) (ReplayFast.packedGroup 6 0x15fcacb512985ae3ffa500ca4505c61afc1b387890e9a175481c9567162e237c985879c91672c844599129140212ac3c487330e9a28441b3958518be559c46f49c9a86a4c72459d129140214d429b876b263e401c8ad815502a21c6439089c9116654842b5907f06d23bbaa90cb070d5653f498e95410d9a50d6a8e802a916714dc8ad87210e32093c35282cf0d8e548415694351165272629b915b05c2401c0a5931f225228043a6955b160e07d4a9083690afe3a1cabe89c8aa4314dc8ad8729263e093c16786c7215e5482aadc4ab0a6a1ccc83f90a72a63470c29d5521849e1e44353957320964012894ca010a6e0bac1a38fad04aa1a4c344931f23b614d43a6815106d225844af90a7141200ac3cc9597216e2384560889d22522c4c1d1947b87860e4a894ca11289a0f0c58b876722514c76355954128f653f4031802a94131dac2948ff32ab62b9a500ca0915fa14dc98f956f02b23d441a48347200e1a0434486930e321c84395931d22ea4ed48948b210e5615542ac8f591401282657e853702b23d645044adb8c6a1b04352912911464ac4a614a0f962e0c5430b87672a61280638c82e10ed614a43a687872bda280450784a90bae5482504c76b0a5214dc39995f9214a2bfc57c8adb2b9e17542888a09147a4af46e8c8c72201282656d91db237228247f983671ba157e629b8159068e401c1708b210ed614a43a68787142257b61b3958511be57b4573558586ce5612a29c2d728a5548628887332a4144f67b493b522794f2eace889ea5af026c210524b8e8e1cccaf344bf86ba0ba43a3878b25ae492c25f53aba7964eaaafbc23b15390b4e115941705a5578e11d834f1539573e25584a915b556f646f879caadb04f4a17523f8b02489229bca7d0a6e0d6c551489986d229a229bcaa30a6e2264ade51df8d4a573a44cc899164242b43c7873315c6272caf58c6114fa1d3458b8feb11be206443991df2a1e2c6a8efcb1714fa0b5caf191df14212b8e53e8ae318af57ac58b4ae38d7657da44cd0ad0f161ccc823956d15c629f458b8ae7247e12a4842889918ae2c6c30e908f1422164c87055f78476567446255ed8e6657b2af5c4b10b1e57ac7ac55e38d8e512c1229263297b002415650ad85d229f229bc53715453f3e333879c98af1daca038ff715ce14a42b695e295c71dac29485d718ae1444571453794fa1d34afb90ad0e66317c57e947111ba57e459094bd1ee24a1c7e78b17163619b498585370ad63bbaafcd3ad2b7b1dac57385292b7957de53e82e915454d2e9a5833aabeb3dc4ac488df0cce22f2985cb210ada15ec9858ae68a6f12aca3888bd11ba208c7b88537067557ce11d88ca89831304af8c62325b63a9aaf7c2f3068d57b6254851118ae22f2abec733117e317cabe50ef8e6643baaf5c76707924bb4af4d3810a15579e2bf95e48c0b07f430255e586b60ba43c584ab029e538c2a086750cde31f446555e385d21444254874d0e660d6c8e88c572269538e1ad82e9029e538a45fc747202922ee45f87b58f6a22eaaf0c2cf212556263c4879511be562446e55df8bbe195465555218f8a214c4639520abbb0dac7e7535385ca08ec0ec833926a60c0aaedc3632565404e1679012aac30d8cab092b30cce31f2ab0c3630b02558446e879cabb31afcaebc57f1fbd5756419847ea58f1a7434d89b0a1af22f443c8538897b188c2ea87470f0e1ccc47088df113621cc25e88bc820b1a6c1fd84ab2926435c963814b0209574e1cd82b9293957467bb888ca9db053c3c5920129c6208ca768540ab9f18d437a55cd8d8e1e3c3538250ab970b5c1bf55c98d5a3eba903c78715fa429c255814f240e1e642a094ed11bd571e2559590ab8b3d740b28f58ab87159c7ae55c18d1209fa984c567261156fe3528f68ab7b144477555bb87460e4aadcc157081e155a8a3d215228e4bb2adbc6a904fd56d63448ffca29f15647ae46078d76181a26fc74b0a2212a4430887309be453c7b5545d8ace5172a3ecf7723f151ee0f7947b28f956ce0af81749e870d7c7a155b182b243e2ad7cfaf055d56b646f8888aa8b5214aa255ab81ae4432ad4c7650e59569e28885811e5d56961f5846aab471a4c2aa55a182b23d62acfc039006e0c3a3d3c5930f4d56760a58f58ab370f243b386cb225156661e49128ab2f434c3cc55958e421eaaa73d56710f150d63609434a3db1d9c8f650f58afa440487a8896a18b211444d85d50d3e539c8624fdf9fbe225aac9c635242950d631a94351ed156460a7857f240e14eaac7c58115b5563695f83af07d61bcaac5cd8d1e5a132c7835589917a479643b91e4ab0f122437b55618f162084ab055858d7e3f3a14cc6bf0531560e7308deb0302386aac0c6231d4e131c3b6557f8912502492e844301562dec88d52d79046237c96b54bd9fd652f446e524b8ce2492aabed47111b940163639004aaf73b4476484cb1afd512e363944aaaf30fb4299557787d2140aabad403212555ce353803b006a554aab8c78d0da24012ab7c159237155b63b285910f4d55ae7308d4f031237aaab4c5931f6d559e522920d14f955962c8900aaac73b5c69a81a31b9955861999084aabf18d437b555d8ace49742c994d321290946201856722d6409425b84b904a21a5292ec6a709124972aadc5111ba1556641491e2aaaf)) (q (ReplayFast.packedGroup 6 0x481c963876b0aca06f418f85852a0954c60de837eaa531bec9db85d2aa431a9c8094c3386ba0ba43c3874d0e662bc42c084a9247e217c4308c32aa0b1734a1285cea9e750d44df52c7a58e12fa96dd2db1f3d53c6184817ea93f06f4857c37506fd207612294d70d521b1c80987c904f642bc40e463f8c7e1dba25fc4bf154120761169078897f481c40e84bea92703cca4344bf86ba1ccc51f84bf293e2c24a498a0d0d7e578ca66c9c5294f0b5ca53549fa50e48cca6644bf947e527c5848733292612fc4e28793037a53be1ba95caa9270b3ca4989c5294f1aa4831549386ba0ba4959834f1046204417e81d916021a94831481da40e524c40e525b8d824bfa40ecb09294e207456f48678bae496c847481d86ba0ba43a6811d247e2074433463f8c2e41e437d43c18c7e1d9c36083c10c19529e39994a6a9cf15a424d85cea94f06f44a9894f0f260c7c18e9079294e2714ae5946d0d8e0dd2a53c1bd0e9a08eca5387710a1a31baa53c35d05d2232446388211e82205419d953d1ee1524e3999493294d53368808adea94f50d456f549f86ba4a1c46f88730e664f8ca87943b8c2e50ea387c5d507361c3aa49c74d06d2513ca2cc6170c3a50ee90a8b04a3d716248f5543586d2309296bd50502f611dc96b534b8d220ac24aec74d05c62572975c24925d54b460ac9528a58f481c954c5651eb9481e1b98a7ca3eb18740fe88d2a25304746f5481d903a0c5a888c6cd25a11f7e3b387de95f31b043b386350c19283e174833a93f31b14aba44bd8ece18d44514373897a0dcc1b789f9164128063a685110afa40624fcd111097a0dcc1b6874d06ae1ccc4fc8a0115f2284458d958511c222743028b172a7e51124fcc9f92bb22b02500d11109561e2425e837306da0dbc3a683570e6644a4ab991f5251a2be450889cb2b0a238446f8803113a20644398a011626481c522956705c64f8c2eb8a0ea40f08dc35f89610d4e0bac8e587410d1247b458b81fd211e0a5430b82b72b0d280644e8a11140251348e58b170d121d9cacc51f58f220d040aa815112c23f6ca0451df8e665602888cafd097a0dcc1b791111641249e00c8926a22305647ac8af8a0770ba43c4814f29c653bc9a54fcf8b261024a539568990303ec0934c578d521bd2619c8df1f9e4212504c6c123bd12f65518a09097a1d34399909715fa2b9c571c57d2bc9282625e8aa305d21d341b983570e66481c59044bd8e9a0dcc1ab8aa305d212f4573811d12bb527c88049558e660e6caf844bd897a255458d837306e21ccc508931318ad12f63a68c3315461e2c174895d18662a8c1748ae306e60dd4122878f06e60d5c5908b1b190212f45048b1298672c8481d8af995ce0dcc1ab8af9186540ee57182d70d521e3c1b983570e660dd41228b0704f62b040ea8c8111c2226c8e48b130bba408a640cb211fd6315a4aec76b0a520dcc1ab873316422c6c5739287095214444ae88de95c72b8c4aa8c8115453f0e38895689903320458d876b0a520dcc1b889cb14222b9c15c851106ee3ad2640c37306e212c42c8930916364b1c3b282e90e9a0dcc1ab87331396284411d82b90d724c4c96a9465162e185c0fc94cc92ab0dcc1b8874d0e661dac3618aa3142255943c582e90a522b9c2548511023a32549328e6112aa421470d885f030e4892619d23f15cd12fe1a784be95c70dcc1ab8aa313962c845718ae7184b48fc57cc58110c256b255dd5b5209928262ee86ad2045257664a88bc92ab0ba40a58ff3113e2eac63e48b3824e3fcca9d47a7848e507229bc81105f9117e36084de86e729f429b8373116645b4390897316361ccc22f927b23ea2c5c9898a1088bf14dc1b98f5102aa22cc8b6872112e62c6c3d3814b05e61ca498f873312aa284422f9313162d25562b6853711661e9c57e84ab0f120dcc8b6872112e62c6c8b18f5102960b84124874d0e662c1c162894720fe15ac22d943523c6539c4648c8118661b749f149478da240ea493c0610225117e364943b08be0f144028fd528b225544938947292625724e4c5d70d7a3f0a1b9c5370f4e272483f856b15f21d34399837314120d241a386810e321c844e58a1115fa2c6c56082b90d3a1ae4a7892d516264c4c30b913d162d0dce29b88b30f4e272457c931f0e9a1ccc1b990070e420bcc0a5815512be2bf458d8ac12a922324a8790f50ede2c5c57386172a89272657c8abb0a6e1dac8888c2514121aac98f8349068e1a2412a87190e420bcc4e44a09916628449d68a08984b444457c8abb139628445898b1b148a0ae4612511195f22aec29b931f11661d34399876b06e6401c38c872105e60554a908b1b13962c4c52281d925511e9e29b88b302b20d1c39087a695f314dc45994072446463457c4abb8a6e55bc8dc814b157653cc29b82eb2b3e22cc4b08a090eca4442a79c53723b62842a4ec22f1f492be65088a0986ca282255dc5371f5a1a248ed88b30e9a1c443a089730f5615b458d8a110d7252749638abb2a92272c45782b929e52aee35c89c315f2574c55d549d96361ae457e84ab13961a7415c949d0ab254c2a4ec4ab0d721a7415c949d2a6314ec43d888129e71b843118b12a93b1a4c34087331626527426394f2a9fb01bc16f49c9aa8253f44e4543590ee12ac29f866f28e14c762bf9530a6171adcaeb49f993f2) (q (ReplayFast.packedGroup 6 0x421464a9199176d1e8e0de955a8b23164c8c24137826e12a42558591020a1d343b5911906e614a428a8f2d15be159c3d14f4b839e08423d1cab9226e164c36185150e9a457487087a315de281c38892a503fa2bb475086a51e96083a89bcab915e211e434d8b9115de1d8cab45119820a164409b84a90956129c56f8587218d445e361946ca07716e43794137a0760414399874d0ed60ba43c581370a52446209bc59120761ccc3a682e90f16445c09b85d7193e16dc2b2915d0c762c1288bd03b222d44663b888c9192a421288bc74d05d21e2c64a81369497187430d8a4aa077164408287330e9a143428a8511240e06f488b85652075445e2e6858720770d6c81d8adea0bf44dc2114fa1a10a217c753c57723a1323625f810515ed2ebe24d8569222d164625f8105175e1dac08285910a520dcc6468515192932363c582e90e9a16441b98515026f1ccc84281368b23041425f8591175f12a457b45918b22159408284bf15ee14447538c8d2a1a4e4408e8bae9d4f1ccc3a682e90f16421446491008bf30d6c19d45918e6612fc3a68b0d095618ea082c105229e04142fc8591259e04142fc85910eca4604399874d2aca457434393ed0aca0dcc28a8fa11d4e11e434d8b910e9a0ba450c83590ee2232446388d1104220543db889f062e06642d74ea7820a17e42c884b1261227f475396029f431d3450d8771119220849e5481d8c462b222fcc5f9229e04122fcc5f9103a0dcc28a8fa0903b4464082832d0b0606f42b285cd0a1a147c8b882d7103a527a3f9c18d1bdd17e688c81050ed647142fc905f06e517e635287410962160c96f81bd0aca45f42e7854f28be1fcca7885f8a38b041493184b10b0606f42b285cf1cca153c79984510322354a7d0cfa122e31ccc25f874d14ca277c1ad917125653e8639985152232041416b94d7238a1d34174835b0ee23e844644abba9ae1e3c2b38abaa38b12fc4c9517da99e00748be505fa2321a943a095410a2a041425884bf0e9a1dac174899306b64b5c8be89df04763d640a5833b20be208a8bec6a50e82550416b94cf22fa47141d0864b2b9d4b5e4c9916b2636052c0ab815313be3d7c11d8617067645bc7f64fa190423e82931c373020a12fc3a6926316624a9496b5263897e498c56c54758c6a17ea97ac4c71b094a9630d90ef254a3fb28b0c583096210247ae92ed0b8645828bcc07322f148f62b08ad8a233498c082911906e648f425f874d15b21a6c23c8b9125af57ac59d5263ab86041291ec4bf167d44669548104a00707949314b918d6a18745c84fb98d6a1b7a260c733098248f27b1cf630cfe17fa753c74d0c3a181488c8fec98cf02b413c4105a12e04125c8d2f51fd9041625f8105161a319c1b987330e9a12ac5c84c6789561ccc25f874d05d2319c2af8ad9037a5484a738a230ada0d64a764c6789561ccc3a6863a820b12fc58687330e9a12ac08283731723156c31dc35b20750416082856909561ccc25f874d15b2053ca7194dc8c730ba47dc4105897e041431c855f167e2b645c884bf0e661d34174947111921db430e863a8c731ccc25f874d05d218e459f8ad9037a327c7534639820a12fc31c8b918bae18ee8f58b3a8c731ccc3a682e928e204de4648770820b12fc28681050abe400c56c4105ac32041439984bf0e9a0ba459f898f13262b640de8ea70bae2cec2868589242a0f2497685cb0c7618e4281915f092601ec633813709962e42753c69b07f612ac3c587c5117a210c42988792942162496b410585d21d3425f81050e662cfc598947525d104163c582e90e9a12fc0de8ea72c322cc459f810515b158662869003837a400a753c4ab0e66131c59f8b311d4e1754a4d50038b12400a91ec5d5247a4ba2898c149226214bab0bc58b259d3e8635486c5081212c42c78f592b72052c0a9833b1fb608d47d052d782964b5aa94c7672a5158561c483a8ac27208443b95d2ac234714580560f8d8a11bab06caed128a28e47af86171fd9582e23c869b0dc5582635b86deac0f1a6c4da56058ac22b4aaffc26325b912fe39984be9ee3116434a44bf897e57fc7b85603abd62b3aaffc4bf0e9a57fc46f560187fe112aaafc6c12abd4b9637b84430c2e4b92ae7c31f2b9d57fe4398f4ea3df1b148f755fd8812155a811c78f204557ee15c8a148c7f0c7418f863ea49712442e844bfa4960cb425f502f87f6157481755f98f161afc11f88908a6f1cc417481d925660d3c29b8822a7c71cd49f155f58f1608ec34e8890abdb0ba43c5855b0ae212acafa52e98e624ba2ae9c5410cea232aa4ac6a709360fd41f6949525fd573e03d832b015207b413c50d3a1a61e72accc4910ba2418c37d867f2b3156d608e89beab5b047456f5599a2c2499e1199266ab0f12449635585848a09eaac0c5130b5d3dc62bc8f70aafb0f843e055738b022b7aab7d03f11ca209c7f284af0af61e743358540aa43126ca90553b8d260aba963c565258d433e2b890ceaa530f2428552c78b0a173a619c0690222522a25fc4bf240e54ec9638c33037a54a43b582db05ae15941958069029205042e9849b291554a62b281bd092254a2ab3c245055d30ce90381bd0aca0d743a6873318664a1c46f88730ee214342c285ccaab754140a485ccaa93118c34a55458cfe1a1c37a553d80e201bc195553b897e) (ReplayFast.packedGroup 6 0x1cfc1988b1d130a26241a981c50b2257941cb8ab11516483c47088e311361edc7388f3d15a939c623c85611ce10e5e39f8331163a16440e286b72bca0e5c56a84790ac20d8c3cd88e111c6226c3db8e719f3e16bcaf388a78a1e2bca1cbc3530b22071439f86b70e2e0e5c8b547b1829623121cbc14b2b090d4e077873f16150cc6077873f2c462c2a0e2c73f167903be8d585912bca1cfc59e8b1d0ae207140778ad4838b1a642ad839b07f6225c23c88a681df164439f91ab163a15c459e86b72bca1a642ad84ab130e260c3a082f70e5e39c432a8b370c321d3c813958911c2237444d88770bd617b48f18539072e071407783fd0f6220ac76c833106a539c62c8873f23562c742b88b3d0d6e579434c87150e221b2caf68a1f2c5a2ac47f389db057208dc54587530f2e0d9c73888e103f22204a83562d963a58ae2ad95c6abdb1cfc39791db15622a2c3a995ecabcf185c30c9215166d46ae397873f2bca16448d587150e222cf45458ab109561adc3a991db143e0d9caf38ad50afe3e0c47088df100622744309443166e1b2c8f58fe715e6276c08e88ab227744ec27155e7a3b6576450f51ab95161d4caf3519f8d6e1e6a8c9c573233d45d6254850f23251c0e38b91748b231c0c2c8962aa3271e2c174811d0eb246aa2c8c73f0e2e464c58585670b21464e39f87111ccf1b3c2558f871f6e43243d28a1f0ada2c741b7855b1562464c5454703ac561cfc38887031f0e287a381c73f167a58acaf2873f15aa1cbc3888fc316160fec3818e67275a2c74579847922711c0e1ab836f0e062ac2b15c73f168158a630c8fb8ac4f15a476a550989565422b12c5932bf9577635f95dca28f1cbc38b91469f371abc7cd465f87d208b432f52f78d964bdaa37d2b103d251ba9b3c4910df53e6e9b38f9aac471c5c86356218e321c5c0ac834b0d26155ab0fc6c32581587636887a4a18f1614863560d89de14a2af2c7410e7e2cb4b068b310e2246b41b795e4ac1b1d0439f8b2d2c1a481c3a385792c3a285490588df10e63d3e3978f4eac3b1d0439f8b2d150204148ed8aa6ac37034c05c560d8e821c44b0690c91661463e1b7918eac1b1d0439f8b2d0e3258348ad95e4ac1b06f43a0960d160215fc39f8b2d0e8e2854aec920b1592237c2b488611502280457684872c3316242e7560d8e821cfc596896d12de5124af2caa7020a2a02a8dc8772a35577e38b8f5aab9f041454751df91c2237c44d887323bd5616ac288c5918a2a2aac2c23f0476287c58389daaaaf555c221524389521d441749084a19b1c5c2c290cc95531d1c92188be95072a0c0828aa8aabf187430c8b2c8f7f0b5c32386fa8bef1b0c3ae85f68c631efc31851df8e8e477a7b0cf610f31554e45f84791ee554963ae9568aa1b225c9649170a9cf1b3c23554e388d6533e1f383caa98f0b5cadb45f78d4a191c9d390ab0bee410c379540fa81e531aa50c26319c5527e048815ea7530fcc9d454839aae06246f95471837a453aa2fc5750ea24052a2ac24d204550de171873b21094fb62cb846aa7971a9c548429b8446073c14d82088fdb08543f65395824a04843b09292a5af3ad46ba84cb1d594b3e7288e61099635a2952c2f30699498e7cf839b258548462448442a02f12243629016a03f093c80f47f78fee0afa09bc6a7026d47461fd8890a3931774aef50058f2240128e2c3db2a4946162489454a2fb1a94aaf51718e6e4722303c74f0c0d45be35395529f3f1cdc7cf51318d42484288cc1cd27293e863989242991b185c30d860d16752fee1629584976f01c432f480f87f6157421044c38d4248440ec8bfa89831a9c37a43738c362caa17fc71f1f6d0b4e24d8449088a49b420093bd25fd04de24d86f8820b1e2c174874d020a1e8c09b851109521ccc3b59130826f0b4c09b810505fe0dcc2b08ab885ff041409b82d30ab21dac64681bd230a161caad42d3820a1ccc3a6876b05d21e2c5db83730a52145464a8fa1176e0dcc28a876b020a14a464a813722321e8c399874d05d21e2c51c87711192203c84284c305fe36241a78141238a26fc19584c105ae0b4a898d1011192421464a904d8292520c1954bb7a09a04dc2ac81bd22e22eda826d119026e156408287330e9a1dac174878b037a41342868771119244c4a38908515be129c2c39308a263175c8988aeea09b17342c3917c898304dc1b985150f1a1e8c2ac81050e661d34174878b128a250c51c8af106b613043b88aed1192231c3558821102a4acc18b95b50d9e41324aec34f13bd219e08e895c8f4704dc08287330e9a1dac174878b0f460dcc29485150ac2219c64a8fa11571219e3d183730a2a1dac082852922320bdc64a91c5116637ac08e83730a2a1dac0828529192a47141ad8eeb06e2281c2c9823f020a0d6c399874d05d21e2c8ae930922de2bbc253861b10cd471609b855b020a1ccc3a682e90f163e8456f516f92864c24a1b84b90296055cb06916f06752ede28884a9020a1ccc3a682e90f162eda8c2cadf2303157c55c47a38ed6041409b8559223216343d1517d95be57948b8c56d229f121c2e75119820a1ccc25f874d0ed60ba43c5911906e614a428a8c9515ee3e862548fa0976f04745db5137823a376288cc1370ab2041439984bf0e9a1dac174878b15ee12a4288811d0f4615b45dbd22510be))))) (q (q (q (ReplayFast.packedGroup 6 0x496c555415babca03bc4c48299184a481c902815b154229ac54892df286a2a624c4d1df117d056e2ac80ef184a481c3a395e50baa1cbc4c486a123562afc537893312620da4907943511c2237c55c889b10e63f4c970953307f2056c30b861b1e9a2b3ca6289fca357579435080ef184a481c3a3872f235629ec90788e111be226c43995330c2e186c92d8b04a35703bc61291ab240d48165438b0915a650d496f8af0931303bc6129207131227144da89a125be53ca8d5c717234f15948a4c1592b46472a8a3c7170e224ab23b9c589228d0a6607782990a2214348a48c25240e03bc25f831d0ee523662c48ade8ee706f448c8917063e29dc83c8c6e853345240778c25240e399c0778c25240e06f48a48773059e12fc3a382992416561c8d5429991be2184470880301de309490381bd22921dcc16782d7056e57941b184bf0e8e1b14248958711b2469c05882992357579453790491419236644d85d50cfe0fe446c86171f3e27f44da86a12bf1469e238846f0b120ec47dd8ab920922b7a3b9c0ef184a481c8a495e506c61cbc8d581370d821dcc8d351ab81de309490391492bca0d8c25f87470e5e1c443b991a70d82547418e831f122e29bc83c86fb0c2e4b6a8d3c0ef097e2a123b9c7470c361aec3b992330f394526077872f2bca0d8c8a484bf150d45263a394509e9f3094aef9206984b3d3c61291db01de1d1c28a872f2292443c3cc514986d627b2876c747117e48cc9744f4f81de14543a3872f221e483a612c0ef0e8e57947a7920f06d212fc46f8873184a3fb454c86170c36485455550918d821b3450d4f4f81de424446f88730e8e3d3a848c0ef0e8e1e641b18a6a9fcf15e49024fbf82d6110a733d52109361a9c3a087150e26502484982dd1cce446a738c3ff0d8a126c353846b1ccf15a45bd92ae93131d0439f87170e2a1c4c38886a905ae535c185831d063e3efca0b907909421bd4a8e865a86a7099476440ef931203bc39f835316821b0caf285d50e5e1c443d892c1201e55945458ab1163a15b48ba8af293131cfc1a98b410e22399c58547b186de25ca381c49b21d916463ac8ae286a71cfc2c88a1f06d603bc39f872f2bca1b544c1898706a61c0c585857f1ce22b543d88ab10b22287c3c9898513121d0438a87130d8a50247f3825504a6276c7f590c509120ffc36286a72bca1d0439787150e260e545bd846f27fe1bdc30b92052122540a862c48907fe1b1435387190e2e45bc221817302d6534c2b4846f0b2e13ec1e192349fd712241ff86c5212a11aca698b7b22dd230e3a9879c8e071cfc3d88ab10e062bcc2c796208e071cfcaf2870315aa0e6c3d88ab10b22287c4c289890e5e1d442c0920b11be215c46194491639230e2b090c48e071cfc3d8870315611ec639f8591143e230c57985810ea2482c3d88feb1616237c42b80ef0e8245242b380ef0912100c353873f0e5e1c5c7ad8443163a0e54862514989121b1420186a70ab2555c92e4feb8e7e164450f88c315e616043a8920b11ba21dc25480ef0f621a9c3a087150e26053c8f185410ab20fe4abf48c38f621cfc2c88a1f1fd62c2c2bf814f2292482c4618707166e48044138fe523c6156c8f58b1ca2931cfc25580ef0d4e579439787150e26238446e889b10ee478c2a085590ab6198c1fc86c509122c74972858928053faeae187b18e7e2b5439f87172bca17541a98591143e1afc34f94db1616431c58e85610e5e0e6c7f588df10ae431457987b11eb1431625491aa9fd748147f585810af22cdc57991611639134e255839b0abe134a7dfc6a9282e1be22c8c0ef1f7e1cfc2c88ab1218a2c2c2559521163a156cac850c58e7e3efc077859115620d4c4c2898906c64314ae6814b06760ba454550c58e7e03bc7df84892bca1c4c38a91fb13b61a841ff86a70b222ac43978711104a226c86286170bd60e5487450c5a07e2394411881906c643147f58b369f7f1cfc7df857f0b0215e45858af325522c727dfc73f2bca0d4c56a8fbf0b222ac4077898713061b543978e711616452459b91a7151546ae28784cea34f1aec3a7879d11ba208417491dd067612a40a58f5915e5452639f95e515aa3efc2c88ab10f0e03bc2ea872f0e22452444d8f9f0c2e48548628a8b15e6490c40b51498e7e57942c88ab10baa1cbc3c38a8b2bd61d4c1748af309521f1a862d21511462a2c57981f9153d408e7c18a8a9f7f1cfc2c883631561164639f835301de579439785911f7e54dc5854fbf95aa261c4c186d50afe39c61fd855f09561a7c1cd87870baa543444b904910f621e444d88451122215c7cf8423083a1aec269821d07be032409986308b23093c07783978e2a1c4ca0443538e7e08d4336867506a62c2c255839713b608ec11b8ab1143e469c8e5835702962a2c2bf85410ea650c21cbc0ef0e7e0e5c50f82c90d520d4c5858665046a579413d827f03aa026c2c88ffd15a916461cd92c322e10e5e39f8353161626144c4823f15620e5c2ad855f163a3e6c56a43978e7e08fc558849d029603bc3548353161612ac33a866d046a1e1caf287150e2614fc43d90c528122b521a9c73f06a62ac438c823522910d4e39f80ef046a08fc50f823b13b61c54354902286630c6c1d89446838b1e1c1748c7d1f7d03be0e280ef0e7e2c2c198962316390cc62bc8590838b) (ReplayFast.packedGroup 6 0x18fc0758fed0e9a2a3a075c4ab0ae6156c34c88cf1192234444d888110ee21543db85eb0bda14e429d84d10b5e16c41cc866b01d611f40d786e10216086c8bf4563abca04dc0ad8b3f0d3204a4077873f0e5e1c5c2b187130c7e45ac2b395c315ee14a43a58f6b1e5a57c446784cd072a226c6c4945d0bda059c4ef8ed104ca337a389d0cd0ac757940ad812901de1cbc38b8ad90ac63d6a09bc1370252056caf2871915b23e7c4468ffb0e261d0458694dd2a96052c1a58ab28e8304dc0ad80ef0252579456c8f9f1136233c7b58af70e5e158c90387750e822decaa191468eeb03bc39795e50252056c09b8ad90ac6481c7cf889b119e3dac57b829701de1cbcaf2812902b604dc56c8563240e3e7c44d88cf1ed62bdc2c1839b1e1215940de85cf1ca211440c88d448e27056c077872f2bca04a409b8ad90ac6481c7cf889b119e3dac57b86930e260a5c58647138d0204dc344874102b603bc39795e502522b642b192072b1a3e7c4468ffb07361c5438994dd112e552c0ce8ab320c6351412793fe8ac73e7c44d88cf0a2a15847f6870521b504de2448136872f072c12b4137914604dc1ca83970d261ffa09bc48901de04dc31f88a30252056caf2872f22ee277ca81889b119e1dd209bc8a3072e1a4c34486a70252056c07795e50e5e126c96f856308922bdc09b8f6b04de233c4ef889b2a05228e0ad8b0d01de228c2b68aa90ae6481a451ce6702b6264c35383970d26122450584ab025203bcaf287410e5e481c31f855b114614e48f18663029e2acc12a824f04a63fac96c90c4914721e4439877490b3100c3ffc6a721d118a6354930c88471a4c2214353863a0822094d5e501de186c311815b0e821c4459f8b3b191a2dec094920706a615642b0855b1e9a2c34353840324210d4e077815b0252481c3a087112bca32345bd83b10c462cfc30b861b1676108c1a98b0c88bf573c559435381de056c31f92070d825794388921515ee1d2c22f835315b1117e20486a7091243a2211c15b01de485457b9241109e37421a9c57722a10a5e2b28fd282531c4407795e50c46056c59f86170c362cec451903b0df6088c15b86c10de619fc39f946d13be4bfc56c81f90e8232345bd898f13261cbc38b82cf05ba288c09485590abe117c58685831e9d04a611b8623167e186c59d86c10c2e4bfc56c839b0d3e1664315862906a6223444a87ff108e0a5c20e8423019226344c789911326212c1df812900f50d4e11b8623167e186c59d86c10c2e4bfc56c839b0d3e45c48638859108a200c14b835308450a5e33583fb052e2c340589184a18f0e6c90a94fb15ed40eeaf2815b01de188c2488b3e991b186c3118b3f16761b046464f4d81de3d345488f9b820a29ba7a6c15b15b21b2438892fa82b703bc0ad8f4d0e2e15e47add0c7240d3d3e90a92ed22c255b4a944f4d82b615fc7a6815b0ada03bcaf287170e2229ec50685810f2e2b7c47092f7113a51345824f4d81de476c738caa1097e29ea619c3b1184b1b142354aa98e8239c2133c26b018e099a4c4cffb22a51dce54384bf155918fe28a920688bf06f436082db186641e489785d285333e0c90589ec82b70a640ad845f0ee6237443b91e3029603bc46f889710c2238444e863f184a481c4c48a0101de57948ed8e67251a27f455c959b2075262622f877311ba21dc07788970c7e30949038e6714dd1dce14c80ef0e8e1e5435f91db241e27b214cc63f08be056c14c80ef184a481c3a0872f0ee6483c7a647738956237c46e885710ee225c29c8a9127960fe424d85691ce2110c2c48395239e2a6231fc29901de5794397898901de1d1c7a7845f01de309490387472bca1cbc47088df113a218443991db155203bcaf28a1b150e2804a268af10ee62cca22fc45f0c7d3d3e45f879906d6476c50d498995522ab222fc2991e9e2a8422f920f14d5117eaf2829913122a440778c25240e1c4447088df113643bc555845f22c22a624c4c0ef184a481c2b189889e9f03bc61292071cce03bc612920723b61c5c7a791a714193d3eaf2871901de309490391db1f363d3c1cd86c102b61d1c3a087110d7e1e544708f5b11361a047cf8f530c2e18345bd8f091e0e16e41bb86fa9e9f29bca1a8f4e9f3703bc3a395e5213a1e54470889d1f3627f4537903ba89a2b3a7cdc0ef0e8e42743ca88e11136309490395e50e2e43bc8d38b049eb7238444d88df01de57943a087110d82117cac68f4f07363e7c7848f070c2e40ea7a7cabf2bd62ae231fc29901de309490395e50e5e18fc554c62315513d3614c8a6a93133d3c077415b81de156414c8c25240e1c5c0ad855f13123d6c550498982b6157c2ac80ef2bca1c5c8a48a7b241e50d44708adf113643bca1d8f9e8c7f2ab44bf898128922c220add5e501de262414c8c25240e1d1c3a0872f02b62ab4543897f13022b4c907943511c2237c5788f9b113621cc4eb86a12a6647aca55415b82b612ac2ac829901de309490387472bca1cbc7a68a9114de24cc498920f286a238446f88dd1572226c43988770c7e052c2a086632a661dcc30d8ace8c7f1d1c24e91cb0c7e06f412a94bf02f53d362ac8f4d01de3094903849b0d4e1d0438a87132812532c1ff92af049e534c5bd960e9e9b03bc14c87470e5e29ac90788df10e61dbc14c80ef184a481caf286170c36)) (q (ReplayFast.packedGroup 6 0x76e13281da95071ce44e749d9817e032c5b6498b8c36186459e4907920e06040c18b6492fb1a0c3468971808e012c15a495d8bbe178c111820c920f2e7c0ca8b688f9300dc2f185e1012203cc015465b9566257453243738cb632ac597865b0d061a342ee867b0bbe49043e489070dea0dcc59a8a89064207f45888bf904f62762483c7c924821a3439485df056e0ddc7a9890712e22cd45448aaf0eae1af41ac946892e308bc4c58149065619ec32d86830de601741f8899320a5241e117898b0292196c34187290bba19ec2ef87150642567c1b986f305ba0fc4829897d12e11f264c581490cb61a0c394867b0e2a2a0c1178c110642567c1b986f30f920b741f8890700f53046394868d06ee3d4c9b08c10950719ec32d86830dea490459f498b8cb61c7438a878325d2178c2ee865b0cf61a0c37a82db05ae07c4394868d06ee3d4c38a86f30e3a1e0c6078cab1316313c1328b5f150630b418f941517094ba61b98caaa5c34dec5cb4b27a5c22f9a1b9cb270bba177c59e8373166948ee91d83e107be31fa91dd23b19254b962ee85e1267d4b865ed860117e5490e9218caa965f177c2f1932495072a0c59752df89b64f9a921cc270c0231ea920c5dd0bbe481260cc5e9180d2e166558c6d0bd2303a595cbe517e52b5e5c28c308cb7306432d832126921a3433d827b15ad276659589d914bd2b5e2ee8ad698871a343949240983308cc32d8321269217742ef85e3041a1a3439483771ea6310c5fc8c19185a0b148efca8f14460d645594c43951e310c2ef8b3a98871ca43468f5303fa30462ee8a2314ca2acc16291de96331a0c3458c1095af30b4607465b8bbe177432a823322ca196c03b832b07ea490c2f1820d0d061a34394867b0e2a51b437c901310aa0adc1be8377061e4d047a98b190ba615a40b989df15ae310c601826516762a3c51181fd169d2b5e5388ad7020a2a4a58ccb1d139a2c645528a1314fe1d24174823b0d7a07f41ac9464a5b744c4ae892b2a5b30fd44e852c3846645924e8c23111a5262e2ee85df13162742960c5dd0bc642a2601cc05169a105c60152ad97ba097c5ef4c2d985a2992921c5dd0bbe08cc921525b8d0619ec37c4c4396a6310c20b8c44a4870fbc32d4b9da68e2e624eecb9d16ce06245de49d584463d1a279c5df0bc213cc1e5498b93ba186c4ea497d92fa186c4c55241a80a0d2a5f2cbe517b148d62ae8b0ca40b520459851df985a277c1a78bfea39f0ae45114c2d966207644ef44258d1619ec2124b398bc6178459c4b85970a132c61651b7981e30f41308b5ea35717742ef807300e21962593c5df164d2ce69969024964f2c9c311861916712c9e2ee85df164e2cba8d3c6dd187942a611481f093b307644ec508b85ca1ce411d81d921520bf684582fc98d330242f48c68a31f03e49b9518587ea19628bfc2e3062945961f988d2a2c31a0434486f4a0af0fc482b5155a40e2c728a9ce651e4a169479951519cca3cb42d68f24a2931dfc7d451478b5616a4790513387de4f924c4c7470ae2156c399863f13124c02897c5730a7943ee328865300f543be6a98def03123992646c409191943a603280610a554076362804d008e0ffc80e50cd80c2019429950c78d921d8ca8e50c580c20194297503d8d8a19fc22786f2a0770f9c1f8846aa03318f4a8f4fd3844a08227d5c049009a142a303c7211f550cc63a781fd0f2e0d9c47088df113a206419886069eb7523c3568637256220c27a7c2a501253d361b1920b1eae3f22763c04d27a50e261ff8433071211ba4f5c36906d627aa753c3ff090e11ba733c36f1ca316348f94dd1845e0b7a54fc35b153d372e05c910d236d35ee0c18d3c991b1b3c23a433b8af612bcab7961306762374336879c963f0ffca914aa987ca0f2a505c11d20b5155e3c7952f0aad25563a7879c8cc712ac8aa4425814e112a20fc4250cc6107a469c5df0bba196a468c7510b021e72389c2450e25228e119832a90ab08b40f847ff85e2094c1a647a39a6638f40c48dca8edb37340c48d348e830e8c22543458d860dbc1a247138da240f232fc08b0055183e8b2853c8c071e3ca7f45b183f254fc469447d8c7e2c7c2878af482b703ac175959f260d03be30a865f0c1d03ae07786030a2211f43a5872f0e261db4463884f0afa4064464882110ee03ac388815b0b6229ac386855b27f23eda389d5e501de186c311861708fa180c2be91330e82405c389447d88fa03bc30185110e9603acaf287110ffe213c46392e916121ec455087a314f51ffe30180ef0e2203ac864920709523a9c53d47ed9af6133476347759a3a06846d847419e9a2b3a39fc36f2759180e30180ef02b6158a389c0eb01de463c2f64603a12e03aa2b1c56314ed17b65438105155916c607580ef0e223e1c4f68105231e27d22b1c1051531140602187ec89a31abcaa3447d9f8603aa1ccc4af029e15020add18f01d504de2298392825315a4a3840eb82b603bc1cc851115ee143407595e5026e2cfc09487170e221624976850116760ec43a486b50c06227446790fa873303ac0ad8563161a579409b8b3f025203bc39783990e9a04144aa95f10eda2acc56c8395118e15a424392af109e11143408a0123962bdc0b196188733056c54740eb82b6158c586898d132204dc59f812901de579417b872f240e) (q (ReplayFast.packedGroup 6 0xe542ee85df1766002c4ae837d173e2da45f58bf317b62c9c5f3831109b62f8457582a317ca44349ab817480172d7c05e80e700164c1c1be8b688017197c5d9850b269e2aa4073805100aa014c00087ab06fa2fac5ed8b2717ce0e0c26d83b708e620fc00582028f57039c1be8b9e8cbf1f245af450b96be032464487eb16be031c05e8b6d08ae1eac0a383f10cbe142a3f5c37d0f55142e38e872708b6142c29547ab96be031c05e80e716d22f7422d845701ce2ecc9838b2717ce011c5cf83f101761c7439385df17de142c26e893b20a9197e5af80c7017a03240738001072a1a2c33d85df0cbe1eac3e485c91552170c2de8b9f16d22f745f38bed17de2ecc98384dd08362c9c2258ab48f93032464447ab99121c7439385c90b7a2da422b850a8cbf1c74393865f0b12141232fcb5f018e02f407380010cbe1eac3f587f50f922e7c2e384c717611fd600085df17d62dcc61885c10b8e2ecc98384d7191e48e420d8ab48fd700041ca868b0cf6112c2e38bf48f93031c05e80e7000217742ef87c916d22f745f38bb3260e136c5938ab507362baa3e4c0010b8e131c65047ab8cbe2d7c06480e70d061a2c5f487ab0b7611aa3d5cc7f0002131c641465f96be02f4064800115522ea45b88c7f08ca32140cc8bcd0f92132c5c641ff9eba41fa073c0c5017e039c9ae8b4303fe2d1c22d818d16b507fe06280e713b24d745d98b5d017e2d0c9838b4f08ae2d5430081ff008e463c32f41ff800217742ef803903fe258a32fc0e7018a02fc5a1935d1692116c0c38b5a83ff17a45a640e793b2033405d865f26e2011c0449307188a307407381ff179a2f440c28c5483ff178c2ee9231180a00041ca868b0cf64cd45c6936f04b23efc05740e7819a197c2f189d90bba48c46029371260e30740e18047006a02247ed80e700a21fac3f887db0f562ea40ff837718a91eae6228035267e4ba45c641ff80a602ec18881fe8cbf02fc5bc845713b21eac0b58001008e4cd4393845b0cbe4c1c5d985e30bba48c405f871d0bbe142c3fa8ba7174a2df45ca8b8117062e2c2f4860109ba2baa5d3cbb1031a326a5d2c4cd00011fd65da818d174d0cee3a982e906751eae04489d91766116c5d287ab030e2f523d5c5e313b21774918808908b6115c5d280bb030e4c1c000871d0d061a3439485df17862f045e583b503862f44300883f0f560d345e38aab0fea0dcc1b0928a97a30a8c05c4ba593b202ec5d28bd097670fcc83d4ba5830a02e41518c5a93b3032ca0189d9019a30bc5d2818d08b630da5d2cba50cbe116c5e28187186d2e9e5bb845b19492e5e06581b2961f0f443e1405787aa1f0a000cc6d287e31b4a18800100ae324c10c8b2f183d015e6368b0f0bba17849ad8056968b17742f18c1324622eea02bc001172e08645a28c6d161e4b945d38b2f183a16b402b8053042617742f18b2f17062d3c5dd8b1103e20bdc12c8bb2972f2d14000805700a6084c6368b0f25ca2e9c2ee85e325a62e5c9a68b1103e20bdc12c948116ba2ece00293a496af035497d4b4580024d5c9a64001992e31b458792e5174e06b49a08c6d0bba1784a628b0f18da4b9491d8bb329562e9c09a8c6d25ca00ec2ee85e1105e0eb4032843d26ba2d143de805b1f2a210423f8c7116ae4ebc5e6809f27ae00045b884db231e2ea25a2c02f006200b4a238b44a9572cbc60d548198da2c3c2ee85e126b52ece5d98c6c981b087c10d9357181951461198fe2a88f4d5c5a653bd8bba177c311861d12c94cfe024933e961f31b42ee85e1277a2c3aa09c1b328260afa587cc6d288e2c3aa01c0cb018a2d425d6c135025a2eb260dc0450086306a587cb0f174d4de6a018c74a69b2cbc5dd4b0fa69a06b4341867b0ba642c458e86f3161e32aa7a3c2131e8e2eea9b8c0cd26e129565ea81811769294e649937918f129362ef8a4d14aa262c3118a5297af2f845ec930717b6070c073808901a22dfc5cf831103fe2f7c3ea92e8974f51445fa8c6d287e31b4a188c6d29022de45d381bd17ad29562ef8a5514992f5e2ee85e108ca52ac0b2816f02e22f5ca62c41107592f5e91d8c7b1912325c6558b5f17ae2e64022802d01924ebc09987cb0f82087c1be8c3ca95719ec34186f32162325c6448cab1942169c9b94ba7837a19ec34186f3216232ac5d39372a903511c63654718d06177433d85df0caa274437c51658d0619ec8b2837d0de95146636944718da02c4341868b176611baa26c5dd0bbe126c87e54498d061a2c237507b8bba177c83d544787d620ba83dc6f120f550c62ee85e12779500e64784db1761469e65591a719112ece2ee8b7a974f322465385a1192d135e5d9940309ae13645d3540398e613745d6465f809203e432f53e78d161a0c23844f387ce13ca9e7d3cf27ad4f9655f814f15214f4e38e8727279701240268506a6931a2c33d9348a6f72c5c2ad8b04a6e72c3c58e534982da112c83f51d9808e476252dc3f114b54d1e1f88530961f17742ef8b0ea67f03c47ed52118d1619ec90847c9808e1f22554c5df0bc22aa2986c63f0a31197e2f185e1006a197a983c22305423d1a980c081018e027297fc07f01394bee151910ca5d30bec085400da516180400683b6a2cb08cc3c09164a4830fa423550c1808608643de4007800e0272608c0e921812d961e689d118c9) (ReplayFast.packedGroup 6 0xd2c8ab890a97ab25847ae8bd18ab6254a5e6c6790cfe11ba5e5c7110e2e141a5e0c047009237946a481890b652ea63b08506974f013402484b128212e360c7818b19f92e062d38e58953b225c9648f9e93b3405c84984890d4e0ffc36285e10bbe1c7400093bb072a11ac237916f263248449b482a312e615a491b498f8022405c849823109121b141ff909508d655d406a83e91f261c9c38e88d30a4604ec282498581f24bc4886497f88d255224bcc4ef233125b609d8121024a13f4949495f8d4e41a42ef872320c24c0c14d83ff26291906320903292bb098c980494f80223e12100c0112751003e021800f0401250e1158309260a4a0249dc02d017a1eca1c6c143022603ac94083ed0a5e4edc3bc93d5071a0c3228bc0450a2e143c9d5493180e601c432e492184ca028248bc0c5275d24261eb83df1ded220e23c88b50ade3fec441958092070b148fe82ab1f62505a473c2e3115d1fd601892268fd704cc066932685df03ac177830e8f5304e480841c5849e0ab2035c27904fe072c0f9406980224152033c011208500e63528647106100de00880492111004600880eb006e00e47b68011064224ea01dcd591de60a4475240158d26111a008c067131e00543fa8010802b00544bf40138eba1e92008c01512fe07144818069002600ec2c985951286048c008891700bb0d9489b4011929e004c008836f122e24840af92b88077071448186b90d9e1ea41ab836f122e248401d915d12f100ee3ab9468806b12bc29f40158fd6242402e8679006a00e44608067002a263c4738e7d069e248200ac91700d6071400a820920d200ec3c280350072230448188e712da39b44bc48af8e7247da456ce79153a3332384ce791aea0bec75440678e12019c5d3803906ee245c1b38e868e131c2403380391cf11c26384897f0feb1fd45d340678e1225fc5d380670feb0adc4af4067930a3e04384897f130a019c473895d12da1a6401b803b0fea22b45c585e91b0a0bec76447f5974e3d043cb891680cf2614384897f174e1afc3c381c500ce00d401d806b04b208dc34e81d905be25b47568ccd18761cf43fa8b8d115e24c42098f48930b00d44c289d9199a535c4738a9d84ca3aa24ecc70912fe2e9c4ec896d25420d9c48b49d980ce1c240e2806b05be25fc5d3803900761ab42ff85fb0e5e185ca22891692bf0ae4a6b88e68feb00e401d95410bfa1a5ca3147098e122ea401a87f512be0984668495f97521c2454e87f5806a00e48614709806e00e4384890901d63db448b8321124212fc4c247098fea2e9c5d48037006a00ec1a7892106d627640d681bd12be3f9c2bc88dd10ee45bc4988709129e0564ae2817d122e250c2ac8753023a486a384c55d219e1c1438449d9974e2ea43fa834f12420dac35f8037006a00ec0bf81750ab2052c0ac894f0afe1e6c46e88770a7a0fec8b789308feb2e9c5d482370daa1fd45e08b8112da27644bc89850e8e242435f891706ce0b8ca334bc18fea24245d481d9153b00e473f47f5974e2ea411b86bf0fea245c54e8920975300d401c88c111cd2e9e0e28902974b1b0480c49d98d4a27625cac0eb1ed9276601c803b28e91fd60758d6a8a170b8c5aa42e18e7a17f20e2c1c52056253c25581c50a16239c8ed89090fea25b40ec873b06da276401b80390076401c8ad814b122e0b8498e83691ade133474047f5838a476c484873b0fea276401c803b0e7a17f431b8979172a253c255915b122e0b842bf91dc972b40ac0e2c921038a245a5bfc8e1110258220e2c50b174a239c5d387370baa2dfc4ec8753006e00e411d8909069e07640e28b95098a35b25d3cb810fe92e9628588e716fe276435b95e312112e564738909287a57447aa4b8d807200ec35585fe97171adc370495d807200ec4ae4b8386da0dfa5c0c03b12da1e144bf4b7f86421fd25b9c75303892dc62658f0496db0ac47da82aa96c731dc7aa4b5d8e0a40525aac5d520e12d26257913523392d1e1318e7695d706740ca8db495af34840cc8cee956b37dc9158dac93b31fd47c4898e92c7053c998853a92bb1cf48bd47f58fea24ee49d898491ab156c46a493b922e041449047f5a3b61fae035806906551f2639b90da8f570e6c7aa450b858a535a212c49122410f8e02580470d261a1c15a42bf87c65852101c28b057d030e36e83df21e1014634f92c48017039c000800b00a22e7c0b8816d176213345be405180160144073816d17e9014600580e7000201440b1816b16fe13345f640518016039c39387290206142c3e487270e52040c028800b006a1a2c0b885550406030c06087f50b921eac5d9895d084a06545e7442580020e542ef937b20fe10947ed804d174a4b823d5c1951789080e0b880010a162d8c2668b7480a3002c10180510f561fac0b8800108e711cc5c784cd191d1fd60ca8bcc88e7000423984c717251fae07387c9920e2ef23d5c00101ce058c5f584cb16fd01462f1800b0bba48c4073805100a602ec39387290a16040c0b1910d05462f5a101c0e70406197e5f5847316fd080e00587270e52058c081850b040603045b1847316e5142e01a85e30bc24762239c4cb0001080e0008055872a2b5a005c0e700020e545af80c70a16002c5ee8c3100aa05bc56b40558002131c61a400b8cbe142c9a78aa916be02f407380bb0002)))) (q (q (ReplayFast.packedGroup 6 0x333e19381f6948f12ac8a54a419ee6467a507c23b141d28f62bd89ba946f124c246807a946b28dc2b88575146928de51e857b146d28ee5238a410ade28ea528c7370e762942665c7610a0629a43c183c921f933162bf958e968f333c5a3825f04ca332a5a3cb4719892d8e1a78b62a4f349e4793528b85d257ca916c3632459224e45788931ea9499613292638bd2273a91dc07300f20b7a91bce071c321b74710522da45a29fa570c5790aee15cc570522d86b62a92534c76114d129b62d285a31e4129a6abb878292e31a0433c897093c30da41b589e093e327c45528a7f06b2284a4f8ca6d13e20d9c5344a6d86c20d744f444c586ca0d7c1b58a6c860313141804e4b8ea60c525b1c2e525b64acc4128823113620445b14e419c9617a4720522b804e00a417a52279b42062468849f980f201d429546338bd20f6c31949d9854e114434a498f931e27644fc44ff8d8a13fa0e0c579233d06fe0e081bf129e4224250930e9edb12c47b6521b85d22a7c0a7921aa017162c805521bac26205a908c1651c7548360fc8fe8a41318648985189863a07c2868d1890b5d21d643a90d095132a24538847914fd480e3a68770a3fb1a6c23c86e6a3ef12ac1fd839b22e2543486c88950b42211c20e50d9873643648b851f18ab615cc29d51ef87f6157489751ed8ac2554a8c3c077230d2f365e686f89f731a6c23c8fb8858f02d41639566a3b354744bb51d1848e4fd28cec02d018e1f0a8cdc12f07a6136c986518f86964a3439482f3210d435e335866721ad3dbe0ac8f6ea2f7177439e872ca2971e6c2b8914aa2eb1ab441840c3843e030a8b4c1432765455e0b58f5c9d0b156c8f142b1849e0db4158495f8ea61e6c7f285710f0e156c25585390cd619bc3ce8889a86e23723cdc57111c61e642b888e3233e1e6c3a98a868f371e6c8ab88e30ae222223cdd16922ea455c3cd857111c6255444a8a191556093c363836d059e476c15693a714ae3ebc592945313a644c40ec86171d0a13042ae8ace91131e64444875112bd45d62b888e3104e48228b4c57111c6480a8abc57111c6487c545857111c622224afd03514ed1e6e2b888e30f361afc4449169243e25542cc8535151615ac4af9156a2d3238c2b8919f11122a1a4aac6bb12a9455e50c95e10ad517be2ea82fb05f2526c2f75141811a02ba89bc3f3094944d624e824905d6471c35681ed297544b61ff931901aa3ef4237511b8572524287fc78923a143ee05694d922b1438e2008392a1370dbc846505f8eba587a445c02d0066157c1fd869b20be426a436c88b10d9436e1798f8ea19f54eca0f50b981ea521a85bc647271542ce2c08f829fcf0ca41938fe7092e174a850c03100661ce42f7509b8956544284ac2d70072191c0f586fb0652415282bd36f05f61fc43ed810a8023004482b508b80225012621c01118852ce60088b38a113004487d4ec780223b1a7b7c0111edd17de00885f68dfb004437e5087802247ba7f0c0111fc141ee00891ec83cf00440f342518022094283cc011217141c600894849ebf00447af50618022522a24bc011092d15460088550a0ab004483c504b8022412a829c0112635413e008940aa08700448a04f3d80223cf2820c011265940e60089310a067004497e501f802248b280cc0112259405600890b69fdf00448714fe7802243fa7edc01121653efe008904e9f63004484d4f978022421a656c0111959037e00880de9e73004479c4f3f80223cfa7c9c01120a53e3e0088fee880b00442024f8580223f6a32bc0110cad3e060088f9280570044015407b802201ea161c02d04c60b0a5f6ccd104c239fa463d3e317da231a7b6c78d2b513d262ea873905c6421277bc01107e24102740d0a10342063c6dc49898b32262273ec57722e939de2c49598961f011458746638f12198a62ac36523e1080e06082028c0f1cac303450180621402348c69118a9220e2ae88829cdb1e4480f4e59869e422a6b7c3f32899134e39b84d29adb1a7c9314d6b8afa46725f7c34f17dd355e34f9498821704ac0854d49879e4efa646c4b328f532162c98c8c8e270dc4389494786e2251a63bc0eb22d10c3e075830e8e8703ac3a14c6d8f16466a387c7370e1d316e1af94ec97231d245c84abb8d562aea169c6a705a53156340911a988b1d5c81c4c3789aa4992417c82f1f2d30c63b392f6983f03ac7c744c38e72130a5f7c73926a52fb639a92bc97cf1cd49064bc18e8e513a04cc68b01312b2e5658000928f09144a3410b81d2042a587c0cd161d245e20b89169217242c7268e69034e3492485c90b1de2063c6ab490b832606446a046e1808e0134236890b0b2e102423786c513022584026804708da242c2cb8bc122ee0134023846d1216165c2048993283e11bc3598be70ada409c47088df10c22204401874f128a2414474836b1efa1a7415c86e111552f06023804d132611b45f3856d204e238c3db8bc112652f9e485804d008e11b42cb840908de1b2c4bd4bc188f215845e0490b92163d744a9490b9216264c023804d08da15b449989190ea60da4acb4be5a04e483c4884be19bde06546a94bd7830633ea5eac74f2bb1242e5ea804d008e0ffc23786cb0d123d744c9846d0ada25ec48589528dc31804370490ba04e237443b88df0e9e175c3c384ab23c656440a589232396) (ReplayFast.packedGroup 6 0x41fc0bd936b02292ba668d837b0b262ba267bccf71b36342c0d08e0c99ef373c69b8cf69b9f066c0ca8dce9a373dfc36a93110b264b241fa856b1a3553ce4b089330aba254aa76cd4b1c3206546f354d9895e316a5f0cbe11c39535e06d8068a9a73e4491b81810d622f5c36e8df4a25744ac7008db9032e3932a64cccd19ce1b7466e512ba25638540c58da4a2570614895544580ca01842984d919b2235d27a7c4631e9d42f62c68528812b3e44a2280950dba42f2a5ed1870a6136466c886dd1b0d52ee0c18d409a3741fc684cf251d721b7479a4cf59a3634240c1818119e952a675c8d752933133475654459f2248dc9efc1831a95025604a92369bfb37f49ef531187e212928c2c6d50bbe17748c291a69bfb37f468a81891b4937f60c181811a01367e06a806892c712bc4b14bd7a622381a08acd9f022a2f5c6fe4d37832e34da7c8cf911c75503e2b3940e9be31b3c3c68c2b012602e433f80232076533ca224db3812602e433f802329c5347e6d981a11a3d355620483ff0ad533fe6f88d5519fd524604580ae802b1a0400a548f8a8e15aaa45d48502e64cb26f0c0411bc1521633d868b0885520633d868b08953f3639487271f993796791818d1bc935560c68d54a8b701e4a2d547b80e601bc297547587ea1974a2dc0750a5d367e08a8d9ea8930524195527580f249d2118c23115fd51163679444a6874d0ca24422387fe516a106c22304190a0633d868d050151a613782750d29518e33d868d04fd468633f91a0a89f19e4ae04ac38c461874561527ba4f61b44a5e44498d5e1122a26d39f2736057a13bcf8f08dd09c613b8270a88b4a5ca7354178d3a581aa02d5fb139d4ee6aaf94a916494a8e5558a992a562a9a92ac73925453c360109444996f00bc019802d196d33069dc9255280932fe112820c921332fc660462d8c5a242478683cf1df932fe0658cbe998332fc06780c71981332601194c89873062c6f64c2b88da0f9ca0b4bfd800209e45a88c2b187249945fe4b2387fe11ba484c3d1121118b6312862d0c3e2c8a55accc91569511e12b9445804a057a211c68108453f360818f849b3317847e64d099a1206246cc5431832233b20e8c1d10055505e36783cb88e211b420383caa61f03341ef90809d5f00cc0668eae9b7f01046df4ab5956a4c3c68181a11b25504e0c0818b031a3842a08c0cb2825502e67b86dd19fd02ce01f807f005a1f0405987cb05720272a02c5e30e593abe1eb90809277097c4e740b3816624ea6dfc045008636fa31dc4af0c75370e2328eae9b2b370c70281a11b29370e0cd81951b85500e71d8d3103123722988ce3b030237221a9d2b126220d4a93cce811a8239340c48dd894db29b493c53f58d02093412291e6a7db032405e8d4a9b3b36740c58e0ea6230bb418752ff87c6507a6d4c0cd1b5138de66e92ff1a95345e635809d00fe351257fc04715fd1f4e9cd80ae81671f4c0594cc9a61e4c440c7818b19d932fe65f80c5019a332265fccbf019238da372c6e51a2e02f465f400d87aa00329efce011a4a06546dc4d2f8312063469753699a9606246f34e39808e034403d4da9817e352a658ceef0b563b92636c3eb26d11b9e68b8da9034638e2372c0c5017e32c20ddc75918d906de0db81bb00f5198637386610dc94efe2d58eb0a6d303749b453bb86f246b29d9d6010949430e023846308ca430a9d7c0b501c91ac670c8e5b0302379a2f8c5f10d614dbe098936ea7571974863807aa7530834004830ea74b086c5cd538b80964dc2931c26124c532be06080c7195d047e074811ea6f737d40c48d589be306440c48df0a6e3413c01581c9061d4dbe099812b1b61357e09681351abd4da69cd93de80af011402b535d81ae4c029adc2a925614d4e06e84a4a69b13ec0934f698d5a28ee39e8f68946b28d451d533f89b624f299ac14727654cc63c6878f0b2d4cb633d868b088d4c9e13994bea63b13dc92751459d8e0fd48a249898956262298dc2f30c0d279e1b5836913cd436e0fe8e4a9cdb0db48ad8e6d263e436a98ac2e5069e130a19bc3fb066d4c466cb8df70312341a987d30f033606140cb8ceea61f2ad40c1818119e52bae56b8aeb0302061c67e4ad7a61e2bac56b530f9a06364c0d18dfe99b34c3c9888ce3082a3362988c41708323c1a987ceff19ba106c79250c38726413a456c8ad17db430c5f652bd8ab64af2982d0d72b114c061f584a4a5fb011c9238089080a0e4c01552fb81b63742637c51d18dd4bde2028fd48677053c19d52f1828a038410052e9895e15f429d41e1848a077e2ee86ad0d29014e8e087968023011c008400782161f6c3e687f103c2077c0298006a5cb0fac93952e1839607ba96dc6850d1e11ba3f4c01f017100363f4883b00194b4e06b804702920802964c1470a5548ae366948e95d7060c5754d0f80ea53f251ec50f28be15d47b949bb8da64fb2106c1d1041926764ce811d1375045608a8dfd03020624687438f871e48ac1e549c38f2626e44e149c79eae50f24e1ca3d138526e64e385710aea26e24e3c9c70ade2702538c5ad1c310d861ac836114e133162d68d8695ff035403d4ae9a35e165a570cae1198a2ba42be8afea58b0b8c3a99588a57b15cc0a7955923f14a861d8914ca297012c113807a944f0afcad283ae93c7289c4f187532bb1)) (q (ReplayFast.packedGroup 6 0x126403d4633843a18ca9bdc24700553c8e79185ad1e55451e7328f2d0b463cca806c21f0f85397e8a38e610b4e396a5c0d4311702397a72ac78f2019167e9bd93f68b3b166c2cf859d1ca950c62d485ab1e394ff606e9140a7ef39a42d48f2ea6f7166c2cf8e60a6e734840d08db49fe31aa47f853058cfe1a1c37c4e73a6e64722549c6c509124dec84949f386c627ca4ffc21f0436085c739436193fe0d845494abd8ab6158455e4f578d0619eca3886f29e6f00041ca80ad29013c5e2bc83631e2d3a8e2b8855b1d453c5e9598f57243d3a8e25593049beb1b0ca354de388b637f26e9cde31bea18046e04d3b9e2e3cdc3008ea299f733ec0c581891a7533ee6e9818f19f54f9e680828b1b813bd61e883d71de939c65858e7116194f960a19578a7bb0fd41f886faa7b70fb4a7e4c7980020f6c1e78c78a21f1d1c39a910f288124a64ac839b12514f3e1578374a743151c5d353998ace2ce29c9c3b11f954deea00846ea6d340fc9fb5343808e0134236529d884e1be294ac32300f527ce1b589f2a44f226c7aa5153955e0d7c50e4f658ab62c2252aca5517e536969218964963f0ffc1528b1e9b3f011c6cf4d95878600aa6a0d1531a82396c2cf8f269a8316742d58e68851b067468c42899eca0a241468d2a98bb31746a08197033634026a0cd150342369262ecd411bb2065470a4bf19b2a31725f1c67d0d1e111a5e4cf8f29ed2bae0a78a46876f20ec1db4ad795d62b5c913818d28612efe5e48bf1177e067c5f1528ba516328269bd4bd1a6e520a3f9cf330fe63992945cb3920fd0e36a1f838ca0970f448254a478ab6291a575c14b15d50cee1ae833aa4ef0d6c9455157a2ae3d6288dc69d2235080e10b8202a4d34d0c9f3411f8256047a6afc1311abd2b1e1f593dc88031004add464f8c9e2b1a646c407191946d634f9508a29f1ae48da41ed83da51ba80cc75f2031019e1f88066a09703249e740c3819e030a128c78f04a14006349904a9a5b3ccc70e819f1ddd34167558e07033e3aea678cf331cca061c70e4caf9aa639940c18e1c98bb34b467881971a092f4ea599001195d2f265e9818703262f225e9cc5d030a2f4a86fcaab0c322a9a71ace351b8206246955001831a064467d4fd9a5320ae466b4ae995d23b927e2d07f19413c2e9c6846a9df7387c4a74de1808a3782756c6850d1e11d270fcbd112c1377e2668d9b9e16366c7564db3a52a073c9ed4cd79422156c50649cd87fe525c23549c39e4e49a475d49b9938626e44e64ac399ae3c8c67084171e09236e56188da9a5f3f447ec8b8a99b717842ef868b0d06538a66bcd2f19ae105466d4d2f8832106c77d4d238cf21a041564caf9aa2398c0c48dec985705642cb4acd867e0dd2563c1eb22e907460269393078a0742151c6b7213e0a7694e86e2812b1a6434e89ce80471b5404a915d0046050c9d18fc123e61b3c294947b28ea5094297860b18560fb481d90e70816102405c900105460a740b485c529a50a76a82816102da0a7491b49f993f238046dc81991cd127e670f8181030e37ca46dcacd158d0a7666c93e4811f059c6fe4023a332008c46d85691b66008c46d84410daa023c04a842d053a036c05689f905bd236e0118db3012a457436a8fc1195d008e011809529fe4da4a7f8db3011e036c011809522ba1e3436a8fb723e61b3c69187110e3a173c1f88fc511b609d41378273295e1a5494493991bbe52f246dd24711b602ba691cfb70e3a457469790e11a450a7686f829d27f9377e6ef8d3783220634680408f804636cc36a94ff011e453c04a915d0daa05aca3a94d2811f53fc69b808f0daa53fc69b8d2f012a008caad4d37812a36cca7f802322ba1b542e7927726f634da657ccaf18564dee870936aa6d3023c2e78528a29f10dc6574ddfa97a377c79984cd1b1d37c60f285fe9b6753fc6d9937b012a36cca7f8529229e051c9d093690a5d008e04a90e129fe45740114db38daa53fc6d98d2f012a32bc8ae90e10046556a6d9c09522ba53fc8708fb70e3a1b3c3c68c2b28f636ca691c2b31be1008e36793a11856034c05c80230816538a67fccff1a4552f66dc8e6903463492a57c9d9012534be1f894bc995f0fc42e194bc8dcf34bc37346e5995e1b926e3c3ed22be550ca70873d1b3134be69794af1b8d387e6d2818d1c3d53fe04a8fc0a9fb0fc4222476d8eda38faa7dd04f061d51ce1b7916ca6f715a4294536987da1112735d37b1cd502562c680950a513abe6e4818b1d5502562c680949a6f3e449bd94030dba373a638c00121023abc1e78c70812b34dc04a5335817e03146594ddf9a8a06246ef40958f02025204cc54b28e502568d78f7f13f2164c1b787a10eba02543c6877f01314616a47817ea17b4434237409981320524763846f16ae527c8d392569b9f4da472d40958b1a02526cdc6dd1dfd025604a8d3787e227760a4852a812b14a47c489dd012a4dac8cc8dfd07fe3dfc4fc8147266a05c4763949708dd27762948f890eba3dfc4fc80950f1a1b548d683ff13ba46143bf8379064242e40ba49dd86f60b7c357817522d2111a483c90713b932be0658cae9a371abc13f4d0b9bea372436e8de695d31b747794095a17a3e2457485bf0b7a16dc0bc817b26d61e0404a822f1f124dac04a80db1f2e0c844934ae995d246642c98f890ad6) (q (ReplayFast.packedGroup 6 0xe7c0b3907f0162476c9d181550f220ffc373844524da4a1497146e7891602e469b439f897227fc0a88791073e456c390872b06190e7e5728137016212e482189ff27460e7c0aa8151022601bc68780b90dce3f6458d4ae5826e02c425c904313fe059c1cf925d02962c844e58ae715822bf43a884af07f615047f288e3241628441b6824f14fa2b9458d86b721652b9616786c7055a4c845a34aa59a7a37540c48e48873f12e41248791026e2a943578f99073d2a9625c904320fd27fe0bf84b9016204dc5738b2113fe0db457d8a7d06d23fd24ffcff301624dac69b44b9816212e409b952713fd12e609b84b913ff2a8c5738b2115fa0cec53e44b9826e359409b80b1097227fc3808b2093ff23347698ecf099235f40a99538897304dc8aa832109711c062c08ae6897302c4204854f0e2e04dc8aa8551048e12e40f28c2b22ea22a4a6844b9848e10242a784b90e3e1c5c3c7870113fe1e0c193832902fe02a49418f811e1611b2380c0ad28ba4e140bf438f8c463e8212bc70118a906ae67d8d1f2aa902c62cb8ae5026e0e3c8218ff30fda052c12b856d21de02c40d54257826e095c552817884af054c09b91551aca50fc12b889902fd30ae3568df0871f0e3c2cb8ae5a6fe12e409b915513fe05e2552d15526fe12e44ffc32111330ca4089438f826e35941c747eda45a2264552439f873e2c82348c4311ee10e3e1c7817f0a9b03cca9c41ab95ce2c8458d8a7d0d6e04747c193eb035510fe15f854d08de3b9c21f910c8a9b4cf4980843f805201c40f9439f95ce291458b8a7d09521cec17191dc871f165c09b8d65071e350c2a681671856052c2b6813722aa27fc46687ed073e1b4c46689f106ea35da1cfc0ab0f1e10ac1cf8ae50d210e7e055843f28aa41041cf894e95cb493421f8b7b011a20c24ffd247119a1fb49da941f1cb9233652289cb069e2a8a1c7c1371aca0e3a3f6c7ed098e13246bc438f826e30ac0a5856d148a0e3c36986cb15462844590909f11991c261d783ad00f24e0a1c7c0ad1a86095c054854d0f1e059ca348271071e11949da8ff319d10e3e09b8a4504b215343c7846f221a334c8868285071e3fcc967837f0e12357ca0882a9042e086c73a438f850a0ebc95f8077243a0dfc38482a913fe2b946af941084af15343c78c2b011604dc362946d071e02acaf08256871f1b14a3681671dd235742378fdb00e60e3c6b2c32122a90e3e8aa86fb0c7a1ddc3be838e9abb0344923944b22192b967c88e5315c9350e09b8d431e7e390c8aa4d43826e3c6c403845b02ce02b48c3921d19d3350c26384c919d235940c48d5c9a87350c6b384cd1c9d350e6a18ddb899a36226a1cddb0312350a78dd43f22a93ba606d946929213b867968def09b63c526dacdff032e36d2713c6ef05ae4ff26ddc48f092a3e92693cd271b7606247134e83a7462f4a723c2bf22fa3ef209bc1370b2e167a460c2d70d52230413f9271048e07ca721c48b090a253a67cc3eb0895334e36981e096ff2dfc8cf4137826e397a5dbc073176d2bd684f8794935f268c1ad89ae953756d44d04a7988f2279a1c4c54b155e0d6c54342af93e6454a126cee11c8e169c2d48e4282af4b841574085810a020c448413782ae04dc7b3817902f612e4055814102260c74242807a826f055c1c4878f14f2038c117859f08b212147d2817f100e02b49308137049a4bea53cc1570916121453c817f02a64a5253cc59f02ae0e2440390430f1e116409b9261049a42ba2a9c18b031e33e20abc40902ae154c22d8179274637f20abc389230e054c0ab859f08b6048c93c454b86d22a1a0efccd31db63ba49328e82826f10242a890410a9604da0abc1df02ad26f62bc8577153629e40828af482af055c79f817f0712054c78d918702460ddc1909281115a26f4ab54f3f81ba5242502c5150a1e281278dd1871e36044c3ccd35302fd055e0ab81df88b6167a0abc15702a60e242048fdd058a1b4c12282af03be167c2a594b502fe4dc41cb935283bf1b4c1628245055e07e4204878f03be461c0a9812320863cfc403935307ca3dec2b6854b07264104103835720ba414484f879911c2237c44e88191f3a43ba828caf715662a3c5288e7c9f3b58147ce92a315022a7c5764fdda0860dd27ced6051fba15845674f3f858a091413c81df2b5d0e2682183889b67093c1b69050919b0b947a6439787d60f941c94389872e397a12bd4090d8a1a9c221936b011a095c3488389119a3e745bd86351b661c449ea439789123cfc72f408d8d2a02341cb4ee19c8e3b842d58e449e7f42f4204855509724a7c36284090d523cfaa1fc48f092a253a85ed0bd1cbd50c61b1836914d54fde0828a84a5772b3c8b88b24a17b42f40a9929f891e12547ed929582823e9418e8112a17b1e3c204944b29dd117e22f8b409dcf0ea415f807321793b8e5488ad5097e29ba723cee71dc616b4723515186c60dac4fa51478d020aba856c747253e1dba398c7310edd3c8e95d933d0ded395e6508c970b522fd23dac6b70f6a15022cec59d1cad22ee35b88ba947b11e42b08a3c9e3701cc03b81131fb5397e72f91508b3f167c8a34d779d8213246bb4e5d95ce2a8c5908a110ea242b47a64325864a4a5272bce571e46168c2d28f1a9caf397473185a11cad2e0684487828b3b16745c0449f893e) (ReplayFast.packedGroup 6 0x49232fc001072a19ec2f1822b23cd01565d1925b07b21c7438a8783268208cc99991ab06422cbc7c08b112956015432f4ba381ce2fa40678bdc92730c84a72492580021774492839b12712d465a8871d0bba19ec2ef87150f06419c5d9906321f92e86639800096a32e745a881690ba52d465ed8b9d0b320c849ab83d90bbe178c7d9800b16de4c947858bbd178a2d441bb8ba1031606045e34ba1974208545d14bbd800200cc3de90811f2a2fa45de93b116952f6e5ce81730ba52f165ec821517b52eb66078215184d2d460008033036642043f18bf91f2a2d44617891717892e7e5ef8135188d2e1e0008c4709962e1a32fcc59000200cc840865e80ab00045fc805496df2eb45cf403f808a00fc5b743d980020f5c1ec8c7e98b34db46434b89800231642658b88973b00041ca8b9c97d72f645ef8b4b24ca2fca5cfcbeb025e2e7a785c04300822e8a602cc1d042a30125fcc21b042e2fe2782c6d3219d0236138808c936f14a403f49a58c0224f24cdc9a5133626da4accb1d12b2186c4ad4f01970a46dc4e74efd8b1e4e8a776c6830cf63bb437a4ef980ca018c4694eeda5861be2130ccd51d0e09847554ee98d4e118c362845b28021be2773c4fd09ee31da771c3fb0c1d3b7677285ad1dd536763618d9c9da7465c5434ecf8d4e4a7434a4eb789fa4e8a324c2dd0d121a047c986490de60facadf4641893e362a0e7c681039e190225cc4b9031e061468a4d619ac206246754805a89e09e48d0880503e53a263628695089e1be2536ca6d1c35169e76a8ed10b4e3b32741c07700f20caa73ac6fb24fe1be2639c3cf07b231ca731cee315b139768b783ff1f7a2a4a729d27528911e9e13c87a704fd29e6153897e86c31fb453c83609c9f1d1c96687709bf737ec79040578432015a723c4cb1db9361601780331b0902f699a80bd198539161f2864a9bf71b74798428985123aac74882911a61190632082089b171a047444d5f8b9a167c8aa46418c8208426adc72b0a0d34766af8d1c991f12d4081c2f30205141638887170a092dc66c58b711e5513c65c984cb191d01b6278806c9a3b4dbc68e812f1ab52abe5578dfb1e3e0f6c77c4aaf87ba3912544c3f105050d861b089f1151211e45578359143939161eb83df1e0137ee1ec83e11df911fe1ee847f20b237ea4d5c5230a4201ea4d3c9ab1312269a713d119069538467c085069c1f08b40f74e0193da04144fa4dfb87ba1462035c6af00d537ce0ec86a104d537c628992029bdb3dcc8134de58c3a3ee26eac7352405228611b88a09b6b1cf432691148f6b12bc3da4d938e8e3f7a42ec61d10b913762eb86bd21fd0c6e0fe83670d76175c17187511b2642149cb881709ba0c6a53ac75114e936c63ac850a9b3b1a9437c4d938d7e0d9c17191bb2b792b76366951e94eb1d4c53a4a7385c6509a513c6b7144d26ce539810515b9266e4d984bf1335289e3a8857b21a5158e2b18af28c874ee4a5643bf8d960efc321951e8c8b1d4453b4205840a1914a46438b8716289a53ac74714e935f67cb87829a5f0d9c697485d8c0a217488d4d7b8d9652326bcccfb007135de3ce8d6791be23748f2866289b33b446e684d91dad357639b80508d8f1b1c16793a68da31b440e2471383f21c4a221c687088535463ac82e911790b2636382c928d518ce09886329a871a0c55484748d0f19fc34386f29a7b1b7478c4ce9a07a583a574cae91d55118667484611c9134e64ce8df7034a364a68ecd5f26de359a05ed335017a349267ec001072a4cb2453d0330aa9040628a88a68133040404c4cb5805e00b465a4cfb845607ba55bc5610a1e2ada5b4c097288d2ade28a8ab693ff2ef40cd8b68873f0e7c6fd8e45032e36c2325c9ff0c9529c667d8ce1032e33f2536ca711c0117ce0f082452671055e36992e10be625fc0ab49ff94da27fa325ca6d1cc11926325864900f5072e0e590a8826f04dc68e8e449a3f0fac8af4d1d826e37ec0cd8d1c810f02040438cb29a1b114437786eb280133ee0cd8ce082af4c840ab4ce988c236d2670cd3d1c2206546ea4c9b8ac224ca648c46b284611b2460d44f274e23023baced529423ae22a9c5530ee930ae61581851af530ae708818f1a2111862308c2a98730b3ca0d4c2ba82636840c98d9696071df43bb872c95871a0434486f693ff39a42d08e5a933b06640cf8dac8fcb4c9c1398021285112e67008d2503363932233c6eb1c4d11860c281811ba910fe06d946922810e7e5818d9c826f04dc70781831a7104de0c2818f1a1902c6778818b1be501fe058807f00022b842cb8c9b098e3242058cb3900ff12e403f904315c101fe25c80b100fe401c0bc817b27464dac56b407f897202c409b839f1da6398c79581351aca01fc20889ff02ce4e8c6708ded018a06cc3f18f9527ae028c6a882631d6e062c5ab8eec80ff3cac731813513fe059c9d18ce11bda03140d987e30fca3e54837919b1e2630ac03f836d03163bb203fce6319c203149d18ded1da601fc4ce8e8304c6506c75b407f99c21e4412c8249013a028c03f8d512836115c233938908c209e456186ad087d30ae9d18ded19c2398c7698e8303163bb41b6941b08ae3adc7238de504c631ac7824ae58492531a4ffce6313fe0db47768afb187127fe0bf936b1fe62f4a373c2cf17050e7e25c904313fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17023ccc5dd0bc648c406d83d900aa1a0c2ef80a528da0b147c286551e8e275462c87e916d62fd400080330b83039c84044838ba2310c02a86830d1a177433d85df0df20dfc32a8483248e241c9798b2f0b164f3a241c001072a1a3433d80a5015209ec7e6822b006e0fdc27d92f288e7236c56240a7814e2f140d987e71066120c60240a7800200cc02d90811082120c5f44055814e00041ca84730cf61e6402f80650b8201542e4892922ca4eca494c5c100aa11cc2e48799014e011c024892888e7170423980a68f332d4c2e0c0a7008e012402a8001072a2c442e08799290224a60b190251c3e2f3c5d8819516e91e669e9804d009200042ee89251252326c9bc45c180aa1c5438e8783014e4f4c02680490f3217046b784d68f3301542cc8b11014e0134023893b02da1e6249dcb1100020e54a4280a7009201349e9892512764de226bc4d71249029e02a80a701c22a5c1f8894e952f01540a280a701c20804858497d96a2312a053c97d014e2a5c5a9cb5306fa01525a9c05502e21a3433d827f0f02197c2f04a9780020e54588948512fa4a2a51ac4c7192d26e651a89b9069e2a5a5a8c0010bba32945ad926518152c4602a816f173925f60de805492772e1c000479980020e546448c7b16be33648258b7888e7011c93440a780020e54a42928a80ab029c02a81490f0208bc23993570f32038c59780671d8e00041ca85dd0bbe2e146d24799864211cc3cc893b00020e54a428927251524ee02a878108e64d5c053851d0a4a367c9d1828102ce241a3ccc47300aa1e04278d35702e60a0614085e088e70c8433d8055014e08bc0a48001072a1a2c23984f1263252141f880110c6700dc1bb927889e311cc053906108e6029c9b08055045e1e040a4876b0002177414080db1d8e52ac49d83f100ce004401b8bf5001613c493989290daa326c31944f18b7a34da239c0a7045e01540a48001072a1a2c34687290cf613c498c879908e60fc421b939f27360ddc7a985672b6511ce02a80a7045e052400083950d1619ec98c8ec70f021c7434186f305be3e1c1bb897d08e64e644d589ba8f33029c2789361015a0a022f0c0010bba313c6558b5f24ca303a278cb1100aa029c117814909e20fc407185c313ba1f4c3cc44f19622029c9b0867b00aa1e0434186f3165e0ddc5dd8b4b09e217843cc90e91711178607380550f0200041ca8c650066177c2f085990a3a533ca558c71165604b48cc8b7c96971a0c3469247056a4bea588c0a700aa1e04341862912760fc42e192729277015405382c526c20a049b5926884fb313c5cc82fb181d029e190805504fa00041ca80a7290a0fc4a4080dd1276249c4a7493b80aa1e040538b11127609f40008395290a520406e83f1169627747ae8efa969701543c08b2f1826177c2f085990a3a533ca558c7912732fd45958b98814f1a3433d827d014e10dc13f80550f022d4a053c0a704fa33f402a8781127202b432f493980020e54394948b061d029e13e8001072a522c58880550f02469c92d827d19fa17742b480a7015605ac5a58327135624e44b44b4ba1d246647e6493b8d1a19ec13d8001072a17746248c35193a3024634893a8f3315ac5c493a102e909f602a86830cf61e645a586f526ae2e3c5a883f126a609f25c7c7991696015400080330bbe17842cc851d299e31e4a558b2f18262fd40739081025a4e8c5dc47998cf601543418b5107e22d2c37a8b8f0f322e3c02a81490cf62d44345868d0a3a16f40bc817f1e7e09ec6a1822b00212e3e5a5805516a20fc433d86830dea1a342e1935316b12d3612f826316992e262f185e10ad641040ba4b51969619ec3468b5116b309fc5a9c65f04f92d4602a8b5106422c425a8c67b0d1a09ec923926896971e0402a4633800200cc6048b930c6632725a1d35704f92cae000803301ce04c4840427d8d1a19ec13e8001072a17747804939800230a4607447380aa14742db8cda807f00fc9838c1a80ab01540a0893908e52aa65ec8b2b255a273a239c05508e61c742ee85df0e2a1e0c833823321fa36ec0248047120d26c619088cc88e701549ab814116a200041ca85dd0bbe178c2f0847301e6539417b93251362521499d816712522ce4015907f00fa320c6048b591892308c20b8920936301540b4847289e30a0400085dd17d511ce00083950d1619ec239844700aa4d5c5a89341050213c45f48bd916962f7c20b8265136113c6239805526ae0a04346872906964d041ec8b51000200cc0738321165e233460b8b9f17fe010c10a908088e701545a88001072a05cca4290251f8901562398e5700aa2d442ee871d0e2a1e0c2ef906721fa2ecc84984f088e711cc5fa4855800217745a98bff24c63132239c5dd0e3a1c543c185df00aa419c87e86d51766039c239816b18b20004019868d0cf6178c13f8855187a313c1948b2f184e2fe48088043269e2aa45d090f126a20a1414582632b562d0a239c17900aa05d42398bb3216111ce21b80dd0d1a0c84588867b04f6491c057801f220a241a02ac00100aa11ca5c3c4c7099a2e3a278c0010bba24a459c907f09e101565a88055170e4d54a47816b19f92e1e1908001072a1a2c2ee867b02d6111c5c3935f1252422c466405596a21a0c346872900aa0c841bb834b2682004c5c48b8713e20b144664bc789f6) (ReplayFast.packedGroup 6 0x42ca0e9d38b03a517162bf957288eb118423a8d392826365a2e0c7470edd155e0c98d38851b0a342ab819f0326069c6814557851a30ac6ff819b1a410a362ab85c1051a37da2e0c1870322341a2abcc2b1c91145ea5c8b4089730d5c25c45058af61ed2279cce908d913c60a58a7089af229c804447d8b3211f2263c51523d90a6e9a18bc884fb0b8c13e40e78ab6039a0e7c29b039d11d60c3899c88e70ba42fc403d80ee00f2005c52100150f6e2bb91a884db170c52d42058d9a08120e5c26d03950f6639b91b4876f0f4428b43738eb22d220f3c0eb03cd0d862828cca85031ce42f7427d86ce436a0e8c48b225906ee3c8918e831f19a486b40e78e6e47da053d18903e901561ad81ba807f1c840e8403d80f24512005c50514d1001639b90d880030154000806500c200fc29980e6800309f40058001028e00fc02a8ad080032e740028b39014e00fc0058001072a4d22005c0550bbe063c025804d1df2002c593897a8017063c02a8ef900c2018c032803f000a00041ca85dd0cf6177c2f1803d12b2002c2d482811e6e479c29980551df2013402580010bba177c60392390bd22592140c00b031e01542ef803f0bba00f44ac856106c1002e0c7803f00aa0f6400584d5288900f60c780551df201245da804703122dda005c0551df2013463c80490016012c01e8005000200cc5d88c2318ea32740968219070618041db87b2831f00140c78001072a0a04a4283f1007e01548814281800a00fc02a8e5722a9063e002928b007f0dcc0c7803f0d06013434580470b7a11d201fc0010bba00fc24d8281073625ba01fc3d900aa3be4026804b00021c74341803f07b64ef4263923923b10f6e00084c719250f669e980551df201340258049000a177c64e8c2318ea4de44d243739632063a1b0c0550bba177c497892d0c3624aa140c04d00aa3be49e989250096177c497892d0a2248e20c7c28104fa039c0c7867b0d06019c37a428180aa177c2ee86550cf6039c96c906284fb09f4341867b0de6063e02a818f239109f6073805525b217020c7c0550bba177c32140e7800228d4053cca1000b0014053805500c20194299800527a6015477c804d009601242ef8c971772490c99f8c7a814f0014026804900aa1c743938569014e3eac86284d6814f15a402a80051df2013402480650bba16dc2dc8f5727a600fc4928a53277a2b2c4b5403fa7a6015477c804d009217742ef893f12d225d44c58a52800b029c002816f01ce00fc02a818f14b609f41178dba84fb01542788e72831f00140b9828081cf00140b780e7000a029c01f80550502296c0c793570d1a19ec13f80550bba11cc5fe897d10aa2d344e7827d22a90a0639487150e4e029c38e800502d2155c01f8cfd0ad509f600093750b463062073c173000b039c1be800481cf1a3433d80e704fe0f6432f86830cf61bd413e40e782e200161b980a706c213cc000803317ea2e646558b5f01ce04c41ed828126c24b0417b8259000a43045978c2689e70154341868b176649044e844f1994e2fd42d18c9686e71ca438a8727014e1c740b58557007e0dcc1f4c4370ad50dce01f80a706c20fa41b986830cf61bca1f4c3730bba178c918827c86e7015496c8bb326aa45521b0c0a7007e1a0c33d836106e61bd413e865f28c6037421b931117390dce02a92c286c31a0c33d86f900aa39cc6538c890b4a2fd2053c3e906fa0fa41b08bb309e21c741f4868306ee1e941b08067007e029c0ba85470b2e441c9a740a78d062ecc2ee85e3246205ac21b827d0c52491c053436187d20df41f4803f09e613c41bb8c6119121c7434187a506e619ec3798c430bba178c13e9231258233f48ea836113e509f6655805500020e5439485dd0bbe2e14187827d149113ce02a92d926824552241c14900210fa61f48173031e2d0a239c68d0cf609ec00083950bba2aa21f4c3d9173a00fc02a83e90cbe518c052816b2c1a3f321f4c67b0d1a09ec2f0867b0d061bd41f491a707e249ba1f4c055167a1ca418785dd0bbe2ccc13e8a4b19550f6601f8055173a0fd48d988d2814f00041ca80a71629063e02a85df0bba3bb432a40a793fe06140c78b66807f00fc05383e902e62ecc1ec43e980aa029c77680550bba177c32a81731685029e01f85c3173900fe01f8cfd0d06029c02a80010bba19ec2ef83e925b21bcc6558c8916be2b2c20b847287d300fc34180a700aa1a342ee867b0bbe49f432a8b58807f05cc05386830cf60fa42ee85e324621ca4187805525b21bcc62780db00020e545b285c50b3208bc1bb81491d8e00fc2b4848323aa2cbc5a54483981e1a0c33d86f300aa3d1c5cc82fb165629345f943e9814e19ec34185b70b8a166402a8001072a17742ef85e324fa1954632856902d60fa49239325168a2dac49c43e9814a3f342799358814f06f42418b9d02d21e6405383d9a6ae0a02053c05513a20fa401f85df0bba1a0c32a946d25822cbc36a83d90b32497c0058b6f177a2f140738001072a2ef405381b318061f8c10a8f95169e2f0c48b8c1c8f332e740b484830ad217042ee935717fa303433d86830dee2e8c2cc91a724be0f6402a85dd16de29545de8acb12cd170602a86830bba19ec2ef86f90ca9120e2b4817302d6166424187990b32491c2ee85e3246231641ec8b2f16d600040198bf5175a)) (q (ReplayFast.packedGroup 6 0x399c2b1857d112e21e443f8861207e095c870837123aa0d4c50093f886a72ac418dca8b24ee276a12bc5630afa225c43f903f10f2218443d869b0bbe380450086b90e1629aa08cc56506a62c242b48abf0d362c3412b8b0b06362a841b1928711c2237c440886110e604642c485d108ee5164b044119961a25444a685990d062b7c27095a70a223dac08c85b91cc23c84317930e8637159458685690636238455f889b29f22c04440869b0d6e29eca1a8adf0b1217442f18a3108ee1c5c68f8a0d0dc6582415c861712ae271218dcb0d0e8e577445f8a0d0ada183c34142578aca0d4c12b831a8bbb3e7c580431b961a2a8418d88df06c629ec17489a3161a29ec3a988192b5a0c5a18dcb090d6e0d8c46889a315bd095e2b2835316121bcc47088df100622744d1868310322c3453d8753214a28ac56f8a0d095217745828257063517764308a7b064244fc51f8db116010c6e5068adf14f60da435b8b050bba0c6ca8b94430c2e28fcb0889c48de729ec5868b090d6e3e0c4d186828c1f0db4803915b263e05440aa8d95263516461b1857f2b22053c1fd87050c1d0f1e3a6921886a715a42ac8353078e1642322c57f0c8a225a1e3c3c72b8e2a421e3c3c7155a2a1c8d2954a878f1adca18857f144e0f1c8698753134629da2c8c3531566117c547832114ca1cec2c889a315ed19167f288e3233d178654e8b3086a715a42ac864506a617843b78ad30afe1bca3b7c76f150e2cf4399857f0956225c5888a5c8edf15fc1e345e18bc229bc56a9435157216244e045e1a3b6279c44b83c71fca473454343c7912e3f94471876e86a715a456c864506a6298c2b484ab0aca42944cc83c7150e14b452f912114620b8c50e8365284e12342f08b34878f42941e3856d224227ec518d00722b61c84395910893f715b453184ab14462a3c532836505c61234a138b3b0bc31d9c1e492ed2b3648547f492cb1fae1c5c010931f29ea4ac47b143c7a14a27ec44b887b113a21e4255900722b605440aa87210e560bc45478b41220a00ac28385e1078d27ee44b8879103221ec44e84ab214a288c5478a6516820d942f082e30e9a2cec90683149333197c4cc43538ad22b641a9852d13810d4e32289fb13ce225c43d889d05d6476c0758a23151e2d043028b3b20f63fa40b4835293f726644f3c56d13831c9c8904999912e21e44308af7151e28045a046458ad2156419089991382191452c857f13ce12ac4fd86f389561adc53786f3146519164e08a2b0afe279c255864513f72a1c4fd8a310ea60b8c35f8d768c8b12ac35b8a3314de1d4c1718d670c8927064d189c093c71cec58849e186ce434a4e0ca2b138215fc39d84ab112e27845888a8693c3225c7f288e30d6e191614c8f830c8927064f089e3144e28e24ccc9990b1227024d1c9a318dd29663b0900722b62e0c0a887190e560b2c16691050f060ca470849998ad22b644e08565214a0c842558a2b133215b444b887914ca29643af90190d960d5c57b8a8f05c6218440c8759023a44ec8104a5994ca2a3c39d856d112e21e42559229167528ae803915b170605440aa87190e421cac17882cb059a00ac3c1832928a23e042038392933315a41908565214a26644e0d12113470ca41938a36933315b4296941715b212ac1fd889710f23f9451189c11332268c1b28a2a9383225c43d889b10f212ac5328a8f10c227043d58af716621d6489f49c190c227043ac8db1227e273a4ccc89710f6200c7f2887907f612ac4cc89a38e762cec9148b03046e268a4ccca2b14b2545c4cc4b198dfe21e258ac6b90e15271e4e3895496230b8c8e14b038bae1af433b49f78afe364a385c23f24021c2c87f49ef93ee04144f74acb85c6359a562c4a91b612aa608e8dd28bbf177c2be8af2952f443469b4a9586d22a92549c6370ebe1e0a53cd5ab1a6d29c61bb8f52838b1b4c0e24001800229e2534c0011dcd1ba600086e894b700047674a5580023972529c0011dd129360008e8880db00040364a4b80024ca221fc001087d055e0008156949300045814a3580023432348c0010d2127fe000945488cf000423349f380022a4a4ecc00127f927560008e5493a300047f8408d800202324d9c001163d269600094ae933b00047a7498b8002503a138c00104e125fe0008e6c92fb000497b496f800227624b6c0011ed925ae000914092d3000485c4967800225b2215c00108552596000897e92b300048a446038002180a49dc001272924e60009086925f0004802492b800255c2494c00127fd249600091fa922f0004a2549078002502246dc00118ed0a9600082a491a7000492b48a780024e3a185c00106150c36000830c90ab00049e847e980024a4a3f1c001251d024e000809281eb000407a47b580023f523ccc0011f511a5600086948e5b0004396476f8d6e22fc8114729863a0c7c82a4727863a0c7c51b471d847e437238ac9b315291bd635b86bb16651bce3a982e30d9b359c7c1468d8d021a24379468b8bda2cf2341c5c50cbd19ee20494f68bbf177c58546698afe3b8a0ddc6a9049206ea32fcaf70afa2c322fccff324f117bea2982491c4d178e1b4928711c2237c44e88730bc64bb458245e38c3a423c9f18a0d23b628fa2f0c5d70c0a2f9c51191db14c9177e5588af31516465450f45dd94f62b7c5828a0d2382) (q (ReplayFast.packedGroup 6 0x4e40908025245e3aac197925f1aea03ac0988e7905f628941b493ad145d04c6075822b266e1cf419540f984f2513c8d085f281d306f471d8085835a03e4a018dc9031a3aec22d8eb10eea200409880851d724efc0f081b3199a1f9c20c95d4810b06b407c8bd7010a05ac666408581f237240d68bd72806063475d81691aea3abc75485470fd2116c75887751002062c0c08041026230fc61d80e91d7a1bec13890810f821f0c2cc87cb0fb6042c17b82fb1cf208ac0428f0d03de09642b58411173502162ac852d08f21b5c36d809f010a21ec47091e303820dbc58640e981f237240d68bd72806063475d81691aea03a4754845b1d620a9c75a92d70fd60bdc17d8e7924b200a4a0e42a7829216dc3c0942e84e3087410c8e7926b63a420f0c0f91b92063475d81ad28063abc5eb8c4101a24e349b5816b02ce118c15482a71d7235d474881e1042a39e41389491085652620f0c0f91b9206b45eb94031882059c6ba816b1d72063475d80d108c64dac9c687e908b63ac43ba8801008204c49e684c92952104475a83ed075e07847ed47e9805e00b46ba816719991dd61e88dc281f303e475d8187220e381a07cd1050eea3ad40988027003e03c407c8e07030606146988eab100211a422d8eb10b5a1fa40928c4100ee01bc05c82a7105e4b5a3f4ceb501e2009c62084d509fa16243f4920725ae2c7423f873d29891dd64bc87749003033422d8eb08eeb04f475d81872022381a098c12d0262372492f8d748e4b25ac352942a8ca74dac2288917248d12d61198f8088ab4fb471b93ed1a2d0e8e6628d88839b0e8c7ff824911520734538440199ca330c2d18cde87473ffc05686af09660924924900112fa12d40aa802b0746111c538872b08aa100225acfff06ee3d42259c2f302a243e2251c5b70531128628e8761096a200438b93cb09661bec25084a3129d139e0a88c8e8967139c28e84b5045e1d84400871727960ca414c90550965139e1be9367096b162432884b50ca606dc28e924a896b14742c4885885a72ebc16990170ca640740558f9685a7405c323856905a512ce1be85d2864713a427384b3096a12c427287250a42367c28e84d508d61a4c1ff882f20fe15ac7928eb91e2a3c1c6f78de11dea033c6a48033107a20d47ca87750426016c0958d8d0646521a3bac5230a4238e43ba8c6b19c5278e00481c91f6a547a4f0c51d0b1617324e0c573138125464a892009383156c8d149a3823a0f1a31dc7590c7526662be94d8931f1fa483e49518ab655624a6d0970b1a008c46cc2990b99234655089c5069e28fa43ec2990b95216602490a28edf122435384032606263c4f988590b1e3ef2366c357235d180e3b08602831f063c36646d183f20adc368411582f605e49b5925f02291c1611d82e5069e4af2379c747243e1b9e9198fec8c5f08fc3aa81fd141517be42f84e28bc70df493c45df84964dea28dc51b0a3e3e4a2eec3f50d0e40ea2e8d3b70df5155e54b89f88a1306344e144bd9de239340c68dd887971b141e54475a2be45ea230c4610aae11d2212ca7b16160414550429982320a64248858d22410a662128299097a117c5a08a8f0aca2c3408c85590e5244842e8858915ed12f619084258532159458684ab151e15a456c90a50232299439d82e30a122d0422f86e714460d94a138b3b097a21e421244bd8e9a0b8c255881910c22d5418a8a01166207e425e8af68a130a6454785690aca046458684ab15b242942848425884a225a284c73b10f621e444d922916761b0431e875f0c5242ac4ef87ab16610d4e0fc906916090a6608c85650ad2156414c835314f629bc54584ab0e8e57644f686e72b2229aa1a9c5590ad2159408c829906a6142421285dd0dce1ca489085df15aa17442c48ab88bbf177c50f85d10b12281a2efc7530d7e27822eec4ab0ea617bca1895968a1315642b4856502320a641a98e7116161b9c3948a0d22421afc28488df10c248fc46c43538bba29ec5378a8b0afe1d1c44b95d910fe27b481f86e706a629aa2eec7530bba12ac2ef86e7084a178c51989fd05c6359c90545e38ea6178caec89e48bc7225c25589e28bbb1d4c55f8e71147e2c2c1b486e705c6283435f850911c2237c44d8819078e09f418a95ad160a07e4a6086170c6a1772284c4251f050a6619081190aca15a414c8a7b14de15fc44b887f207e0d4c53586e7092214244f68bd515090d4e51495db294e268214cc1190ad215643a983530956177c37384910a1240e484e856d0bc628cc56582988bc71d4c1b490d28bbf12ac2f784ab0bbe178a2f7c87d1521178e43e8a2c8bbf12ac39d82e30afe470c44b43538ea604642b28569157e28fc2ef86e70922142481c909d0ada42dc14c8b0106a623841cd92271389177e55094cd06d22d8c85b8b00884b15b421245d19402217c43b92e90296472c8dc83771b1516e624885892241081e25a82070535142631e875f0df60ddc1bf82db05ba0ca48448d7d0e321a347a9435395ca05ac2f7425793de288208cc11904ae425c2b28a7b06a62a8408290cb16150d4e53d95ad06de463457d9047141a46442848b0484af04642b4825715a62a1c1a9909715e10d4e2be889710f2218450090cb1679095e84b85650ad2156425590cb04ae29bc56a8ab9020a28042be8a9110be546c91142578b32) (ReplayFast.packedGroup 6 0xa4614885cb06ca244a2e5c29106ae431c03180650d9a19741b2803ba18e012c023891500762442148c35705220a4c47e83e3a6861b3c2c985950b1a1e9428f88f311e223d43ae88ef110623fa149c3e312e224aa148d0c7009a012c023804900c6019414885cb0ed6197414988f7000e06846e9429380c6431c03285cb0ed6197414882928b970a441ab85cb235e23fa2e5c35f06ae46bc48f429385260d7c48e429386ae0d7c14943f98b1a4d0a149d0c70096011c4768aab0077187401d429186ae013402392fe851f172c0238007009a012c024960f07c62414147829103423702147c047009a583c20489530f120f8c48283f9203a24cc36293430ada001c0258c5f1d320a4c147946d11d21a8c33b8fe50a71137611b84dc8b97011c02686c506ee2f3229cc933112e254a28fc04d008e2c8a280c019002e207a27cc04d00921c846ad44f5917e1d1c37344e9974e14ca26fc63f0a1e2502235cfe90b2d115652488a2864710242a781652bf9089e3b184de827b05eca49817e80231d9c3658fe9242a547411383f50022147c22a8a3700f6420c23580d5260900461919529027a4854a1786cb242a3fa411383232a5204f43bd84e900223ab404744e988d61a3c49d4323a42a0fd47f482270ece1b2ca8e8149285e01ec31e84e90646122c008940d1a6d0c8e191846c88ab48541fa8fe9044e1d9c365951d0a3a439c28f9213146e01ec235846d226619fc05a8c3125621c5c2ff4417846e27221eac0eb209e1cb21e7c6af048e1a52111c0ad04450ed61e4914c87671ceca7443a9a4be05f21d3c2e90ea63d321cec57110f623845ae853885071e341b88947048a0b144b2927b04f509ce08c85ca84e32c3432f889684cb053c8178829141d08ae36982b0842b45448ef41e19bae065469f41dd9dba39320edce4d297638520e1c829205d063e7f49215176e452a050c73b09561d4c171818e811f263c27a9198810f1e3c3b740578ba6173c3cc93b6800f34d402b8d25000e058c024805986f23172003c007124e32cc02b8d25000e05bc6a980591a8a106c0b08d15010e012c69582f706122484694405980ae349400381611a2a021c659804b1a560074032805905ee0c2469483a704ca10440504059924e001e65980571a4a012c69580491a02006c0318ceb025601646948007011e07bc6fc825903b6070a047c0491a02012c6958ceb00b234a402b8d2500360074031806505ee042c3ed87cd011e07c41d482590822028c0edc0c701c5023e67580491a020bdc08587db009634ac02c8d290256015c692804d1a8e13e42fa8d5904320f548ce80e2800f32cc02b8d25000e0bdc047826301c70df40424007809234040258d2b00b234a40038df8811f35140248d011966042c3ea87db10761f3422a932f009a351c1c183cf009234040258d2b00c217241d983b504e2356202cc26520ad001e6a280491a02015c692801b00c601942f280071a5207bc26684cb1aa6353c14187811ed1015e0268d47009634ac0248d010036018c0d6812d00ae023c69481ef1bf209642f281db19664cd44938ceb02fe070c6a2838303ba086402c8d59082e038c6a541dd809a351c6a283cf04b20124680812d00c2019427c8b9b082e132c6a58d4f0456170c7b48532838701346a3804b1a5613e42fa8d5904320f545cd84110385076e02b808f1a52018c00d81ef015a17cc02481ad038635146fe84cd02d6354a0e1c01d00ca0e9a047c05700923404096804d1a8e012c695806100c600c410a808f1a8a070c4938ceb20ae078412c87db18da2c3c6a541c3809634ac02b80491a0232cc13290570be5023e0258d2b042a00c40248d01025a01346a384f9079e023c659933504ca2e6c3de905708363e546758d5326ca05a468a408f811e33ac02b8926811f012c695821500620124680812d009a351c030805f00c6019482b81e104b21f6c3e98b0f0386352a02bc04b1a560124680806100be018c032808f19d6015c99a80cb1b5202140ee8d2920ae096463681db0fa5070e21b81c283bb018400b806304e64c9c63681db886e35140e1c4cd1aa5015e17b80491a02023c675810b0fb620dc3e687d7005e04b40d6804d1a8e012c695806100be0074031806509f2015c6ac81c31a520c140ed87bd24b235141c181dd0bca471c1ce822b0822352c3e98417196507760258d2b042e021400d806303e248c412c8cb301c611520edc04d1a8e00741e7863283870bdc0248d01011e33ac08587db0fe200bc096804d1a8e012c695806100c613e410a81c303b6077458787c3196617946a583cf282a3512047c2f700923404096804d1a8e012c695801d00ca0c2469486db011e32cc13281db0a021fbc1e787cb1a8a4f1c051408f809206b404746db835a4cd40b386d7809237f2319d2591a8917ce4938cea84e3135426d8d4f0f024d1a071c213042e02141f980e30c6508ae26584cd1a9e354c0a487810b8650ba0f0c2fb0215001e13282fb000d03ee362880681d34cac0ba4085810a38ec07d8dc901d2381c0cb83791d5503a60428e3b036a03a40f08eb504560584a5483ed0a6606e407d8dc904e234c40d08f8c84e3011c4a741e1810a38ec0b08d7503c208ae0429210836704d4abe40fb827240447038ea906f204e4620812101f60d1c0d989671a0907862648eb88367)))) (q (q (ReplayFast.packedGroup 6 0x128e2dd84a2900322d443c886123251fc634d847917210b1e36982c6848f091ca5b440ba4be05d2125c24b08161a523f7d4d502f503d607a88d302e91fae7d3879a8fd318a41f9946c8faf041454347d581ea044a3e9c0d713491f3690a8ab88f8707941bd47b5a642530a3d2c1bf0df6174c16e82db05391e760de87268dcf362c37391608ef7123c02f458b8b16462a3bac58900230f2400843d581ea54e2003c00707a909ce00382728947001c251476f800e21f2394c00711b1073600381cc8e4f001c4a645df800e177a38bc0070e4d146e003851a8233001c08c4299800e0a62307c0070c1d1bf600387288377001c0dd4649800e1922320c0070c811b9e00392f084ef001c13b46e1800e26da36dc0071355135e00384d68daf001ca4e46cd800e36ea365c0071c851a3e0038b80864b001c1924677800e50fa03fc00700fd127e003849e8cbf001ca3b4659800e535a32bc00729f518ce003897e836f001c0db45ff800e28da0dfc007037d17de0038f6e8beb001c84a45f3800e51422e5c0071fcd16d60038ef680cf001c0334201800e08022d7c0072111056e003815a8aa3001c37e4539800e17da28fc007127114160038aba8a03001c7f044f9800e41ea0f3c00703cd0946003825089d3001c83c44df800e3d7a24bc007092d11ae0038550889f001c82a4427800e414a034c00700d11016003904287f3001c79e43e3800e3f8a1bdc007203d0cf600390148677001c7f74305800e3efa17ac0071f610a760038f968527001c65640df800e037a148c0071e71057e0038f9280f7001c7c74065800e1012031c0070cad01860038fa48057001c015405f800e01ea025c007129d00ee6f58db90b5a379a00eccb11c99006e0d08da08033063468c40178d861a52003c03b000e005c2488980802f006c00c8751002e1adc3ca88df1032017c00e89532056248c00d836300321d4448c811d00930ba418b40478d6e0a7200ec0190036018400e8047123a0cec489404780be005c00381bd0036011c024836d00962a54489406180c6006400d80610a09018e003803b07f6121c49940618296001c0de829280bf006c48286bf002e00643a8836b0f3a237402f892310422384003803b0922260424389330d3606f43c9804700921c2c4a9858506ea2a9202fc877000e00ec243801725a214e2025c03b0096011c1b6824f08b20ad200ec03b0922001a00bc01b0afe006c2c0856d000e06f400b8047009224d42b2801d17a5001e4b0801b003215d4003829112f6409c46f886107b62462026c6992c51006600b8944800f005c4a2801b0032005c3a8856d22aa137c030803b268e11dc0238049000e37ac0c481a11ec216d200cc01722aa137c030803b268e006c2bc8f2e802f0184026804900ca005c281801909d200644b0804d0092005c281850d003600ec23b89530ae2017c148897b1c3e37b202fc019009a012400b90cd0a0500660248017008e06f469b4017802e06f44b08019035a15b401d847700be238c3db85b30b1e4074a79405f92c2006ca2089188033005c0de801b009600ec7f4856d17ca238c3db81ad08ee00642d989608033005c01d806500be06f425295c31c3d005e032858900c20cf429983050b1200ec02f8459089e0bd414980172b8600640af87b50f22011c024806309f2456c16f837f06821a5421a8e1f21dd0cf62c4801b05260bd401d95c300963fa40a5856d08ee013402487611c3e2f9446e88e310ee1edc19e8507094e14ec4a9433d8ada14342d78960860b00ec24482f58b120a4c2c794f3291e011c02490ee8527011c36b42918d96013402591e0851f0764693401d8076121c2ac894512663d742af89528037006c4c981bd009a006400b8047009216347288c8506de057c56b401b932600ec00d8489009a011c642856b051d006e0268047190a425c367828f218e1e3401d806100be006400e806300ca1294213842f086a12ec34a829300364eac148401b8f1a006400d875d22f61cf43d2833d0bfe0c1417a429380ca018c32c8291a1d20134025896112f625142878f10851f01340239097190a0a444b08981128a008c5e8828e852301340238c85212e00ec23b8489008e001c024893312c225144a994f3116a15bc6f78ffb031240b2147c04d00923b8201dc28f130200ec025804700920a4c370837b07c634dc71a8dfd0a8e11ac148890487c700ec14986e1008e01240b2805886f71b84023804d009601241f1816518ba0dec78243e3808e012469b92791bfa0db428042938076264c0238049037a37f469b92790032005c149836d0b0a057a149c049008e0a3c0de8d37009638d46fe814b008e001c02f8063120a16142c4828b12a62514042850505be0fec922893280770a3c026804708da0a4c1fc803b00c2017c02580470092018c03286cf0b26165428f944d18ba53b41bb8371010a172c23c8ab9121a0f8c47745cb8096011c0248937121e23d41f1c11d27cd0a4e01d806100be01240318065123a4d0c2c98595129624fca2692b912250a464bd81fd123100ee1fc836f0526172c1f185cb06de00ec863895b26861b3c2c985950f4a252428f893d0eba24b4441897680770dbc01d8291009646c22e5c36f052600ec14890c7009625d48d888fc80770dbc48990c700c6019414988eb0d9e1e943ae865d0075) (ReplayFast.packedGroup 6 0x60470543e181e2373471f83d9831a3b5a1ccc855250102fe06680bf1d990ce67de8f45249a4c8c6bd4303826a0334903847e830f180474a40f1867238fc0788ed7030e441c70540bf8196031405f8ea919a234d424383028717115c765438782ca0e1a19cc0f10f520de476b8e0b033e3b1209cc45b1d9903c619c837901e23b1207ec96701d61c6438880fd044a44145e38455004a4f02078c0f11a6a04e40cd8e0a855f0df475441398f520ce2078c339245e0ce43d480d318a2259c38c813909de13ec7688ecb06fa0de402280851d8a0d1c078816f02e235fc65a813308b64eb4766957b0be63b6437d80c30dba0a1415740f1867213bc7688c5112ce1c4409c80fd1daa13246bf80f106190ce619c92f2870f132476a4339870e31444b3833924be35fc2778ed109f63b2c1e980451c7e04d426a829309923b54abd843d0b1203ac986915510de1df439e8ed90e121fd473f43878672497c27790b5220a55ec0138ac68673497c8838174862704642e64303a48e3144137c26f04ea229a17ec45b1dad0be60b58ed485cf119476542a19daa04ac02081d50b7e037c04281630436334413c88ad018e2e6c2b089ca8527033405f8ecd0503116c69a427182920c94298426b8daa461a114c229052509a61f885c92591097621983eb01ba03ec392880684a74f6429541c98392182211cc6d5023107ee1f8925283af0a84a0d419d825600bc02083d325bd042692f816d1569040e67080e781ce06740cc8cf281cf341c0d18d96819303241b48365142503264f4836b14fd027e201878f22ee51742ef8690813b1ad496a4083997632cc0c48cc280b70a7408c82f4805b1794016805b0d4e020c24d856907fe532c9578b7b2c1e404c9b54083805a016c35386c50912020c05682d72aa21e9c37b4083805a016c29a85e5013a020c590409d87fe1a9c4978feb0b2e02743c8890704aa094c19e84890d4e2dec1e184fb203645bc015817302d6040a04ec7910d4e0ffc4f9408394ca0274559405b8106016c01681cd1565020e4ef8083013e473c59f409f94ca277c35080830bca294459f8a230d72027c59080c91676481495592088193175459f8789019222c454782e32236185c90a8af70ade143c1b940c989561e240648a8e813f277c04f8083144608dc59f805b156629940ec86a109561794528802d0f12039c547809b26ee09a459d80c90ff5039e2b481bd02f605fc0a888988107016c559879114ca12ac2f28a51005a17543c48925013e2cfc4ef8a8f05c6020c59d920920ee526a041c791124a277c25585d50f12032443c80830c2e44c444692f915ee47ac590855b0ae6459c8f140838da612ac2ea8789242a547c57b83b10eb250dc42f8083164215bc7be40c9907236c4898953f15ed027e5328b3f168212ac2ea87890c46231c54740838ad20db40de837f05960b34194849705e9016e5328b3f00b600b419685e514a2196c4ef82e5082208eca3e8082813b1c144ef40838476076434c82e5111a1fe440690a12262099c18189910c4a189c084809e80b700b4583814f0956299451182e52402209c9228fe523e22c82016c05b14ca12ac56c802d0c2e1e2429a8b3b151e485457b8db110f209c202dc4ab15b2157c532802d00b6020c12483fb0f12186483b809d29461aa459f409d8e7217543e382e3151d020e5598ad901ce214c421802d03f617a453281d70bce00c4172805b04b21ce41fd84ab0abe290c269853f099e107406482fb07c226443de8f9526c60274041943283f7039c446917115b1039e56c8ffb2a95027e11d834f05ca076435087390f821f2c04f82fd04d5027e04f834f01020ff419c405b94ca2b6402d89df03b21a7c0738b2080b7277c56c81bd14ca07642af87ab1aae22540a5884710b60f62016c02d15b101462be8398805b2a742be855f14ca1ce41fd805108ee00b436a84ab0f92143454e856d00b620f431f405b8f1212ac6b68a9d0abe1f2439c83fb00a2032423c83dd1f3e22347fd94dd112a216c269853f0736041c040888b0baa1464438886910d6214441d8f95013a067c0cc805b04721f1417182e703f60ee41c3891b0f5907ee7cf888d0d3207ea11cc707098507ee35a93fb04b6542a02dc83b102a1a6412e828105f24fec3ad83b906260e1c02187ad03f6016a027c5890eea4bb2016cad90956299439c83fb0abe35b454e8f9f0f92014444a83dd0b42216c29f802d106621bc2be930c805b29947cf889510b635b42af84ab0e7214fc54e87c907f601442d083dd019200b402789911095013e5328f9f1ada22347fd94dd0abe12ac54e87c907f61ce402885a107ba032402793630fa22104240404f8f12175425583fb07361a7c6b68a9d14ca1ce42af80511f3e223444a87c907ba168442d8ffb29ba0204269810703ae084c2b680c9005a179412c81f70902212402787bb0d660e2ca8a8858809f084c12c81f7009e08e43d6951507020eb442cc1bd1c4920ce0648833090120f60de82728a7f12ac2af839b09a604cc2674339895608ec1728bef06722094413889b1fca3d54266853e8e2b45542b985770e2902862bf80a0906f0ae4697483584aa05541a4482fabb60d8c9b4481f955a50e4865859315462a843c48aad0a722a9c3ae897306ee29ac84b909315322a4425788b510f236c42ddc3211459)) (q (ReplayFast.packedGroup 6 0xb5c46040cd8f123a8a031c0d51339007e39590c280070b6c16e837d019a000c14e829905e9000e16e804b0ca20334346868706520ddc001931f1ea60d2438c87210e5603fc347909902aa00aa001c0cd05ba012c194837700060b3c16b837d00c606640ce9491015e491c00f812315690676328868d0e46241a031c04b0ca21a34343832906421c8c0898855004e009400f80f31af2241c03f856b075a018c1fb8465039206720ccc2dd00961944066868d0652000c39182cf06fa241c0188175243a155a066c2dd091e012a001c72305b60b5c16e837d09420c843b086db00960ca4328868f27d2000c37786eb093e0f944ec8f7917963ecc018d18502e9000e3b082dd05b61b6c194868f0e320b3c02583c1000619449f4837721560b5c1908ccf094213541be868d1ea606640188a6d03ba42d432d8187065e0d9c4fa40318ed627c44d88ebf1c7a3b0473d8e931d8604d40668031043a010ca9641c9842a07720cec9f1136234cc71e81831c11066688383bd0a0d0656598802d1619061e4d08a6b069e28a20c0ca6b06be27b2032c6af00ca33e48ac41398f5204e20abc36b06ca2a3209cc34705e6460a08fc75920b503c6056827921f613441f58304817f11743e9405781e2373402b81991c7e0a4c1ec4057823e34d405f8ed101e2373402b8d7f0eda06541c38e0a823f047c05f8ed102723b5c2d08ecd02ae0f4c1c54157817e3b4408f81391dae168476680d70b363b542d18e3f01e213646e680571afe04ac01780412af610bc9288157276a0e043d993c51d95055e1f58228827302fc7688139023e02fc2328ecb08b63b3485a85a702ca034c05f8ed101e2373426d80571afe04ac01780411c1605c46688157033a01e41f781811db202e401081c90f6620ec1048187077106760ab811f017e3b4402b8d7f01e23734114802f010206741c083b68453084c0a2c14500bd067601794212791060614280f11b9a015c6bf812b005e01041f78ed901860aba0abc0bf00ae55ea08fc0bf1da2047c76580571afe132476a80f11b9a066471f81811c161db40c58ec516ae02140ab819d053218fa0ccc0bf1da2015c6bf84c904a63b5208fc0bf1da2015c6bf811f09923b54abd93b5082210bc76683dd0452213405f8ed101e2373402b8d7f005e0664a10422980ae02fcabd8ed11afe132476a93b5085e3b342088e3f0ad20c0a0e4c21f055d06661be8085042e087c10d8e951db2072473f411f817e3b440788dcd09b63b2c26a80572af6144408f83391639047e05f8ed101e2373426d8ecb00ae35fcabd84c92c4e4ed205fc0d9023e38fc05f859901e2373402b8d7f025600bc020876d0302062c7058ec516ae02140ab9081023e38fc0788dcd05023b340c68ed70eda0f441734157842e086c74a935b1cfd047e0de80d881bf4dac0ba40d983323b340788dcd01b238fc3b681810316382c76280df023e3dfc0ab80f11b9a38fc0c68ed703163b140c08e0b212e3144566895882af03445ab93ae823f03c46e68e3f03163b143b681811c162d5c042818d1dae033402b8d7f025600bc886846505523b2c74a83d1042e2c3c3f387db02160bdc5cb811f0b560be208fc285010a03c46e680571afe04ac017804118a2030c8798ed904b222b4116815703ed037e0788dcd01b238fc0c58ec50eda06047058b57010a063476b81991d9a015c6bf812b005e01048bc9155221a16ac1428ed501860a9c76c40d9828e015c6bf82531daa133476483ed0a6603641f680f12ac6034c02540d980ae35fc1298ed5099a3b241f692c909aa051c29981991d9a03c46e680d9023e037c3ee40d983323b342758ecb07a2015c6bf82531daa133476483ed028e14cc0788dcd01b208a41508e7e84530fb40788dcd00ae35fc095802f008208a404283791d8a0d9406187811db1036602b817d01b2012a129c0f11b9a05941838e0a81bf03c46e680571afe04ac017804101be1e040428ed9019e0f7c806419984a6066470542538502059414083831d9209a417e843101e237341c68d350342094a1c6c0f11b9a314422d931708ba3b5c4b781a51d890e0e14080571afe05942668ed485fb07fc76a42819c7e03c46e6876d031a0bf2134c28104d2116c078876c85033b5c0788dcd04d2063471f419981e237340cc819505023b5a183c19704a70de4762405780ae058470580f11b9a065c762837900ad04e61ee813880af38fc02b8e0b01e206046e6405780ae3b441f080f11b9a38fc096804101e605a476a816719a203140c5876d1d8a116c5ab8ecd010a0f7420c92811cfe22b49d240579c7e03c46e683fd00ae3b241f082530b6e31440b380f3111e04f41c683e101e603c4276858311b6527c3b640579c7e03c46e6847f07c2094c2de8ecd0b6e3b5420a83d71c7e02fc0788dcd025a01046288cd102f604f407980eb03161db47628b57010a0c1c02b92811db222b410f8b9a84a703c46e68e3f083a10cc8aa814307c203c46e68e3f025a01046288ed504a63b34066848109ca14ac8b483cd07ce0fd47648ecb1db200cc1c18415073239fc10e911d23891206219915518a221543bc830c84a710cc8aa814307c231441f8852b04a61202219c14307c238fc62884331daa16ac76683f10a56094c299848189ca2154186447f82ce0ff2219ce3f01e2373420ec16907fb) (q (ReplayFast.packedGroup 6 0xfc4025401983460062279c1bd060d13c60de817887eb1b5c16b8fda87bb0fd40a4805e83c32ab41748a8683a733dc5f886dd03a607846898197281507860d0819b1b45074e5f88cf70dba07841ee4021804200940e944d78d7a1d5ca33440f85221ffc26b834d081a103c276c2f3005513ae3c787d4853f087c318428d977e0a34230925f02ea05e49b5938d23aa0dfc923829f0fc510e69848de9023a29ba1e4c50f023a10e2082ca61145a041451442079fe6493cafe404f809e3fa41e48589040d139659b93f71555137626e8b210aee2bda26ec5790e01136e0b781610aa913660aa90f889a7047454744d18d461372267c5771e3912ee7758ef10b46393225cc4a90e6e099224bc5b11fd112060a584e8866b0b941b1833488ff0d3c1728823102222ba0cfc69b033d02763a4809c86730ce4ac58ddb1e05027630e809c88eb1d442548432846308c414c444383ca474438c9288807f00fc3064439975639f2219c73b222510c6646802a88530db448143f78e960fda20ecc7d23f10ff60de831287ef1cd41728998876f1abc056817b02fa06d41be81b901e254048d0844b07d6017c0f481eb270d0ea61db83a881630fdc0588e6887ef06940c98db8854b361c77f84cb1e410a863d493810e51091ea5886af015a125c123865e82070fec150401b89e2040c00d8d1084df2cf44d48105133d0226044822f07ee0a9413794be854b10e421480ad054a0b7a1fbc48908cd0f9e3af8612801b00343d943e586d20d8c53340c38256030a1f0c4090dd10016254800487bb384c70686dd1c09002e005804a87b31a149a5434b8a3a1ca2156c58907921dd4acd850325221dba0e5c3dd06420f4418383d907a20f740e58d8b05d60d2c19083070f22455432582ad291d0f2e09583ca87bb072c17583d10df64c140758791276e1e640368c2483970b7419081cb07a20bac36b8a7106ee1a348dc83f502d2174c1ecce5f22a9072e17580eb061e29c418f864903950f5e18f831d00bd0f4624a831d063e1dea1e5c041005e30421b0cd8105f63a1a0edc4b903b503f609d80fc842f087c10b8ea4833f0fec2ae84792a6a0e72073c0e7034a069c0cf8cec861711d41d742b18cf2451a156c6c514b509fe98f880484130aac9c682ac8027004c74140f9848a09fc33e80f8823308247da82b081df03bc08c81e307720d841248d1b25d609e43bc877f223209243c8834b0e5a234c185851d097600a499b436183c6046409e824904f24bac1b043b982b214021c6c94320e5046613c92eb049204641b0d11906f23d4a08cc0ef071a0924adb92eb04f2446408c82490696441c394836100fd046612492eb04f244641a595b71a3604641cc430b8a9215aa114c16900fd078e19080ef871a0924adb8d1b289e4bac13c879124e244647a9834b220e0de48ad83cb01de1954114815502fe0ee4a2481e306160cf4a3d910d0c8633fa1dcc159077108a613c92eb289e092468d95b7071a49c488c8f53069603bc883876904520afcaa1850284530e3413c92eb289e46841248d1b2b6e49c488c8f5306960f2c07787690e3e1c441bc879102b212cc0aa817f0772512403681e304510ee6394856a81df44648ad92b106f20ee407743cba96a050419543b98ece0ee40a492130c1618421dcc729073201fa1c6d44f06de0e321dbc7a924be05fa1ccc1590ad50e36aca916c87171a9c1f683f508850e1e6d58cb91b5e36dc9328da687072c8491a8ad88703157c21241438286057c1fa82db0b6a0b7476384f2802f1e3400b437386ee3fda19cc3392b150d9e2ac82d3837e1284194832705a6113c9db830686a7506c0bd433989924bd219bc7870ea622247c142d38652113c3d242318b6e50e428682d3067215941188b0d15b2412485b8b308463159419c85c30b6e1494293850d05a6128485b83530952154430b863d07960cdc11886bb11ae4c14619435395be2ae48248aec867316dca1c84a10aca1a0a19bcb05164a412456743078532174a181c0cf018e337217ec35d138d0be63b488da85cf020c1318084855f12bc90d42a78b86171c08c42a180a221ec43f903f0e150a4e95f954d0df50a06362809284530e4c01541239a762aaa08fc5791f05015602a8379211901563ae900f0b260152072c4b70725015684d86d5103e19dc02a909b00060c8408f88d1029e0ca43ae900f0e461bec3c0877d0b5e039446684a30ba5039672f8a6d02d6234ca4f80e4823f0ca436180030245015608f8559050214e4114907f13c246042af8ac914de175439b805484533e245068a7b0c72208c40c829315be08a41a98a9e823f1d74807811f0542165456f42a1823e0a043ae900f0ada053c1508f43104e3f9429e829307f62ae2150cf890526281a08fc2810eba403c2b68f8905421d74807856d211a0d5c7c4811f09520cdc4b1823f05d227b208fcf89141a29ec08e908d06ae08fc31c8229023e208c0fc86ff20d218ec58242a194de27f48ca8abe85271d742ca900e824737d462b812301ba0802140d0930007000c1bb908c84d301140218e9a80cb02b403242658f163542129c35b04c908b61bb85e284530d9431741238642048a110c3ff0d21018e2348062843b08844f1403d80e600f2008c01125d907260999512833b378c4fc40c18f2626e2059c0c1016506663c483728247) (ReplayFast.packedGroup 6 0x186458941478922586209fc95d24420722095c5df1a35046621a80be822f0a34a0d837e81bf497c4c280de81ef38b47118e331c62499465e40e18f562a0206cd19f243e2cf2069c6c5091e177432540cf9c8a140a061d0112702461c32540998af22332047ca99137e0d3c51c407d9556295c1a789d2807b15b41dc8ae0801306f40a3800901c20fc402f804b23650026004803d0a5101b62cb8ae1138500f6036803d028e0df40428009027e17e41bc876b064e06e402f8ec7079a0fb46c2809907ce01f4134936b1b960c0c10a81d11de62ba46c08f8b1dbe04ac300829e80fb48bc04286fb0512023c03e8d0b217e0c444f6409980be0efc8c8406d86f246bc004802306f2411c01e85f9028e0df437d82b324ea3b1c036807da45e46445438289142e2aa4501406da4d60f3493a82b301b2008c823837d010a1bec9b58dcb041647cc181821712f23b4c07b403d801204fc1be85f906f200f4823961d0e421d7493592751ca60fb49d4806c807b0024294832101b20a140a3837d010a002409f85f906f200f41558d2301a60c9c02f81c507da3614304808f17f6196c1b48186807b002491787790efe0a140a3837d010a04fc2fc86fb06f2089404c81b900be3b1c01e821d197e0fb46b8807d0712023a04cc225263e401c8ad82f3264a3ed408c8091007d023e0e88ee51de6360402080c280fb2ba468581a50a7e270c04c93310e5901b6304830e801301f4075800906fa17e41bc80d900da033c84b84c5011d033e0ad91b923221542047c37d010a1bec6318ee51de62ba404780cf07be087c07bca871bb201041be8085022e03dc1618cd481ef058c9b58c5c80db021407586fb212e01b46318ee51de62ba404780cf07be087c54388f911f6376408b90f080db03ac10a879123723eb4175879900da4c5ca0c407d8372007c19391b280f302dc2184009837200240a3801f00f20c9c299401f8db65122004d0d5050a17e40a3837d0df60de4190831d23b6021407b80d300be3b1c1f691110012085c69185fd0c122fec18782ef0e560bb430392fd003e22b403e826f25ba5322304d3f528fd17f61f6816f02da0c249ed8cd923fe22b44cd400987da32fc9d48009183e05bc13c88ad19b24f6c4cd40f7863a03ac0a3837d0bf20de415583d903723b1c8888cbf27521e6407b45f9846606e41ee45e99212116c37245e7820245522f1c3d103960df46c583791f591726381829920c10d861b080568b8f0b3405a822a8453058411445c3836a06e402f44bd8ad20eda058c0b1097916a62b5813c8b371274a5a8b9487430544a2b42738c9a0e8451d41b78bfe1d8428e858904e6447c0db44b982fe262c0ba44338cb612fc0c343258b5e276a15ec4a90ea2160421942bb8baa12e20e1c07700de0c920d4c8270fc23f9441188611ad64d142d481a8836712ac2b988d4833f070c46541578b460adc7ff8ad502ae15642028b0b0abe055e2d184b3056e3ffc0ab8a1f15162b5435c82bb057a0d940cf8b1d1cce4b442e18b411616052c3a98668833f3ffc56a869b130e260c1968479033e2c2c81481590a020dbc2b68b4100ae2dfc2cd8a4106aa06cc415419f9ffe2b5423c869b065a067c1b78f510296171c43d8845101e026c13f419f8ae611e44c38b4100ae166c520819f06aa06bc9be882c8b8f0fec89745c3837a0454251910513f1169e9758fae835304742bb81a88b47276c0abc5a30b4e055c12c85bf01c6170c0424353a6d60d4a2e1c6d51ba20354a9e8c63121649e407589668b7f0ddc04245b19c7a34cc3d18183202238220abc9eb02ae28822d7c34f1561169e2d885af143e08dc15c85a71ca22c7434e8a8b06b216fc364914f10c64eb41ed8af28b7f287c2d78a8b06b21ae415c85a71ca22c7412c869d0daa2cdc8c881fd2a2e3a3c3dc923b1a1e0df445b85331c5e1b8c2d68e968b6316bc50f85a71ca22c743b2876300462a2c59b919106b207f40808e968b5f2ac42d3805d2359169e1bb80850b470ae450f45a180ba1ec22cdc57923a515561bb8e508a7f48dc0cb8d0a868b441c952910484ff458c938827e80bb0dbc02e42df94f227e2138c5f903b50176728805c83a34bcc6ec405d8eba455402e83450a1e1c841b7915b0eca2bec39083471dd637ac0c581a11cc24c5c6a7405d80ba1d940118a870eba14fc729405d868a1d8c3ae87650e3e1c843c6836f28e6456c7a9931f068e2bec34086890d2609540ac815100563f1c13881d100ba0b7a2a8c37f262e0a2216fccd7140a3cb20e8c16b02ca0dfc117948f14aa074416f42718566394c84c8270868b1d8c3ae87650e8a1c845798a7715de0dbc8b689bf0aa228e439a82e30aaa2bc48ad8345263e281c11a8f4b19f60d9435e81fd1cde3a4c12f94648aab1d8c3b28aef14ee1d7457987450c3a1ad434e931328f24b543688a068aa31d94390836f22da26fc3b18aef14ee1d7457991db140e14fc42e8af08a7f0dbc7d683d11b160df40e5453d8e5a255c8a185fc855b02a4a63404f809e0ab229cc003274d146631f8dd481ef04fc07b8521009503de09f816f02c203dc0b693e5088a41fc696413f837204fa269c4d315ed04fe0de8529027e1e343ae83210efe0f5209fc52902da05bc09f804b06421de43bf87d50f1e4cc457085188a4f48f45904519a7b641fc79941a381ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15f41574225800639da0d2c4a104d100660d2801884130fc41c541bf837e08c20f0c0031b39072e11983dc81cb103407241ab8f1e41fa0ccc0030ba1057e29e8cc082bb15f40cc4143822e13ca09bc3cf08d504a61ed8e7d10be19c44108472822f124c246804a806f54948aa40178ea20b94ab0401180222c240948aad029e045c58d80171eca478c01b8357022e2c6c0088b091fca1e6c59f887f207e04a4556814f150e0dc444f8a1a806f04dc59e8117163600445848037275a262459f413782522ab408b8b1b00222c248d7962b167d04a601b873f150e2cfc08b8b1b00222c2401b8129026e052c2748989167904de59f811716360044584854b148d04a659f811716360044584854b12be297208bc0370b1200dc08b851d07f9045e5438037167a1d3408b8b3f0b120da41fe80370b12005c0088b090eea1bd4869812915a5045e01b858b0d15005e0088b09006e15fc84b8b3e802300dc00892a91635004600880370af2005c59f4011806e163c08b8b3f006e12c40088b33044a2ab41b1895511ba20844708845026e286c3698f5d0ab23d640a584090f1e2a1c3b98a0f08e62cf44eb86650cea24946698b29028611c433d80b5077a012a0a1cad308ee411209bc0371eb2052c09b8159155904de08b8b3f074e2a1a08bc037002f4eb4a928016806f00dc54340d3841203e2033c78b095e1072030c2bb11bd00de0338b3f006e017602e836f235900de0308aad006e1f5c59e406781a60c8403340d380ce2bc452e82e306d216043c3811d0eb212a439d91dd01a62ccc50d9091022e07e48108817103250dc46f86671185045e3af87592456185459483b11e9217ba033c36915e2160459e806714ba268c40c88df01b1019e0338b3d23b61dca033caf1167a286c2c087592416237c08e806681a70b8c2c08787023a1d6490588df103221846d88c5509c62ca49508b3280cf21842704049823a1d641ad804880c3399c865868a806f2bc48d7875d155a2a1c1ad81e1163655a4584814f03520dc47e48a1a802f2cf41b785ec80270ca4117837706fa0b34875833b05ea0a7438c872107e61e0a001c01300060df4030915500ce005c2448e5e802f019c1bb837d00c2000c01b801700260b3c16d82dd0912455435381dd1aaa405c069813b028208543c8931f120e27cc12a83c309ce00aa069cf810be6583c9b5916e80cf004c08b901680c30a7c01bc01305ba0df401b849b0ad2174ca4a8068806f005c009800306fa455429486e10ace165c3258499006d005e00982d7059e0ddc1be83732aba1a9c1ff80170f1a25cc388896714a616845b48ab48027019c001806122aa0bb40698377002601842b5858f0bed004e1bb80d3000601840098793059e0b741be835302b2057405c8afb1569034e033800300c24554009879305ae0b3c16e837706fa034ca48941b026e523c0188143042a093209bc2cf01a6506c033800300c2455416b837d026e41840a1859c826f13fc2b540d386ee0df41468067000601848aa80d30ad60bb2069c067000601848aa8013059e0ddc1be915103ba163c294406780ce123c0af406780ce0ddc1be800300c245540098793059e0b7403b83f50ad61e3c181406185b6018403382c280c30b6c16e84f3022e0524763868700c2128c612406185ae0df483082890285004e030801306ee3944167800305b60df412b81cb04de0acc195401381a601842b5801300c20b3c511401386fa0b5c830800322aa0b3c1bb878d12e60dcca0382ed1d6e14a450286f108ce004c02b40d380c20b3c0018377071204dc1b980d2826f04dc177856d0b0606aa177c00306ee501c03082cf01a728842fb89ee80c30b3c16e80d30ada0bbc1cf830f096256e405c84ff00ce01821cfc3770ada17dc1c480030a5245542b68373059e0ddc1be821509750e261be958685df034c2b6837305de1a0a1a9c56b0dc10bbe177830f85b60df428d876f05870acc22740d381a60b0c0d5c00322aa0ddca0382cf06fa0bbc0d580611eb20e64a47941b042a4e045524061861e000c8aa82ef03560ddca0382d7059e0b6c16e837d03ba192c2a382152372057474194bf00c200c2187c00322aa0bbc3c78377280e0b3c1be830388ce0c0c01884bb0bee0852181c2db0d9906ae3c78377280e48f416b837d20c20bb451a925f03550bbe001915505ba0df42b583f5091e0bb2144c2d706fa0a22176c37d05ae418472f81430513491c14442c386ee034ca0382d705b60df428d82b302be113c1e085d30aca429456c89df161a2cec1fd86a3082e225a069c2dd06fa015c36280d309220b0c251876f0bba01a2161c2d7059e0df483085d306a6050a0efd36b02f5034e001837d0a52077c370856b22aa0b5c16e8377026e034c2fb83d70cb504de1bb800306fa14a40ef86e10ad6455423e82cf291e0b0c018936b026d0b0e8aa847d0a523bf41cf41df8006455416e837d06e6164c2b58e5f091e0fd2009c37d06e600c41bb82db05ba0184009830912e61c449f0800322aa0b5c72f817b07d630e42a981de85670b5c1be81410b910a7e28d85b8851330e40bd411785b60b741ee4037859e0ddc1be811705b60b7401b822c80271b0c009426f80060b6ca24420b8416276a134c51d0b120c4a112c40502b214b4280421d88b61ac2105c5af14c107266b08d6882b7) (ReplayFast.packedGroup 6 0x46439a80cf013a00d402392d10232073407280d3017d0396311861725a212cc53d8b0105c60da4356928701ca237ca1a84d910322b7c725876703f2184c221907081a71d1c985409d82321cd401a8047039a4b44067861d013a2b3a067c0cf17820da453d409da5a22a1458283690c8900d602e8119039a2d0456c87350d3600d459d8a8f26260274a3c8a23056e07e41b680d2806b017408c8b41008e01740e68ad925a22c3454780ef0abe00d2077c05d039a12cc12487910c2e188c59886ad01ca45b41bb87c304f500d63a6805d25a22c341fd90a5096609243c893e3119221dc0778477009e2bdc25780351e92052c598928d0d5a0dea077c05d27c6233c44088450d360fec21086df0cc2026c33382b701de231c2c484af15ed011e08c805d039a011c091814107062c3456c8b2107f6220c34d847915ee055c0d38b3b151e4f8c4678845110210848fe809b056e09e42d38fe8834f01747dc88b110e64f8c547415780ba2b645908b0d11062bdc30b861d242a2cea0a0c1cd0232011c09180bf22aa073408c80470246429c263412380ba2d045858ad5163a1adc1fd855d0d3611e4891839d15e62114440880f256a582c04d8617056e055c975944f056203e49dc82a9237d011e02e81592052101428083570ab215b48aa812316822b5454586b70d3611e43a991d3008e06b415b8b8302ad048e0918ad9151e11e431f90d11ba9048e94388df10e6131c28c8a6e823301740e68a61146629940918a4502320564280856d098d046653081cd023228ca091c1cd14662984968811980ba29943a386b72bae28fa05fc1cd017e1cd451940bf839a2afc05f86b7039a033c30b861d103a2b3c35680e522da0d5c72785110f99039638c87212279035e1bb89c2819f1adc2bf90ac817f01740e68ad881332c2c2af8ad480872e349b9400b817e0de44fc800b054e1c5c2468493090e1734025814905be1fcc1b6854d0e4e05fca8291570702398a005c379008634dc19080bf06ee0de44fc832929ca1b2c1938fc108ae117422880d72b56120c2a883c100160804142836d0552347403f83cd1b7e05ac65b808500ae085c04c90f304b2098c20088cc8133031c0658cc2808702fc1bc89f922aa34dc16f845708ba02441b882a9023250b404c83eb07e2121474180cf0086357c3b4878f0a920394003409981ae015c1bb83d705ae553c04c4119a5a60fcc1de8d5f0c2a1c6c08c40438ad6357a020c0430082370205fc2cf05860f5c16782c300960de405f871b0732069c02b82f50a96115c15782df01330db41b882a9285a082c32d81410132048a1ccc3791a6d02fe7db837905860b3c02582af0576455469b8457017e440c2cf40bfa2aa0de41bb856b0f1e02fc2dc82db05261d0c1ea817507320f7c72989bd25cd07fe37081ff17a5181e56f921714f50ac68ff82792b920ac2300cd9105390c0e574829c834f0c0c05f411987e6035c08c82d6832700640c981a719dd17f659084ed8ae62c321fac4ed07ea0dd22fcce651bde062c77745f7abee29f22fad1cf13bd11b6229829c87bf12c4af492ee852305643c7856705220f7a14dc7990b2d02e601583bb08da0a6c05c44b9815a12e2122c7070ee1051e122851e81a7091406940d98daa0362061c6d5018500460a380108bc7178c0084003800600422f8c6d51ba106de36a81b6855b0ab400845ef914a00421f0c3e100210c4e36a8312837f06fc00845ed8dce00421b3c36700210b4e169801087a30f440084209841200422eed4a70021174688b801085270a4c00842818502004202ac05500210a9e36a82a68b931fa4008405b8daa016a0c7c6d5031d16e632980108b5f1b1c0084087810e00420ccc1990021168637e8010837706ec00842c9859200422cec641002107860f08010839f073c008458b9cea00422c1ca4d00211606adb80108aa73fdc00845398a7200422a8c6d526b9152e31480108a7f2b0c008453d9b660042296d3050021147e4ea80108a37531c008451593a20042281cf23002113fe33b801089db572c008449f893e0042275d3dd0021139e36a940c89c71b5498844e18daa4c02262c6d525f5130636a85f089771b5497244a58daa343a250c6d52475126e2fa80108933417c00844958daa44da248c7bf0021123eaa280108913514c00840398072004223ec6d5126111c65d2801088cf130400841ed8daa07b2227d593002110d68be80108867147c0084431ac2e0042112c2250021107656d8010882f5304008440d95f200421feca0900210fd648b801087cf50e400843df920e00421eed3a700210f3e36a880687831b5494b43bd8daa43da1dcd03500210b6616c8010874f418c008439f8f0a00421c5d06900210e26849801086e71c8c008436f8daa19721a9c63500210d0e3238010861f18f400843038dda004217ac6c500210bc6361801085df1b0400842ed8d52004216ec6a700210b6e352801085af1b5425242cf892a0042161c48f00210aee244801085671b5432a42af8922004214fc6f900210a7637d8010851334f47874113a9ca57bc089426f8a2a443a134c3c30a0d095e0de828c84ab0bc4276424d8f220d2455a8681125100c6231846502a205543c8872b05e20d0c015817f0062259421d839282830cb421940db828213aa044c0db011100fe390803e8463)) (q (ReplayFast.packedGroup 6 0x2e670d8d630996385a010c0290041028e1b6801a811b110404640838106028a057c9b100ad020e2c980832611028e0418fc3014602bc3909568815f010c02e96250f1e25b439680230eba3fcc8aa810508f21cec0898a908147010c2c9847701060c8c051875d0eca4554011864a8147010c2c9847701d6020c20495b929ce4ed43c780070e5a32346408023006e11e455c85770a1e10e2041c59305fd01ee2bc84ec80f3178c2f782db03e900c61bc801b80620df40578013003600fc0ac816502c64c7c190832704fe07bc13080a280630dfc018807b003500c600d80d301aa506c319867f003602448ad825505e61cac98f80af0106006c0ac86d3002601742328597072601e401840af8026006c01f80af06fa441c116822f0162506c22d91db289207748aa40af802600fc00d803506fe058c66a808500ae098c0ac816501474a647774013aa62006c009941b037a01ee8839278802754c4051801300f5028e00d84a3054206f4058401b8036028c25182568147006c0518c5d200e06f40ef40a38036497c278401ba3721ffc7a8805d0f22401c41a8347069209541798689014606d4b0d8139003602bc2078597191a0f0c13b825d01cd02be051837d069220d405790072c3604e400d81b50372114c25a80e4815f028c80388352c360d24349868908de0d243448693200e20d4051961b068e1cac12a8393015e06e4270808a815f10bc23740a386921a4c3448681068e0bcc395883504aa401c7a88791051a028c057817526d62ad4090934d00de0e4c21e896a815f0d24344900724be09341bf40a382f605e49b581088117000c077837e807f00fc02e81ba8113149432c813c80f70df403d82cb23b6093c3c894490532174c051808902fd01ee80382cd23b605a436b80131d0501e61278791085602ba01fc079007e1624307803fa2b60d5c05e90071fe6475c058872b007e118c05e8079200e024412a84650726171c36984a3049e1e4403d817f08563f6a03dc2f323b6521c01f807908b613ca01fc0bd049e0d5c01f8201069900fe03c8357049e1b4c15a822b085214f40a8815522b64c7c319802b00f61cac10683c5007e0e4c75384c080f340ac05e835700ba401c03c808b1fe602fa045c07906ae401c307815102aa4c7c015807b078603e4646407980ba02f41ab902b200e01e47f985970161020e0258397017101e603c80bd06ae00c43074079817a0d5c80391d700ba093c3c8808b015e05440b58f53263e00ac3958083271a10ac87180790776277403f4083817a0d5c1278082815f022c12780af297e491c038931f16d903e6369824f0f2214f4115846f044212ea018d31f200e05440aa915b0e42476c018802b067a497ca438268817b40ac1ab824f017a0df48ed805d037a401c0a8815502c6456c98f81c5005603e4390872b2642090c1298b470b2e00241344253a14e17f2121c9a106d2277a0ddc1bb151e0d9451142038dba0212100cc81156907fe684829c83c7196c02b41d3a1de487465741c980460c4a08bc1bd08120a5c2b281170b0a556a00cd41b0031045e08b81bd258d06ee1b5836913d906ce51c8513148906a6187846d08e104a60948ae7140e270453b4129829e06a44f68129142106a6257814f0ada480462d88270eb23f949fc855b0a75069e56f8a7b0baa1ce473e415b82b62c5a0cac57d029e12bc3a582e9023a0d6cb098817062d064e0a781a908e5059e0c98e5102ce0dc42d14167832649140b341939616059c0c98b1d0ae60174558814f0ab6478c43f903f06361abc1414193963a2c2c02e8ab1143e08fc0d98a8a82cf2b545858193166e059c545419395aa2c2c02e8ab10d9e064458e900b0e4e1634579922f28c22a2a0c8c6b50bae053c34d83fb08f247bc43d8845110243fcafa880f2c161b7c11f82430c424b720b3c76300ba2ac4174835b02ce287c86490d5163a2bcc12982310e26276a0b3c23f033e432458e4123837a16340914157826a04bc1c34097812e53520a0c0030539048e218872907ce046600184eb2215010e02181bd0086161c001915d093210c4178872909d6516c157858a82272ae41e48a6e8217380450f40438b26010a077c37d0bd9010e7e780ef0aa5006600c804281df03bc1f391550216044c1b8816505be192a089c78d1f6e000c38f854f0d2614b41f0848e82173fcc178956481df0bc4ab280550a51039e089817c8033064c00c8cf3032236b2072c1d30a7d006e073801a81a70b14a0d40bf95c2165c021c043154902f63d492a52305028ea98837d01070d1493c403584920cb412c84b3006a0bdc24e8fad23b60ddc882859b2562015c0428351105620b43ec880906f252d4041936b1c6a0724101810b1a01020e1248fad06f20ddc7ff859b2a3244d40f194f109460e32023c0bd0146020a01ac05d008e00d4124851f017d033e537827d159d02fe0e6907f0ad602fc8aa8579006a033c3c88249055a0bb4140851b000612cc17a8515037610cc203816302ce400c28180d303fe4e045b840d38006160a05fc0351682122405f80cf85da18ca05fc1cd0492147c5478a2306ca2994171873515b242945868195095643d40f2942715ee2cec3b3841c813b15642028382808f177401ac035008e4b440e6809d16162b54545857f0ea64b4458586b71fbd027601a804725a2) (q (ReplayFast.packedGroup 6 0x41348f480af0112018406884bf1502032487640d18ac650d453540c98ada2732030c0af15622bcc8268027029214bca1283ed015e022453a86b7276e47a429480090b9e15b43ca8a8b00c22cb2057d04d004e0524a12852f07da108c1758a7100650226011845e804f0524013852f07da5094294805300124edc66c805325e60224923936b022e00d416283811a1102267358dcf045a080a013c0090642009c0d1813c804f022419083270efe1de40298023276e342405781790a4a03246cd954329c2009c014948701a219f46458831083207bc05494c881a3457c1858d99014654c456684f081934edc0048f9108361054a6480d11a96322c52581891a1502be9db89dd03560fb44b4812481130c84193812d0046052400493b706ee16d4044813d1efe27743f283ed05c202bc16280c91dde41fc29384050d6e2b9c5228b131546175415e412d80a6166423c8f7f09c63c94065c56100a500ce9db8d091b3600247c88445006616642d5852919161de43bf832112d213343004033815654049db803300123e440a4815102f2182c29783cd010a0a24065804525e6342c0969081042e086c10f8fa31d1905e6292804a82a34edc2948f7f13ba0fc49ed8209015a008c19080ae824b377c30040af815e015c466840500d902be2f880a3015d030e66c8052810717dc4e5405b8d5e12e2028c4ab0ae2156c3f5404f80a2014c02784790b3200dc02d8b0d01062d0412988748107014c01b8ab3009e016c586859904a6064459d92150c2e18dc2f0405b80b6013c01b84b100a61664ae28f592bd6163c59d87f11682030ca52405b801200dc028805b009e166402b83210106196a090c7610e7a1e0c326804a81070c9c3b0801f0efe4f0c05482d504f216a43c784b11b8e057a028c037151e014c02784790b322bdc26e85270a1e4adc1ed404f806e2acc59080490cda19ac35a8b3b022e2c34547804f15ee053c028882908e5013e027845e809300dc59080491566016c547835b05d2045c586814f00a61a6c0278b3b0bae41dca6d94eb010608ec39d8b3113be299432781c3036d020e39b94ea809f014c08b8b0d07f6013c90a83b508ee185c598906b1ab9016e01b845e809300dc559805315ee2a3c0418049102e208422f81bd06b60c8453292b313be0c9c194805b03f208c4090405b858e17fc02d404995660124547408381062aca090c1171619040e08b868281072bdc34d8a23022e040c58640378f3a020c01b812081071e740908083212e008c029815102f209ac09286cf0b26158c2f385771bd2047454585610fe256045428227110905e60a8879d0242020c84b80230b26158c2f384ce82a35494090c79d212e048457e8a7b15be56b40a8826b024a143c0118dea82a32bf4029847900463c842878ade827315f42b98ae682431e7484b805302422b9c53b8a9905d204e41ac823f033d04e684b8121140e2a643ce8ae700a60dc4823819115dd04863ce80530d3604e45358a7d116a220c43d887f151640fc8d78b15024104e6029879d07f604e44008aa282730d6c3ac811d15c62c64028412186e227b2089c3650301014e0298ad900ba2a4453781211572044c55f8f9b2a4a2b52089c05315b20174548835b02262b040c98195047e2b547c489fc8243014c84b8ad88227014c56c879d02450426157829c81f30bb42c140ef8ad6478c0a5811481a7033401a40cf85ea14e2066c2f505b21724025405394de03340298ac1019e03bc19086b714660b8c06988c311be20641938329242e06dc55c40d3819e014c56081bd0ada045c1a58abf0af62ae2067ca6f019a1e4c56a8e63006a028c4da89fd019e21745679435092e2ae2067c7931cc6028c4fe86bf00a62b049688abf006a26d456a8a6f019a1d4c00185e3146615fc7fc88df1032268c067917f15720ff40fc8ac9082e185c069405394de03343a9879300a62b547318035014627f435f879711c2237c401889d110221cc07c8003021228cc1e889891fda2afc30b81590a7e472a084ca6f0f2e237c43988190ea61cd406793e31be20bbc30b8ab90fbe45fa07cd417136a2b542cc89fd0c0a0ae44558acf0dc602140fc847706ee0df425284a11fd214c40ee40ef81ce2b04029c32100a628ca073c1bf05a5014e2cc8053157e29bc4af80cd807e0f92029c05300060c8451980cd01cb0b6c1a185ee819b2b240018ac114de13fc14e830f159e1aec06640d3a2624c544468a911e8200fc46140cd853a185c1878acf023e238444d889d2262423c4da82c913f9014e069960301a61d8453780cd0e7a2b2430c805313fa40ac7ac858f15220f7c1ae9392819b034c3b08a6f019a1e0c30b805313fa40ac548835d1f960ec42c792ee81a70c845198ab901ca034c56740e58ebe039439e8637019a1e0a072cac128be237c1908a3314de1e1c5628ac8819b1434560832114661e1c0668acf01ca2ae42ba875128be12a446f88611f760ec4537914d1b622b22072ca330e762b0435b95eb20fe2afc2558571258a29ba066c32114661cec560874f01a62ae43b085230a4229bc17180cd157e180c5608a330e761d3c53782e3019a2afc3c784b10d6e15e4ad08f591eba163c54888d302d60cc4417939d13fa26d419d827881a71d3c2eb8ac10f0e517c25488dd286e29ba05fc3bf242a14aa05ec753106d) (ReplayFast.packedGroup 6 0x5641fc850100a60e6c02d800306420a4c018858f25e613fc67a829d26d61df43bb80db02e9016e1fc805302b214042b6803f00b6359400c803707362c848cf88e1113629147aa89ca80bb550c1d683af16f640c45d4405b80360ddc01883f900a600dc1cd81590a02028c2f2858f2b621c8438c84b302b2005409391190f0609e495f936b19e901560018388806f2c4c6b2915500322c8453e875300aa1adc01b89cb0d3a016c01f80a31fa2284447080bd057208dc4018617052a545c0fc8d7b162d016e00c8b2115462334041403780321ab45228a7d05c62c843a9805506d23f4446f8819062a485c0fc8ae71fd22c5c0fe8a1117f60b1c0f2803680ab033c8aa4043a62e0dfa019c74d004f07f48bf4019804e016c00c804300aa00cc01a84250ade135408081230a520bb43c680030ba20a0c15d82cf021615ac83f82811d663534795828b01f2073c74f405b80b600cc84b8af280b701543b58035212e158a02ad0970032010c02a805d084a009c2b980030202158c1c48053116a21e44308d6b134229ac8248705150204141e881e0804f006409180268067006402a402780aa4552011c07700ea0dba00cc05700ba009c00c909700460c84019805b1f6e1c7c191871502ce18fc797405ba12e009c9798019064200cc8aa802300b6002c325405b803247ca019d097003206f40e44019804e00cc72891af0b26059c075878d063e016c86a802312ce18fc7758deb0342062c0cb8d4f1cc2386c22d80b501c6058c0b28dfb0be6006202dd3ad0046411c18e820f1ca246bc0b380eb00ba1e344b3863f1bd63bac7508311030100ce3ce87a10f3e0dc41bb8593004e01743c6859500460c84979816722aa021431f8deb006637ec790847900a60ffc02d8f2d00c22a6c12f82631d16023466f4061884e319c0f682b280b71564a808fd880671654011802725e60c842c981670c7e1e7c22d93bb2ad5009e013805b00661e3420185670d9e164c09b405b804e425c030879300ba013c0368afd1546016c573406d815a01740de81c90aaa128c25e80971ff9018602e9097004e01b4516805d15322a843c9804f160e1cec287806102ce27d4535811310cd018602e8a990f26013c05680230f1a0184535811d05c605745d58967245e3fcc074406d8f26017402780ad00461e340368adf147e1cec0448061034e29ec58083c90e7a259a044c05d084901b62cc81390f2601740278b07029e01b451c8a0705ca2542036c59900b71e4c02e804f160e016c0b3819513da0fdc514405ba0ea1e4c02e804f160e02b43c6875d235e01843d081290e5e0de41ea805a80c346bc8728377289d00de193801f02424cda013d09700c2017404780270112082c289806d006622cc01b4089804e017404780230f26061c08e804f00c24bcc365803a804f0174013406d80ba023c0119129030d018602e81bd119a023c011922f030e047485d820b06f246ba01bc0370b32008c3b592f300c2179cac140618ed63a0c979805d030e00dc01180330f1a3c3467d806104e20dfc82380b108b6018c0eb83bd0076077472f86ab0622062c0b5843b01ed01863b5953d25e601740c380370b32008c019878d06ae0dc42df855716d244341ff87a12ad61a5428986ab137e06cca028537153100de02e88cd037a16340e4403380ba00da013c79d11990076959833308ea26fa00bd0a5147e2c3456f8aa1138a1cec2548016803311140614015802a05249db8019002a4edc0a08015003a052400483f103f614ac2de836719e1007600a81490012007401383f103f614ac2de836727221fca013c0150331007600a8118803350940a04015a76e00740a481fb002a14a400485b70aca008c8cc868301ae02c200ac149003a07ec0118009276e1de43bf80150f22292c00d83771f22342ca69818d067e05644e185b7053500560a4801d03f600249db80150aca15a42db8179009e00641bb80d5121500662e289c2802b0c84193877f0ef2052400e81fb00124edc4ee83ed004e00642b380ad0d5e00545f180f5088e4a9c1c8815e8033009c3bf8779003a00242b5878f149600cc1bb82c500c2151c00c406186ee0c8406d878f02ea118413a8545087e11a455a40338ef21dfc00e856b0f1e292c0a481fb00124edc0198061138500ce0048149003a07ec3bc877f0ad61e3c52593b71a1606347c840278efe1de40a4801d03f600249db80270ad61e3c52580331f22342c2848061a91e534a019c01d004e15aca0b805302920c9c7bf8ec703f6008c9db82b70be22b7419080571362196c23c82a30ada19ea013c9dd07da05241938f7f1d8e0c843bf8779003a07ec2ac802300124edc2b38db5004e11345f1951f0faa05d40a58057030e196c06088d11b7a427c45d88df14722a6483a905d0cc5009e2b38023085a01b40a483271d8e008c4dd85f0803b008c0138061064200cc044801d13ba4f6c05681e2806701841908027004600249db81cd01460fe409e80ab034613140bc806c803b007435b8061064e009c0a48009276e02247bf89dd02a23b1c1f683f11b6a4f6ca4b80331a8202b4a8f82b70ada025457a88e11102437c5c5401d80c20c840138009065a02244ee815107da0fc49ed8033015a0ddc00e805706ba061a044c321001205e4055813c80c3009c0a493b70a1a5094305852f07da)))) (q (q (ReplayFast.packedGroup 6 0x8cc1f1844502da0ce202fc1b9036a016c01e848508a6116c568805f1e2a354c796821307a6019470e819b06f23bba032c37d010a058c0b08ce31b1a04cc059402187fe02b4357844900420edc111848508b2328c664822104960eac2ef87ef00ca41940f580f080d300f40578405002a15b4030837d010a06b401b85e701a201a45798c37151501a63a393f30dba13d202dc03d00d2016c06580af081200dc02984791e4a09ac22d93ef03a6058c5f0405b80d200dc0298479007a016c79280dd079e09ac22d84e31e0e3cb403d90ef202232ba03dc16d09963632034c03700a611e434d803d0ada01a40d681b906fa021403d84d52b8a016c0628f25193e338c2d9845308b6125427080c7110e3c546a98f351e0e087c36c84131a92224441f828704b61fda03dc06906fa02140dc803700a611e401e8015015e10249f880cb1e4a338c7968def08b6139c24a812f1aa60f3479a821f016501a601e803700d2016c00a80af1cbe1024135845b27de2adcab5405b8ada163c02d4069806e014c23c803d1e4a01a422d8cae80d300f422d910721dd016e02980370aba035455e88bf11c2220495a8de5287500f601b805b007a339403d8f33015601a4029847908363c9c78484e10aa206e48838d3680d302ac01e807b1e66016c672806906fa058402b80851b1e098c058801501b502c601095c5253101a601b859f1a824f6c245817f00d2497c005837e815701ec01e805b2a4e02ac05889f924be05da058cf3300420df40428f3319ca4a64131805681573ccc672803700a611e420d8f271e1205ec0dc84e080f701ec01e80370ad602c405580f3085e4b9c0b7925f13f103ce32581b503720df40b789c30be64b9a058c03d00b603e40798a89016103e68bc8d550292314c5688c9081e7102c4fc40b1836a0df4a1789c2815705943259107001602c203dc03d006e159c02984791e4e09ac03d8f5902d22b4497393b5224d01ee01e80150bce3cba01ec03d02425714080403d806e00f42cf80151eba048201ec03700f6159c2bc803d01375684027403d806e00f4089405b806e016c2b98579013602ac0b5807b13f23d6497940ab80c23d74036409b80b605c40b195270241016e055805b02e2058c799952720fd016e01b80ab00a611e479380dd09c63cbc1e78f09013639a42cf805b224902ae01b80f30156192c21b859e815702b40558ca9006e072c07c8d41138611044d984c481f30524242853281e705b46c781711e66002406dc4c91e5d027e0da81b906fa05c40b2816f010a337470c8057010257fc109821f0012017c79483ef054901ae01080530ac2157c01b81bd00d60e0453d81a52b5901ae01080530ac2045c01b4021815a49c40568559004201ac032809f02fe03cc0bd409f8d5e02b40dc837d00be46841d2844a80cb06d4032406b8042009405680190ab201ac0f9837d01e20196086817e804302b42ac802106fa05ec0bf80190a99008635780ad003215648d0812b0e8201aa00cc55900ca0064a58802101e2043c0f4824680330c8401a80190702014a032c0190ab241fc0108111061203c2010c6af015a0c740bf81b503720df402f9501234233e200cc1170ab20064010846b0b1e156400c80210642036c04f8153019645dc032848b063a0512065c0cb006d027e2ac8019006e05f405680ca80330c8401b8559021e3d74204852901b603e426d9527096e027c06540178032005a081c0190205027600c809c824b00641214123803206ea090c01904a501ee00c807a823b00642fa41198032134a089c0191379042e00c8c2c807b006401e41018032137207cc019045103de00c82f8805b006401640f580320852071c0190a2d036e00c86e081af00644d7407f803201fa06ac0190705034600c845e8193006432d40c580324292061c0191321030600c8b30817b00644c640b580320dd2057c0190b2d025e00c8a8e812b00645a0408d8032288a044c01915ed020e00c8ab280ef006459d40758032277a036c0191619017600c8a6480b706b40b98ce5080216941368cdc806f0064036805d00b6429401b9155064212ac0168aa314fa291405187531e9228442bf88dd1ff1018600c806080db016c57e4061802a01fa02ec05b15fa006425580370e6e29f4174832d00b642942ea8b210fda1d4c45e882310f2094c0a795d280b729f402e8ae7003200dc036807500b608ec030832d05ee233439c85d509522dcc590407580c2272a036d15506422912030cd6500c203348aa40618032017402d80370baa2c845738a450d6e0af202ec019006e481c8aa84b109aa016c19685e50fda0184036882511362114ae1805300ba0e6c7cf91710c2e07547ae855900ea000c1bb837d05a20b543128e410db63b6c09a906d08f6031420f4075a2ae09e2036ca7d00c24554258805b006e1794036856722d651748bb80ad02962dec1f583a908e622e418282351ff901b60368019164101b600c803700a60e6c2f2915500c21d8402d832d0f1e01b430180eb148a1024ae295eb1eb2163c1fa8b1702b60f7c92a83b110d901b68aa832100b60cb40308a4500da0b147ac8f5d02a605ac9ce827880db006402d832d0fda2844ace871c80c3455453e83210032272c590805b065a00dc4668a45287a0764412889b22e2570c029405ba2aa00dc2f28aa30146) (ReplayFast.packedGroup 6 0x3619080008013002401f94308013000419080230026070446f8819001213540068a3f0c0e0b8c53d400d8012135400a80230b32143c51e8eeb00a60de42b3807e801300ec00480010642008c2bc80130d6e271400680a30036008450640098076008c0e088e11102000419086b7003a014cb0582b70012571401780248013008c2bc86b7147226fc41782b90011007601181c111ba20842bc86b707f2570c51c8a99011e007201dc013007a29ec53b95c3007500f601181c111be2064000832100261d4c01e86cb160e45dc5068a3f15be45fc0fc81fd1fd22c1201ec7530046070446f881911c2220400083270642004c0298479256a185c01d8a3f15be45fc3b0921503f22c1402681fd1602283439e82c70db61e0a01dc0230382238444086b700a6582c15b847911c61edc2bc8025005e06b401895c506f216cc03581d0805f0004194803b06fe00bc005403ba5e640447ac402f804616642c7845b25e60184a478dfc804b008c02984790af216647938ee50b1e0de49798061291e1ac2009c0130afe50c4011879b1fca0094009943100460004535895f0b7500960a78e848047000401b81bd0045004e0008031002600dc011c1a50033000400a81428027006c1bb801307f6014c7ff803f0f3621940518001004600644f683db12be291c503848113c9008e3cd88651342291c1ed895f029626fc27489968033008400d4013807e0142007c53520fe03ba004ca990146281a000c0090002028c06840018012023435c80010b32003c01a92450091003e004808d00ea04740048095001e00fc04b91f500ee00040098377092e005408c92f301c63712007c0d100130004004800f15620d8c012803b01b2008c46e8a1f10ee2084017814f0e1a1c7400c8a60807715fc0174023804a2c1c029800f0076008c04c403b8012003c55880010b2200be08b8b0a804b00240078ab10d6e276c11d80231616053c4624023822e0002007c00928621ccc94388df10e600242e0950f2202185c27292150ac5003651f882f154100260048001014600fc20280350b464a1c47088df110221840068a7b141a27148fa911b160a185c90a8103244a2b7a006c03f006a028c2d1928711be2184470889d000215fc0068053001e26544d092250c0a26fc8f589d2801f000400480a3007e00d42d18013001a014c2bf928711ba21dc46f887310c21d1c35b81bd0e66008448089ed244a281c00789e507420e3c50a85c105d603ac05186170c3a137c50c815509f1003e39984ab0afe21cc40c87470f0e0f1c19b917f27c648a408d866f0bb2176c10c800f029a1502010c2b90b7d003601f864480131adc00081bd0472143400480a3007e00d42d187331c9d0026000856900a615942ac86b7001216442124009956227dc5504007961628fc78b89c4800300ec02b8021007a00dc000837d02e205940b78085001a116c0118285016e027c23c86dd00a6159c5838379015e0df404281b9036a00dc0048025000e38842f980b8800f065c197800704c6269c06b400799ce32ec5b085f304664c7427e8c8d000e0caa012ce1519aa3bac6c0813f0c7e0c92011c03d001a116c010800102de0df40dc81b5007602d407a80091dd6360418185f31c8d0036000837d010a00840b7816502e206d401d8057007a003405a80f50012317470a8cd51dd636046319105027e259c012813106c10036010800102ca0164000837d007a0de415583d901f9000601d8021007a01040008dfd03b64bcc92f8377016a163c27d817507d24b6c07e8f048003010401d8001016a037c8954001807a008401b804108b61194006847900a6159c057802f22560ddc15494d31fd2008ca1782b32b061aac2d68bf7000100be029845b12f2497c5368175087a110496785ad030a32640008eea801b016c6458e5b1e1e1ac414281af0362011498e897925e6259c92f813b01fa3c841d184d50e3203ac22a832b1d3a0f4c0178f2904260032020c03b004200f42a38047008601042b54043816a506c0214041804205ac01e91070a8e02bc023845b08ca00ec7868091067a017ca4f80ff199205a402b8559160e01041bf8063045e1aac0f88657020a234406480a1030d01060b583770bd2010202fc71b17c6141c0a4957880830aa40208fe906ee0214583841108ca116c00086ab08761d0c15980a70c5a1e646fd94c9042e055c5f68b9a808f00f488380210a8e052c01d80371d02034452384248077008401e80470075016e72d86b11c32037c9ef4047806200dc2b381590b1e014c9798479043a37f201dc01b06ee00c4051879100ae008401e856b015e00ec946959b008e37f40ce94d308d211f415986ab0125011e94680350f2213dc4b38a6902761c64074874319f6115421e84410bf500ee010856b0822028c00d85bf06ee00c43c8832d02d60d04883803b05ce011c3e7880b06a900ee01e802102d617a40b480af0ad600dc22d910d12ca01cc038806f2a7a45e4355843b031e0dbc10782f700762abc30082170795008601e803700d2163c01080a30062006c01a85bf1fb2045488390ef08b644348bc8e5e804300f4034858f006e00842ad8424804300f402d80690b1e008402b805f00ca13bc0a4942f15a234241bb85f880cb00dc72f8f2d0c7e121424583d70415017e02d81b503720df402f81ff285e)) (q (ReplayFast.packedGroup 6 0x1e1c979943122522a2c0048733192a237c45e8873048900560028a61147250d451440138002000c1c4805305ea0c841ee8a291472293c79d8853109e0f6a006c0010026096417b8005006e003400c829102b2028c01f928d00a63f4c67d838b0072427400d88e111be226c40c80e10ea645fc00a81fd0f56285200dc0050af2047c4aa8a84803300040068037000a15e400180132862006453595db207e11fc4728a8112aa0ff4542401980020014a1880370af2000c12c82f70ea6006441188df2566482c4aa89f5155616bc10295eb077e06a41878471154e07dc2e18207053a115c147401980020014a1880030032237441092b301ca204441c80050ea61e1c55381d90a163d54553873905c60c0200cc0011032204417180050ea650c401b857904b20bdc08f89550d6614e418a81f9071601f44578b24801b004c000800304b20bdc042800d05220564018928d00ae097c1318cfb1c0638a46638183248e34a2006c037000a15e4a18800d11ba20849598ab1003629aa00ac8e111362c940ec92ba8027006400e8001000a26843a98003006e004c2bc801513a5007600080cd003300644ed8005006e268400dc63f221d0066000878f05da00d400c8001006e00142bc9151000602d4778808b0b0500660008146802b0004177830f08ce014c1fe89cf08e20afc1dc81a91536081c1cd8ddc802700044d082e3024a00dc00285790f0e175c4aa88df10ae206417a80870a72014c54189cf117a129c0138995014626b40098f3b137d004e00082f50a72273c029800512aa237441088e11136000c3c787611eb2163c149814b02a60c348b8839b1b060bec19a400d800a483c004c005243e2a2a002c001000a033c04a809700120224006807701a2038c2548733014600fc04681fd0026101496881590a02150c294928d01ee084402e8c2114e5004e00080d10146023401f80950e66002404484a9001a01dc04b80c514e6178c02e400d8002001400184350012022404a809701a200fc1e8886700b90026000800d000a0b6c0688009002601dc1a98767081a105c0f387b48027002402980d10146023401f8095012e005440d80330026017200ac08d001a01d426895a100d9002606880a3011a00fc04a8733012e4a6c062806d0956005403b8a730012017200ac001089e0012006c015000a0034000839f000614e4248849b01f6160200ac68904920004002853901a1003601a80d0800b000400280cd01a200040698004801300042f1400580020014004800c80270004006c5e301a1002619080058002001400180c1001213fc14e40098002025c02e82e300ea185c18784c300ee0324051803f237a0232002c0050112025c02e82e30216030403a80950e9a0034064803f002607e418a881b1136002489840138002017404b8095001a0324051808d05c600fc622807705de1d3403a91bf0c2e44c444d88cf0e6100360008097012a1d3402e873905c601d435085d5018602f447388930986204c40686170c56186c3fe88151eee01dc20b81f906320c5401f812301060034142878b0476396407687c51be6099c0e382c1070a02043d7400582160304009802d00da032496883f9006e0274029850f0009004e00080c1021600b4036805d00ea000c25480130f16020c0ac8c01251a383c03c4013812e1ce417185d525f22034457400d80ba020c03a80c922e5002630b861b242a01da000c00d00120054044801300ba006c0368001080a0fe400c80970ab2014c01b875905c611e4254850f227219cc38740018012020c000807500ba007441192b306b6025a00ec00900ba00540448013010612a439c85d504ca025a000c00900ba020c172878b003601b4027856700261ce400a80890d321794000945d22ee2c1c05683b7072a2dec1f5808d02960eac1af8fc900522094411924911360ecc34485eb00ee185ca8f401b801200b4009401580120054036800100260c8401640158012570c04d401380020c8400a837d06ee000400480c10026013c6da808306520c9c04b830515fe0d6c06485b0802b0024009804f0182006c006805d0e76020c1728015160e0324000948900ee175c355807504761e2c00e80890eaa0ecc033882300da45cc369814b04a100760098009009e0054583800d00ba01d4041801f006e1c14ae1806c80370024000801b0642017200dc0090026020c0278015160e01d411d878b0002030417b82e5069e4c849158077003607bc00e801f01120ecc4119037012d007e0048013009e15a400080c11b6a14742e5401d806e00240098083009e2c1c03a834f05ca08ec06086ab257a27fc036401b864e000200ac009002600041908015023a0324754401582460024009804f01823ff4282868900da12ac00480c100020c8402e80130e76020c172808d0f16025c7ad942700ed004e000800901820c8400983770035004e004809700ba0b8c051808d007e000439e8013002a01d408e823709ae2a4c03b401580021ab497584b30492537c05280a9005609cc0254013814600240008015064e007c009811d01524baa009c01500020c9c00f80bb0f02147401b85230e7a1e443b087d50062002402e873b012e0b8c051808d007e030c05e801300ee46440fe84d7237a30547158d73048208f430f8621284e06bc08384ad1ee9004e291851d017d) (q (ReplayFast.packedGroup 4 0x160008009000e001400580530aca06fc51f8a610e8e5762001c00913ca000c003800d000200242e7856d000a1afc00787870bba0e9c00889970d2e0b6c51c8a4f0ea21754450400f8012001c005805307f6045c51f400d837a001a001c0010005002600080070012000c084400b80020152004c00700020abc17b93c309e5001e000800d001204840018005006e001c1b9800b0026028c01f80310f363f941948327001e127c2ce82dd053a160c3c0864a8027001401b9431002a004c5758a2c802b0014a188aeb14d5004e01b80052862257a005c001000e00340048121000a28fc53d800b154203344e288d105fa005c1dc8b04801700040028a7b06d21d4c0518a0d2416237c40c917f03f207f41c58b04800f00340048005006e001c5858a3f04de29ea003c001000e00c4001803f014600240908005006e1e6c7f28389001d001e0028037000e002c1b189891561002e0038037001600144c48036800f000400680090242000c002803715422c2c1b180070de60bb430b85ee801b000400480370642178c006400b80160012006c005286210944c4800b948e053c55840098002000c01b82f5001257acae28f590b1e0dfc883800b053a0a7c933864a8013000401b800d0026179c29480150bc6158c00084a9000a00dc2ba85e314ea) (ReplayFast.packedGroup 1 0xd000e000400185a1060e08940cc4003800a002400180a302090016003800101cd000e0048001000e279400282af0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34688 : (runProg 6 (evenMask 217) (s34688,get4 s34688 0) p34688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h91 h92 h94 h96 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34688 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,Z5278,Z940,Z940⟩,⟨(R u117 Z1903 117),(R Z6363 u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2623,(R (R Z7306 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3756,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1127 u94 94),(R (R (R Z5497 u62 62) u91 91) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2055 u39 39),Z6657,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2741 117),Z7531,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4245 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R (R Z5826 u62 62) u126 126),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2236,(R (R Z6916 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u57 Z2918 57),Z7810,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4716 u62 62) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨(R u15 Z2420 15),(R (R Z7144 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5311,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,Z6431,Z1948,Z1948⟩,⟨Z2673,(R (R Z7397 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z253 u14 14),Z3801,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1161,(R (R Z5564 u62 62) u126 126),Z1161,Z1161⟩,⟨Z2073,(R (R Z6698 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u53 Z2760 53),(R (R Z7626 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4414 u62 62) u126 126),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R (R Z5852 u62 62) u126 126),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2276,Z6943,Z2276,Z2276⟩,⟨(R u121 Z2938 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5100 u62 62) u91 91) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1741,Z6178,Z1741,Z1741⟩,⟨Z2459,Z7185,Z2459,Z2459⟩,Z3257⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1039 53),Z5396,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1970,(R (R Z6492 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2699,Z7453,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R Z5691 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u42 Z2141 42),Z6787,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u117 Z2833 117),(R Z7736 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z4612,(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1487,(R (R Z5872 u62 62) u126 126),Z1487,Z1487⟩,⟨Z2321,(R (R Z7008 u64 64) u128 128),Z2321,Z2321⟩,(R u121 Z2981 121)⟩,⟨⟨(R u96 Z804 96),Z5164,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1799,Z6238,Z1799,Z1799⟩,⟨Z2489,(R (R Z7226 u64 64) u128 128),Z2489,Z2489⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,(R (R Z5415 u62 62) u126 126),Z1088,Z1088⟩,⟨(R u103 Z2016 103),(R (R Z6598 u64 64) u128 128),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2721 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,Z5795,Z1235,Z1235⟩,⟨Z2212,Z6878,Z2212,Z2212⟩,⟨(R Z2881 u64 64),Z7782,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4668 u62 62) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,(R (R Z6028 u64 64) u128 128),Z1568,Z1568⟩,⟨(R u42 Z2359 42),(R (R Z7052 u64 64) u128 128),(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u121 Z3028 121)⟩,⟨⟨Z890,(R Z5193 u91 91),Z890,Z890⟩,⟨(R u4 Z1838 4),Z6314,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7274,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),Z5285,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6386,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2649,(R Z7353 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z202 65),Z3762,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R Z5505 u91 91),Z1134,Z1134⟩,⟨(R u103 Z2059 103),(R (R Z6670 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2745 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4306 u62 62) u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u92 Z1328 92),(R (R Z5833 u62 62) u126 126),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2240,Z6924,Z2240,Z2240⟩,⟨(R u57 Z2926 57),(R (R Z7816 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4724 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),Z6134,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2432 103),(R (R Z7166 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5325 u62 62) u91 91) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,(R (R Z6448 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2680,(R (R Z7410 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z268 78),Z3808,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1172,Z5576,Z1172,Z1172⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6708 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2783 117),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z4488,Z546,Z546⟩,⟨(R u96 (R u92 Z1439 92) 96),(R (R Z5858 u62 62) u126 126),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R Z2289 u106 106),(R (R Z6958 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z728 15),Z5111,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1761,Z6210,Z1761,Z1761⟩,⟨Z2467,Z7190,Z2467,Z2467⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z5403,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R Z6554 u94 94),Z1974,Z1974⟩,⟨Z2704,Z7458,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,(R (R Z5696 u62 62) u126 126),Z1212,Z1212⟩,⟨(R u42 Z2149 42),Z6823,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u117 Z2843 117),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z4632,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R Z1497 u94 94),Z5966,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2328,Z7023,Z2328,Z2328⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z840 65),Z5174,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1808 103),Z6260,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2498,(R (R Z7237 u64 64) u128 128),Z2498,Z2498⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1099,(R Z5424 u91 91),Z1099,Z1099⟩,⟨(R u103 Z2023 103),Z6614,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2727 53),(R (R Z7487 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4184 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5801,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6893,Z2219,Z2219⟩,⟨Z2891,Z7789,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z685 78),Z4680,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u15 Z1572 15),Z6042,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u78 Z2389 78),(R (R Z7081 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R Z3050 u91 91)⟩,⟨⟨Z901,(R Z5215 u91 91),Z901,Z901⟩,⟨(R u68 Z1854 68),Z6326,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2576,Z7284,Z2576,Z2576⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R Z5296 u62 62) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R (R Z6400 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2662,Z7367,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,(R (R Z5530 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u103 Z2064 103),Z6678,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2750 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4352 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,Z5839,Z1358,Z1358⟩,⟨(R u42 Z2245 42),Z6929,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2930 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4731 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1703 65),Z6153,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,(R (R Z7172 u64 64) u128 128),Z2439,Z2439⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z5359,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,Z6474,Z1962,Z1962⟩,⟨Z2691,Z7415,Z2691,Z2691⟩⟩,⟨⟨Z281,Z3828,Z281,Z281⟩,⟨Z1179,(R (R Z5584 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u121 Z2121 121),Z6719,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2805 u126 126),(R (R Z7677 u64 64) u128 128),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4506 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1453,(R (R Z5862 u62 62) u126 126),Z1453,Z1453⟩,⟨Z2293,(R (R Z6981 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u57 Z2948 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z767 15),Z5131,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,⟨(R Z2477 u64 64),Z7197,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3321⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z5407,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2007 103),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2709,(R (R Z7467 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z361 68),Z3863,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),Z5702,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u42 Z2159 42),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u117 Z2847 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4643 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5982,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2344,Z7031,Z2344,Z2344⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z851 65),Z5182,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z6282,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2505 u128 128),Z7260,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3730,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,(R Z5453 u91 91),Z1108,Z1108⟩,⟨(R u103 Z2027 103),Z6630,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2732 53),Z7493,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4220,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5812 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6905,Z2223,Z2223⟩,⟨Z2904,(R (R Z7795 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z693 78),Z4690,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1588 96),Z6078,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2404,Z7087,Z2404,Z2404⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z913,Z5228,Z913,Z913⟩,⟨(R u68 Z1862 68),Z6340,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2598,Z7290,Z2598,Z2598⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R Z5305 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z6414,Z1939,Z1939⟩,⟨Z2667,(R (R Z7387 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z219 65),Z3786,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1153,(R (R Z5557 u62 62) u126 126),Z1153,Z1153⟩,⟨Z2068,(R (R Z6688 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u53 Z2754 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1365 u28 28),Z5846,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2267,Z6937,Z2267,Z2267⟩,⟨(R u121 Z2934 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z718 15),Z5087,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u42 Z1726 42),(R (R Z6166 u64 64) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2454,Z7180,Z2454,Z2454⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z5388 u62 62) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1966,Z6486,Z1966,Z1966⟩,⟨Z2695,Z7431,Z2695,Z2695⟩⟩,⟨⟨(R Z328 u79 79),Z3833,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,(R (R Z5678 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z6749,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2810 53),(R (R Z7684 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4600,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,Z5867,Z1472,Z1472⟩,⟨Z2316,Z7004,Z2316,Z2316⟩,(R u57 Z2955 57)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5157,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1790 u39 39),(R (R Z6230 u64 64) u128 128),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2482,(R (R Z7201 u64 64) u128 128),Z2482,Z2482⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3712,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,Z5411,Z1076,Z1076⟩,⟨(R u103 Z2011 103),Z6582,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2715,Z7476,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1224,(R (R Z5707 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2196,(R (R Z6862 u64 64) u128 128),Z2196,Z2196⟩,⟨Z2866,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u78 Z635 78),Z4652,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1564,Z6014,Z1564,Z1564⟩,⟨Z2348,(R (R Z7036 u64 64) u128 128),Z2348,Z2348⟩,(R u57 Z3015 57)⟩,⟨⟨Z882,Z5189,Z882,Z882⟩,⟨(R u4 Z1833 4),Z6294,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7264 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3737,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),(R Z5480 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z6646,Z2044,Z2044⟩,⟨(R u117 Z2737 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4237,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1294,Z5817,Z1294,Z1294⟩,⟨Z2230,Z6912,Z2230,Z2230⟩,⟨(R Z2909 u128 128),Z7803,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4702 u62 62) u126 126),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R Z6098 u64 64) u128 128),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u15 Z2411 15),(R Z7129 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u92 Z3088 92)⟩,⟨⟨Z917,Z5251,Z917,Z917⟩,⟨Z1871,Z6350,Z1871,Z1871⟩,⟨Z2608,Z7299,Z2608,Z2608⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z5281,Z941,Z941⟩,⟨(R u117 Z1905 117),Z6370,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2634,(R (R Z7319 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z181 1),Z3758,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1128 u94 94),(R Z5498 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2056,Z6658,Z2056,Z2056⟩,⟨(R u117 Z2742 117),Z7534,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,(R (R Z4246 u62 62) u126 126),Z436,Z436⟩,⟨Z1313,Z5828,Z1313,Z1313⟩,⟨Z2237,Z6917,Z2237,Z2237⟩,⟨(R u57 Z2920 57),(R (R Z7811 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4721 u62 62) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1663 1),Z6118,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z7149,Z2428,Z2428⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z5312 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1949,Z6434,Z1949,Z1949⟩,⟨Z2677,Z7398,Z2677,Z2677⟩⟩,⟨⟨(R Z254 u14 14),Z3803,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1163,(R (R Z5570 u62 62) u126 126),Z1163,Z1163⟩,⟨Z2076,(R (R Z6700 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u53 Z2763 53),(R (R Z7631 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4416 u62 62) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u92 Z1435 92),Z5854,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2278,Z6944,Z2278,Z2278⟩,⟨(R u121 Z2939 121),Z7837,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z5101 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1744,Z6182,Z1744,Z1744⟩,⟨Z2461,Z7186,Z2461,Z2461⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5399,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1971,(R Z6538 u94 94),Z1971,Z1971⟩,⟨Z2700,Z7455,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),Z5693,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u42 Z2143 42),(R (R Z6792 u64 64) u128 128),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u117 Z2834 117),(R Z7739 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4614 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1490,Z5954,Z1490,Z1490⟩,⟨Z2322,Z7011,Z2322,Z2322⟩,(R (R Z2998 u106 106) u126 126)⟩,⟨⟨(R u1 Z814 1),Z5165,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1802 103),Z6242,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2491,Z7229,Z2491,Z2491⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3721,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,Z5416,Z1090,Z1090⟩,⟨(R u103 Z2018 103),(R (R Z6600 u64 64) u128 128),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2724 53),Z7483,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),Z5797,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2215,(R (R Z6880 u64 64) u128 128),Z2215,Z2215⟩,⟨(R Z2883 u64 64),Z7783,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4674,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u15 Z1569 15),Z6030,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2376,(R (R Z7067 u64 64) u128 128),Z2376,Z2376⟩,(R u121 Z3036 121)⟩,⟨⟨Z895,Z5204,Z895,Z895⟩,⟨(R u68 Z1848 68),Z6316,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7277 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,Z5288,Z966,Z966⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6390,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2659,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z206 65),Z3763,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1135,Z1135⟩,⟨(R u103 Z2060 103),(R (R Z6672 u64 64) u128 128),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2747 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4308 u62 62) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u92 Z1329 92),(R (R Z5835 u62 62) u126 126),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2241,Z6926,Z2241,Z2241⟩,⟨(R u57 Z2927 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4728,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1692 65),Z6142,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z7167,Z2433,Z2433⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R Z5326 u91 91),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1957,(R Z6454 u94 94),Z1957,Z1957⟩,⟨Z2681,Z7411,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z269 78),Z3823,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1176,(R (R Z5579 u62 62) u126 126),Z1176,Z1176⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6710 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2785 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4492,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z5859,(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨(R Z2290 u106 106),(R (R Z6970 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2944 121),Z7843,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z731 15),Z5112,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),Z6213,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2469,(R Z7192 u94 94),Z2469,Z2469⟩,Z3263⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z5404,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,(R Z6558 u94 94),Z1975,Z1975⟩,⟨Z2705,Z7459,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z351 4),Z3860,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),Z5698,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2151 42),Z6826,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z599,Z4636,Z599,Z599⟩,⟨(R Z1498 u94 94),Z5970,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2334,(R (R Z7026 u64 64) u128 128),Z2334,Z2334⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z843 65),(R (R Z5176 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z6266,Z1815,Z1815⟩,⟨Z2502,(R Z7248 u94 94),Z2502,Z2502⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1101,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1101,Z1101⟩,⟨(R u103 Z2024 103),Z6622,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2728 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5802,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R (R Z6900 u64 64) u128 128),Z2220,Z2220⟩,⟨Z2895,(R (R Z7790 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z687 78),Z4684,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u15 Z1573 15),Z6050,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2395 u106 106) u126 126),Z7082,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3052⟩,⟨⟨Z903,(R Z5219 u91 91),Z903,Z903⟩,⟨(R u68 Z1857 68),Z6330,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,(R (R Z7286 u64 64) u128 128),Z2581,Z2581⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5297,Z970,Z970⟩,⟨Z1931,Z6402,Z1931,Z1931⟩,⟨Z2663,Z7368,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1148,Z5531,Z1148,Z1148⟩,⟨(R u103 Z2065 103),Z6682,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2751 117),(R Z7588 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4356 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1362 u28 28),(R (R Z5841 u62 62) u126 126),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2248,Z6930,Z2248,Z2248⟩,⟨(R u121 Z2931 121),Z7827,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4732 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1706,Z6154,Z1706,Z1706⟩,⟨(R u103 Z2441 103),Z7173,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z5361 u62 62) u126 126),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1963,Z6477,Z1963,Z1963⟩,⟨Z2692,Z7421,Z2692,Z2692⟩⟩,⟨⟨(R Z304 u39 39),Z3829,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1180,(R (R Z5586 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u121 Z2123 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z7678,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4508 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,(R (R Z5864 u62 62) u126 126),Z1469,Z1469⟩,⟨(R Z2294 u106 106),(R Z6992 u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7850 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5135,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1787 u39 39),Z6222,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2478 u64 64),Z7198,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3325⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z5408,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2008 103),Z6570,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2710,(R (R Z7473 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1221,(R (R Z5703 u62 62) u126 126),Z1221,Z1221⟩,⟨(R u42 Z2161 42),Z6851,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7763 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4644 u62 62) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R Z5990 u94 94),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2345,(R (R Z7033 u64 64) u128 128),Z2345,Z2345⟩,(R u57 Z3012 57)⟩,⟨⟨Z859,(R (R Z5185 u62 62) u126 126),Z859,Z859⟩,⟨(R u4 Z1827 4),Z6284,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2506 u128 128),Z7261,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3732,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,(R Z5473 u91 91),Z1114,Z1114⟩,⟨(R u103 Z2028 103),Z6634,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2733 53),Z7499,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4224,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5814 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6908,Z2224,Z2224⟩,⟨(R Z2906 u128 128),(R (R Z7796 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4692,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1594,Z6082,Z1594,Z1594⟩,⟨(R u15 Z2405 15),Z7095,(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R Z3076 u28 28)⟩,⟨⟨Z914,Z5231,Z914,Z914⟩,⟨(R u68 Z1863 68),Z6342,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2599,(R (R Z7291 u64 64) u128 128),Z2599,Z2599⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z5308 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,Z6422,Z1942,Z1942⟩,⟨Z2668,(R (R Z7391 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z228,Z3787,Z228,Z228⟩,⟨Z1156,Z5558,Z1156,Z1156⟩,⟨Z2070,Z6690,Z2070,Z2070⟩,⟨(R u53 Z2756 53),(R (R Z7617 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4367 u91 91),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1367,(R (R Z5848 u62 62) u126 126),Z1367,Z1367⟩,⟨Z2273,Z6938,Z2273,Z2273⟩,⟨(R u121 Z2935 121),Z7833,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5090 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u42 Z1729 42),(R (R Z6168 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2455,Z7182,Z2455,Z2455⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5389,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1967,(R (R Z6489 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2696,(R (R Z7433 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨Z1189,Z5680,Z1189,Z1189⟩,⟨(R Z2131 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2817 53),(R (R Z7686 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4602,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1473,(R (R Z5868 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2318,Z7005,Z2318,Z2318⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u78 Z799 78),Z5158,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u103 Z1792 103),(R (R Z6232 u64 64) u128 128),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2484,Z7212,Z2484,Z2484⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3713,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1079,Z5412,Z1079,Z1079⟩,⟨(R u103 Z2012 103),Z6590,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2716,(R (R Z7478 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),Z5789,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z6871,Z2198,Z2198⟩,⟨Z2871,Z7771,Z2871,Z2871⟩⟩,⟨⟨Z644,Z4656,Z644,Z644⟩,⟨(R u15 Z1565 15),Z6018,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u42 Z2349 42),Z7038,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3024⟩,⟨⟨Z885,(R (R Z5190 u62 62) u126 126),Z885,Z885⟩,⟨(R u4 Z1834 4),Z6298,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7267,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3738,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z5486 u62 62) u91 91) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2046,(R (R Z6650 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u117 Z2738 117),(R Z7522 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5819,Z1305,Z1305⟩,⟨Z2233,Z6913,Z2233,Z2233⟩,⟨(R Z2910 u128 128),Z7805,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4704 u62 62) u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1640 96),(R (R Z6100 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2413,(R Z7132 u94 94),Z2413,Z2413⟩,Z3092⟩,⟨⟨Z919,Z5254,Z919,Z919⟩,⟨(R u53 Z1879 53),Z6351,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2609,Z7302,Z2609,Z2609⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,Z5282,Z950,Z950⟩,⟨(R u117 Z1907 117),Z6378,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,Z7334,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z182 1),Z3760,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1129,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1129,Z1129⟩,⟨(R u103 Z2057 103),Z6662,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2743 117),Z7535,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z440,(R (R Z4248 u62 62) u126 126),Z440,Z440⟩,⟨(R u92 Z1316 92),(R (R Z5830 u62 62) u126 126),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2238,Z6920,Z2238,Z2238⟩,⟨(R u57 Z2921 57),Z7812,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4722 u62 62) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u1 Z1668 1),Z6122,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u103 Z2429 103),(R (R Z7151 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R Z5313 u91 91),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1950,Z6442,Z1950,Z1950⟩,⟨Z2678,Z7403,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z262 78),Z3805,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1165,Z5571,Z1165,Z1165⟩,⟨Z2082,Z6702,Z2082,Z2082⟩,⟨(R u117 Z2780 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4480,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u92 Z1436 92),(R (R Z5855 u62 62) u126 126),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2285,(R (R Z6945 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 Z2940 121),(R (R Z7839 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z724 15),Z5103,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1750,Z6186,Z1750,Z1750⟩,⟨Z2463,(R (R Z7187 u64 64) u128 128),Z2463,Z2463⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5401 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1972,(R Z6546 u94 94),Z1972,Z1972⟩,⟨Z2701,Z7456,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z345 4),Z3856,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),Z5694,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u42 Z2145 42),Z6803,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R (R Z4616 u62 62) u126 126),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R Z1495 u94 94),Z5958,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2323,(R (R Z7015 u64 64) u128 128),Z2323,Z2323⟩,Z2999⟩,⟨⟨(R u1 Z819 1),(R (R Z5170 u62 62) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z1803 103),Z6246,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2493,Z7233,Z2493,Z2493⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3722,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,(R (R Z5417 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u103 Z2021 103),Z6606,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2725 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z384,Z3886,Z384,Z384⟩,⟨(R u57 Z1242 57),Z5798,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R (R Z6882 u64 64) u128 128),Z2216,Z2216⟩,⟨(R Z2884 u64 64),(R (R Z7786 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4676,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1570 15),Z6034,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u78 Z2378 78),Z7074,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u121 Z3037 121)⟩,⟨⟨Z897,(R (R Z5206 u62 62) u126 126),Z897,Z897⟩,⟨(R u68 Z1851 68),Z6318,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,Z7279,Z2560,Z2560⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R (R Z5290 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),Z6394,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2660,Z7364,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z5507 u91 91),Z1137,Z1137⟩,⟨(R u103 Z2061 103),Z6673,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2748 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4324 u91 91),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u92 Z1330 92),(R (R Z5837 u62 62) u126 126),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2242,Z6927,Z2242,Z2242⟩,⟨(R u57 Z2928 57),Z7821,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4729 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1694 65),Z6146,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2435 103),(R (R Z7169 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3602,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5338 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1959,Z6462,Z1959,Z1959⟩,⟨Z2683,(R Z7413 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z274 78),Z3826,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1177,(R (R Z5582 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6712 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2786 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4496,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R (R Z5860 u62 62) u126 126),Z1447,Z1447⟩,⟨(R Z2291 u106 106),Z6973,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2945 121),(R (R Z7845 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z758,(R (R Z5113 u62 62) u126 126),Z758,Z758⟩,⟨(R Z1763 u106 106),Z6214,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2472,Z7193,Z2472,Z2472⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z5405,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1976,(R Z6562 u94 94),Z1976,Z1976⟩,⟨Z2706,(R (R Z7460 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z352 4),Z3861,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1216 96),Z5699,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u42 Z2154 42),(R (R Z6828 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u117 Z2845 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4641 u62 62) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1499,Z5974,Z1499,Z1499⟩,⟨Z2336,Z7027,Z2336,Z2336⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z845 65),Z5177,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R Z2503 u128 128),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,(R Z5430 u91 91),Z1103,Z1103⟩,⟨(R u103 Z2025 103),(R (R Z6626 u64 64) u128 128),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2729 53),(R Z7491 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4200,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5805 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6901,Z2221,Z2221⟩,⟨Z2897,Z7791,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4686 u62 62) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1581 96),Z6054,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2401,(R Z7085 u94 94),Z2401,Z2401⟩,(R Z3073 u64 64)⟩,⟨⟨Z908,(R (R (R Z5220 u62 62) u91 91) u126 126),Z908,Z908⟩,⟨(R u68 Z1859 68),Z6334,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2582,Z7287,Z2582,Z2582⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R Z5301 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,Z6403,Z1935,Z1935⟩,⟨Z2665,(R (R Z7369 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,Z5551,Z1151,Z1151⟩,⟨(R u103 Z2066 103),(R (R Z6685 u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2752 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,(R Z4360 u91 91),Z493,Z493⟩,⟨(R Z1363 u28 28),Z5843,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u42 Z2254 42),(R (R Z6931 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2932 121),(R (R Z7829 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5071 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,Z6158,Z1712,Z1712⟩,⟨(R u103 Z2444 103),Z7176,(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3629,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5382,Z1023,Z1023⟩,⟨Z1964,Z6478,Z1964,Z1964⟩,⟨Z2693,(R (R Z7422 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u103 Z317 103),Z3830,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1181,Z5675,Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R Z6738 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4592,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,Z5865,Z1470,Z1470⟩,⟨Z2295,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2295,Z2295⟩,⟨(R u57 Z2950 57),(R (R Z7851 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5136 u62 62) u126 126),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1788 u39 39),Z6226,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2479 u64 64),Z7199,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3708,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z5409,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2009 103),Z6578,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2713,Z7474,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R (R Z5705 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2189,(R (R Z6855 u64 64) u128 128),Z2189,Z2189⟩,⟨Z2859,(R (R (R Z7765 u64 64) u94 94) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),Z4650,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6002,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2346,Z7034,Z2346,Z2346⟩,(R u57 Z3013 57)⟩,⟨⟨Z864,Z5186,Z864,Z864⟩,⟨(R u4 Z1828 4),Z6286,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7262,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3733,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R Z5478 u91 91),Z1118,Z1118⟩,⟨(R u103 Z2029 103),Z6638,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2735 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z5815,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z6909,Z2225,Z2225⟩,⟨(R Z2907 u128 128),Z7799,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4696,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6086,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2407,(R (R Z7117 u64 64) u128 128),Z2407,Z2407⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z915,(R (R Z5233 u62 62) u126 126),Z915,Z915⟩,⟨(R u68 Z1864 68),(R (R Z6346 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2602,(R (R Z7292 u64 64) u128 128),Z2602,Z2602⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z5309,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,Z6426,Z1945,Z1945⟩,⟨Z2671,(R (R Z7394 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z249 u14 14),Z3789,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1157,Z5559,Z1157,Z1157⟩,⟨Z2071,Z6694,Z2071,Z2071⟩,⟨(R u53 Z2757 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4408,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R (R Z5850 u62 62) u126 126),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2274,Z6941,Z2274,Z2274⟩,⟨(R u121 Z2936 121),Z7834,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5095 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1735,Z6170,Z1735,Z1735⟩,⟨Z2456,Z7183,Z2456,Z2456⟩,Z3237⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R u53 Z1036 53),Z5390,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1968,(R (R Z6490 u64 64) u128 128),Z1968,Z1968⟩,⟨Z2697,(R Z7444 u94 94),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1192,Z5684,Z1192,Z1192⟩,⟨(R u42 Z2138 42),Z6780,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u53 Z2819 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,(R (R Z5869 u62 62) u126 126),Z1484,Z1484⟩,⟨Z2319,Z7006,Z2319,Z2319⟩,(R u121 Z2974 121)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5162,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1796 103),Z6234,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2485,Z7218,Z2485,Z2485⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3716,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1084,(R (R Z5413 u62 62) u126 126),Z1084,Z1084⟩,⟨(R u103 Z2013 103),Z6592,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2717,Z7479,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z373 68),Z3882,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),Z5793,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2207,(R (R Z6873 u64 64) u128 128),Z2207,Z2207⟩,⟨Z2878,(R (R Z7775 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z645,Z4658,Z645,Z645⟩,⟨Z1566,Z6022,Z1566,Z1566⟩,⟨Z2350,Z7045,Z2350,Z2350⟩,(R u121 Z3026 121)⟩,⟨⟨Z888,Z5191,Z888,Z888⟩,⟨(R u4 Z1836 4),Z6302,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7269,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3427⟩⟩,⟨⟨⟨Z175,Z3739,Z175,Z175⟩,⟨Z1125,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1125,Z1125⟩,⟨Z2050,(R (R Z6652 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u117 Z2739 117),(R Z7528 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4240,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1310 u28 28),(R (R Z5821 u62 62) u126 126),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2234,Z6914,Z2234,Z2234⟩,⟨(R Z2911 u128 128),Z7806,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4708,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z6102,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u15 Z2414 15),(R Z7134 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u92 Z3093 92)⟩,⟨⟨Z935,(R (R Z5256 u62 62) u126 126),Z935,Z935⟩,⟨(R u53 Z1891 53),Z6354,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2610,Z7303,Z2610,Z2610⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R (R Z5283 u62 62) u126 126),Z956,Z956⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6382,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2639,(R (R Z7342 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3761,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1132,Z1132⟩,⟨(R u103 Z2058 103),Z6666,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2744 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u42 Z450 42),Z4252,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u92 Z1317 92),Z5832,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2239,Z6923,Z2239,Z2239⟩,⟨(R u57 Z2922 57),(R (R Z7814 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4723 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1680,(R Z6130 u94 94),Z1680,Z1680⟩,⟨Z2430,(R (R Z7162 u64 64) u128 128),Z2430,Z2430⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z5323 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1952,(R (R Z6446 u64 64) u128 128),Z1952,Z1952⟩,⟨Z2679,Z7408,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z263 78),Z3806,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1169,(R (R Z5575 u62 62) u126 126),Z1169,Z1169⟩,⟨Z2083,(R (R Z6706 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u117 Z2782 117),(R Z7649 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4486,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5856,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2287,Z6956,Z2287,Z2287⟩,⟨(R u121 Z2942 121),(R (R Z7841 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z725 15),Z5107,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1760 u106 106),Z6206,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2465,Z7188,Z2465,Z2465⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z5402,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,(R Z6550 u94 94),Z1973,Z1973⟩,⟨Z2703,Z7457,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,Z5695,Z1211,Z1211⟩,⟨(R u42 Z2147 42),(R (R Z6805 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u117 Z2836 117),(R Z7743 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4622,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1496 u94 94),Z5962,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2325,(R (R Z7021 u64 64) u128 128),Z2325,Z2325⟩,(R u57 Z3000 57)⟩,⟨⟨Z833,Z5171,Z833,Z833⟩,⟨Z1805,Z6258,Z1805,Z1805⟩,⟨Z2495,Z7235,Z2495,Z2495⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3724,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1098,(R Z5419 u91 91),Z1098,Z1098⟩,⟨(R u103 Z2022 103),Z6613,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2726 53),Z7486,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,(R (R Z4182 u62 62) u126 126),Z387,Z387⟩,⟨(R u57 Z1244 57),(R (R Z5800 u62 62) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R (R Z6883 u64 64) u128 128),Z2217,Z2217⟩,⟨(R Z2885 u64 64),Z7787,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4679,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1571,Z6038,Z1571,Z1571⟩,⟨(R u78 Z2383 78),Z7077,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u121 Z3039 121)⟩,⟨⟨Z899,(R Z5210 u91 91),Z899,Z899⟩,⟨(R u68 Z1853 68),Z6322,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2573,(R (R Z7282 u64 64) u128 128),Z2573,Z2573⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z5293,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),(R (R Z6398 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2661,Z7365,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1141,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1141,Z1141⟩,⟨(R u103 Z2062 103),Z6674,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2749 117),Z7569,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4344 u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1339 u94 94),Z5838,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2243 42),Z6928,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z2929 57),(R (R Z7822 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4730 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1700 65),Z6150,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),(R (R Z7171 u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3603,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z5339,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1961,Z6470,Z1961,Z1961⟩,⟨Z2684,Z7414,Z2684,Z2684⟩⟩,⟨⟨Z277,Z3827,Z277,Z277⟩,⟨Z1178,Z5583,Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6716,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4504,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,Z5861,Z1450,Z1450⟩,⟨(R Z2292 u106 106),Z6979,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z2946,(R (R Z7847 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z765 15),Z5114,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1764 u106 106),Z6217,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2475 u64 64),Z7194,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3319⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3692,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R (R Z5406 u62 62) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2005 103),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2707,Z7463,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z353 4),Z3862,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1217 96),(R (R Z5700 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u42 Z2157 42),(R Z6845 u94 94),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7760 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4642 u62 62) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1505,Z5978,Z1505,Z1505⟩,⟨Z2342,(R (R Z7030 u64 64) u128 128),Z2342,Z2342⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z849 65),(R (R Z5181 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z6278,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2504 u128 128),Z7259,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3729,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1105,Z1105⟩,⟨(R u103 Z2026 103),(R (R Z6628 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2731 53),Z7492,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4208,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),(R (R Z5809 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6902,Z2222,Z2222⟩,⟨Z2901,(R (R Z7793 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4688 u62 62) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1583 96),Z6074,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2402,Z7086,Z2402,Z2402⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z911,(R Z5221 u91 91),Z911,Z911⟩,⟨(R u68 Z1860 68),Z6338,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,(R (R Z7289 u64 64) u128 128),Z2585,Z2585⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5303,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z6410 u94 94),Z1937,Z1937⟩,⟨Z2666,(R (R Z7376 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3784,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1152,Z5552,Z1152,Z1152⟩,⟨Z2067,(R (R Z6686 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2753,Z7600,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z499 15),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1364 u28 28),(R (R Z5845 u62 62) u126 126),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u42 Z2255 42),Z6934,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2933 121),(R (R Z7831 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5086 u62 62) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u42 Z1720 42),Z6162,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2450 u79 79),Z7179,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z5383,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1965,Z6482,Z1965,Z1965⟩,⟨Z2694,Z7428,Z2694,Z2694⟩⟩,⟨⟨(R u103 Z323 103),Z3832,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1182,Z5677,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),Z7682,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4596,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,(R (R Z5866 u62 62) u126 126),Z1471,Z1471⟩,⟨Z2299,Z7003,Z2299,Z2299⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7852 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z797 78),Z5137,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1789,(R (R Z6229 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2481,Z7200,Z2481,Z2481⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3710,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1070,(R (R Z5410 u62 62) u126 126),Z1070,Z1070⟩,⟨(R u103 Z2010 103),Z6581,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2714,Z7475,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z367 68),Z3875,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),Z5706,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2194,Z6860,Z2194,Z2194⟩,⟨Z2865,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z634 78),Z4651,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z6006,Z1553,Z1553⟩,⟨Z2347,(R (R Z7035 u64 64) u128 128),Z2347,Z2347⟩,(R u57 Z3014 57)⟩,⟨⟨Z879,(R (R Z5188 u62 62) u126 126),Z879,Z879⟩,⟨(R u4 Z1831 4),(R (R Z6290 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7263,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3735,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1121,Z1121⟩,⟨Z2030,Z6642,Z2030,Z2030⟩,⟨(R u53 Z2736 53),Z7509,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4236,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z5816 u62 62) u126 126),Z1288,Z1288⟩,⟨Z2228,Z6911,Z2228,Z2228⟩,⟨Z2908,Z7801,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z700 78),Z4700,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z6094,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u15 Z2408 15),(R Z7128 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R u92 Z3087 92)⟩,⟨⟨Z916,Z5234,Z916,Z916⟩,⟨Z1865,(R (R Z6348 u64 64) u128 128),Z1865,Z1865⟩,⟨Z2607,Z7298,Z2607,Z2607⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z5310 u62 62) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1946,Z6430,Z1946,Z1946⟩,⟨Z2672,(R (R Z7396 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R Z250 u14 14),Z3799,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1158,Z5562,Z1158,Z1158⟩,⟨Z2072,(R (R Z6697 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u53 Z2759 53),Z7623,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z517,Z4412,Z517,Z517⟩,⟨(R u96 (R u92 Z1432 92) 96),Z5851,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2275,Z6942,Z2275,Z2275⟩,⟨(R u121 Z2937 121),Z7835,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5098 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1739,Z6174,Z1739,Z1739⟩,⟨Z2458,Z7184,Z2458,Z2458⟩,Z3256⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5395 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,(R (R Z6491 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2698,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R (R Z5685 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2140 42),Z6781,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u53 Z2821 53),(R Z7735 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4608,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,(R (R Z5871 u62 62) u126 126),Z1485,Z1485⟩,⟨Z2320,Z7007,Z2320,Z2320⟩,(R u121 Z2976 121)⟩,⟨⟨(R u96 Z803 96),(R (R Z5163 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1797 103),Z6236,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3718,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,Z5414,Z1087,Z1087⟩,⟨(R u103 Z2014 103),(R (R Z6597 u64 64) u128 128),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2718,Z7480,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1231,(R (R Z5794 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2210,(R (R Z6877 u64 64) u128 128),Z2210,Z2210⟩,⟨(R Z2880 u64 64),(R (R Z7781 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4666 u62 62) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1567 15),(R (R Z6026 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u42 Z2353 42),Z7048,(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u121 Z3027 121)⟩,⟨⟨Z889,(R (R Z5192 u62 62) u126 126),Z889,Z889⟩,⟨(R u4 Z1837 4),(R Z6310 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7271 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3741,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1126 u94 94),(R Z5493 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u39 39),Z6654,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2740 117),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4244,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1311 u28 28),Z5822,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2235,Z6915,Z2235,Z2235⟩,⟨(R u57 Z2914 57),(R (R Z7807 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4714 u62 62) u126 126),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6110,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u15 Z2417 15),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u92 Z3094 92)⟩,⟨⟨Z938,Z5257,Z938,Z938⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6362 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2611,Z7304,Z2611,Z2611⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34688 ok34688)
