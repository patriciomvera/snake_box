import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s35092 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8560081975002093977638) (lf 90117)) (node (lf 4228112411) (lf 8043744273325080887326) (lf 4228112411) (lf 4228112411)) (node (lf 105015911243935) (lf 140754333827084) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243881) (lf 6125039686479826386958) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646737) (lf 3391869) (lf 7305793459875714990136) (lf 1646737)) (node (lf 1035923583082487942) (lf 1035926877187260468) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 936838892378947604) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 102263507337270) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 1144031961552699446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 1044959920468590648) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 7231952421693516349462) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 1080990363466727526) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 981902372551442510) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072797) (lf 1153006176397639692) (lf 2072797) (lf 2072797)) (node (lf 3383707) (lf 7231916398394055458848) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3342661) (lf 1153025969352065062) (lf 1204359)) (node (lf 720663361889681550) (lf 6862999539014284247086) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4094042145) (lf 1022438071222370318) (lf 4094042145) (lf 4094042145)) (node (lf 16175145161) (lf 936845489046159374) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 963857190602063902) (lf 936857586761252924) (lf 13624270987)) (node (lf 15637749927) (lf 9298077846437966217268) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1022408385884373028) (lf 13758980291) (lf 13758980291)) (node (lf 141303419363537) (lf 936853186030321684) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182836929063844724740) (lf 981886982408585274) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1450033) (lf 8043699252721969889338) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 124808529952830) (lf 1761367) (lf 1761367)) (node (lf 140753999036600) (lf 990906277297881110) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 120407194820755) (lf 7527055295275178770462) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 1144052852273938510) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107553823) (lf 8560036924712169029644) (lf 6107553823) (lf 6107553823)) (node (lf 3260687) (lf 7969840204539308245024) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3490145) (lf 936852088397725744) (lf 1351813)) (node (lf 11476967587) (lf 837765193437495342) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 1022438071625023508) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941675) (lf 1153025967741452302) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 95666571755566) (lf 140751448555582) (lf 1171471)) (node (lf 11745452195) (lf 9371927873127721943092) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1130506871703568422) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 8117261029244364079126) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 117656670355534) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 8412697184591615311930) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 1044959921408114758) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675216444) (lf 1153018271965249562) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10805747853) (lf 9297969747952281223198) (lf 10805747853) (lf 10805747853)) (node (lf 1548349) (lf 9371972930014716657754) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 1153024868095590412) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 972891879459455008) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335889) (lf 3457387) (lf 1153030368069730352) (lf 335889)) (node (lf 12148088997) (lf 8043744282121173909550) (lf 12148088997) (lf 12148088997)) (node (lf 98531217785703672605851654) (lf 1022438071759241238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 8559964871516177481748) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 1144009971924451374) (lf 140751985573976) (lf 2214731791)) (node (lf 15906349221) (lf 1144016568389681206) (lf 15906349221) (lf 15906349221)) (node (lf 1080978823225868432) (lf 1022425978875985968) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056403) (lf 6789140491931134230550) (lf 2056403) (lf 2056403))) (node (node (lf 5972893717) (lf 1026940570734198874) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447603) (lf 1080976068271784012) (lf 103916265447603) (lf 103916265447603)) (node (lf 1126020867820241098) (lf 140754334482524) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153061709118554302) (lf 7231862355198526914592) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1302559) (lf 8855274911780210950174) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 1022401787203895308) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 5903624714399380570126) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 936849888569131044) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 7231952430489609371686) (lf 548871)) (node (lf 4228112399) (lf 8412697169198452523038) (lf 4228112399) (lf 4228112399)) (node (lf 105015844126878) (lf 1022405085873045518) (lf 105015844126878) (lf 105015844126878)) (node (lf 13282160193960348811304) (lf 7010483402019495477262) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7379454317793767374980) (lf 3506557) (lf 8117459206319666413624) (lf 7379454317793767374980)) (node (lf 3288670247) (lf 837768491972378676) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 1130506871300915232) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 7010555462912068419604) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570256915) (lf 119855827861558) (lf 5570256915) (lf 5570256915)) (node (lf 131403519221927) (lf 1144034160575987766) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832787653) (lf 1022421581634715708) (lf 14832787653) (lf 14832787653)) (node (lf 16577781975) (lf 1153022669743390742) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404369013426501148690) (lf 1144040758115811430) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93696104730989123407855638) (lf 1144031961552699470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1040475) (lf 6936696424625011425292) (lf 1040475) (lf 1040475)) (node (lf 3260681) (lf 8560081971703559094304) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1044949473900167206) (lf 1335435)) (node (lf 1318945) (lf 8043591159733843034158) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 1022405086275698708) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 893027) (lf 7231952417295469838350) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 1035914784774340638) (lf 990906279848017980) (lf 1155085)) (node (lf 12416589993) (lf 1035926877187457076) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 1022421580024102948) (lf 14698504331) (lf 14698504331)) (node (lf 141303419347153) (lf 936857584076898324) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243022086067363844) (lf 1035930177937129530) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11216124826914795094032) (lf 9371864826031473524794) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 140752723623998) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 1153049058022850582) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 8412499010814847860766) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 9298140915524447191126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761945) (lf 7231916387398939181068) (lf 761945) (lf 761945)) (node (lf 3195157) (lf 7231979448788838760480) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3359079) (lf 7231979457584931782704) (lf 188423)) (node (lf 12013887651) (lf 9371783754641110941742) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 140754333892628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958059) (lf 972891878251495438) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 918829990555516974) (lf 936857587298123844) (lf 81605370723237347941498886)) (node (lf 11879669925) (lf 9371972909123995729972) (lf 11879669925) (lf 11879669925)) (node (lf 8707854109071898132676) (lf 1022425978204897318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 6125039690877872898070) (lf 974947) (lf 974947))) (node (node (lf 711652314142883974) (lf 131950321729614) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 9371927876426256826426) (lf 12148170899) (lf 12148170899)) (node (lf 1549287205854838808) (lf 124809335406684) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153060609606910172) (lf 1153024869035114522) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14832377997) (lf 963857187447685150) (lf 14832377997) (lf 14832377997)) (node (lf 8389107765) (lf 9372026973210245202010) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280644) (lf 936856484028383244) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 8560262115688654241824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 140751448440880) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 8486484154289517969454) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1022408385213284378) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974509) (lf 6125039689778361270292) (lf 1974509) (lf 1974509))) (node (node (lf 3288604689) (lf 918833289090400308) (lf 1153042465382170712) (lf 3288604689)) (node (lf 1062946280492531852) (lf 1135019264605519926) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1728595) (lf 1022438073504071728) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 936839992024809494) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 1135026961187028997) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 8412679180088710447180) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126020317460381850) (lf 1152999579327774732) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249067249) (lf 1153011675298037792) (lf 17249067249) (lf 17249067249))) (node (node (lf 2214846491) (lf 7896125284738862252062) (lf 2214846491) (lf 2214846491)) (node (lf 4228309023) (lf 1022413881831981068) (lf 4228309023) (lf 4228309023)) (node (lf 131407277777063) (lf 6789077437138304417806) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309873) (lf 936853187104063524) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 7010609516003201613862) (lf 286739)) (node (lf 88521357582479) (lf 9371927861033094037534) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358201) (lf 1022418280012775438) (lf 4228358201) (lf 4228358201)) (node (lf 16175145191) (lf 1153009475066789902) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 3408255) (lf 140751448506424) (lf 2885787659)) (node (lf 3825541157) (lf 8855274923874838855732) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 1022425977802244128) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 8560081965106489327636) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 131950455947318) (lf 14161191059) (lf 14161191059)) (node (lf 105015105904783) (lf 1144039658134208566) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836757) (lf 124808529936444) (lf 14832836757) (lf 14832836757)) (node (lf 16577798361) (lf 1153024868766679062) (lf 16577798361) (lf 16577798361))) (node (node (lf 12550660251) (lf 1135039056553410672) (lf 12550660251) (lf 12550660251)) (node (lf 3825655833) (lf 1144034160575987790) (lf 3825655833) (lf 3825655833)) (node (lf 712735) (lf 936836692818788364) (lf 712735) (lf 712735)) (node (lf 3195149) (lf 7231952427191074488352) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7010591507102250238000) (lf 1597603)) (node (lf 270361) (lf 9371756733043346669614) (lf 270361) (lf 270361)) (node (lf 4765294659) (lf 1022413882368851988) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 7010609502809062080526) (lf 909355) (lf 909355))) (node (node (lf 9731940491) (lf 1080950781048127518) (lf 1153040264479834172) (lf 9731940491)) (node (lf 1400875) (lf 8412679166894570913844) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 124808529739812) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789224625) (lf 1044949472692207636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147957909) (lf 1144016568860000314) (lf 12147957909) (lf 12147957909)) (node (lf 132503030849705) (lf 1080966172667134010) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748119) (lf 1022435875822960708) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 8117288053041151606810) (lf 1007675) (lf 1007675))) (node (node (lf 12684894363) (lf 6862999530218191224862) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559963) (lf 9298194958719975735382) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520221224992) (lf 6936804511016068513804) (lf 193520221224992) (lf 193520221224992)) (node (lf 3326229) (lf 8117423164328507850784) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3539303) (lf 8560145030894435418160) (lf 1237127)) (node (lf 10773132748219717271556) (lf 9298077843139431333934) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369543875) (lf 1022408384944848918) (lf 15369543875) (lf 15369543875)) (node (lf 2056363) (lf 1153040261392826382) (lf 2056363) (lf 2056363))) (node (node (lf 96217938911371) (lf 1026916381478387758) (lf 972891882009591878) (lf 96217938911371)) (node (lf 11476967565) (lf 9372080995515052818484) (lf 11476967565) (lf 11476967565)) (node (lf 8707854107422429315212) (lf 1022438072832983078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 7010483406417541988374) (lf 811059) (lf 811059))) (node (node (lf 963857191810515078) (lf 981902375437156438) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 8855473085556978401338) (lf 1482805) (lf 1482805)) (node (lf 1777865) (lf 17181728976) (lf 1777865) (lf 1777865)) (node (lf 1139548160517701820) (lf 972891879056801818) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832607381) (lf 1134993975837900830) (lf 14832607381) (lf 14832607381)) (node (lf 1548475) (lf 9372026978707803340900) (lf 1548475) (lf 1548475)) (node (lf 130307766132933) (lf 990906276626792460) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326245) (lf 6789149506826970382372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3359091) (lf 1153049059767681072) (lf 1384583)) (node (lf 88859811084653856798556166) (lf 8486529190285791756334) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1022425977399590938) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2072813) (lf 7010483405318030360596) (lf 2072813) (lf 2072813))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 14026940559) (lf 14026940559)) (node (lf 1433647) (lf 126450682937398) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 1022420481854636088) (lf 1761491) (lf 1761491)) (node (lf 7852564533) (lf 6936768487716607623190) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 1144034161180262490) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 8412697194487219961932) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718605901) (lf 8559955859918876213260) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195139) (lf 7231871362397781671968) (lf 3195139) (lf 3195139))) (node (node (lf 34636831121423) (lf 9371864810638310735902) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341855) (lf 1022424876948422668) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394278) (lf 936831195394785294) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359031) (lf 990906278237405220) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1153024869840420902) (lf 1204357)) (node (lf 105014032031895) (lf 9371972897029367824414) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325409) (lf 1022425976594284558) (lf 4228325409) (lf 4228325409)) (node (lf 15638257833) (lf 936839991487938574) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 810734803271188510) (lf 8560145037491505184828) (lf 10403029131)) (node (lf 7046897705) (lf 7896125296833490157620) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1022438072430329888) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1153022669609173012) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 139647037456438) (lf 12013756563) (lf 12013756563)) (node (lf 8781442908838841073806) (lf 1144046255204073526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120960776290452) (lf 140752723607612) (lf 120960776290452) (lf 120960776290452)) (node (lf 17248886969) (lf 936856484699471894) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550627467) (lf 1144052852877934716) (lf 12550627467) (lf 12550627467)) (node (lf 12416622745) (lf 1080990361923141710) (lf 12416622745) (lf 12416622745)) (node (lf 6107619407) (lf 936838891842076684) (lf 6107619407) (lf 6107619407)) (node (lf 3326221) (lf 8560118000500578123808) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3342681) (lf 8560118009296671146032) (lf 303109)) (node (lf 88521290481808) (lf 981880382318624814) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 1022424877485293588) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 1153024868229808142) (lf 1958125) (lf 1958125))) (node (node (lf 1187981) (lf 1144001175226662919) (lf 8117459209618201296958) (lf 1187981)) (node (lf 1433771) (lf 8412697181293080428596) (lf 1433771) (lf 1433771)) (node (lf 114912724082829) (lf 140754334023716) (lf 114912724082829) (lf 114912724082829)) (node (lf 8892402629997261095088) (lf 5903651740395191353366) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 1080976069681348684) (lf 1237015) (lf 1237015)) (node (lf 1080961229026295952) (lf 8486466146488078221370) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108004270019068102) (lf 140754334285892) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056379) (lf 936839992293244954) (lf 2056379) (lf 2056379))) (node (node (lf 14832328853) (lf 8043591150937750011934) (lf 14832328853) (lf 14832328853)) (node (lf 9224227824150620029082) (lf 9372081014206750490710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811043) (lf 8560117989505461846028) (lf 811043) (lf 811043)) (node (lf 3277079) (lf 936856485370560544) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3309929) (lf 8560172052492199690288) (lf 204807)) (node (lf 10773348927599102173188) (lf 1035923578652573742) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8412634141899923931268) (lf 1022424877619511318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389533805) (lf 6493929535256949604372) (lf 8389533805) (lf 8389533805))) (node (node (lf 783713206245908614) (lf 1080959577006932014) (lf 8117540278809540624454) (lf 783713206245908614)) (node (lf 12685025421) (lf 981886979388424246) (lf 12685025421) (lf 12685025421)) (node (lf 132505178579145) (lf 1022418282294476848) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 7969714098252183502870) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 1144031961552699397) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 9372026955618059157562) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586587) (lf 140752723837016) (lf 6107586587) (lf 6107586587)) (node (lf 141304358887615) (lf 6125057710773940551712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 990895282853200020) (lf 7896044219945569435678) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 8707908163813707907236) (lf 8560280119092047478796) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260711) (lf 6789194542823244169252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3449251) (lf 1153024871048380472) (lf 1384581)) (node (lf 127005338427555) (lf 9372080992216517935150) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 140752723329050) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 7969714097152671875092) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 1135006071204577332) (lf 11879587985) (lf 11879587985)) (node (lf 26941189316623) (lf 981902372551442486) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 114361558130744) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 7969786155846221561878) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 1135032459483644004) (lf 14563942553) (lf 14563942553)) (node (lf 846776247694688404) (lf 9298185946023162839116) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810651) (lf 936831195260567564) (lf 1810651) (lf 1810651)) (node (lf 3326211) (lf 1153012774809681952) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870935) (lf 1035914782559551518) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 1022438071088152588) (lf 34638576082975) (lf 34638576082975)) (node (lf 1908841) (lf 5903651735997144842254) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 6789194543922755797030) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 1153018272770555942) (lf 90119)) (node (lf 34636696838159) (lf 8855401012569777553438) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866543) (lf 1022398488803180558) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454227529) (lf 6493974567954688507918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1384601) (lf 3416479) (lf 936856486981173304) (lf 1384601)) (node (lf 1035923583015338118) (lf 1135006070465806388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 1130500274231050272) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 936839991890591764) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 102263641554998) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 1035947767908483126) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836819) (lf 1130531062167699512) (lf 14832836819) (lf 14832836819)) (node (lf 2023639) (lf 936849887629606934) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707979) (lf 1135033558861054054) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307581975) (lf 1026938369496236110) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353229) (lf 6125039685380314759180) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 936845490254118944) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3211591) (lf 936856485773213734) (lf 1335431)) (node (lf 855771900802187414) (lf 7527082325669036064814) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 3825606689) (lf 1044959917650018318) (lf 3825606689) (lf 3825606689)) (node (lf 16175145129) (lf 8117360104038119899150) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476885643) (lf 963857190736281630) (lf 8117459208518689669180) (lf 11476885643)) (node (lf 11879653541) (lf 9371864822732938641460) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 1022413883442593828) (lf 14698520779) (lf 14698520779)) (node (lf 141303419363505) (lf 8560145015501272629268) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243006692703223812) (lf 1026922978548154426) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 7583703087) (lf 8486421110491804434490) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587159) (lf 1022435875420307518) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753998905528) (lf 1044949472826425366) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 102815008776331) (lf 783713201815928862) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064422427) (lf 8412697199984778100822) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523538511) (lf 6789194529629104635916) (lf 8523538511) (lf 8523538511)) (node (lf 3293455) (lf 8117414157129253093408) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1613957) (lf 3391845) (lf 7969840213335401267248) (lf 1613957)) (node (lf 12013838499) (lf 7896044228741662457902) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1044959918052671508) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958115) (lf 936856484162600974) (lf 1958115) (lf 1958115))) (node (node (lf 43433863667727) (lf 837765197128482862) (lf 1153040264614051902) (lf 43433863667727)) (node (lf 12550791339) (lf 8486529193584326639668) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1022421580158320678) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 8559982887014198624278) (lf 958563) (lf 958563))) (node (node (lf 84023517546408279848181766) (lf 117656804573262) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 8486484160886587736122) (lf 3691405347) (lf 3691405347)) (node (lf 1108003719927611542) (lf 140752723689542) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050138345532) (lf 936849887898042394) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12684894357) (lf 9371756724247253647390) (lf 12684894357) (lf 12684894357)) (node (lf 4094124085) (lf 9298194960918998990938) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 936853185493450764) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 990906277968969760) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598033) (lf 3285391) (lf 972891880533196848) (lf 598033)) (node (lf 15369314469) (lf 8855401021365870575662) (lf 15369314469) (lf 15369314469)) (node (lf 98531217821732469624815622) (lf 1044959918186889238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 936833394820726804) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 98964972421172) (lf 1044956073788506204) (lf 3288473615)) (node (lf 15906152589) (lf 112155421147190) (lf 15906152589) (lf 15906152589)) (node (lf 131955422757008) (lf 114361021259824) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056371) (lf 936838892513165334) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 1026940570868416602) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740197) (lf 1135019264605536332) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820241050) (lf 140753059471464) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1148555360443678910) (lf 7305649331493499338784) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 18144022454295) (lf 9297996769550045495326) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228341791) (lf 1022405085738827788) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798918) (lf 936830095883141134) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522863) (lf 8560118002699601379364) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 936849888703348774) (lf 155659)) (node (lf 88521357615255) (lf 8486484145493424947230) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650796044462) (lf 1022407284896333838) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282160193960214593576) (lf 936836692953006094) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1138699) (lf 3539325) (lf 972891881070067768) (lf 1138699)) (node (lf 3825541159) (lf 8043618184630142189620) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1022421579755667488) (lf 15638012103) (lf 15638012103)) (node (lf 16175194343) (lf 7231916391796985692180) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 125353251864630) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 1035953265466703926) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832787605) (lf 1022424880169648188) (lf 14832787605) (lf 14832787605)) (node (lf 17249001705) (lf 7010609507207108591638) (lf 17249001705) (lf 17249001705))) (node (node (lf 10404369013426501148682) (lf 1144040757645852679) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93696104730988573316399126) (lf 1026940568519524430) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 745503) (lf 7010483400919983849484) (lf 745503) (lf 745503)) (node (lf 3293449) (lf 1153018272367902752) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342663) (lf 140751448358950) (lf 1597579)) (node (lf 2214846489) (lf 8412526041208705155118) (lf 2214846489) (lf 2214846489)) (node (lf 1441185969377509408) (lf 1130491477332590612) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1007725) (lf 936849887092736014) (lf 1007725) (lf 1007725))) (node (node (lf 1206973497100812292) (lf 1080950779503951877) (lf 1044949475376562236) (lf 1206973497100812292)) (node (lf 15637815465) (lf 1135006070466002996) (lf 15637815465) (lf 15637815465)) (node (lf 981896882577490058) (lf 1022424878559035428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 141303419347121) (lf 7969885233938512265236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147925139) (lf 1080966174076698682) (lf 12147925139) (lf 12147925139)) (node (lf 11879702697) (lf 963872580610670650) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 140754334236734) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 6493974574551758274586) (lf 1024123) (lf 1024123))) (node (node (lf 8043618172539877081226) (lf 8855220868584682405918) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550600218) (lf 9371927891819419615318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761889) (lf 7305703363693911605260) (lf 761889) (lf 761889)) (node (lf 3227925) (lf 7305766425083811184672) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3408231) (lf 936853187909369904) (lf 319495)) (node (lf 8338730055520019054755) (lf 918829986730311726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755716) (lf 1022401787874983958) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859787) (lf 990906276761010190) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723245044590043142) (lf 95666437734446) (lf 972891881875374148) (lf 81605370723245044590043142)) (node (lf 12685025451) (lf 9298194940028278063156) (lf 12685025451) (lf 12685025451)) (node (lf 8117504253868195217548) (lf 114360350171174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 6493974572352735019030) (lf 974931) (lf 974931))) (node (node (lf 7895918115861830975622) (lf 131950455947342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 8486529196882861523002) (lf 12550824099) (lf 12550824099)) (node (lf 1777879) (lf 127558584238184) (lf 1777879) (lf 1777879)) (node (lf 1153060609606910140) (lf 936853186432974874) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14832607393) (lf 981871586225602590) (lf 14832607393) (lf 14832607393)) (node (lf 1423205656064114740) (lf 9372081016405773746266) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 107598678076773038304280612) (lf 1153029266142167052) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 1153040262600785952) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1106053) (lf 3457393) (lf 8560262124484747264048) (lf 1106053)) (node (lf 30239724216359) (lf 8855419035764380090414) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 1022418280818081818) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 6493974571253223391252) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 98964972617780) (lf 9731956877) (lf 9731956877)) (node (lf 1062952877965000844) (lf 1144026463994478646) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 6107619411) (lf 1044959919931719728) (lf 6107619411) (lf 6107619411)) (node (lf 1126035161941164210) (lf 8560036930209727168534) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805780631) (lf 1135026961187028999) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447589) (lf 8855401037858544992332) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 5903624713299868942348) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 6494001599448057430048) (lf 17249050865) (lf 17249050865))) (node (node (lf 18144022421519) (lf 8043699237328807100446) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341879) (lf 1022418279878557708) (lf 8523341879) (lf 8523341879)) (node (lf 135805324288199) (lf 6936651389728249266190) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375413) (lf 936856485638996004) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 936852087726637094) (lf 548899)) (node (lf 105014166282391) (lf 8486529181489698734110) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358193) (lf 1022420479036063758) (lf 4228358193) (lf 4228358193)) (node (lf 132506789404873) (lf 936838891976294414) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3441023) (lf 8560280143281303289912) (lf 1812062219)) (node (lf 7046766629) (lf 9297996781644673400884) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 124808529707040) (lf 14564335817) (lf 14564335817)) (node (lf 16040911023) (lf 1153018271562596372) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 138547391594550) (lf 10403111059) (lf 10403111059)) (node (lf 105015105872015) (lf 1135033558256894006) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564237461) (lf 1022438074309378108) (lf 14564237461) (lf 14564237461)) (node (lf 16577798329) (lf 936853186164539414) (lf 16577798329) (lf 16577798329))) (node (node (lf 14698143899) (lf 1144046255673950320) (lf 14698143899) (lf 14698143899)) (node (lf 3825639449) (lf 1080989262411497550) (lf 3825639449) (lf 3825639449)) (node (lf 1040463) (lf 8560009903114404757516) (lf 1040463) (lf 1040463)) (node (lf 3244301) (lf 7305739403486046912544) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7231952435987167510576) (lf 7158066364012550996100)) (node (lf 270353) (lf 837765192095285294) (lf 270353) (lf 270353)) (node (lf 5570617411) (lf 1022418280415428628) (lf 5570617411) (lf 5570617411)) (node (lf 811051) (lf 936852086116024334) (lf 811051) (lf 811051))) (node (node (lf 1155211) (lf 1134993976442454046) (lf 8560280145480326545468) (lf 1155211)) (node (lf 3959808043) (lf 8855401024664405458996) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153092) (lf 114360216150052) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 141303419117745) (lf 140751448211476) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253525) (lf 1144016568994218042) (lf 1253525) (lf 1253525)) (node (lf 132503030849681) (lf 1135009369000886330) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415303) (lf 1022438074846249028) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 1153009475872096282) (lf 2072827) (lf 2072827))) (node (node (lf 14832378011) (lf 7527082316872943042590) (lf 14832378011) (lf 14832378011)) (node (lf 103916399648923) (lf 9371981935014948159574) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 7231952416195958210572) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 8560145022098342395936) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3211625) (lf 1153025970023153712) (lf 1368199)) (node (lf 10773348921001831055364) (lf 963865983540903982) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758963909) (lf 1022413882503069718) (lf 13758963909) (lf 13758963909)) (node (lf 1663147) (lf 1153042460416114702) (lf 1663147) (lf 1663147))) (node (node (lf 6420178585566483398790) (lf 1035923580733145134) (lf 990906280519106630) (lf 6420178585566483398790)) (node (lf 12685025445) (lf 918836583665713206) (lf 12685025445) (lf 12685025445)) (node (lf 8707854109071898083468) (lf 1044959919260631078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 7231844335302459260950) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 981902375571374166) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 9298194943326812946490) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777817) (lf 17181573243) (lf 1777817) (lf 1777817)) (node (lf 2089087) (lf 1044949473094860826) (lf 2089087) (lf 2089087))) (node (node (lf 14832607373) (lf 1144001175226859550) (lf 14832607373) (lf 14832607373)) (node (lf 16980091067) (lf 9372081021903331885156) (lf 16980091067) (lf 16980091067)) (node (lf 128108474179749) (lf 1044949472155336716) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 7010510435711887654948) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3424627) (lf 7010609525898806263864) (lf 1646727)) (node (lf 88859811120682653817520134) (lf 9298185929530488422446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789254) (lf 124808529657882) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941709) (lf 7231844334202947633172) (lf 1941709) (lf 1941709))) (node (node (lf 10805715085) (lf 1026919680147488820) (lf 10805715085) (lf 10805715085)) (node (lf 26941189349415) (lf 131948912164918) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794259) (lf 1022421581366280248) (lf 1794259) (lf 1794259)) (node (lf 8523800679) (lf 7010555464011580047382) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 846777897163571364) (lf 8855419052257054507084) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8389369933) (lf 5903633720499123699724) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 7305658338692754096160) (lf 3227907) (lf 3227907))) (node (node (lf 2214846479) (lf 963857187447881758) (lf 2214846479) (lf 2214846479)) (node (lf 34638576148527) (lf 1022425976460066828) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 8117243010447808053262) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408183) (lf 1044949473765949476) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 7231979452087373643814) (lf 1335429)) (node (lf 105014032031887) (lf 9298239963929923944478) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228259873) (lf 114358739558414) (lf 4228259873) (lf 4228259873)) (node (lf 16175145189) (lf 1153012773601722382) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 810734803405406238) (lf 1153025970828460092) (lf 13624254603)) (node (lf 11342766245) (lf 8043699249423435006004) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 1044959918857977888) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792662171752) (lf 936852086518677524) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161240211) (lf 918836587625283642) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651726) (lf 1144052852273938486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118761350267028) (lf 140754334220348) (lf 118761350267028) (lf 118761350267028)) (node (lf 17248755897) (lf 936857584211116054) (lf 17248755897) (lf 17248755897))) (node (node (lf 14698111115) (lf 6641611579735509680158) (lf 14698111115) (lf 14698111115)) (node (lf 101716906541208) (lf 1135033558256894030) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523571287) (lf 8560027917512914272268) (lf 8523571287) (lf 8523571287)) (node (lf 3162383) (lf 1153022670414479392) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3359067) (lf 1153022671488221232) (lf 565253)) (node (lf 1335331) (lf 1026916379263418414) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1022425976996937748) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 936853185627668494) (lf 1941731) (lf 1941731))) (node (node (lf 13758505101) (lf 1144001175831429150) (lf 972891881472720958) (lf 13758505101)) (node (lf 1400995) (lf 8486484157588052852788) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 1022413883576811558) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107209818288) (lf 6493947550754970746902) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447049751) (lf 1080976069815566412) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 8855401027962940342330) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 124808530018374) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 8560036932408750424090) (lf 2072701) (lf 2072701))) (node (node (lf 12684845197) (lf 8412526032412612132894) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 8486529214475047567450) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 1153022669072302092) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 8560172043696106668064) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598023) (lf 3342697) (lf 1153029268558086192) (lf 598023)) (node (lf 11342749859) (lf 1080959575597367342) (lf 11342749859) (lf 11342749859)) (node (lf 1630279) (lf 1022425977131155478) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 6789077440436839301140) (lf 7584194637) (lf 7584194637))) (node (node (lf 783713206178758790) (lf 1135002772535476270) (lf 1153042464174211142) (lf 783713206178758790)) (node (lf 15906349233) (lf 1026922976333217846) (lf 15906349233) (lf 15906349233)) (node (lf 132505178579089) (lf 1022420481317765168) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 8117288050842128351254) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 1144031962022789206) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 9372080998813587701818) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 140754334449752) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061709118619886) (lf 6493992592248802672672) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 990895282853200012) (lf 8043618172535514284062) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 2072765) (lf 1022395190134030348) (lf 2072765) (lf 2072765)) (node (lf 1044961022799544484) (lf 1153042460281896972) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309863) (lf 936845490522554404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3187075) (lf 936853188446240824) (lf 1646725)) (node (lf 783718705347707014) (lf 98961281433652) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 140754333941786) (lf 5973286983) (lf 5973286983)) (node (lf 7584211023) (lf 8560009907512451268628) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 1144013270325116980) (lf 14027071633) (lf 14027071633)) (node (lf 34637904994319) (lf 1035945568885194806) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 124808529903672) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 8560081966206000955414) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 1144039658604183652) (lf 14564139161) (lf 14564139161)) (node (lf 846777897163456660) (lf 9298239989218691383372) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832853197) (lf 8559964867118130970636) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 6789194540624220913696) (lf 3416479) (lf 3416479))) (node (node (lf 2080595991) (lf 1080950779504345118) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705583) (lf 1044959917515800588) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243941) (lf 7010456380421731205134) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178809) (lf 6936768496512700645414) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 6936804525309719674918) (lf 155655)) (node (lf 2080563215) (lf 9298122870339612098590) (lf 2080563215) (lf 2080563215)) (node (lf 140200551866527) (lf 1022399588314824718) (lf 140200551866527) (lf 140200551866527)) (node (lf 108807456308923179341512744) (lf 6789122473134578204686) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1646745) (lf 3441021) (lf 8560172056890246201400) (lf 1646745)) (node (lf 1384489) (lf 1144013269854765108) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 1022418281220735008) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 8560036929110215540756) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 112159246352438) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155303) (lf 1080983764853276726) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352197) (lf 140752723574840) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 8117396137233185439766) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404224882845061103626) (lf 1135033558995271782) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93694038668630720082395158) (lf 1080981565829988430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 745559) (lf 6493974566855176880140) (lf 745559) (lf 745559)) (node (lf 3211529) (lf 7969786161343779700768) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1153029267886997542) (lf 1597575)) (node (lf 855771900802187406) (lf 810743595673223214) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1441185969646010416) (lf 140752723230734) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8855486620552901755048) (lf 1153018271159943182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 981871589111578654) (lf 1153030368875036732) (lf 13624369291)) (node (lf 12416524453) (lf 981883680853704756) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1022418281489170468) (lf 13758980235) (lf 13758980235)) (node (lf 132507191877809) (lf 936856484565254164) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836929063844724740) (lf 1026922978682372154) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7583703081) (lf 8855355991966666555450) (lf 7583703081) (lf 7583703081)) (node (lf 5973401671) (lf 1044959920871243838) (lf 5973401671) (lf 5973401671)) (node (lf 135255501242552) (lf 140751448227862) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 120407194820747) (lf 7895990176750040891422) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576050203) (lf 8486484176279750525014) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839118367) (lf 6936768482219049484300) (lf 5839118367) (lf 5839118367)) (node (lf 3326223) (lf 8560136014899087638560) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3424613) (lf 8117414165925346115632) (lf 1105927)) (node (lf 11476983971) (lf 8043618181331607306286) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 1130531059751780372) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2056431) (lf 1153029266276384782) (lf 2056431) (lf 2056431))) (node (node (lf 81604190059559036492267526) (lf 837765197262700590) (lf 1153042463637340222) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 8855464075059188760628) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 1130507971215212582) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 1153006177068728342) (lf 958547) (lf 958547))) (node (node (lf 118208171548823) (lf 119855827861582) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 8855419042361449857082) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 140754334302278) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 8560117997202043240474) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832378005) (lf 837756396002263070) (lf 14832378005) (lf 14832378005)) (node (lf 8389107771) (lf 9371981937213971415130) (lf 8389107771) (lf 8389107771)) (node (lf 64328477483045) (lf 8560145011103226118156) (lf 64328477483045) (lf 64328477483045)) (node (lf 3277083) (lf 1044949473497514016) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598041) (lf 3375473) (lf 990906279042711600) (lf 598041)) (node (lf 15369412773) (lf 9298122879135705120814) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768226848774) (lf 140754333909014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16980517101) (lf 8559982885914686996500) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731789) (lf 98965106638900) (lf 140752254009436) (lf 2214731789)) (node (lf 846773498378748044) (lf 963882476215304246) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131955422724240) (lf 124808529838128) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859795) (lf 6936723451720333836310) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 1035947770123173978) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740181) (lf 1144026463994495052) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126020867820175514) (lf 140754334580840) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249067261) (lf 936838893184253984) (lf 17249067261) (lf 17249067261))) (node (node (lf 18144022454287) (lf 9371783745845017919518) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341883) (lf 1022407284762116108) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 5903633721598635327502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 936852087592419364) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 8560118003799113007142) (lf 286731)) (node (lf 88521357615247) (lf 8855419026968287068190) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796044446) (lf 1022408384407977998) (lf 139650796044446) (lf 139650796044446)) (node (lf 132506789404901) (lf 8117288046444081840142) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1006739467) (lf 3359103) (lf 990906279579582520) (lf 1006739467)) (node (lf 7046766631) (lf 8412553066105004310580) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 1130507970812559392) (lf 14027399365) (lf 14027399365)) (node (lf 17114734831) (lf 936845489448812564) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 126452763508790) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 1080989262411497526) (lf 131404458762415) (lf 131404458762415)) (node (lf 14161584277) (lf 1022425979681292348) (lf 14161584277) (lf 14161584277)) (node (lf 17249001689) (lf 936852086652895254) (lf 17249001689) (lf 17249001689))) (node (node (lf 10671579283) (lf 1144040758250029158) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 1080983764853276750) (lf 1515577) (lf 1515577)) (node (lf 712783) (lf 7231844329804901122060) (lf 712783) (lf 712783)) (node (lf 3326217) (lf 6936804522011184791584) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3375437) (lf 8560262118987189125158) (lf 1335443)) (node (lf 2214846481) (lf 8486313017503677579310) (lf 2214846481) (lf 2214846481)) (node (lf 1441184869865881632) (lf 1022407285298987028) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 892971) (lf 8560117990604973473806) (lf 892971) (lf 892971))) (node (node (lf 9887797105876965343236) (lf 1080950780913909790) (lf 140751448539196) (lf 9887797105876965343236)) (node (lf 15637881001) (lf 1144013269854961716) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1022425978070679588) (lf 1679437) (lf 1679437)) (node (lf 141303419314385) (lf 972891878654148628) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220755) (lf 1080966174210916410) (lf 1220755) (lf 1220755)) (node (lf 11879702673) (lf 981886979388588090) (lf 11879702673) (lf 11879702673)) (node (lf 5839052823) (lf 1022425980218163268) (lf 5839052823) (lf 5839052823)) (node (lf 1040507) (lf 7010483408616565243930) (lf 1040507) (lf 1040507))) (node (node (lf 10805797013) (lf 9371729702649489375262) (lf 10805797013) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 8486529212276024311894) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 729121) (lf 936845488911941644) (lf 729121) (lf 729121)) (node (lf 3277077) (lf 936853186835628064) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3424615) (lf 7969849220534656024624) (lf 581639)) (node (lf 1351717) (lf 7896125293534955274286) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 1022405086409916438) (lf 13490495683) (lf 13490495683)) (node (lf 1859755) (lf 1044949472289554446) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723245044522893318) (lf 963865986829303854) (lf 1044949475913433156) (lf 81605370723245044522893318)) (node (lf 11879669901) (lf 9371981916323250487348) (lf 11879669901) (lf 11879669901)) (node (lf 8707800064226900869260) (lf 124808529756198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 6789122477532624715798) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 138547391594574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 9298185936127558189114) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 138004280246376) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606779068) (lf 8560145018799807512602) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12684796045) (lf 1026907583170396190) (lf 12684796045) (lf 12684796045)) (node (lf 12685107381) (lf 9298194966416557129828) (lf 12685107381) (lf 12685107381)) (node (lf 107598382910851810972958756) (lf 936857583540027404) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260709) (lf 1153042461624074272) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3482023) (lf 1153040263674527792) (lf 1187975)) (node (lf 56628540203047) (lf 9298140893534214635566) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 1022420479841370138) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941733) (lf 6789122476433113088020) (lf 1941733) (lf 1941733))) (node (node (lf 10805715087) (lf 963869285229969460) (lf 10805715087) (lf 10805715087)) (node (lf 1062952877562298508) (lf 119852807864374) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5839151171) (lf 140752723509296) (lf 5839151171) (lf 5839151171)) (node (lf 8389566565) (lf 1153012774138593302) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 1135026961925505114) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447573) (lf 9298122895628379537484) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869901) (lf 6493920523659648335884) (lf 6241869901) (lf 6241869901)) (node (lf 141304291885296) (lf 6789149504627947126816) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 34636831121431) (lf 8855355976573503766558) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228243487) (lf 1022420478901846028) (lf 4228243487) (lf 4228243487)) (node (lf 128108608413863) (lf 7010438366023221690382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 936857585150640164) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 8117414160427787976742) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 8855464062964560855070) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228358177) (lf 1022421578547707918) (lf 4228358177) (lf 4228358177)) (node (lf 132506789404841) (lf 6936723447322287325198) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885902347) (lf 3473791) (lf 936853188714676284) (lf 2885902347)) (node (lf 3825606697) (lf 9371783757939645825076) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 138002669240352) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 936849887495389204) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 138547525812278) (lf 12013723795) (lf 12013723795)) (node (lf 7010555477762724118670) (lf 1144040757645852726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672917) (lf 1044959920737026108) (lf 14832672917) (lf 14832672917)) (node (lf 16577667257) (lf 8560145016600784257046) (lf 16577667257) (lf 16577667257))) (node (node (lf 12550627475) (lf 1144046255808168048) (lf 12550627475) (lf 12550627475)) (node (lf 11511025036863824265240) (lf 1135032458745249870) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 647199) (lf 1153009474932572172) (lf 647199) (lf 647199)) (node (lf 3260685) (lf 936849888300695584) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3457359) (lf 936849889374437424) (lf 106501)) (node (lf 10805829785) (lf 918829986595913774) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 1022420479438716948) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 8117414147233648443406) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 1144001175226662917) (lf 1153042463503122492) (lf 13758472331)) (node (lf 3959775267) (lf 9298122882434240004148) (lf 3959775267) (lf 3959775267)) (node (lf 12249124504285601153036) (lf 1044959919126413348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9445818464107210014928) (lf 8560280123490093989908) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147957909) (lf 963882479503720524) (lf 12147957909) (lf 12147957909)) (node (lf 16174686377) (lf 1144016568389845050) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 1044959921273897028) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 936838892781600794) (lf 2089211) (lf 2089211))) (node (node (lf 10403094669) (lf 810734799580200990) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276699) (lf 9298239994716249522262) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 7305739392490930634764) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 1153025968949411872) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3228009) (lf 7305793455477668479024) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 981880382318821422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 1022418280549646358) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023323630321834) (lf 1153049057485979662) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 711647915559436422) (lf 1035923578652311559) (lf 1044949476047650886) (lf 711647915559436422)) (node (lf 11879620749) (lf 102259816349750) (lf 11879620749) (lf 11879620749)) (node (lf 5302181903) (lf 140752723427366) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 7305631311597431685142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 1026938371845161046) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 9371981919621785370682) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 17181925584) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 140751448260634) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 846764701211852940) (lf 7527109338470707314718) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548469) (lf 9372026979807314968678) (lf 1548469) (lf 1548469)) (node (lf 1062977070778040516) (lf 140751448145932) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211559) (lf 936839992964333604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3539315) (lf 936852088934596664) (lf 1187973)) (node (lf 96218610196643) (lf 9371972905825460846638) (lf 96218610196643) (lf 96218610196643)) (node (lf 1035945575395639430) (lf 1022438072027676698) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 1035926879268028468) (lf 11879456909) (lf 11879456909)) (node (lf 26941189349391) (lf 138546787237942) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1022424879901212728) (lf 1728707) (lf 1728707)) (node (lf 8523800663) (lf 7231916392896497319958) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 846777897163571348) (lf 9371927886321861476428) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14832853197) (lf 6493929530858903093260) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 936839992695898144) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 981871586225799198) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 124808529543180) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076843046387410583718) (lf 8559964868217642598414) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424567) (lf 140751448342564) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 936853187238281254) (lf 1597573)) (node (lf 105014031999119) (lf 9372026940224896368670) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094107697) (lf 124808529559566) (lf 4094107697) (lf 4094107697)) (node (lf 15638241481) (lf 6789194530728616263694) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403045515) (lf 86870478733342) (lf 936856487249608764) (lf 10403045515)) (node (lf 11879653543) (lf 8412634130898297126964) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 140752723378208) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992432) (lf 8560136008302017871892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 102263641718842) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 918836583800078394) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960373522580) (lf 1022424880303865918) (lf 120960373522580) (lf 120960373522580)) (node (lf 15638143161) (lf 1153030366324899862) (lf 15638143161) (lf 15638143161))) (node (node (lf 14698373275) (lf 783713200205316126) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 1135039055815114830) (lf 1531963) (lf 1531963)) (node (lf 6107619359) (lf 6494001588452941152268) (lf 6107619359) (lf 6107619359)) (node (lf 3211535) (lf 7010609512704666730528) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3440987) (lf 7010609521500759752752) (lf 1155205)) (node (lf 2617548835) (lf 1135002771930923054) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 124808529608724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056429) (lf 8117423154432903200782) (lf 2056429) (lf 2056429))) (node (node (lf 13758505101) (lf 810743599364210734) (lf 990906279982235710) (lf 13758505101)) (node (lf 1532075) (lf 8855419039062914973748) (lf 1532075) (lf 1532075)) (node (lf 121510062301381) (lf 1022418281623388198) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445818464106941382832) (lf 7010456384819777716246) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84022336846697872777953286) (lf 1135019265209892940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 9298122885732774887482) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 1022435875957178438) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 7231916395095520575514) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832328845) (lf 8486313008707584557086) (lf 14832328845) (lf 14832328845)) (node (lf 9224218816401005428890) (lf 8855464095949909688410) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 936852085981806604) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 936857584882204704) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598021) (lf 3359083) (lf 936857585955946544) (lf 598021)) (node (lf 12148056227) (lf 1135002771931119662) (lf 12148056227) (lf 12148056227)) (node (lf 56630687948871) (lf 124808529625110) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 936831195797438484) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 1135002772669693998) (lf 990910679236706392) (lf 1187857)) (node (lf 15906250893) (lf 1080966172666970166) (lf 15906250893) (lf 15906250893)) (node (lf 131955422757064) (lf 1022421580829409328) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023603) (lf 8560009908611962896406) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 1144031961552699399) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 981896874993238092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733373595) (lf 1044959922884509788) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099734106302) (lf 6789140497428692369440) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282450497676) (lf 8412553054010376405022) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1564735) (lf 1022398488668962828) (lf 1564735) (lf 1564735)) (node (lf 1062975421309026468) (lf 1153049057351761932) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3326247) (lf 8560081973902582349860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253521) (lf 3219847) (lf 8560145035292481929272) (lf 1253521)) (node (lf 8486285992611741450374) (lf 981883680853508148) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1022407286104293408) (lf 7047028807) (lf 7047028807)) (node (lf 7584210991) (lf 1153009475469443092) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 1144013269854748679) (lf 14027202705) (lf 14027202705)) (node (lf 34637770743823) (lf 1080981565829988406) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134419) (lf 1022435875017654328) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1153018271696814102) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1144039658134208519) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 9372026965513663807564) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353243) (lf 936833394283855884) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 6936768493214165762080) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 1134993975838097438) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216672815) (lf 1130531059214909452) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498697) (lf 936833394418073614) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277113) (lf 936845490656772134) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286727) (lf 3473723) (lf 7010591501604692099110) (lf 286727)) (node (lf 4228112407) (lf 9371909846634584522782) (lf 4228112407) (lf 4228112407)) (node (lf 140200551768223) (lf 1022401787338113038) (lf 140200551768223) (lf 140200551768223)) (node (lf 13282128667113555558440) (lf 6936696425724523053070) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646761) (lf 3473789) (lf 936857586492817464) (lf 1646761)) (node (lf 2751782949) (lf 7527109350565335220276) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 1022420480244023328) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 6789194534027151147028) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 9060335670) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 1135026961187029046) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352149) (lf 140754334187576) (lf 14564352149) (lf 14564352149)) (node (lf 17114783959) (lf 8560117995003019984918) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368998033136959498) (lf 1144040757645852677) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93696104730989123407855654) (lf 1135024762163740750) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 745551) (lf 6789122472035066576908) (lf 745551) (lf 745551)) (node (lf 3227913) (lf 8117360113933724549152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3260743) (lf 990906278371622950) (lf 1204363)) (node (lf 855771350710796430) (lf 7896017207143898185774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441185969646010400) (lf 140754333843470) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 909421) (lf 6936804512115580141582) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 981871589245796382) (lf 972891881338503228) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 1026919677798498356) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 1022420480512458788) (lf 14698504387) (lf 14698504387)) (node (lf 141303419347177) (lf 1153029266679037972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243022085866012676) (lf 1035930177802911802) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 7583703057) (lf 9298077849736501100602) (lf 7583703057) (lf 7583703057)) (node (lf 5973401623) (lf 1130531062570352702) (lf 5973401623) (lf 5973401623)) (node (lf 140753059381432) (lf 8560262110191096102934) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 120409073901723) (lf 8043564129339985739806) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 8855419057754612645974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523472927) (lf 7010555458514021908492) (lf 8523472927) (lf 8523472927)) (node (lf 3178773) (lf 1153024869437767712) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3457381) (lf 1153024870511509552) (lf 122887)) (node (lf 12013854883) (lf 8486340039101441851438) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 140752723279892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958091) (lf 936857583674245134) (lf 1958091) (lf 1958091))) (node (node (lf 81605370651179753903570950) (lf 918829990421299246) (lf 1153049060707205182) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 9298185932829023305780) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1022424878693253158) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 6051252714582900473878) (lf 958515) (lf 958515))) (node (node (lf 118208171532435) (lf 126452897726542) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 9298140900131284402234) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 124809066971224) (lf 5973401673) (lf 5973401673)) (node (lf 141304224522429) (lf 936852086921330714) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684894349) (lf 86866653528094) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860085) (lf 9298239996915272777818) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 1153025967607234572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 140751448309792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598057) (lf 3408241) (lf 1044949474571255856) (lf 598057)) (node (lf 8412526037914533249156) (lf 9371909855430677545006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520195) (lf 1022405086678351898) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177933) (lf 6051252713483388846100) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 837768495797583924) (lf 140753059315816) (lf 3288473613)) (node (lf 1062952877965000868) (lf 981896874993221686) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1080978823225868432) (lf 1022435874480783408) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 1080983766396960858) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995749) (lf 8043744298613848326220) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224362949183415074970) (lf 936826797213990924) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304359002353) (lf 8560027928508030550048) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 34636831121435) (lf 918821190637289502) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228309039) (lf 1022408384273760268) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563297027211302) (lf 6493929531958414721038) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 1153024869706203172) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 1153022670817132582) (lf 548875)) (node (lf 105014166282395) (lf 9298140884738121613342) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650795946142) (lf 1022413881966198798) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257893) (lf 8560009904213916385294) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812045835) (lf 3383707) (lf 1044949475108126776) (lf 1812045835)) (node (lf 3288670245) (lf 8486340042399976734772) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1022424878290599968) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 8117360107336654782484) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 126452897726518) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221903) (lf 1135032458745249846) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836805) (lf 1130512370738184252) (lf 14832836805) (lf 14832836805)) (node (lf 17249001657) (lf 8560136009401529499670) (lf 17249001657) (lf 17249001657))) (node (node (lf 10671579275) (lf 1135039056419192944) (lf 10671579275) (lf 10671579275)) (node (lf 3825655861) (lf 1135026961187029070) (lf 3825655861) (lf 3825655861)) (node (lf 1040471) (lf 7305631306099873546252) (lf 1040471) (lf 1040471)) (node (lf 3178765) (lf 7010591498306157215776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3391821) (lf 6936804530807277813808) (lf 1597587)) (node (lf 270367) (lf 9297969756748374245422) (lf 270367) (lf 270367)) (node (lf 1597507) (lf 1022408384810631188) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 1153022669206519822) (lf 909411) (lf 909411))) (node (node (lf 1207006482650996740) (lf 1080950779503951879) (lf 8117540273311982485564) (lf 1207006482650996740)) (node (lf 8560118009301034123428) (lf 8043744285419708792884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 114360215953444) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 990906277163663380) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147925139) (lf 1135009369739460666) (lf 12147925139) (lf 12147925139)) (node (lf 16174686383) (lf 1035930175722340410) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 124808530001988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 936836693758312474) (lf 1007707) (lf 1007707))) (node (node (lf 10805797005) (lf 810734797969588254) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 9371972927815693402198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241853473) (lf 1153018271025725452) (lf 6241853473) (lf 6241853473)) (node (lf 3293461) (lf 7969849211738563002400) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3457383) (lf 8117423173124600873008) (lf 1171591)) (node (lf 55528894308389) (lf 8043699246124900122670) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931139) (lf 1022407285433204758) (lf 13758931139) (lf 13758931139)) (node (lf 2056395) (lf 140751448162318) (lf 2056395) (lf 2056395))) (node (node (lf 96217938927759) (lf 981880385338818606) (lf 140751448604740) (lf 96217938927759)) (node (lf 12684976293) (lf 9372026952319524274228) (lf 12684976293) (lf 12684976293)) (node (lf 8707854109071898132620) (lf 1022435873809694758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 6936696430122569564182) (lf 811091) (lf 811091))) (node (node (lf 963857191877664902) (lf 139647037456462) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 837768498751226002) (lf 9371972912422530613306) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564384921) (lf 17181573219) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 1153025968546758682) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832279693) (lf 1080950779504148510) (lf 14832279693) (lf 14832279693)) (node (lf 12685107381) (lf 9371981942711529554020) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 972891878117277708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 1153049058693939232) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3539313) (lf 1153042462697816112) (lf 1253511)) (node (lf 88858040197222780681601030) (lf 9371927869829187059758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 1022424877887946778) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484301) (lf 6936696429023057936404) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 981883683873701940) (lf 11879456911) (lf 11879456911)) (node (lf 1062952877964951692) (lf 125351037091894) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5839151123) (lf 140754334122032) (lf 5839151123) (lf 5839151123)) (node (lf 8389566517) (lf 6789194535126662774806) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 1144034161046044762) (lf 14563877015) (lf 14563877015)) (node (lf 101716973625493) (lf 9371909871923351961676) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369947) (lf 936830095748923404) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 7010510433512864399392) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 9298077834343338311710) (lf 2214846487) (lf 2214846487)) (node (lf 8523341871) (lf 1022421578413490188) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 7231799294908138962958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 972891879727890468) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8560136018197622521894) (lf 1138821)) (node (lf 87421577519247) (lf 9298185920734395400222) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325425) (lf 1022424877082640398) (lf 4228325425) (lf 4228325425)) (node (lf 15638257865) (lf 7305658328797149446158) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3539327) (lf 7969849227131725791292) (lf 9597722763)) (node (lf 7046832169) (lf 918833285265195060) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1022435873407041568) (lf 15638143177) (lf 15638143177)) (node (lf 1144046262788341934) (lf 8560117993903508357140) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161207443) (lf 139646903238710) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 1135039055815114806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960776290500) (lf 1130531062436134972) (lf 120960776290500) (lf 120960776290500)) (node (lf 17248887001) (lf 1153025968278323222) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698111123) (lf 1144052852743716988) (lf 14698111123) (lf 14698111123)) (node (lf 12416622761) (lf 1144039658134208590) (lf 12416622761) (lf 12416622761)) (node (lf 1040415) (lf 7231862344203410636812) (lf 1040415) (lf 1040415)) (node (lf 3293453) (lf 8117396142730743578656) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3211609) (lf 8117396151526836600880) (lf 172037)) (node (lf 10805829777) (lf 95662746550318) (lf 10805829777) (lf 10805829777)) (node (lf 13624713411) (lf 882786897469407252) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133264657432618) (lf 8560136005003482988558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 1144001175697211422) (lf 1153049060572987452) (lf 13758472331)) (node (lf 3959775243) (lf 9371909858729212428340) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 140752723410980) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818464107210014896) (lf 1153049057888632852) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1482901) (lf 981896878013235276) (lf 1482901) (lf 1482901)) (node (lf 16174686353) (lf 8043744288718243676218) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 140752723673156) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 8560027925209495666714) (lf 2056411) (lf 2056411))) (node (node (lf 12684845205) (lf 7896017198347805163550) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 9372026971011221946454) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811075) (lf 936849886958518284) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 7305793446681575456800) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3260777) (lf 936856486444302384) (lf 139271)) (node (lf 10773348927598900822020) (lf 1026916379263615022) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369609413) (lf 1022420479572934678) (lf 15369609413) (lf 15369609413)) (node (lf 7584194661) (lf 5903633724897170210836) (lf 7584194661) (lf 7584194661))) (node (node (lf 783705509597364358) (lf 1035923580867362862) (lf 140751448621126) (lf 783705509597364358)) (node (lf 15906250917) (lf 963872580610506806) (lf 15906250917) (lf 15906250917)) (node (lf 12322920480632667160590) (lf 140754334040102) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056439) (lf 936836693489877014) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 1080981567373705302) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 9298239979323086733370) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869851) (lf 1044959922616074328) (lf 6241869851) (lf 6241869851)) (node (lf 141304358953151) (lf 1153049058291286042) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 990879889287708812) (lf 837756397344473118) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091061) (lf 9372081023002843512934) (lf 16980091061) (lf 16980091061)) (node (lf 1062977070778040484) (lf 1153040261258608652) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227943) (lf 1153012775078117412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3252619) (lf 8560136028093227171896) (lf 1253509)) (node (lf 127005338443943) (lf 9298194936729743179822) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 1130531060154433562) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 936836693355659284) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 1035926879402246196) (lf 14026940557) (lf 14026940557)) (node (lf 34637904994343) (lf 139646433083446) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 1022425979412856888) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 936845489583030294) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 1135032459349426276) (lf 12416458905) (lf 12416458905)) (node (lf 828761849185206420) (lf 8855464088253328293964) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353243) (lf 6789077436038792790028) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 8560036935707285307424) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 1026907583170592798) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705591) (lf 1022435872064864268) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 1153003977508569102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473719) (lf 1153049058962374692) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 8560145025396877279270) (lf 1138823)) (node (lf 7010483411371519295630) (lf 9372080983420424912926) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094107681) (lf 1022435872199081998) (lf 4094107681) (lf 4094107681)) (node (lf 15638241449) (lf 6936768483318561112078) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 86870478929950) (lf 1153029269363392572) (lf 11476787339)) (node (lf 12416524455) (lf 8855355988668131672116) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 140754333990944) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662171696) (lf 1153024868632461332) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220629) (lf 963872583899070522) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 7896125300132025040954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776175764) (lf 1022425979815510078) (lf 120960776175764) (lf 120960776175764)) (node (lf 140753999036632) (lf 972891878788366358) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 102815008776339) (lf 6862972508620426952734) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399019) (lf 1144046255204073550) (lf 34638710399019) (lf 34638710399019)) (node (lf 8523571279) (lf 936839991353720844) (lf 8523571279) (lf 8523571279)) (node (lf 3244303) (lf 936852087323983904) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3318163) (lf 7231970450385677025328) (lf 1220741)) (node (lf 11208532131) (lf 1144009971319881774) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 972858890016981012) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 8560145012202737745934) (lf 1941707) (lf 1941707))) (node (node (lf 1679501) (lf 95666437537838) (lf 1044949475510779966) (lf 1679501)) (node (lf 1400971) (lf 9298140896832749518900) (lf 1400971) (lf 1400971)) (node (lf 130306155323589) (lf 1022420480646676518) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818463007429755056) (lf 936833394954944534) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84023517438318590189256710) (lf 1135019265344110668) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 9371909862027747311674) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1022438074980466758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 936845489851465754) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832607387) (lf 8855247890182446678046) (lf 14832607387) (lf 14832607387)) (node (lf 9224227823600260169882) (lf 9298185953719744233562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 8560136003903971360780) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3391851) (lf 8560181059691454447664) (lf 204817)) (node (lf 15369281699) (lf 1144009971320078382) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 1022435872735952918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 7969669061156398088212) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 1144009971790233646) (lf 1044953874765250648) (lf 1140973581)) (node (lf 12684927117) (lf 1135009369000722486) (lf 12684927117) (lf 12684927117)) (node (lf 114912656949392) (lf 1022424879364341808) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056419) (lf 1153009475603660822) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 1035940071326990412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 120410684874907) (lf 140752723869788) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061709118619838) (lf 7010501426313609642016) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 990895282853150860) (lf 8486340030305348829214) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228341815) (lf 1022399588180606988) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 5534689832924518449166) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 1153018272636338212) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384593) (lf 3375485) (lf 1153025970560024632) (lf 1384593)) (node (lf 1035920284480454790) (lf 1026919677798301748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1022408385615937568) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 7231862348601457147924) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 1144013270459334708) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34637770711055) (lf 1135024762163740726) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 1022438074040942648) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 6936804516513626652694) (lf 2089207) (lf 2089207))) (node (node (lf 50031738740763) (lf 1144039658738401380) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 9372081008709192351820) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810637) (lf 8559982881516640485388) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 7010555469509138186272) (lf 3547567) (lf 3547567))) (node (node (lf 2080595983) (lf 1144001175227056158) (lf 2080595983) (lf 2080595983)) (node (lf 69823216672799) (lf 140752723214348) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454243913) (lf 1153006176531857422) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 7969786164642314584102) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p35092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x248e4bc864523f2248c8fbc2a90c461ada4bcc6d70c8a188435a892589261c7a491d1f30f92194432291f70d76248c4bb8979011203dc17549238e72346c67783c5084224944918c9f240f03ec04451f7a3e61f2439c92071a360f14492892323ed481e8f9897712f247da8fcc7c90dae1c8468d8d07083a47e4677520381720baa8f9c7c90dae1ce46b08d1b23e61c8c6838179083e327a8f9c61b073247cc5a683c3158d47ce1cc861b23db0f241e28a8c9ac31b5c38f817b0e411f2636b87c90e46481c6b08179193d358690386d70f921c84310862323e647b464f8d552406072c6b052078dae1f243908d07240e3552904c79110fa1ed2903c6b1084633ba902c5891745480e39b856f12c2136c2b98b70a403154c391496192c625840444b838b36167c5c1512184da1cd439c840b224147f6034825323f744a43c25121850233123e4c7c90c2247cc8fd91fd19de0cbc1698cb9050e448466b51fd85120a3c66b8cb906d6062a8fdc7c90e3a188415691f323f647f464f81c303961b8428c51ffa2aa14628feccef01d2356c0b286450d7647f40e88c49006e356c370851b008612f422c84351a8a06fc026847b18f601a408287898f12048c43187aca3fb191435d86e10ca2145c28c836d02e6010c0e682e904ce00c4011845909b602228fdc7c923f31ac46aa51f7866e02223e4c6d70c8a1a6435b86b50e3e0aa407e849302f6359416c82d3180232e401a829323ee182c429887d0f9209641a8839aa3ef11f42408d451a72015402180888f9721dc3e551f592f625fc04451f38dbe191430d86b705a6175a8f8c0f1011147be0e982e8a3db1cd45e987370b122efa87dd0fb084947ae0bd8088a3d3167c5c351e7865e4796347831aa3c70a3c12851e181f608e404284e4a3bf064487ac3d121e947761a6834b0941466e39a86952335476e39a87050d221d728ecc2b504a144063999100a3af03e411c51d582f60aa48e9c0fd0111202640b8808a3a3124c29d51cf8fee4736436884ea2d31cc41fb9168a3971cc41a083f5074d472644688010e5a1d5436683a6a38f138c43f511f8e620f7c8b450fd8e620f8c0bf90fd075218d488f50fd87c643f28b8c5b522e1471607780d4a387192c3728566a38311742f151bf889e00ca8dec5fb0d3946ee2488088a373128c27985750acd457e39c8861077a43c41a5834d23291efe43d87bea1df457c03448618e72194c16282c721dd1ffe41f87fe8c6f218431b51b78d1a1d6a8c9c7070eb5220639c86e906960d348c985688ef71dec44051b58dda1e063c0887f0e7d46ce1618654a363115c26451af8dd214628d6c7390586100c34a83b70dba1d8a8d4c673235146ae15e83d1235302fc175483b911e20ea8d3c68d0ec12106440888310211df63be8840a34b044c0a851a389ea13dc01945418e7210143b1453b8a821b6c29d43fd8d0e1cb437b83fd0ea94686396873d233f1f8c8cec72d0de619fc3aa45e78b6a179a8cdc4030eb94666150829b0bad465e2de85c104f921763c0885d0c6d46562549193894e00ca250c4a5094200ca8c8c84d1125463e2df85c10065463627c8568a317221c418c86d106146260cf81a30065461e34e91859102220c4335183a1f221928c0c4f10a7d45fe33c917d8e5a1d528b3c73922cd45ee1238282a2f316ec3369144a2ef02fc17447e3a2ca22323bfc77f0fc545d620e83868fbf1f7c426c879109945ce159830090bf217c31b517188ba179a8b7c2ed22db03d419c516b817e0bb28b4c341074d20b6446888f1059459e0c883bea2cb223c43f47e190da1f828b1c27b0d2609fa8b0c05304f61a4c892515f90c61e222f4c43508dd0c2602985e9061209f20c5c041053608fc133418989f2158a088c18b00160622087c111021e1baa8aec345076d456e36e86e90a7145668ac8f7b05323e228acc295052e3e628abcfc109063f128aac03f02e602228a4c0552291454e2dd85bf08b145467d5847d1f65453e14e829b05cd45368a38fc4a297452c7df84791f75452e23e84811f6d452621c846ca28f12047dc50eba1d611cc24284870991451639c82bd0ca93d667ac8f77050e3d9a7acc28d05263d628a1c289052e3dda7adc29705263d6a8a0c053053e022289fc4090d2a1032000c00d00020a44128513d857219cc89dc4a30ca944e624384e4a26f1ab4273513580aa122c04451338c1e099a898c5bd0e6a1c14375512f86f20e6a896c1ad03620de2895c36b073544a643e87c8a24b0a6c892512782ee08e2892c053047e09fa891c0f501ee3e0a890c053053a0a0288fc6d30ab5447624a8088a23706943a2862990fe1e044008871074e18cc36a41a58c5218b436a83a710e621e440241a18342069401944e3911e20021d7c72d06821bdc1d791050ea9137626e808109c5446624d84b4a1db43b42b45111871e109a5ead11117a9445e1a28378a1ff1ccc87f51158ce21ccc1ed90fea22716ec2ea51118b262e6240ac77f1029443e247871ea1e71ccc879510d8e8618b41d3510b84ca44262dd84570bb9441e39c82bd0779441644888039106200a881c33f074d44062c08748a1ff16043a8485f9106217a87ec72f02fe0eaa87dc80f21f3223c44650f7826e0dd287ac2bd077543ce3388750a1e3159c37483bca1df159c876c4ff0a0200ca875c43908e9) (ReplayFast.packedGroup 6 0x1752812c7030e45406e381854b0e4540262a5853aa00f1c0c29d853d087611ba7e9c4f10a3534e62c98589171d32e60b7816d0e45243636e890b8e3e1c840bd839a9203142437548f589e61baa478c0710046099a471cf311db607dc70648c38aa21c7a3c0c72b0f0122fe2da86830df609b42f248bd8e56459244cc6ed0cba1cfe395873e911b16f491c406ba44a01aa400cfe71d3e0d5c83c406ba3f6010c6a286d700d632e436c85bd111a402469c88011a51223636c91b70815213e1e082ec8eab00fc0208c35194e0d5c678406ba3f6010c6a286d7200e2264427875300d6006c03c880104f6102c91c90210eaa234446188d30cba1bb41e292348eab1d541e2892704da24023aac6870e56242c37b826d0eaa25cc446865d2369213e44c80431a8a01ac00d807904f648e442783eb07de22fa427c06b00f2006c13d884f11a2234c45e865d0dda3f4c1e09234909f213c91488f4909f1a1c379919d112a21b442788e31fa60f0448648e391e2238c13690249fa700fc0209116921b467444a886d109e1bcc343890b04da409480c83cf11e1242e48586ed1219226644c806b00f2006c13d92390086351490a8d3980d601e400d827b0082010c48b88df12f62624205893107ce16cc34186fb04da406c7e983c50566171c88f8d390bc9226603b8075113248f437f9009080a08e244cd23d0dfe402401f80411132489c45e489980d601e400d827b247200fc0209241244e23d41368f79080a08bc44c5241807e010491388e2a47b00fc020922711f5401e8fd80431a8a01ac00d807904f648e4803923d0ea601dc1a880790736102c37783c9100224341c7907ea47b01dc1a88079073648f291fc7bf030948f637783c9247a234445f88d30cba0fac91a523d87921bbc1f7890d071e0f4483c490d9216243432e92349fa326241f3833d071e16cc34186fb04da3f441c385f90ff2179440b8850a00f01ac03c801b04f648e403b835107361b5c65c9215122e102c46f898907ce401a91dc2b3223d1d063958740a2070acc88152398c221c0490b51c98d161ada8b2c73f22ca472241ac86d106920061f783e511851e063c08800a46f222c40a8424a46b1cac8cf873ea46714bc37552318e3a146a917c65309a148b61a786eaa457072c268500784da0e3c8034cb9807a010465c5229807e0104913c345079e0de2912c03d00820cbc15c82e8a4470cf41c78386a443192435d521f8fc2201a90ec28719a548469088068a4370c0c18583bea43301a490880ae99730af465c50098d1a1d727e8c04100863f4480685c72011485e34585f0a3f71b5c8fd8997242b1bfc8db520f89c6203a8fdc593129940962d9804100863f5c2f285c72049356e27985790a3935162dd861b0ba932e61e882ec8daf355436b803d008232e432886b105d1341e2a58538908f21b4423479b808e21ec3cd80c68bc719fc2f1478790ee1e1c03446d78dae355266bc06923f60942660c6ed0cba16cc1bb8375049a0f042e5873f18cb211443c888492f305b40444923860a09f23e4ccc50e521c8a3d9c87b0f651ca60bb8cc08daf1f244918cb90c4617e44bc86b11a0e483c63286d70e461bb432e85b30e521b848aa851b0a3210fc2b585c9108a21e4442873c8f131e240344c659ab633bc37086d70ca21914028804f00a601546328c2719ae0c646a2853f05f214a446647a990fa1ea2907c9790f9232e44918d070d6217e406e80f701f603c4376865d0b661ca46778d5b193e30046138165006a0234023920f0e7a221c43688470b961724147847f242701a405592118f221e12907c6ed0cba16cc39486e10ad6145c21f85c9108a21e444284210e7d341e358871d241e03ec683921119dd483e38e86b10c46341c677920f011205e4908c423193d483e322804f0ca2014c18c80511a0e33bc6328c2719ae0e0417c88c0a41b040c09f520b8b0a161c2c48b88a3f334ac5d5858d172134ae2c785931701248e49186d70e46152c69551f382de0522491c9230e6a1ce46b08b5b23d30f7c58d4d658de61bec58d4d178712343e44987f590f21fd2491ccb90e3a343c308862312f2345c491816d1ac9345e3228d0f0d7603c40368cb90e3a184431189790dc21b5c32886451a2e0c6413f803108de14e469549238e6a194432280892282013c4cc8319124521ce43c88730da9448643d879a9acb1b8436b853d1a571cdc39a859b17962e842cc8bb88b37166c8f48ba88b37166c2d18b8e9a2f1cd439c8d2a9a1f32e430886230e6a1ce468b8d611a1d34ae2058d2a9ac30f941f58ade92471cd439c840b130a237448a83ef124534e68e688069a2f0cbc39a873916b629e41f08bd71332448458d479190fa1e42687cd2b065e102a662c179198303e40444cb98f9225e436f86d70c8a1adc35a87211ac20aa407e8cc5197202248a080550be233044c24cc5998a32e602080431aca32e42e38d38998b03f436b872105520c846b080892282191436f86d70be20154376865d0e420e3439a87290e723304494898d078a0f9421288410e7d33066b28cd70bc23512491c26d19891f264bc86df0dae19143e491f31246186c35b86b50baa1c842eb82a901fa010c044914119821ce468d83c9078a09944734cc18c8a1b7c36b85f100aa1ce44c2892f19820f0c13288f89983345c66085e11a1d)) (q (ReplayFast.packedGroup 6 0x4b4e3c3879ea5a310d428d52cf867a2a42966c65305d54b2e1a083a8a59305bc0a7521982e2146a4e7d219139d4b1e09b8518a58b13c428c52c3889e145a960c07d09cd4afe1a28374a20f0f4488352bd8f521e0a95dc2650bbb19b42ee52b9833a457a95bc4a325394ad62b5867107b61d42959c2bd076d4ac6251857b0acd4abe1a286eaa55b0ef4955c2c3081d49f6099927ca5531974376873c8b07160c3a852a7857a4572952c2c525470b1c8d152a184ba0b9a94dc701253515d62518574a53f1c14348875aa53b19cc05f84cea537183c2f785f50c721a4c94ad199252a09ea94cc4f30a2d1f8e3f1873ea52f1a4c2f75295847e175a949c33f078e4a3a948c43508d946fe09b8347237e1472947c73f251b471c1d4528b89e2145a944c4f10dd54a1e150827aa50b05cc1cd5283888a203403452818912122c38f45d58c3a175293fc09d01a549f60858148a4f7044c93cc16d029149de1568624a4eb0f3c1de527385520e6a938c7850fb609ba937c31b063a0b0413f526d85860eda935c7d3088949a63d98778a36319ac8d85267813a0352932c69524c71bfc3ad45758aea49862798560a4bf1a548c9525d8b760ae4926c66d0ca9492615c8654a48b15cc90dc6610e7945ae335916aa4331654579520d8cde160c3a451e39c2207b46fb51d9855618928e0c113029145ae22b9112a26713e42b0512b8cba1d1288dc0ef01b1443621a8470a20319c48805103806a4862660c72b198143c61529132a1db1cac88d50eb8e564432491c32d249118ae39b90ec834b18ac0d245d58b76175247ac6f92381223e02a90ea91071ce487843af87ee0eba43ec5b5249921ee39b88f490f31ce490d48778e62440a43ac0492419178e2da85e290e3014c491472985521ca2436c03923b121ae01c91e290c705b41cd485b8ce645aa42cc49309bd215e152912a87571cc41d545c98b66172212bc03904ad094e01c825284ab00e412a425180720942223c03b088d111601d8444889300ec22440ab806a02aa056c035015902be01a80ae828301240a0413f809204fa0a1c049028504f6024813c824b00dc09240c5808e0312064c0470191031e02380c6819b011c06640cb808e032a138c04b04e109ce025827284df012c1374129806e04a2225c03b0895096601c8258824f00dc0934123806e048a230c04d08c1118e026846288bf013422f4465809a11922f2c5b50bc920be441882e9087220c421478b911e1e2a424c88f10911fc644787f08eeb218c3ba481d90c620723ecc8630fb11f3643187cc8f2b218c3ca485590c6215a3d0c8630f41209e43188268ee721dc3b9482590ee215240dc87710351f5e43b87d68f6f21dc3db47ab90ee1eaa40bc87710491fe640b87f88fdf205c3f7463790da18da422c86d10d51fb643c87ec904321e4422480d901a208241fc80d10b520e64068838905720344154819907e21623f4c83f0fd11f6e41f87da8f9f20fc3e7477190fa1dc23e9c87d10311f0643e87c08edf21ec3b7478d90f61f4a36ac8750da91e2e43886d480d31e3403447858f1601a23c1c78500d11de63c18068802b1de400a47758eea00523bbc77700291dce3b980148ee31dc400a43a78e620e9a1d4c73107510eb639883ac8e7b1cac39e47458e561d123a1c72b0e85156e397855a8b9716cc2e545cd8b6617322e7c5b30b9d485e0279244a3e701448f951c5809e47128d5c5bd242d1cce33991aa8daf1ccc36b50f58e7243d28efc73923bd479e15c91e6a34f1cd48d351b78e6a46da8c9c735232545ee029917a86130a741845161853645828b1c05322c546662dd91988bd301542f451a580a246928c6c7372319062639b8188a2bb1ce48ae512381e6448a13dc05304f509f6029827c84ff014c13f428380a60a0a238c05508e111d602a847488df0154237446d80aa11b2239c05508e51d7e39a875e8ebb1cd43ae47618e6a1d823adc7350eb51d8e39a87628503014c14045658e6e15922b1c7370ac50efe39c83be8ad31cdc2b445618e6e15822b3c7370acd1d36399874c84971704125443d8b7e10f206bc04f01ad036e02780da8bef16f42fb414b80a2052a0a6c051029905460288150829f01440a740d9809e0362069c04f01a5035602780d4829301440a445d78b76175a2edc5bb0bb517d62de85f48be716f42f945f18b7a17c22f7c5bd0bdd099e020826688b3010c22c43b78e720eda1dcc73907710eee39c83ba877b1ce41de45d98b7617622eec5bb0bb91d4639987508e9f1ccc3a7474b8e661d2a3a4c7330e91492e027924aa4831cac92052278e56489a8dcc737237123c602088f09a8b198c6a252258cd248928e1c7372385465e0299196a2a7010c8a9476f8ede005292dc6ff0e4102860508654824301a409087a90f09496681d83811df9495e23885bf08761baa92ac6eb023a493a929c64d058e0b14375925189f613f4019524f8c9a192c053918e9de33fec81783811de1428e7d390790846411a80ad0a30bc24052926c67f0bc9492e0789244a4930ae407880f70632449417452478db21c7a922c0a101a9490e0278053063149063978731168d48f62dd85d70e420a9448552398c361c7a913c72f0e5a2f2a803d007242b015429d51fb8b6616d45e651b58de61bd45d851659c820be4810510f8b26163c5c345d5a21e) (q (ReplayFast.packedGroup 6 0x4d241538089020200bc05480c101fe110c7d584791f52174c9a78458888713dc73884771916323422185ea8233046437545eb854e00b401784710bd6183c375834904cd17b6220810100b63d7c02093551f5e4d2423b8fb322a212047d68fa90bda4dbc70445ed804e008407880d701124a442f4869304ee14cc2f8444186d2016c7af93551f5e11dc2208fb322a212047d68fa90bda01fc14d92910bd214cc8d584e48edf040c09145eda2a23ecc2408fa91f5a01547388041269211dc04480f11c124a44221d3551f5e019429085351da2040c9b0444180b63d7c15393551f5e322c64684411f5611e47d485050ba61c4437582430886099a220d3551f5e1c4402d8f5f06d211041a8876f1f52016c7af82a72692010489a8fad01e238241b48e7126aa3ebc23b8c8b191a4dec2ef85ed1ede4d9c37585031f6212c49ac9368a6cf016c7af844386ce0d8c22150f18f561f9a3b7c0551ce201049aa8faf00ca018c6458c8d0a0a10d4375812904861eb40198795011602aa220c05b1ebe0a9c9aa8faf191632342208fa90a0a174c375852f8486099a220c05b1ebe0a9c9a48041226a0da47388fad01e238242208267011a4d547d7806500c611dc05587930f56048c0818ed10a6a183c2394441811a016c7af93551f5e018c033847719163234018823b047e090c7b786eb05f2140c2978fb108e212c42ef936686d3016c7af93551f5e11dc6458c8d0882144c2838fa9090211e47d98fab26f617ac08786eb04860da487a834e88873e7420e8f8e8883016c7af804126aa3ebc23b8c8b191a144c2838fa9090211e47d98fab026e06dc7ce937b0bd61bac121841d21e23e3a02ec54b08e1016e9c08fa908f23eac9be876f088639c49bf82a11ede08f41568f8f26aa3ebc9a4806300ba016c03385111f6212c405787930f9621ac129835308823e7409681b71e5a023c3b9810726ed4e062218e7126aa144c7d7537f807e4d547d79349226a3eac23c85131f511e5e032806300ce09443e787af0f2e4dd6092800b0155110e9be876f26924dfc9ac84431f5611e47d491bb00a2013c7688e0902064dbe046936ea6b30194031800d00224d62221c76f26fa4d2402a937f23763ea49aa8faf00ca110c3d693748887018c03387950f9a02bc2218252a6ff019403382a1055a3dbc7c7823d06ae04a49a98250a6fb4d547d7806500c6019c23b8fb322a212047d484350a2639c49be8793015602bc005800d095a048c22c87ad0b861f34129537da6aa3ebc2408fa90a2639c49a480650f56048c080810326ef3b449b9c53502991dbe3b78fb322a212047d68fa901e2382404693551f5e11dc289936f1ce2040c768853525211dbe7d680f11c120234031937300fe4ddc7d48fad01e238243b7801108f23eac9aa8faf00ce11dc129844326f6177c2f693691edd1dbe04684791f564d547d7806300ce11dc05587930f2e1e3c3e587e90ede094c11e8f6f0bda4dee2a584728edf11e47d5806300ba016c03384770b8611043b7823b047a3dbc2f6827d0c4a0bc434c8328a6ef4ddc04693799c1203c47d65377a6aa3ebc03280630a2639c405587930f564dd609483570e3a3e3a9b9c7cb26e31e4c055536fa6aa3ebc03280630a2639c49acc0ab2612048a9aac47f1f5211ec7d584351f5a120c7d984770b523ec425e845926aa38240789358a6ab11fc7d48fad0b523ec425e84831f6611fc7d4847b1f5610d423b84590ba63d7c2e18fad00ce11bc9ac85df0bda03f47b78f7f047a0be49aa536d847a094a9b5c10502454d56138935504a54da6031806705f202349b3c271015a4d963c887d4a69311dc2a98faf1f5a01f424193491f654d8e738835726ad4d86102935f90ea4d763da935b8f52048a9acc46f0c1a13829abc06500ce09549a98128a6ab1e343e353538f9e1eba9a8c08d26894d3e738806500c612b42608d8b011a048c98480aca69b0494987813ea6970d24019534989ca1ab47da5347811a03229a2c0c7267f4cfc3ce53438e2e3ed29a0c107030e04fc3db87c2a67f1e44056533d811e02ac0c387bf0f1d4cee04b80eb01a94ce636486d1266f45f499ad105074d4cce15e910707a20d141a582eb05da4cc61518266a30f461c39e532f867a0e3c1ad532d81f2449a8ddc04323752ec659c83c517614cae8d1851aa65331942e453278126031a73fc037007600e473f53258f9e1e1240cc7851032182a991d2510a79178e379919d2322178a990c11d00654436242910ca63f08f4128531d8dde2ae2902d205175d468637691a0a63715fc28c52ab877a4aac1dc5319857a0eea98bc27f06314c560b5814ea62703b47195311824a4c3e3d487b4a61b1fb41ae530587d24c128d2d1a51dbd4c2e14990eea6131e543d643a9867e0f0c1d4530780fa0ce2982c13b0dfa4bfa981c6610e854c06089814aa5ff0e3c19e8388a5fb0af41e883b6a5f70f1c43b52f985720baa97bc2b906354bd607280aea5e709941bc52ad879e0d1495692dca5e30f3c8ae52dd879e4b72929c34524a64572888c3c922214bbe1518338a5db1a442fb52eb8e121baa974c6ff0ebd4b9e04b8032a5cb1c042fb52e384ca0dea967c341259d4b8613285d6a39f473c1c352df8b6a1bec43952dd868a0ee21fac3f516b14b6e09b851aa5b317e42f852d78dde1d0296ac78b10fd) (ReplayFast.packedGroup 6 0x496c8728dd5006a144428786ff1d66433c3ad8473095e19d486b869f009a10c423c886910ce208442f809101561e4c40b87ab10361e1c230812908921804378824f0b954d16040808706723e2c83485ad092641b2728c0fd09cd375e3a786991bae39442d6926524b74d1492d8081010e124c19c9068a68f130c2735345a0da3ec4870525b8dfe496c834930781ee139292dc0f5269d39467c580f524ca496a6ebc74f0d32375c1198f8b1b2a3f1c06f8e110ec23ec26ebc74f04d64d1c9aa8dd71b2a394470851a581064c1a799c13d002209ba728c08d268a07840ff8205234a3cca6ebd3550d3208bc2d68dd726a2393c9b08e509baf37546eb936181fa4d5e24984e4a4b31f2c3eb823d24b14d5607786990ec2496e19c82a90556496a3b0c69506161d829a3c74f0d3236bc7c5822f0b5a41a4836849326a2389446ac0f109c91d3e135929f11aa1bfc932875f0e9e020407c80ed08e64d1a529ca530b22268a9a3ce4f20d2435c19184d514a6164429689a304263c923a7c6ff0eb6191c3af926511aa09ac34c874f02f208e40f0820f0426085472793470aca376c1919069269f0ce4154934985561c829a3cf5501263c940e481c51baa3acc0aa93470b1a161c9a0534781be031c95bc79d0f2202aa3a7d2650d321d3c92fc33905520aac393474f91aa1bfc3ad86470c9218e4932906906460c9c3a7524989e615e40c98562a45715ec95b51fd8db614628f7c695080e1d828e8c6390c8e133a8a8c673249144d60fd85572679394e40687b09c8b05849b548d5a5d21a648f0840711aa498a6edcddb0b0a163452a4ddb94c2161c52948d58d32137407d84e5091a3ec432386490c7202fc91582ea84d71a64383875f11aa09ac8f080fb0426139424391d084d72354135832706460c848c986470c9218e492f874f9bb616542c3874f05d637540d881c31eaa3acc082933c8e9f071c05f81c9035e43943a7856514da15cc5274ddb9bb60bac05f81c9149643943a7857314b9376e1ed81cb14ba439494e85731495372e271880f084d35a60e382e891ab09ac19091930c9218e446a8d691f8e10845af82a51b0316ac85691ef21c917fe01c85ff0bf647f26b4c8d51f8e235413591930c86497c94f822f046210845af87070a421cd42d690ad21c205ec42b8ff505020e6c815835106da0d8411e86eb10d63acc29887c71e4a1ecc43a4b5f8846424246ac26b064e0c8c383869909ba12b446a879b09ca03c407b8e111b2a0234056878f224203142ca9346924b01fc27248d584d6108c2108231045e1a6426e8327064a0c8c383925f085613943cdc495124910ae94f80f70f3610ac04680931b8236042d581bf1bb51e6e07b80f1095a35a471785ad0b5602bc7288e530f2612f440d8e450e3a39542409103001223542fd8446885703dc2568047018a1e7c3ce8791015e36ec2d685ab1bae376c25e8dcb00761e1c240871d1bb909ae383875f24be148494f8699085613747d884ad226a41b424984e500fe037407d80f101ee3e2c7128daf045e08c404680ad0f261e3c3db9121018e031426a906108de14d40188efd04fa09ac0a1442b8e0e1d7c92f8521253e1a648a890690856037402f83391f8e020c11c81e1041e08541098f551c9e3c9404980df268237542ab81c921c910ae290925f0e0e1d7c94f915120d24d2434c83dd232619d45af865b1f8e1a7c07c886f06722054041828505460a74215842904723fd4815835303c2083c10a823d04a23d5472787c701261e6a9a4c6990b2a3f1c2c380f90672020c15482392122083c10a82131eaa393c792809302b24d025afd25f0d3241a494f91512326191c324863926923f1c94e929f16be497c52580f906720a74571826d20554d2634c8fc701f2072c0e4833905460bb292cc25304a217ec1c78272a30f19648c35151a0d208cc118822f0d32496419c8087050a0aa415582a3053a42448738ff52056107c01c804b215a0b648a88dd501ae00ac045846f0156435c3c9934388fa1e1a92cc0f501de454629085ab0b5a375472790e521c2023405587930f1e1edc89080c70b0e135486b85351e4a21d49a08eb303723d52135c3230d3213742568fb12006012c135913520da124c27280dd01f603c407b8f8b1c4a36bc11885ab011a00d4056906f0f2612f43c3905b090211e483890610a6a1c7492c51358a8a16b47c591e101f6084c27284870a753ec607e84e51f57021c19c4fa9a22221047b7c6590dde0f2439f4f5f908a204a2fec63f0ca60b9a2f6c291007201240ac90ee8bd7017c03087ff0729110628286ea80b7016c7bf844101fa3eb2220c05b1efe11dc2208fa909023ecc7d686b109c9110e33984d088833eb4021805b1efe4d547d7934908ee110415586b1011201440278ed11c12144c7388103269e139a220d151088612b402d8f7f08ee010c9a4805501120a8c7af829d1ede08f41548f8f0882362c7d993551f5e019403180670a2639c41ab9357025217f43d387ad0f1a1e5413880ad05e2022c04680d71c11110e02d8f7f08ee010c9a4805501120a8c7af829d1ede08f41548f8f086a4d547d784590a26170c9b1405b80b6362c220935526863eba220c4771f6612047d68fa901ee0da626084de80b70da402d8f5f00820c849a48477088200842f682a701124de401084770082)))) (q (q (ReplayFast.packedGroup 6 0x529e0bc80fb294b078411c54a38c36198c35b54a18e2a1baaa4fc70d268952763b491a6a937042c10e814aa9334cec200941ca9271e443e99492a92f13cc2b15495917622dc04454938962111400780aca68701349a1549180320084044548f84860d3aa46c017003e0222a45c3630dd5522625880aca90f124c07d84dea90b10dc22c54838e061c042385481809a10c49415137892a44daa3fc06726b2094c3e587cd0f261eb4055800b024551f61b18266a8f705749b554798ba61162a3bc2ff018951d60fb82f9018951ce0fb93268f1300dc3c44461886217842305471843649fa906c669241951be0b79300a8db13c42a1546b807a03cc04454698926139aa33d341030e017c3e28795015951961e183e110ed518e203827aa1f71bdc1f5838f21f645f2187c3d721e50c0e181830f0ca951860828e52a8bf14a409f545d820a0d5c0924785809611f42f0878528b71f6c13954598072056c02484832615515e2398475010200ac06b5455850e08f412a545389e2152c28d545182aa040c0fd935ea89f139426f866709a1513604f830301ad512e2429290a23b03f488e54498126031266dd44919b6108c6785449883e108466c5447813a463aa20c64d28815116027806d063e0ce2616cc2d194a33c41ac8c32a887038460e544185da50bc175543f86aa057c092543d82aa50b6081813ca85350a46a5521da85a487465a543b86b24c7aa1cc7ad024550de075809701a550d6020803d05d950ce0729431811e02aaa17c5bb0b824cc261ac0e3183930b6a178c3506a630b2a17c35506ae329aa16c293051a3282a15c03b007232aaa14c4811a5d335e11e8cd6a84f1784686480b8f56202aa11d4230f0550960728bf4a6eb1e1c3c187930f524dd2a11c7a90251508601b803b1871507e1b793e8a83b025c06b541ba83633ac1448cd2a8370a5c1468cbaa8331ee409f54178d6249daa0ac0df21dd504e3d9813ca7d316ec2e093e8a823171c647540f82ae04faa06c04d0092316aa05c6d90dca16f42df846f0a7d50262de85c104fd501e6a485af1a8d50162dd85c1054e099aa01c2a705d1483619b86baa2a748348a95401897a4ffe2468458a7b700fc9ed53fd996a310c1ab8d00a7f701a4406844aa7f3123407b84c109cd31061ab8c40a7ef16ec2de807300e218929facd01084633aa9f9cca50b8e33d29f8cc9919fe108c674534781ee4d1a9f6c17b01120aa49f653ef83160c5a9f6c2a505d14fae07b84dea5031b6494053e9854a099a9f3c15d051a1fa29f2c6f10b8e0d6a9f1cc8518fa0d5c61453e1993a34142118ceca7bf0cbc35b53dd855a0e6a9edc10d0132463a9ecc5bb0b7a4f5e04280830c494f5624a86b127a703f427253d18336065c01953cf8b1e2cda9e6c18b279719b4889537382de4dca9e4c4f109ee05329e3c29f04fd3fee17f8ffaa78b0a7415585f4a7871bbc3768a2aa783099c0c582a70be10ede1a582c5076d4a1e2fb92870bdd4efe33982eca77b1c3c37553bb81e6133a8afc19d0af6457a9dcc0ed24fd4ede028804f044d4ed631583bc91031ba4440462b8ca60b14163862aa7671bdc8be46bf8a36131c28c46bd8d7e18e435e48f58b6a23d29d8d1c30ca909ae149826aa75f05b40a753ad910e211434d48818ad212a444053ab89f214e29d4c77b0e7d4e9e33682eaa74b17e434d534b85760afc9a553a39012225c8be47678ece1d2a9d0c3eb22f91f9614b80e701560ca43c887e4a73f45f431883a6a73b1c242f7539b8d1a464a9ccc6db09ea1c7c9cbc49108b14e569078424a727115c6a25391847e09ea951c6e924b24a8c1de510b8ce6442a9c7c4a3094e11629c6c4990ac14e2e132866d05cd210e4218866a71305e49c3c0fb04714e161a4812b06e94e0e17782eb04ba0afc019538189e615e4963537f8bf617229bec6ef078e1cfa9bdc19d23714de622b851ca5c319b497052538e72494a9bbc8510ff20e2a9b7c21323e54da608a81170e221baa9b3c1f726a14d8e17f826ea6ab0d5c128534f829a4d1608b81150dd51e9622f882b0f494cfe0b785350295496e081812489a74b9431244cb89a618fc265525986960b141de4e5388f210c40918e530889375e2f082709b03097c5afc66d0bad294e00180ac8fbb1784138846510561f7242bc7b30f1a04f413781e105e2034a3f4c0e5006a012408187888f7b190432984ce8ec320ac3de474f8d221d8a257c7850fd20ca2215c3ef07c20f9c570426b809600e411e85ff04e21e343e387790c06094a127c80d0f3102463a7842b1f8e10ac1278091064e0c8c3a7826b0d32499427284dd095e03c407b84ad03c238446ca808d267e0312257ca530b2a12ba215c09108461084118822f049e0c9c19283230d321bfc932875b0c7219243b084e5085613723b0c5ad08420c845af90ad21c205ec3b0424f81220c843a78085049e3f1c2108b5f215a1bfc3ad86390c921d8642b8d80895f294c2c689a4849f125424986ff0e3d02463a78699012249949a24091812209ac94f869908e6093c27280fd01e2418426a8e24849f02443a786991f8e41a486b82330b5a135472780ef0ec2035c19c925b01160a1415582a3053a0aa46ea80ab21ce3fd4815909124b21e4a048c74f04d64a7c34c8dd7095a196c932934509ba3f1c6a78d53046208cc2d685ab21c2) (ReplayFast.packedGroup 6 0x133a9d8c737033a0b0c9d855bb8e821fbe3f7888aab731a3c20752dd8322103a314c19125b906961e2872b07be0d0437e81a50c521cfaadbd1952b6b192c3755195868e46529d2d3a50e4956cea7c86eaab6319cc05f95afa65e1094ad6c24d06420ba2ad5c5f9071a1c92ad4cb0907ce29baad3ca1107d22c2293ac34524e9569620083baab47093499755a18dba1c92acfc66b0bad567624d8636ab371a2431b5599871e0d72578c67b15e1565e02980550bed565632982e8ab2709bc3ecc7d90f7156460f19340ab1f127425a558d8e0e4eaa988d3110279562e08281248bb319ac2ec47778fb61dda916c02f006248b2ac4c4a9094e53e4019958784ba0dcaac2c3d5017e1ef48d452cb87be4b2a337c67b0d35160e3378582ab0710742118fa4ab030a7c18a55398562447a3efc3c32a71179618087df0bc94b6640387e1108a0c0434e826925b155fe3e78776aa870d1caa1557d8d221c142f855438576550aabdc63f0ca60bb2abccdcb259555de020803d05c92de632d865716f155d608c81aaa277199c89d51ab8e1246aaab9c1b505d93cae79581fb1d9555c612e82ecaadf381c1028eceaadb10dc2554b17962e0c8c51e556b9c1a081476d4deb83de07cc6f54de99bd23b341028e049bd307bc0f98de8aad3395c1028de0a54f0f3495350318cf61a7a6f3c1f31bcd18ae315888107793e3e839903108423e3aab3c67d0d39559630795638e0217c2ab0c4012a9d557e3238568aabb17ec5eb4849909221928add15b23e6150aaadc9ad07ce274a7c2d043082a3e12aacc62b11020efa9d9c3eb2765555e1618401077d555642e8864aaa719a435d555185660d04136838706021f843fb52a185764a82aa7c2c322b94ed60d393b48297042c0a546cd8dee43e4271917d0c62447a1d5c89910fe138c87c86ed0cba4a3c1d586cd0c6245f2aa6c65d0dda172a8cac6e9069246542b454938cfa524aaa5d54927a214062b185650a0212a4019554989fe129c2b05547894602fc221554580660154a97554384ba092aaa0c1912a7f0d1488351cb8e7e471c8e5553d8cd254ee15e82e6aa730e3c1ef9072aa6f0f141598899238e447aa9ac3c50e7e21fc27183e50dee447c31887e2aa4721fc3189522aa670ae43348654aa63122c23651bd864646f29dfc6830bf6524a998c673277e4cc41755513832615a23f1c7e322f94bee9be91c725f518062fd88be8bff18042ff40a58c9e029241bc161106d520623c94808237056408d4785851a1e12a22c07128894e6628293988fbb11f43ee525780aa495a8b4c6f722d14e561e19394a9d3120ca8954938cb253a2a3ac0e529254f3e0499474a6cf16249e7533981be4d9a3f4c1570fd118be3179338aa5f1a44a9753b38cf24eca298c16f0a61541e0af9506a40f0144903545d82be5172230c48108c1517e0ad945ea8770a1ca1d51f78cd247daa8fc15d02454d4606f93509baf0a346eb535585224d52a8ac16f2a3d526e15395148b070f642c1532b825e4caaa4cc0eb293151f6152947ca8f305a4a4d5441892251e298fc287263d507631d944091eb1a0447a536f822a4dba43ec6f310f921d60aa887490e30a74438539185364e429d1c0eb28391d3e382874e8daf18f436b5161847e45822f4c4850bd145a61fb93a322d154be3829286814b046405281aaaa5b0f0c1919394aa570f2419192371edd53e61a494f8a3bb12848ee819507794e561f0939528c954a619792f8aa4f20244458740a36f1bfc8db5525846e08d4044552389c60e9a1ebc3d70e955486313862d266d47ae15491eaaa3f14dc0a645318a620532a8ec7d310a5546e2438472aa33112c127c24f015d143628686eaa89b01240ad8786a6db0a342e3936c814303bc06b944d0141545e38085eeaa2b174c1335513853254460b38786aa1f19a435c550d8076206c3c380090889542e077927eaa134d643cb550786ae04a2a82c2f92891540e0f29448aa0318e432482e6a8ff0194031947ea9ff009422c54fd8f564daa88ec2ab223953ee05280a30ca953e61a38032a9ef03c426f54f58cce1952903c16b240d46de3b491b6a55f1ce495754f38d2a101c3ae54f1a20e4514a77c199032a463aa76c49b096553ae8c2869ea9d30c8c34e54e78db61c8aa72c5bf0b7a1b9436c853929c7121c23745a1940e27fc2cc8a108b3b16745c485a1175516762d2859d17210c7689087b3018e002c09e4315863a192418a54e18b6a19dc42e54df910e211c2e7537f8cae4dfaa6ec65926f90ebe15983aea9b71efc3d3535d82064d723b7c1550edd533617194cca85b1e44a5c535b810601fc11c482388be4d6c411411b872a50b409e411982360462a6bc08d29ad44263359108a9b3155c9a054d781be02b2a6ac23d04dd0066010801902ea124c04454d389120222a68c4c327d5533e34c84dca997124ca6542ef892e530a172c2e50c820bbaa66c2d10ca9532e0bc80fb29214cae0138021003200b499554c98e261baaa63c141298b1d8423154c382f251aa41bc54926b620daa60d3cb04cd52fe04680aaa97b1eac09151db8d2a476c9e38316a977082c0a454b9811e02b2a5bc2ad011152d62bc8564a96705e4a58c0ed047152be0bc8238a85b1ffc3dd535d82aa4d74a1654ad853e0e6a980c20b260152ae076820d24cd52a604680df018d)) (q (ReplayFast.packedGroup 6 0x3d7c21440598f561dcc02c8124acf716142c68aecaceb16142c68b8eace7012c66b56719082571ab0bd1850cdd58063399176abe31a2c94355298cd254a2abac7312c01557e1938782a96f416c2e38fde972316545c854938b262cb29c6d0f907f9127e159849ea563064c95847fd8f9a1ff21d5c3e5075523d62fd88f4a47f46948eb51d5acee486a5a9c657078a59dc44c4b4396861d8a5a5c6f72bc12d0e0c9955e967348fc3d34b238cf619f452f4a8f910e2114a4949df8d1a1bfc8ea4929891211c2493c3232c9915de38187248967249c49484b3222a2d4c3778b4a89674e34591857713be08bc59c8b430af244545a986610ae6491425994b7035a06dc7d18137151d52de59c9497168512ce59c8b430af212ca9c6cb392cf948e622795f08967221c41884f30a3a10fc9c684b2a407145c0e2851aa3ab198c30d94a32472175435a91d50e412d56334920296a353ecaba4b398aee162c4ef4b2fa6121dba547c3c9151d291e24a94b68aef44545238b550aee2ce42d18b2e948f2d4c52391b716a1291eb389673080e291c59786592b9a219c417877b2c2d59c62b9856f2d022c8ab0bc6592cea59c4b0b8b22ace7196437f875f0ec61a545978a472b9a59ec4338b23105e1dec2b9967329d92d2e3768a8f26962d2ab40d5d5168515deb408b55236e15dab40cb2f0b3e58cc5a1567f84920d3a9d0c6f7274115de2bb8707165e1d8c32385872bfe2d0ab3dc76516a659fcae645778aee0864b3d567f90ce1decb3a856f2cfb15d45a1567b8e0e59e6278854b0a7959ce21f9670acdf0e3ca954577ab9e291c5a88577164659bc5a986592ce659d4b3bc887108a5732b3ad2a92ce2115c5a556738ad615bc0c48b42acdf2d443b280908aef2d4404895cf148e0c8cb37865b0d3e219c417877b2ce646340c484990ad612cc21f96710aee2d4ab39cb510cb62d0c24e856d096610fcb38876516a559c69548f6f16964aec547566facde2d4433c867d16aa573c523566facde291c34391b716a959beae78b550d0a2cbab36c6ff0ec5335e1438cd69e671edc3eb8f32acd702340625669829e052438193448f0b08f43c2566787a24bf2ad2c34d077d218620d907e8afb0584082812087a70f4c2be8860a5fb0b0c0c895a4a3bb19cc15e83d110b602fc22b825f23ba134296ed2fd25ba441ab32c3cf2cc704dc95f56618bf23196aa68c652551597e08f851cacb32114403534b87aa04dc95d965925e611449a5565d82061e22a3ec3c528f918de24e8636acb7199487f564b89d60692a3ec8030ef6447c316873ea3ef0cd48fb51b38e7246ca89dc73722754f3e07193ce96f319645bc4531822e14c2441c24328f90f4e2be83d3033a592c44156598cda0f5409b92bb04ca0bb49798451016653e2b2bc6670d6d58161a096052475574638295d0a27f1d6c89f875eacab16545cb51c7a38e48eab29c6770d3558fe049963ea69b040c9a65651a5762f02b27c2b3074d593632d9030a51b0f149468740ac9718fc3a856498afa579ab23cc650e795916197950eac870f0c1ad52e3826e4b8ab20c43508b14f7e334868f27bd58fe0fb9340ac7b196c34f563b8cf21a6aaa3c4572a8d48be91791a8ac7315e4a4b557f807255fca2a41358a2e14642298134ab3b1984ace563788b21472b1ac64709a119c6247851c826b04d404443d78ce20f5ab19c5792bcd58c62418786ac5f0ae4347832f062d58b63478318ac5717a428d56298aee525aaf0c34107ee5782b13c2b90631589638484690a71588e16482d70ca958861b781de8be71a2c2f94613a89617ca2dcc6130e121a2c23485ee875f1a1c1d743438b720d0c3c5561f816a129426753a7857a4e9ab0ec1690299586ea9087e2ac330accb0952eb8b7a4baa9cec6932739585e21f94ecac2b1a2c384860d0bdd054608a8150ac270e9c8e38744a9370aeca4d56118cb21cf2b07c48d09c958361549154ac1716cc96a92a883530d340d483b8ac130144027821ea61b4c344425607815212d2975c4f925d547de152950123ed581613688050fea0e1ab01d34502a15806159959aa7170ae49c555ff8326463299bc3fb0d0e0acc99b55fd87b21d42afdd5e30c8e44caacdc6890936217224fc49f2b3557e632482eaabef198c88955f58cd20ba29cfd0f909c64e7a0cdc19b095215a2af9c66905d557c62bd9546aa4f0f1ca9355ef867e4b549be43f987f24beaaf6c19d220d54160719504abd7090c37555e7832606228c9d5e72326064c323918cabd31c1c37555e7abb644fc8c9436786ce1baaaf2c041007e0de2af1c7070ec5052e0b4814aabbf0fbcaef472d8dba1d8a36ac72d0da95786a909534abbf1a1c8be4633900a18ca36ac62f0daa21cc404863391264e7a317c6330c5d577626d9140aa4f549c43b51b38d1e46caa99c68f2a65122e245853aabb71c1c3af4fab81023eaa89ec7350d2a44f2430c19d10c1576671c82051e21575e1ea95d2abab064c8dc526d868a0f3c93655d3865e0ae48d4531187aa0d1415e94f110b609748ee526982060554988480fa4d204fa3f8c7f1101d49b6201926caba31a442f755678646559aae7c7072b855736191867d0d3d18a62028628ab9708a40ea55c98e0e14e2ae3c22f07d2109aae2c40523bd570e34a84070ec5570605c81deab7f08fc17455bd8946) (q (ReplayFast.packedGroup 6 0x17846a156299ebe358c38d96288e8f1d1caac5629adbe193431d82a5055258a417356bf8962440ab14c6e52c5150d631d864d286a190c04483372a1e5afc17356df8dca146c0b992db07355b7648c898d04da2382a13d427197d25ee88a8f5f12f61db46b1497b92f644549f4836f06d616f489280411ebe1b6437286e70dbe1db428e857928a6230c92b96dd179216145db56dd8b7a557468c8cd51a860f142f0898d2d4a12caaaec5bb0b7a55724bdc97b0eda1604aacc6e50e36145a940c33d2ab132de6b18d370b8e32da4bdc97b0b7a1704154827f1ebe16ec2df8d631a6e32dc66a85c7179e17846a1928108dd2f46a088c9a92f73d7c36c86430b7618ec2de85bf1ac634dc65b8ced0b8e25ec5e88bcf0646491c6a88a7502f61e6c491914119aa17842378d428347067c0d1918eadaf1934373863b2ae60ef2b52c64d0dce5a92b6ac3df1261505e2dd85bd282d3d7e7af87190b7a1704156827f0c8619342dd96d5062e3544a0bc495282d5b567af864d0c8616f42e082ad04fe5b54b6b86b1063203c4b6c87190e3a35642d68c9cadb3085489356d78e323542b6ac7190b7a1b642dd92770f363542b69c2f719d93d7e7af87190e3a0ab4b6a839b2db25b5cb6996db947e0fa44d656d7adb23d7c8c496d70855462632686e70b8216fc46f8a3f11c20f7c5249189077d5b6638c8d291ebf1c6438e82ad0c9a102c7af840eadaf1934156871d0e323d7eb6a8f5f07355b5637285bb0b7e02140b98d510a32146c25e8458ada71c6432692f1085634a2b68c3c316b55b3e1e483c515295b3601e80b30256463a35fc6bf08b15b2e0e9851ca9e3190c32586e70c762a5447f94f0ad931b9428d56c78dca4b6ab62c6e50c9a1b9c31d85c10b7e0ba40e680b303764c82b61c29d232d328e14882951945304e6048c11083e304a670d6c1084633842f08cbaad8332f42f08cf6ad7f0104326863b05d6098407b8088ad7b328c2e38cdead77130422c56b98dca1472b5bc5bd0b7e14d423856b581f25a5ab59ccb10b8e34bab58cca10b8e331ab4fc5bb12f65a7ab57c6610ae61d0ab2ac5bb2caa2862b56d3d117895aae2dd897f12f6190c32586e70c760f14a788b4ead53133c07a91eaad4f1c6c28d5237a46e2262b52d4ef07795046a088c7cad4707040d6924ead4315b45e5555daaba2f4ab4dc5bb0b7a5a6ab4fc56b0ade4f445e0569d8ade15cc5ba4bc58ade2f129e8c5c10b7e4f42b4dcac90bf62b32b23d6470b915a6619f83c706b55a5e1098238ad2b0a848cb56938db21b9437386df0426083c92a5691810201fc312568f872a1ff498f53d1a7a2470a9fad3f519355a360db812d2d17073492756838dce5a0ab44c10b249d5a1e66d8c87190a107464056859a32341420f8c9cad0704dc1bb56818dca59262478518ac53145c0e8851aac27002ca8f56058e46125c8ec54478226511aaf2c4970c4933766798cdd0846322aad6c6410c921ada929d5e524a547c624991f0aacb19b430785d6aab34c343a254d38a961c7a975c3c50e854b3e1b6839aa013188431180889523393c26a90d6924301540289008923f2a44490891f12662f562c9891c923f247456e858d123d2b7638384f917a92a462c3891c91c71c1c2788bd48a0308bc47141a1aa920684280477386461dccae649958c22545a496c48926e614d4017846c91631bdc1f5922287a722c44968a9115ba2f644ca899307a52b7656e81a72c52456e2c98b9c95bb165c8ad4a9191622a4456e4bd580a201542a14add97aa2b748adc59313f52f562cb8adc96871b748ad4add943a16545cf4a91925a22c45488995034e264ca694a91925a22c45488bd5034e164c4a589491102163c2c98b850e6e4baa548c1a709e6158c2b4856b09462b74548859312952b762c98948952318acaac83c107ba4674448877b0e821d0c3778661079a2a7a496c8b116b2164c59848b1968622c42028b310b1a2cec496964916ad24b65a188b1080a2cc42c68b3b0e0e2b74aea84f907ba2c94aff86610ae624b4495863f0ca6129c8768a91259e0e3c1e486ef0e8a221c442888b10621fb440a911906b6109405495aca52b5594336860f252922c68ba96052d0222c4456819d11021bfcb0984f90f015a062ca9605929625240ce94d387a218aa5a1cb4329a658140ce95b4ac0b5814b09c5950b1a280ab02c9fb0b222e12a69cb4322eb27842ca8b30968713cc37f8b42a2e7056c9a048518842106c84d47f980aa534a3bfc68906820f7c37e826d0d02212c42888030efe1fe491d917522e556de0ce90f4ab6b463432395e2ab6715cc8725377845e54aa8c8c57f03bd179e9bb85e6a2e31a0c8b848bd8d0e22f243ed19d232221f2ac7c48708e11be619f86ef2c251a0637c8680a1db1cdc32584a92b651e0639b95b50ad11d3639b84f90e0e56dc8c646d187b21d32367c6fb2c091b2605a84d0875b1e041d646c38d9e1b0c36486d121d954d62e78821110a22622b8c6610ae2563a9c6d38d10fd4cd63769534917b22f4b4086c726695a068be86c11179586e32c873ea43f17dc2f884392a6145c61f9923b04da487c18046818d0245c2a95c3e9222146861f3952a8da719748d046c58da61b1431886270f020e9a365c6d30d961b141e2952387ca5484b0d95230e7d59f6020803f06ed3d7e0c892748ee7) (ReplayFast.packedGroup 6 0xdc418c8317081a034410e821b26412f163aa911508ba0f54568445da22a1d5422e8bc507a22d6a5e2d11518da33545e2876d0db231b42168c1308ba1c94321863b0d72124c377833d0c9a1d541e085bb0b7e0e3c6798d05113222143f6932f27ca093467a917708b134162dd8b4f0802595266ac42d0db21c82636c5f9178b315c66a410d807e17042df809d021a00ca412c6430c9a0c5c4c48d2488bb0e741a88c130eaa117463647e78c9a16ec31d85bf05d207340e980bf08b25ae222ec42d071e3414216838f19b217e488a87550c9a190c609924307820ec436c86e70dbe16ec31d85bd0b7e1db439286990d724894249854b24ae117437787e719ea143c22c93d119fe02fc5e282e9224a5b0222ec42d19ee16f45eb8bb908ba2e823f3c481052e0e3c19e947d1022109c07483290fce209430588990fde4f9266ac3510eaa304c636c38f0c9a190c921842d0c7633cc680840d280a26241748319007a0874b624c139826315e1e8875498270ec43aa842d081633cc1c783d514610176244805c931316f42e082a104fd1d561d88cd51a1210b46788d57182626243aa96a4931310b44c48cf11aae23ecb5249898dce19341de8cf11aae16f4b3e837306ea068c8928988982743fc8a78c57085a33c46ab85bd0b8210340f08219042608746369687190e304c049887101c232fc062879f0f964b54a17931f194d4b56373967d06e60dd416a9688a29f10b4678864d0c7616f42e08381197e453c13f50ff885a0e3c6784d5780a2014c6ab4cd5885a16ec31d8cd525aa23c447f8c2d21fe26641e396d712654b5666a911525aa265c56883c32d4a2d6a96ac3c929214a0633b869ca3ff314463185e118b53d7eb3086b899ab10b437390f6931349f46ab43b18b7a170417882830762102c661826d19aa262468483c51ac744545eb49898b7a170417882830762102c661826d085a33cc1c78acd13120f645eb49898b7a170417882830762102c66185bb04da2f3ca9b8cd487631b9c88385bd0b820bc4141842d131232f4661840f0762083c65f841f18fd262617885bd2dba09b44c494ee9aaf315c1c08cbe99ab12cc1368a4893171bec34183f32aa1213e66a96d31a5113ae27586fd25a91d1e0428087073510b688a87472dc63d7c2de842d17ae213c2468485130f556469d497ba9be3242427c7470b7616fc22c857f0b7616fc3a384591ebe10b44cc898b130e25ec321864d0c76491ca4686b3109d261e02185bb0b7e143c247898708b1262e5ec876d2aba358a4c3c6430c9618ec4c396a90d7110b67af86430c7610b46ab898b0e361ad24c5c747085a123c287928100865b8c7af86d90dce1b7c2de898a9aaf16ec2df8747085a123c22c850f2502010cb718f5f0db21b9c36f85bd130e262e3b68d5f0a96495c9e88d431789261e321863b09b647ac38d86b6885b3d7c92387470b7a17a4216484f8552192c372863b099e146407a91548c13352c2418d46885b1db47af9629286a0c8415486b30c1210b48ff86bf88fa11ec6ab4609a50225ec3a3838d0dca16ec2df8609073602140b986be8c13261c37383c12d9a0de2216c5bb12f61d1c1c6864d0c7616fc2168459010a0e6c4278986885b16f42dd8bcf0dda19743b686992dc63d7c4bd921d0e8e10fc1c6864b0c9a18ec267856b2552221c4458847102a1724304883f085a261c1e0885a930f16f42dd8bcf162a193491b83dd07be4bc4259442d9316261c1c6839b159a054c1e48069046610b2a1ac5bb12f61d1c7af86430c9a18ec2df94350d7158a63b6897b0e8e5b8c7af864d0b7618ec2df91ff2ab21acca1ac48d286a1162addc0e7220550062dd85bf280155666a585e11999537e63f85e1193547fe4bd876d0e8e3d7c321864d0b7618ec2df91ff010e0aa422c948d8d7250d626082e8a3ff1db494087470dca16ec2df943508b234ec25e84db23fd50d63a3848d1a754a06b718f5f0db21b942de805100aa26346a1871b0a7e257c2c6894e9a875b7c6b1497b8db21b9c3a39281091e1b7c2de854b24ae143c4bd911500865b8c7af8d6319aa357c6a185e1131a5ab45eb528192f63d7c923497b854a1c6c88a93e906d6507c1268747087e5b8c7af86430c7616f43b6839912f64a04a13899917ae2c6ca1a848d0d720cbc53c826d1999509e32e86ed29be4aa2940c6e50ad614624bdc5bb054a44549f4836b0e8e5b8c7af85bd12fe2f3c5e994352d561214a138d148e8f52343a3836b27d11d1ea4683c112f63d7c1c686430b7618ec3a3897f16225b8408f836d25022b24154833d0d6e1dac5e9969f0dde56ec1ae54f18902120c6984747a91a1d1c94094f1291a1d1c94092cf8dca5a9a940c173259d1d1eb1496e32d625b94b6385e10b7a2c547af863b12f6190c15486b7291a0f041c686e50e8e55645eb856b0cba1bb438d83970a362b3408f9280adcb021c2de85bf08dd5b8e2de85c1278d5b8637296a729e15b1e69685c7195953c6a468f5f0c7625ec32186b705a61ad407e82a90db21e6c2dd96c902f632dc8fa548d8c9a18eca788173283e52341cd82a905cd5236a4696c6a9e35234b64549191f60f14a78548d92f63d7c321863b0e36523424986b4a91b05ecb14897b1ebe190c31d85bd0b8216fc38d86b50d6e1d2c15480fd04fe5244a46806b00661fe44c696df99aa))))) (q (q (q (ReplayFast.packedGroup 6 0x209466f88b71232323c3c6860b04de31641be816b2d6a34724bec38106fa316468e816b0426052248cc8b7191e1f1c3f38cab047a4c7c9aa88fd86a630e40e18d0a916f107c0728d0b05b22fc2427c21123ad1f9e3f38cdf104b03a4073841d191e2fc40e38d0a8fcf0e3437382d305aa50bc6858bf106ea107c20880df191e347460b8171042a475a3e8c2ab0d5e18923aac15d02491d2e2118cde8c170a2c1c0826e895f063c8c7442d87d628ca1d8c0e101d2303a1c8c03f2d450dc601f968c83cb31b40f181e518090c5e629810b1861068e1c8837107ba10b42de85c1095e0ec4b6d8317034609fc22e808700fe020c11c87e72d0d068e1b883dd0c86193425783b12db60c7c3058391034610b437383e9050622dc4e183bf071e511c62a83831979182e321864d0c150ec6257837107ba190c32691890762182e0278053063d0c5e321864d0b7a4494a17831687630dc40d1860b2daa12bc1ee91890722445421686430c9a16f41ef8a9516b60f241c78cf107620c5c18d8cd9224a106cb6282111909182e1b883dd0c9a1b9c8b344af83460f9c1b8439183460dc41f3839106e20f748c496da8803152c3924391a22a0dc41ee86430c9a16f41c89125062e0cbc3b684ae876316ec5a7911516b61bb432e85bd09660c841978b590bf619dc34e91852c350e4621686e706ee59f40d1837107ba190c32683b100a6117418d810d077e0e421d8c42d0dce0ddcb3e81a306e20f74321864d062e0c7c027810d10f20e46095918f01a20a0e1f483df13c9068e1c891150506068c1d88a3e87230a0c0d1860b147d0a0e2de8b150b762c441b8842d050610043a585fb16320e443b58b1a8723190c20085bd0b762c44216837107ba19340d18a3f062e449436c839107822264444877d0e4a15143e88cd908321d523e8c42d06e2100436c87250a8a16ec58885bd0c860f7432681a3147e0c5c892839107822264444877d08361d563aa85b08e97340420b8cea88030dc41ee86430c9a262418b81a3147d0a0e1b883dd0b7a17042008283109e28fa200c42d06e20f7436c86430c9a0c5c4c487208347245c48c837107ba1934373842b07da0efc0d189d286e310b431d84010e9620949f08d1906e2072c3a443718b760dc45888b1b0e9620942008cd50bf2226444388472a9a09342168d1927c2193431d8d688e9710041b88917123218ec1e0874b0fa22c6a412c401085a1b643908401095e1ac46a844018b7a0dc458a85bb162210042fc88250782445458d865d1132221c42288fd06421abc9408b1891fb193431d85bb06e22c4488a8b1b080217e441283c11132221c423954d049a0ba4376865d0b9210fc37281cd2d9520962008371104a20fc2fc85bd162a16ec58886ed18ca09341c883210d5e2c6433b9186904b0dc431d856b0ea21d5458d44018b7a0dc458a85bb162220942fd8b190ed62c6c200875506e2245c48c96a506e22c6c2dd8b110cba1bb439e88890efa1b6421685bd162a1c942a285fb16322b841e28d090b62102c1978cda88030dc42de8b150b762c4441285fb16321dac58d86d9085a1c942a285bf07822264444877d0eaa16c4200912505a601746704755922e24643aa440186e2100454285bd162a16ec58888250bf62c6436c842d0e4a1dac58d88fd0d66124c3f348fd86e216f458a85bb162217ec58c86d9085a1c941e086430c761ae419092372d6610fc289850f1882509a412c371104a20fe88a8b1a904b0dc42dd8b110cba1bb441283c11132221c423954d0b92093441f85bb162210b437393fd19822a1241fc43f0c9618ec0e881cd1aba2fec26884b115d520961b88917123234543e8c3c52d4a2b823aac56b0ade4f4458443918c9a18ec173437198260dc41c8860b865e12be21686d90b7616f4b02872088bb16f42e0829d04fd0ec6197876c87231d541b89115076216ec3b6839105a61006216968287230c841e0832f14ea29e4518838f246d0dc63aa842d0c861b9432686e70b8216fc609924308ba23f41b8882518ae10341c883190436034410e8033025a04721c8c40d085a16f4892898927ea084cb624371885a11745e2864318261d541e086d90c9616ec31d85f906e21c942a28391079e2b2444c88890efa16c42b5856f27622b021c8c37108ba304c3aa8cdd08020f3c11789c286e30ec43aa911518261174373842d11fa2b341b8914f0c1612bc326864324860e44679840d1a0a070c642460b8bf210b436c87d1285512be373842d11fa2b348a783710bf2335436c85bb0c1612bc66c82990e4a144cb5e8cdf09021db44be8699046620623e8c5130e49182e2fc842d0db21c9428981c30bf216ec7ad8bd1190231f4647897d090209643e89129107e1e0c193860a959b17e421686d90c86193431d85bd0b7e2b34b4d8acf0e4a1ae424987e7224a0c6418b840d08de0854670897a91fb59f447d44af884603a414b8229085a31ac6198cf719ea12048a788fd2d3612ba8a7c42d0dce0dc41bb4cf78db217e439286e70dbe16f4247854b24ae33dc87fc1291aaf013423e92bc98d71b642fc842d0e4a144c2168cf5090207440e681b727e22fac635808f291212c4a8687929a0b10b40ab815d18aa30cc0858219043a00fcb454cdd845210b466e4c6d989a07dc60443718c9a190c92186e50dce16f42e085bf224a) (ReplayFast.packedGroup 6 0x123c372851903925a4c8934cd79a96011c0608ce5186a0a5c67a8cd71a8e05843ce878918ba040467bc21324f1335e0bb864b0b7618ec2df848f0a1e335a67acd4b052e192c2dd863b0b7e1e8c247850f02f2335e22c84cf0f3a03ccb4b8c5c8f471b6439240c98dca16ec2df848d280203ec22c84ad01924d440f087a3295e14623d1c0c90b7616fc2468459095a4d440f084c781f605c411c40c998ae011c5fd847d098e2fa4071829701921e8c65dc16b04164e1a3d1cc5717be06b45ee879d82aa5972064c0e3091a315c0218be101922f7c0fb94730f3e1eac3db8cba81932f84049829701c611f407d804701820144903816b249e04040858bdd0f12057c5f59141054a2f9c5f282f9047a03246eb87db0f45131e62b848d0182010c2638be101261e7466b805f018e1e7c3d587b719762f7c028924f0e52042c5f5815f17b9335e62b940117f203ec66b82f12d862f9c17f8bef116e2f843ce809317be33c62ab852d2681131ea0086d90c86192c37284c70ac2082c1078ce18ec630e266bcc570182010c5f0879d012603343cf87ab0f6e32ec5ef8051249e0404085812317b91e7607d81fd03ee2fbc45b8bde898f500407d8cde8197124406580df01c6335c62b8cd517d1032e2dd85bf0922116425684c70f261e7ca6b8cd7280203ec62b8cd517d21e7406480cb012607845f08cdf8dca08e40d68cdd82f214623cec2f105f25a545f344c78b7616fc2488459095a011c3ce81e126a2131c62b8cdd0d5a2ffa65dc76f020e2f74a2f8ce08f3b193431d8cdf0f3a02340498cd718ae2f840d882ea8f3b32ec2dd85bf0922116425680470db203243ce8791015a335c07d8c5719ba1ab4675d127240208e266ec7ab0b7612442de862524ee0a141538beb17ca00e4a838cdd17ba33862898bf699af16ec2df849108b2131e5fa84c719ad337e2dd85bf092211643258cd519824a7265dc5bb0b7e124422c8cbb1982335e325929c99770bc4b4a849118ae335465d803517ce0be45f44cd58b7616f466a4cbb99ae03ec1789695008e32ec66c8cbd052a3374a578cce99b303ec8934cd781f6011c17c8cd70d62337c8938cd899bf0a2c66e94af19cd337623d951099af03ec9ec8238998f16ec2de85bf19261234a008c5708b22f8c2568035011a037c05693510f261e3c0f0912101920bc4663969518fe0be46408cd58d624762663c7ab102e011c64d847d198e325c2898c290ede313466a8c8502be0a643c34cd5adc6326c23e845b12f6119429093ae998f11f402386e50a8a53a428c8c85283e31f4149944d24fa3132660c5bb0b7e1244655c57f08b1323e13f921c98df1b942dd85bf2c921162636c64b0b7618ec2df84cf08b201ccb408391825a0e42635c6990c492e3e88a8b8e98b31974376923498af16ec2df848d2d7531061fd81a29873068c36c86e50b7a17a42a1920b1a5530c6376865d2c8d305e60b85250a4e316a60bcd3d0a5a317a609c16b2601303e26a8d3a97e31224b5b4bc5826e507258cc9650ade261258ac6e50a2d2bae1c188c0959f013c9734a958d6639423fec10b231d182e3fe860b187204dc6998acf283a070c54a4acf8ffa34cc3058c3903822a562d58c8e8ffb182c61c85110c1630e469885ad0ff90436027810c92fb16f42df958e8ffb0714647460b8c1634ba3a5c29d060e465a305ca95023e1b9c30583d506e9182e54a8cf50c16323c3a5860b191e1ff46378105152a33d40af897d024a1eb43e6811f104a32ac2de85c108323474438931f198d182e54a8cf502be2b3c305845d198d2b3e3fe8c6f020a2a5467a815f12fa04943d6879519be2b3c5668bf0959f337c54a8cf5038e10746854acd811e039c055497d8ffa31bc54a8cf5159a057c08f80370b7616f42e085bf06ae0d546558d0b104a099ca0282df19be021c69a8bf101ce50c43c9934308de34b23fec7fd12fa323a3feca9519ea057c08f8acf01d203940708cdf17e2305c412803d0376013ca238c2d18b21ff40f7934c959f2a5467a815f006e16f42e0841f0832108c6858d1d19be0b4c0dd887119562fc46638357047a1e5cb394acd8b7616f41428299052a34d466f86b1092a189254acd37023e4b3a4bec11f0dca25f253ac30b28e128ce0bb92729313072428e4755820a1d524bec1b30a3923f60f5966a909f084411c47fd8a4216f42df85270a5a34c44948d2c8fcf012c14687828c1703e4305838106fa316445b8d1c8c17182c655823d05161f9c1ca87fd04a11fee0bc87248c17182c17882a31a6e03e419c86b31a5d182e3fd860b02a6058c0ac8c8f18b20144085884f0721182e30588fd13120a2c025897d05aa2fc401a87830ef21e443c6826f14630034055497d809632aca15823d24e123f64c487fb007e0a2c025864b0c9a0e041be8c591a3a0144085927d231e25f40f0821d0432029c6478c1718de0b540b188fd289250ac96949898b7616f423b8d370fa211dca1480fd12331acc27248fd81c2039460b8bf1043a0c2c04b80dd01a51fee1c688250ff60e0462c8c3919560d5c0af94210096182c69b8cd70b7616f423b88fd0fa234d247ec47729e211f4b5b8d2c916f05acb4b48258dce0b4c1ba942e8ff730e40af828b195608f41ab826f0f1a1fec1ca4121820604823f3c351285e32ac1ab88fc8c170a2c3f38cab047a)) (q (ReplayFast.packedGroup 6 0x143c247863b0a2631bc32586bf099e335448c8d5d17f21ff40648043009e1d2ca238cd127ce318248cc5ab019120e6a3d930929711ff631d860b00d2143c2898c6f0c961afc26780fd091e246462346bf8192182c62b80690a1e16ac6a440c188fa43ba034c0c10c16330403486bf051a182c0609401199a5b8c3d146bf8c160304a008d4a8a9303bc53a40698c160304a008d47019208cc06487a30c160304a0086090d7e2e040b287fd006e01a441c8b190a911ff630580c128021ff2602d42d0f05300eb0980ac97035b8c35b4b198c1650042928d3a8ffb145461e46bf8c161afc06047d1820a1e2235fc5bb0b7e12146554391855a46ea065c0510ff90306064860b0182315ca0340c1818216fc30585bb09221164064864b0c76133c66a80cb19ce16bc67440cb8182182c248863b0b7616fc22c864b099e1b9428c812d0266032c3058043018212442dd85bf08b21b9428c8133258e501431d864b099e1f441c880c919aa2fa425685bd28162c6488686bf1702108c67e4b818e3235623e8ccd50b7616f41428ca3051e0a243128ca52bba328235fd40d220611ec2d78d3e87232e0406440c18dca0e4428c8133025a0304065d4e5029903063058391091a1b9428c92c70b7616fc22c8c57008619342e087d10182032c478968d2661032e06485bd0c161234a05910d0d7e2c64a068c571702182c62b80cb019203842dd85bf091a116425685bd0b82535c3c98787050a323a3e8c3910dca146409681330192182c62b848d0b7a502c88686bf17021f4406480e5006a16f4305848d28164434a0685bb0b7e11642568c570086170402780f100660224045828518052fa607480e517d1300e58c87830f2202b45c0cbf70b5e2fe235fc6bf1a7a120c6a04b1982ca055c62f47d1983e16bc61046b7809a012c6644391a80e0322065c039006a2f92064c60b1932032406583910d6e070c0e086e5258e507235bcd09072303b40bc8239009e010c9e886d90c860e42065cc990c16500428780c90366303c065808501da1b643218239072308541088ce081931adc64c80c90c160e44a008c1c87230e4458c8c0314ae1f4258cc6e519b91f463e8911516311f463e882391842010c36c86430dca193437386df19ea301c60281c72d2649549278c15077e051c3b1855703464d9c2c983f72cf62e02602c1dd18ae3072601c64b0dca1582554c06f04710e460e283908fa316ec2df808118710e46021863b1552070c0d68c0f038212343a8839119ae2c6235bcc990d6e182c3e88c0315520e4435693f69807182c35b8717092216ec2df84590dca4c6a3e8c60b092216ec2df84591932010c325863b01da1f446028c030a1e05e42678c110471300e3058c990fa2300a602c4910a26032a3e8c6b70c1612443e885bb0c9a18ec2de8c570d5a301264cc6b70192182c3728c09193234bc649940119be14623e8c5bb0b7a1f42697cc930b7e16ec64c8513192e124422c84ad0b7a315c35685e90e3233545f18625192232146408285009a11ec0b395ba9933324c64c86b311ab123446a4c9998ae3262696c3e50965326664c8d2b8c9a18ec1744d098dca146264ccc9b1926013c02186e50b7616fc246940101e2116464c82a527d202240bd81349933321414c85bd0bd2324423e804d0b7616fc2468459095a315c5f18c990a2630a4412815f2b76320264cd401193216a464b46b781921adc64e4cdf98ae123466a8be31902039c2dd85bf08b212b4289871d185232140af80af0f261eac0948351280a4f8a61cc4590c9618ec07d93ba982317042df804f012e304235bc6b70c15304601986e50dce0844106811c980b500c3124c038922032e32586e50b7618ec2df8459263615fc06546b799be1adc612848d01f616ec2df84590dca500428c81710db2190c08691b90472084461c46b799be03ec0bc823919be010c2de85e9091a50048a9851301f6139435b871d02f207848048051009e014c6028c031822342460646b781f61b64321864b0dca18ec35b8561163234768f58720963316f402780531832308c6108c0d0bc22c6266fc0430c961b94373863b0b8216fc66f85130a1e31bc2678c25009e4cec04b8211041a4c8266fc5bb0b7e347422c8c2501da013c3728cdf02e24c6a68ec073010202146128cdf8c86010c36c8239095e08446078c398eb630e2607c5792385032e0e084ce8193182c06480cb0c16337c2de85e9181d337e66f860a9a170fdc0d14d0987024d72682c155269933d6257823899bf123407d84e5236e331e2c981a298e313545f940cb8b7a17a426a8c908193182c2de80c9019617a464840cb8c1616ec2df80cb091a315c22c84ad198e2fcc9a881e101f631c462d816b047131c6a6b87930f564ce43b78c71035a30ea663c48d18ae03eca0080c10086331c66bc0550db21b9437386df249e04b428c96b724a9331e02a8cdf095f063425740cb8196182a636c7950155295e2de85e8819716f42f48d3a819303043058cc70196032452b8aa9838207146364a57819603246a5847d08b6190c060864d0b7a2aa46908a5708ba261c666831f05fe296252bcd211a960304321864d0b7618ec2de86b919ca0c6c17d8a5714b217ec52d4aa9987a030437385bd0b82335c438898719ea33ec4128cb106ee0d5c5544cf58b7a251c07c80430e52) (q (ReplayFast.packedGroup 6 0x324c62e8c1d19ca1d2c666831719f60e0490c8d4718ba1b6432186e50c9a1b9c11c8215041a14f43b181a31a410c5e3a58ccd1a8e317436c86430dca193437381772db208e4690820d070614f43b181a3877e149c56b83e5034505a60b4805d01ce339406f8c1d0e9633340278019192605e462e80dd0db2190c37286e70b7a0c5c03d84970912352c4c385392db233d4690878107061c6c2a1875b24162c0a29cc05d01ce339406f8c1d0e96333462e80690b7616f467d83811616171c6588461a85e04dc41243178e963334027817918ba01a42dd85bd0b7e11bc18b91eb011233ec15182ab070232c46a589870b8e2c2a18bcd3b18ba1b64372801701ae0354ae18543034614b42c9894082d30374034843f0c96124c0b494870afe513a0f3c069087e171cb5893f30702313a0b4c49300ba039c00c80dd190213943598c9c821b01a421f8b148193121ca05405d81922fcc36c86e50b7a16fc02e897d17e9017602e853c81932f7c03486d90dca116c21880c917ba040c2968543021a05a40f38bdb040a135418b41e781ba499a0b4c10d0a5a01a421886d90dca1b9c5f0878103f60c5c2c38a00821b14b4034843108b600645f186d90c86078418b8c7117b608543b18cc6819701a421f96c881932fd400c8be3038a01a421f864b0dca18ec26894870a2d006603180dd00d2039407080c9003250945ed86bf0e962fec5f38b1917e610c42f080cb17be04345f0810703c605a40f384630ec2503a0f3cb1917e601a421f864b0a522fdc2498511289d05a600c80e501962f7c031942501c22f6c064874b17ce1afc5fd8b1917e617840868be103c605a40348431009e037437385bd17ba079c2948bf7092647ac4128beb06ee2f941ab8381150104360348b1917e610c40868bdd03de14b40f3d4c510e9032e07280190192509435f8bfb01c22f6c3a58be716322fcc2f08169009e511c065416980d216ec2de804103ce25ca065c01901ca03240708bdb0e962f9ca1286bf17f62c645f985e1009e01a436c86e50c9a1b9c2dd85bd17c2118401f816901962fb41de84b307422fbc10e94790a7247c40f482a31426079e2e38be48197118401f80cb0032039406480e117b61d2c5f394250d7e2fec58c8bf30bc201a42dd85bd05a62f942e381e7043a08b450941e797c21b64321864d0dce16ec2de8bef077e079c2598a1301a21d8c6208a7088c3039400c8be1019203845ed874b17ce509435f8bfb16322fcc2f080dd00d21b64321864d0dce16ec2de95cb05a62f942e3846112322fbc1df84b30ec6342c58544618032039406480e117b61d2c5f38be5047a01a4a1286bf17f62f740828b1917e61784218805700c600ec013808b10a62fbc0f380150eea20ac3e2846108c616640c3485380d21afc5fd8be50b8e2f7437385bb043a49e45f5837703d20d5c4dd401980320324a2182d91a22214c20a8d2090a70c2c9d147d58a4e04fa00cc0c908ba038400c8b19183201a406486bf18460b5460585c700c6018460685e10c0e214c894936c862f017c0318316803300640de8069087e013c9ed96b88ee301a421f96c70bc25ac200cc04f007a025c8c780c90e961afc16a805701ba1b6437385bd0032471406b82f1061621e452b8b190ee229d4ae18ca1195a32a40d185e11a591dc608080690c961b9437385bd189604746278c5118b647fc0e7823d0862375c25985670ee21f5258cc5bd0b7e538a53ac06914ae171c04b80dd01ae03248e2804f007a463c3a586d90dca1b9c2dd85bd0196051c3c095c312fa068c53a8c2f163230ea53ac097238a1b6406e80d72b86068c37386e50f0201a42e381e1009e00f48c781010e9616ec2de8a7506b20b6465f8d0d16332e0c2f08bba94eb017c03085bb024a1e9c3d687bf0f9a515412a8c69001a2e0c0c34a578192025c00c804f007a463c080874b0d7e0b5402f8c6319a632d40658c4314ae04943d687cd263d295e62182d5196a0d6416c8d149233087418580d28ee301a401d85bb0b7a08f42e3877103062eea35fc49519a9006600c81e12675006604b80dd0032035a18bc317027d182e218845e8033032404b804f007a463c37286e702720474185860b020203243a5804f00be0374a07813d0a4225f400c83830702347c679945f055205cc8f88d22803304046618cc906fe517c65e8ccf05520062305c0c906160bc40e6804f0e960b5403087bb0fb6182c35f8cc3082a32fa35fc2d5007a018406e8383070232a4679823d0552505c0b982710112349424385e11a3d182e3ed860b082a32a4a6a8cc28c1732fca6a8ca68763564c09e43178f72209c22f40c981d21b9437383b117d233940278097007a463c0648139062e33a40de81cf02390c5e5f483b1009e15ac01e8097231e01a421f86e5025a1472064c04f007a025c8c78069087e1b9418b8c53023e1474027803d012e463c034843f0c9a18ec0e98cdb05ce05b415293e923e24caa034c0c90d7e182c034850f045224649f8871b1abd20e63c887a918051ff635684e48d7f1afc30580690a1e144c63784ad01921ff448c8bf901ca295c69f8a75107231d252bca570c1529d6064860b00d2143c35f891917f20394247863b0a2631bc32584cf19aa35743fe815d006e12b423e8a751842535c3c9879126861f9c14c8cd12dc633fa53ac60b00d2) (ReplayFast.packedGroup 6 0xf6c23189970dfe25dc34c8829003601e403d803d0c4a1a44943803f003a010c03d945308d900f61ed891300f220a400d827b11b6118c4cb957d130617ec1369000802f0f6c414801b00f223ec4768017008217e401e898f127a17644bb85fb14ae260a01ec017007a23ec49c8829118e196447596771edd010647d8017008200f449c40418186005c47583db05e624f401ec82900ea01e447d8339007a0104021807b0ce60ba432984e509990bce5478f6e818720a447d88eb07b6236c46c88cb0cb2585c7b740578dde0f1cb0c40179052005c46588fb129219f41ed894d0cc223ac7b7832329d5005e47d807500f612b427088eb00ee00fc020804300f2005c7f58ea506ae0e6c841401791da005c41488fb0186236433d83db11b6198403a807b095a1384475801b00f2015c44388450d3617e452b40578cc21bbc39f873d096220d200bc82911f6030c46c867b11d601d403d84ad09c2005c06b801b003a010c03c827d08de234c02b82f309aa20a447d80c311b219ec1ed88db0cc223ac377807500f612b4270801701ae00fc0208e131bc60bd470c83590e8a17849d642f387b620a446d86610dde00fc01e80411b9a3aa47f684b106b21d1444388450bba1a6c2e388d0818723ec17988eb00ea01ec25684e1002e20a406b8077007e01e434480c31bc60d5c1cd8e2a81870bcc47d83db131e198447586ef0e5601d403d84ad09c2030c45688b305f60bf4495959b10fe4912495c8fb105201d403c833919c522ce47d83db131e198447688eb25f65714495468991f60f6c4c7866111d61bbc395868900ea01ec25684e111da005c41480d7007a01040218caf1fd6384c6cc80c3096222b490d888710fe5674aba82fd125610147f442f380ea01ec47d84ad09c223b400b882901ae0f6c00d804100f20bcc5388caf1966384c06188b314ea3fa4a318fd506720be47ed4a758cb60bec17e964d2b362192538c8fb14e220a403a803f00f20ce41918e8c94e323ac47d882900ea01e41ab8a7106720c8c81a4a7194e223ec1ed882900ea01e419c83230bba41a44bb87190b8e419a538c8fb105201d4021807906720c8c82b42f38cb601d403d88fb095a1384475803f0082010c39586ef05e61cfc39e883509623fac1ac8ea4906b00fc01e80411ade0d646cc42f5807a010c72184b11acd0bce32d8689093601d403d88fb095a138447680171052035c00d8079110e21fc41a88450d3e1a6c2fc82f509ae306c22d959b2ba20bcc13e8e1885eb196c414801b00f20bd417c959b04f6332a4c9c6ef2c2123b623188fb132620a4475807500f20ce44764a13837e41ba476c4631052237c1ed89971ede21fc2719465126200f402083d105c923ae01f804311d6514c2c688ec91f7118c509806b11f5295e13d957c9427010c6a28463105201dc03a801b00f201ec13d839b111a284c03589171fa247d2035c3db00d5284e41483db08c6237c035c7690cd201aa4cac2b322e1262633e92d887b720a403a807907b655dcb2d8338930f09b4340405780ae390a4bec33f266d176602080430bb122f61e283fb87f622f24bdc68b132922f615988bc92df09b445849618dee0f14af0495b8cf21a72452c56f12c1177602180410bb91e76024879c91431c04308871e905320a4231c043007e514c23148538dda4912414c03f0086356c414896f1052010c01f94530b0a256a414c6ff2b86214c021803f28a622844148585114925ce32c874292a307ec6f249418dd2147248cc6db0a3921e61f48fa890a7010c01f94531052162c2c889509053010c01f8d5a8f470a4c3c0c4810fd11d8633982e88a73023406f92b72cd5118e2c9858f12811176029804f0ca6191c18f41e5890a59020d1c035008e50520b4d35526a65172095d16325ee09ea031c3f107c6292202bc4d52191004600c8069087e1b940088057189a07240e0851c80bb30d467240578022006403181c1192600640088063038205a416a8c7d036a319c08386e70c9a07341de8c870c76073c3a8805700d210fc2de86bf17a20174604809316323244218812b08ba31fc4bd823d09660f1cabf412b98ce07942dd85bd0b82285c5e6821f10e225ea02ec5bb05aa01a421f81c10d7e2f4437381b50c9a07341de8c870c76073c3a885bd0e96017458c897b025612cc56183c7179905a600880630032070464080e3181204b402e4063802201a421f86e500c606f428e40638022006402f8069087e1b94373811d00ba018c6148c090206038c6498c8105aa1afc22e8c7d17a231fc06481d3190e0d64092935328a90326034843f2d71018e372801100d210fc4c4405d807a17042df8ace80230064034843f0dca017407381690022480c6404011834605a4064897d00ba037c00c80dd00d210fc2dd85bd0d7e14e4008845d0f0231346048c97193631fc4bd8c91070614a46458bad06165044a3882d3283e0752008c16900ba037c00c8069087e1b94008874b24063022008c53903461afc0b480c912fa006402f806300c2037403487610f02325c63f897b192210c42948463298e20a4008945a8f031afc923912705521b643598339222a570c3b6476183461afc0b480c912fa16f48ff8c1715f514e60d186bf02d21e8a064c6d90dca032429f431799a60e0468041a382d2017407380df00320374034843f0dca)))) (q (q (ReplayFast.packedGroup 6 0x543d6880d024e30dc61f847f089129863768a60907b1984278895f25d6260c59f4745893a1984278895f09d21bbc19e8ccf17664b7c41e88850ab61d140be83c1078e305c59f4ccf867a2b3c5d7860f27952e964b184f10af22e945d586fd16112e96278920a94c34aec5d7496394c2258c2788579174716242c78aae94c333542bc85810a06142427886db0dd215fc66e8a610de61bd42c48ba5199e2e8a530c58f0dde16245b38ba3248a351443f8ba721f245fc53083f719b5337666a857909e21ba42748cdd0ad64aa443f90f90b122b3c19f858f14c3298459b4ccf9a8a183c6674c918cfe32424b1c4f10af2258c66ec6f70dea336e2c48af892c733542c484f10a161ba42bc83d525e6258c43f90f90b1e48145308cd795f22f7459b49638dd2142c1ea92f30afe15e42b592a912c62dc44c1866125d62d0266ac5810af213c42cd4cd1879e305a667c76d0e3d33361ea90f694c329842cb8a0094c30644aab95df14c1332e66586711816063c05981dc8ce319c428c4ccb98be5704044405987ca45f488283a880130aa4003c2a505c900160048007000a000c02c93709993040ca1f4cc781be50c2662c03501ce43ba661c1fd0a71263e1e3898e87630a24799879f018a002c00683b0997f30bcac048cb820e149c4654cb5890e53da659c137127132be363961a995715bc652c3c5194921de214920f10ed32a624a84e68eef012c3bb8286879b0f34a9f82bd068a4bcc33682652ae5329632c96770e8518de3978636994702fcabd929c99433ef42d790d2993740548594c998c364b8264bc2a5073532461e283e522fa2244401877b191f1d0436390ea991718b49be4c8787920f145434c81820e07e40c24c7f870249a263ec16d18eb084cb344c71a4222b32257d43b06b21f343d68bac802f005c2574c6f802e47c2634c0172d49319e00b93d098c7005c804474d802e1d32630c01721d9317e00b95248ff3005c3fc41a1802e068262ec0172571277e00b89de98b7005c8ee4c57802e4d2a09ac017026918ae00b862a98a7005c9884c51802e5622627c0172a95312e00b91949883005caa24c3b802e4ed261cc017240d30d600b94f8985f005c8f54c23802e457a610c0172239307e00b93ec983b005c9c14c1b802e4a9260bc0172545220600b8880982b005c9914c11802e4942607c017237d1f2600b87c8981b005c6624729802e1ca2250c0170941302e00b91a29813005c8a04033802e00ca044c0170111301e00b866927052aa60d68aa8980b36b483284b120ad2aa60d88aa901e6083c6029529081d30161078c03155203ec3b4920c9553083c0d88aa9180a1da437f91270e41301610781b1081a449c95f4aa9802e083c5549009073205e41ba92bf0dba10343b487229553083c5544c038d1a56e25fcc6ed22552fde39a95e88dc31b9436d86e12c052fbe00b83cd2d4a0d1439c813713065994a50851897db1a54348827c97d3005c24991d283e3478c10181f11dbd2f9e0ac813c80b300dc02c4be38cc24752489c913272120e6072883880af0cfc02b4be1868a494a37cc3c70df12d0e3748b4297bf00e4b39449f8e5e127a567c6ed159d2a5632b8a9491a701344694bdd8cba4cd25edc6ef2d310a0e1f5828297a303b4b6c4bcd8c8e487a367c3f30d9d2eb60aa925a97070414a1f460b88f2182a01ec48900790a1e14394d496470384a814b198cf22c8a58ac0df2cd52b5e10693b8959f1cacb054a958cee46f2547c33f2c8529d637795268d9b0fac36640a58c960292538c03b2901295e02994448fbb0a343ee4a478af6551a4cbc017092e0aac662445f840a0554081852d08be50624c7c77b10060cfc9be862d074d260e00b953f079a04dc0cc911704ba468a4bcd38d24350d7e33684572212093412f835f2cbe1b2600b845709ee468c25086c892ef1bd4a91494d8c9a0efa49cc4f10a96146245dc939129e165445d49398b2624e24a4c1f104063b5a49ec1551ca524e62cb889e92631c0c29f492b80de01b411c491792e2161c4a74913a24a18449ef4169847a05a247dc09301c207a43d391210f7e4c9c476c587030d23ae387934491bf03b489348d59b9e11ec6e644cf89a2235426746158c2a472204fd24b01b2035427284df013e1a3ca7a48db8b26161c50848d9802e291a469c47d05e5234601a8c049197078c09f445f8f42209c063800f08bd231e081945e91670a3c17b94d4915b10c423c844890c300d406f8778906b13c43818d0690531c3c08c473d89262a52344c0e52971177601b80351ad5176688a876c89c3445453c44cd8e06534a238c66905d60b94324824d1ebd118e2318fb5082e3e6a231c42310c10f6e33982bf016e0ba217ec16d2cd10bd610c927a85e700e4985424186920de2061c16b00f7044ca5d407982b604fa03bc2e505d6090413340759076138c87e406b802e02248f593488087005c07e911d1a390106331861b0bad00fe00b805112f100f629a9373005e11c200ec0170afe04dc1ba93850dd246fa00dc6390c920bb200bc01b00d620a403a80790672007400b401b88c6005c03b8075008601e403d92bb003647d200ec3d52aed006e00d801d08c624c441488df2a6e245a00ed229002d006e1ed8463132e005c02192bb003601ac4c7401b87b620a446d83230d3220a403a80790672) (ReplayFast.packedGroup 6 0xc9c3ce84770bde4b1c0009359159a1e5c79b8c771eae1c341b3400183964b1c09b80c90362071c1a88bfd1afe37646ee870d06ce366c000855703f6061a2f7c6e90db613d4278837722c2449423685ee9a4b35c47328eb501ce31d60839134863731143fd8053026e43dc9c2837b0dba1ba41a39161053644949c885ef1a060c6c1898c750ede1eb43ca8327083a36fca5f8e3698eb107474e431b864204dc18d8d250ede1eb43ca841718e9340e09b81c90ce2340a692c4171d450c6e09b81b30636147421a803298eb37145668f4c988b1fecb32813706a21a6463a8c4502be04a43d687951a4a0f640e381b10396032469387351b4235ec0b596689af735ec5668ec29b43084c10a8d7b1d86331c6fa4d27881a084c3b68f289a4b04dc234841d1e1d340ea6192c6988b310c62291291cc131d63fd835118ea057c09487a722420c8c1938417083a3c546938d25213205ac42781b12cd238fc7a681e1289131d609b8e6107aa11a60b58053270a0dec0a4814d053644949c88237273a11a404447fb864204dc1a88ff918ea368474b900d0ede1e9c3d691210f2a340c83e8e850ff6071c0d88db9159a3d123fdd0f70dba1fec07d908e8ff71fec11c4e85841e08547a293cf1c59368663a83211ff20d440ac8e850ede1ebc3ff8327083a3684775c3810729368680b81c70362368479d808f165d3a1663a815906423fe409b8e8507020c8c193841d1d3a071c0d88d711cca023c055879303f63cca681c76f0f4e1e341c182f724d209bc0fc800d1e8a06bc6dc80e7165d31d609b8d031886311474b8e6102d6105c63a8ea29a0759941a88eeb223a340a775c32706a2105c0af841d02521e9c3d691210f2a3bac80f8f0f038e06c46bd94311d85407e0b5912b04261bfc200814e9dd7599480f8eeb1e2a453c206501fa03e084c206501f82d6407c6938d25228259a2427c16b01da213a8a7c1e1041e085476195051be944ae0b58735203e3494895914183c208441058e3f2a0a3d32895c14f02921c1c1a492889a073404681907d1e0e44a60b58213081a053c0a4870726894476209832720ee071c0d88db91e8a4416a1881050f261eac0934ba39cf61e7476e4a0197462802880c875261e1dba87ecb350b122cb2876c32b274543ae01d9282a1a717a49014b918b162e42859cb4907be2c22827c10b2c394126109927ca02b02cc01950018096011c7004ff9a0023fe414b828920193fe68008ff9051a40e2800c28b05320a548004f6d851a0a647b650099eee0a2c7cc4fe98ff2125c94b4fd1869a2d0a22fc4d508bd25467e881ff12a13f466fc82051d7135a67348f731ad23dc21d8c2fb07060ec2597cb2f01553d7e79f904b1ffa0bfc6614e899b6e38ac84390831ad23a5270cc15f0f11375e6db8e2b1e8607dc29c4dcb9e363c0c72e8f191af23afc790815f096251826cbce13095e38ca6b4c47904ad357631c875a84af135412b4d5b80fe0e6a6acd0cf1baa12c48724d478eca440269fc731056619f4aaa95cc8b6f0acc2db4d3d889e00ca69bc48d09cd277e3b489de91b305dc07d88d898df16ec9264a31809e31ba12bc0df08bd01865d687ad0f2a1f3412c825700c228c269ac48d1ca134ce374851686370274051831a9a6305bc14f87f904fe458ca8a85ee9a5f34bc24090490a1e16ac8274d2f82ae012407280350fd21e0c74481b90a26413ca3a90489a5b00dc9ba482b80a6091c686827b065a185c044436981ee12341b447fd892a1ff23ccc82b0f310c2611f830900a612442e9962309425212691c46d289613d428d4d218a52347e08188369a3b1cacaf74977867e0f0c377897690ef0f841e1887699d300a46744d0d848e09fa685c15f02c6395a57dc6f70de61bd457d4d09967e16145a44d0781de022267ecd6f01ce3a3267acd6f01ca39da679d3b7044e088c076808899d3009c1a74ce78d3e460c8bf4a598cfa19ec33b8a5899cb514c0f2883494032b042c28ab68b431c0cb3c459d8b42165c2ce45a18b42163c2c48a0089171c0c2454ce18b5a4382245c48b0e3d337e01d8039006a365a66ec6f7070d336e2ca85911711335666889ff0b1a281a668c5970b26163c4f94ccfa41647e2630c02f00620d3a61fc5930b12165c4fa48198b8e120440c4c3795160cf456c43118622492c32a4bb38dde0f1c5a544a9894e12a4019425384a64d4c3b74ba582fa58e2567cdcb0751298698a8f1692c70cfc1e183a692bf129c630495d8ae6142a4acc5e92b9121ce21f806890bb1bfcae1483d80fa0e6a0cfc34d033e0ee241dd2870be2079491842a1854209ea3a2c44d0aa2146a2dbc67d10b90a8614f82a10e41156e8cc827a8a170fac37b83c506821b34a90887f25d50d0e04292c083070a9c1568376802b0d0c0c18015174a258c2bc85810a1213a42b58bcb1692142c5608b0906822b3cb28450b89d21bbc0d28b088893196cb294183802a258c2c08579030616145e5418392c615fc2bc856b06862dd4584866103061d0c445881512e21ba44c19107158206441c795c71421060e4b883c903050d0e2c280148307260c560401592c613c4580857912c613c45d5857f16de12744af895912ba16045dc8ba5244e140c284850b09d215ac3a28ab7107a221443f883b0ab605f46688b3f14c20d0c1a08181030621cc2d985b70eea)) (q (ReplayFast.packedGroup 6 0x6fc75a91571746364e14b8ed71b2239dc073879c97470d447e78e7b1c1e2e8c6c9804f013a450c1b19125047e302c8984eb586a2405c14b901f1942120c21090a69943057409487ad006e03a43ce90ef000a35e2636c0bb0b0202c42348001026e0d4434c88551f8e03a46508f5518da39966ee8eb70eaa1eb43ca9432994311a434c8001016202ec2c088551f8e03a409b8351194231b614b8eb31baa43840ae8c6c9943000405d81bf0d3202c42c084c110ab05b409b876d0e6a21540ea83610dfe25640a6928910e6514a4acd32b10e64d1242ac16d18ee0bd427892db0e9e256205dc0bb000202c409b81df06d64b1c278851f08d20d44a25885522ae3ef476b8e771a423f0242ac0e920fa44a40ae909902521eb478d90d128b23fb205dc0b1026e4b1c27881d71e1e0002058c46901623f1c05d81d30c0f108485640bb88d202c47e390e10b5e4392058c469000204dc34c9105052e02c40e980bb0c0e3b5c8ab90ff1ced181e75a901e817716043b6805102da44d488e40b1a20a39942348001026e4b1c28f84f509ee13c41cc814d225602c476b91571f823484a258fbc816307641b5839922560e5c14b835102ba426409487ad10aa1f346508055090a443404485df017602c40f280330b8608ec303825509063fba895ce7722533abc2d78eaca20b11a400081370d3244142c081d30eda44ac028816d225244d627892db087e01a45fb95c9090a10d461a80b1181255f42f4512b9f9e405c8ab8325174544a62c0911d82da05341a4932b087e01a47a6510588d241de83e8fc49ccb04dc0de81bb01324b1c27a84f7201a399414b92c709e204dc28f944b08d200041a88f0f20ee328423e90991dae43fe193879ca13300dc14b80e902ba43fa650cca121a139962348fcf258e13c409b851f289600047878e64a0fb438c2d790de9d6b0a5c0748421214e3ad478650779cee407e2108e9a9ccb399480bc421215540360298e9c9f9f03a47e24f2782522eb40b08f269f93180c6964fbf872e02227a6c76d0e1e1cd44804d939b26039c7a2414182060502234c3d508d13d167b38edd1b260a3ca84879c9e7711f43ce4f37a89611b4799c43b0a393c56ae180d69e1f05b463b44698d3211a476cc57f09b93b0e17d85389c1f3b747078d9301c63aaa75ac4830f393aae0468b2e9d473f2476e8e0f0a4e08146824e9d986a00cc11f83789d2f05840aa8ed89cbf055c0b28e5e9d0b120c23e8eaa9ccb450c7e48fbf08f62e8a6bfd5430166302a234c69908d235fc713c6991bb303ec9ab4d7f826e03ecb07851e988b03ec09b960f0e36147a234c1370d32077c07b8469092630ae05f84e689833f3c21090b688d304dc0ef92c70a3e1ba427a848d09824bcc22c4001826e0d4434c8c2b000215fc62281b30392072c87b86e908d235fc74a4c45800230ac09b8351188a3a547ca815d02521eb43ca8dd9037e074c7a194331b6d37667ca8db1884241d2622c3d521ee1b7434c80011bb24e142bf8c2b0e4a0d9ca3480f11bd20c8c62284211b0e14e47024c459b6214e47134001985604dc1a88c451d2a399400081c7036235fe6db8f4301ce4412000cc2b188a35fc7328179026e43dc1bd86e90ce2000407180e71c5636dc027826128d500066228c2b000241d487b8d7f1cca05e409b8e95052e3a146db81dd082641ec107936f04723c0c0768b2f011a38aa742c13721ee1ba428e86dd270a3a5401b8351035e3d0c082893906ce049c78187ad02aa0304a2590869ccb30ac6228e61a11a16ac7ca40c1809a0302622cc4501f61a649ab8d7e9c7f3e446df8ecc9b8b0584636c483025234b43d6800318d9325607480e71b0d30ae09b83510d3230ac0af81290f5a1e5464a8dc50afe06cc0e481cb21ee1ba4234841d1b7a2b347a34df59baa2b347aa4dc5992a30ac0af835102521eb43ca87a7224204dc6e28d7f02f20c8c1938417083a37d41ea81dd212a36f410780ab047202349894df5838e06bc07990951e8e08e410a81e1289238ca6e2cc950d320f546924c959856108c00082970d3237142c08df519263f1c64a876d0dfe1c942878503064e451c375879d06920d9c76b4e37a93e0d9a6facdc50afe533a6ecc13703a617bc37490f69b8b108c62283d51af535fe09b8d7e988b1a646224dbf89021e726d0c79d1b37180c12c4d7fa3fa1c926bdc41d1f3d31de089814c9857108c00081370d3231dc2c0857f1856072c87b86e91a4e11a607d846898570a5c34c8e771cfa30ac614876d0dfe1c942a8850f0a0651a49a38e730dd603740788d6b0bba12041a48de106ce011c0468e5702b2484a63bc3d518ed35c636d872098ef31dc09b86991a4a349e20e8e9a9a4b43dc37481370ce203ec2724c778d3204dc2118e77188b0f5487b86e9188911a62738d3708d1311609b81df27f21472000c3d500012ff6a4f814c8ff703dc273400180021fec7cc842120ed1fee00095828bdf4d1c9fc84698926146a1b3c7250aa60c6e2a5814c800304dc1a886990ff6000474b831b038e06c40e58db91e8a424c0738105011e049c3d68795297252242569085211e03ec69b431b826e3a5c02990f706f61ba414d84691a063c1c6dc80e7165e02340478e2d29563d12000cc45052a1fec09b83510636071c0d881cb019234943b781030f4e1eb43df87950f9a) (q (ReplayFast.packedGroup 6 0x522c12e939124ee191441d4755a58e4b6c9c081bd01720e44b04859c80f704dc1a8836103a606fc4808c49193e300463d80e900f61d52234c7130e3a4b1c96d8cc1255e124409b931b27020e641568321271649dc9cb8153005e11a40444127824e1ba4666412787aa049a636c8990dda4ca2314c64509a515f673b8e5d03d6378a177c1530c49049e0008127092e003419081370d3243dc9c2837b0dba0a9c2a9901b029a15f497186251762022417780dd0c512ec609b80252b2e18e432482eb23520724b1b462981da18a2435ce951b6e38ac7558f028c53180c20e8e9f1b823c447558e388c073a647848dbb1d5638ba2bec00d02570c84095446981720ae48d481d509ba03fc04e80cf0355054e34995968257428c210841d1f35049e00680bb8e461b74666400d80021c6400640afa9f6302a006c3d5001901f60ae8e96801b000438b8699000204dc1bd90f70dd200342bf85790b020a9c1a386e70dba1b8c9c29665015e0c841a892db0922174ca2081e50c4a009401580bb00fa1db4a97869109a604ac0d5966903aa03ec298812702c2057c845412b819e101c09540bb89221a6431281e5226e02240a9876d2a5e1a4426980bb036605ac093c2f12cda0c4c29881290f5a1e540938dd7052a11a2298cd271d2911a6193879d11aa2b347a3841d1e85049e75f8acd1af102ee0ea95c3035502be0008719015d02c612e8c0a815f0f5400087170d32000409b837b21ee1ba4006857f0b021b8c15386e725b6174c24894850c4a0b4417186550d221db2006c717258d000609b835108d200340578f5500023acc08281270f5a1e546fa407b8f5a1e54a18400188d200340578f55000202c40bb813706a207240e380f301760a5c7598037020a049c3d687cd00f63c940aa85310afa0a943fc8d2d21ad15f68568eb306f218a47fa4531817604dc05784691d6601ec7928049006e0a5c0068f5506a2438424183270af901ee1a88137015e11a4759800d1eaa041409387ad0f9a02c40e381c901e60004028807b0c060a942988d028c0742b475983790482180c7fa46298dd250ec3388c092055180e1a3943b1a6240aa192c535289502ee23490e7015f00340588469000204dc1a88699017602bc30189590e360c94314876f0f5a1e545d88dcf159a3d42301c0af017602c4000800d08d204dc1a881dd06d631b4435871b052e0c9431490ff0906180c6e7947f1fdd18a60248297064233f47318d6f1d5a00d4241815b18e10c9614b8e5d1af2039c19240af80021c6c09b80b103921a6400080af01e6071c05d829702ee11a4963851f0dd20de41528607194218a401b81550ede1eb45d890d11a5b0c9c0604bb18206120c41bc527106d18a60e481c701e604dc96386e906f20a9488a81770a3e181c2788e9b1d5a3aa42949127026e3aa43b695d10c5244945d885e11d05328600080b102ee03cc0e481370a3e071c96386e906f20a943038297001a11a472e8ebf1e3e3c6c01b81610906391402687a92abd21ce96d88730dd525662c0876d0e6a1bfc1cb871b02ee21ac4ac92db0292053411b8607106931b638d92c690d705dc9e4460780aa121404440af8e3602ba05dc00d08d204dc1a88f531d62041409387ad0f2a02ec5668dd281770c9c2348001016202ec79181c703921c6c09b8eb1258e147c86f84f509ee13c4303879d051240a4059900c8c0f11eca2590d48177071c85580f3116e104c85f40af839201ee0bb93c9258d003600080b102ee11a409b81af001a439c14b8eb31baa039c03d8f250f3a2cbc23b847d0c06023486b947f1c9e01547fa80ed054a0222006c0010e3602ec00680b1015e06bc0d98469026e4b1c28f84f1064e0a5c1a883250f3a120c23e944b21a10c9678f8dc51af102ee006829701620004057846906421c6c09b81af1ade00d472e8cfd1d5a120ca268793015602346f1820d11bd00360008469001a02c2057c1b3026e24e4609400d864a06bc0d881b302ee04dc1a88d4d1ba6438c05d80e71e461dbc59787ad0116003404687950f9a21ac72680af1fe6013c07684b1054a022486684770ce211343ce84f71d3a0a248144325826e3ac205dc137036603241059668816311a405d83251eaa3f1c07480b1000204dc1a890e7052e3acc84c875521ae1e9c3d691210f9a181c1b58ff518da36847924c6d8a6a0c8c20d8b232182393c10e93ae8c0f11a405d8606864b11a405d8fc701d202c4000813706a231b419282971d6637540ae81290f5a1f34650836b1fea09640028fc8994304dc759815d1baa0a5c074835103be143c8678005090234b2192cfc706a2181c1b5832498db11a405d81bb0c0d0c960748ddd1d6e057419280051a5a54247fb46078c0e3f1a5d1cd0d224a0de2304c735029a1d5c9a244c1854a0de205dc0b10e360002058c469026e0d4405880bb18da18247e384c1037e3d5473282971d66375479290e109061fa2260cfc709820a5c75990e109063282304cc6d017616040588469000204dc1a88ba303aa0dac1b0860922ae364c7e78f451cf5182634c835101d2383c14b8eb502ba04a43d687951e1e1e74241860909023d348654f0f9af250cc75f4eb5852e03a47318d6f1d5a397401a8483289a1e4ca194e0f9d623c9c3d687951ea650cc6e94ba38d32000405d85810eda31b40588469026e) (ReplayFast.packedGroup 6 0x85481a90410822412a0d1c12701fe072c87b86dd0a1e04dc34c80f919420ce495d81a3092e0bbc4cb41a38d32049c2c080ff039604dc87b86dd19421c846b3876c81ff000407f871b20d20f5409b824103aa328407f871b02f6152c2a88c770c4a0e540d18eb306a2057409487ad0f2a0f54650817b0c4a1c6c6ea94bf1c9d090609b83d519421a64093850f01fe1c7438d817b06a206f405c82d522da1fe41bc8e7f04820bc436e92971a1a152c2a8806b029a189402286031d6633340ae81290f4e1eb43d491211e4a18a417980e11b2e40aa314ce5516463d5a179c2f30fce3f5a301ce7d1ed23de47d384af1dbd03fe1ea8001026e43dc9c2837b0dba098407f84970e2e152c900814d20d20b5431283950c06068c3148d2f1e4a3aac7274629883e3a7a0d1ce111b2a023462440ff8c520f5409b837b04c243dc36e93852cca049c287857900020d442a8855306ce068c07f81d4834702e40448f8300a63fe474681a3206918a61ea813706f6098487b86dd270a049c287835105aa15442a98367072a189443586291a4a341e0b181290f5a1e5438880ab011a39347218df105321e02388cdd31b92332c6bc46299cee36447058eab1dad18960278d06872b03745d8804f0111068e0ae81290f5e1ffc1ca841f1de103fe7c18e8d0a96154c63b80ff013a06ac10d86250c521c4481a40ff81fe15442a981a3050a3fe46bfc0530111068e1a8815d02521eb46d68e2103463576833848120ad34c60f98b149a5f370420f8dba9a5b53cc34a8b509a4b107c74d4ccb853236fa622c6dd0e4125461c1935c8f9308bc4a84127824e0f5409b86991a5e1f246928c451c4e47f438f47c99a5e049c97083d5026e1a643e492c70a3e357437484f5031e0de487b817704ba0f5409b8d2d2b0a11640398081199608e2696c25d026e0f540ee91d70592083c6658a5700e6474422c47c980021f248348d2d0f9234bc0bc812725c20f5409b869901f20ce48eb82b91afe0774107819323de34c412e8ccb00e6009452b91d108b214746ac84f1241624da698c3d5026e328c6984d7f87aa04dc05f82d51a6134b61ea813704c20e5c1bd47c99a5e05e409392e107aa4454000813706a21a643b6871b1a5a24e42a8870d21ee0dec0ee8c130dd2098428e8d672b0a079422c95d1004a34340448ff901da1f246d64d6782f203e419c95c323ad34be09392e107aa04dc34c81df017e02e46ae94691a5d357605980bf07aa04dc963851f09ea13dc806845900e635fa697c3d5026e077c05c80bf024e4b840008d2d1a5e34c416a90689a9b3e2c823841f207534c61bc837b0dd205ec693c51d0ce2349a697cca120d134b605c80bf07aa04dc38d85510aa643dc1bd86e904c21474693d4ff011133c681a8ef718fe3ff2666d0e708fa435a64fc1fb19e11f267468d03006a327c3d68e21199a12b40f2903502be1f22691cd6d1b5e35d46ce871b18fe368a681c0df1c4133f63b7812902c23be2666d4d70f261eac64f8e8c99430a8c154837a993f1dbc094815f1ddd31ee06f8de298e3037c6fe4c419f0603946d64bb197623102389c7131c1531066c880df1c152ec607280e11acd234e605851d023a34f2462cea91cc633c475747c9a0ce030482e47558b5641ba389c9491f591c4614c84191a5e369a314d03908324142312ceef08323bca260c29908fa1e221ebc16302ae396a1d7c5ab20c9063e09b84c121ed060e09488d30f59054e70182051d95049e00081370d3224e41ea83af03be077460981270e3a125c38b85530e224b8c1bd90f7054e1ba43128153132e022406e80ed1d263bf46d78b2f011a38920a9c3d500da2ec40a98338824f0f5409b83af03be4b1c28f91fd024e1ba42488457030643dc93b818f0e321f2407c815324bd0ebe1ea8137017e02e4093871d092e154c971837b21ee0a9c37480890a3a00949cb4127826e4b1c28f86e909ea51041bc40a786fe49a203dc8dd122a0ebc4cc400da0763e2c20c9052800304dc34c83210002003409382ad0e261c7403d83d5031e15fc0e482e506c6099412e80a727220e4427a84f709e200541eb80731aba30721ebc6251a4654ba1c8d2db10e612440f28628814f06cc0e482b905d618e431d863d0c7e490c3758c0b002a029c5e891da831f0f5409b92c70a3e1ba427a84f709220de497994410c4a02fc8d486730c92565c60e407b824e0004389800d07ae04dc34c807b0dd213d427b88c5072215fc28483d525760de412e926518e207540c78199130631040399276831f1d54605818f227d31c603d86e9026e0f541bc800d07ae23141c8857f24ca4e440de8d7f2a7e1d52624cd951cfa2cbc76f439180f61ba409380010e3a003409b8390918b01ec374812700021c740068137002a0e4628f83d525e6077c05f939880f7049c000871d026e4c6c96d807b0722572441dc491086a0794307846e8723000409387130e3a4b1c96d8cc1026e4c6c03d873512020d1c1b092af09220ab400683d706421a641c88d232a5e189462b87558d32137419188dd118a0f1485643918e261c7496392db19821cd4480836129160e6434a82e5057202e4921839080f70004093871d026e4c6c03d84699242315c672407b801a049c00087130e3a4b6c9638cc100f64abc248813726360e64190869908d2102c3aa82e50ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8caf594c081ff012421b40d38792285a05dc053053a0222057c0492205029616a80f501921cd48b68089059a0b7405f8b5f0d2a295c32a8d27080e100c27980a4804b0a146bf82ee8003000408e884f0175000609386991db20904093857f0d32094426e8025000204dc74680af023a03b437f804f004a03fc00080d307320e5c46f8bd1011211dcb3c95c30e9e515c8318ef71a424172069c3510002009407f8cfd0f4e1ecc08e80ed024e06cc0e586ff009e15fc09b869921ee0dec39286e9054e4b6c24891bb2882174c62f93d7005610d406986910bee0c4c8318f3f1dee417482581f9118d0476093857f0d32137408e427b9c4a3d040fb8efc823b0474120c0250481047609380bb039603fc09b8699023a01440b5895921ee4e141bd86dd0dd2052439292db046e0a9c8dd42518b021db208ec1270afe1a6426e8025000204dc7468001004a388409383510002009407f8cfd0f5a1e5405d81c9023a07c66818dac823b52fc6d640d1a24252a205dc1270afe1a6426e80af804a03fc000809da0c616b47c1403f83e239047da81eb1e2d009605d82a901fe049c09b8699007e06cc07c8177265a0ce476c8025009e189410880d1060e550c60592db089a00cc61a811c804b1a6405d82a9007e03e419c82b905e2049c99681e1036607240e580ff026e0d44012851b0dd21b6c00a837929e61a54203825d12b2295c605808b015e14e404e8de3165e37c204ec05f18f631c40948df11c66027471d40af9af236f46e18d6f1afa2eb404ec3a10f4e1efc64040679b9214e472140258d3202ec154803f01f20ce415c82f1024e4cb40f081770392072c07f857f0af2160421f85090c0e01a40338251013a46ec012939728821744176409d813a02ba128c70304f502be3758c010a72309a033c1370eda1c6434a95d1080e2e8c18f403f824e15fc34c84dd00ce02ec15480ff024e15fc09b8699015e0c2401f8fab07aa4bcc1bc927704ba1c041508391253e005201fc309015e00fc03380bb01fe049c2bc81371aaa0d8428d86db0dca00548cd825106d60b5c69681d486c3142466094c88613049c03380ff0af2133438f827b8dfe333a128c1370a9102c636d871e815f00fc03380bb055203fc093857f0d321b743748361068e0d8c96d871f015e0ce413d801b00da315c05540af8d320d8c1b086e305520e6400d957b10560ae463780ab89220794269403f80ce02ec15480ff024e15fc2bc81370d3203d48b6825101660b3416e86e30dba1b9c37492db013a124401f83990c0e14fcab68ccf0d2a195204ec6dd0e3d019e05d80ff024e15fc2c081370d321db4387873500ce21cc128857d06d6075426e80ab009e027405840ab8d3204dc093806704a202ec2be836b03aa16043b687350e1e03fc43982a90af202ac73b8309067201b405787591d42105474d4309826e0754372876d0e6a49b434a82b90612295c05743098d2a1cd45ef40ab8d3204dc093806704a22ec405d857d0b021db439a870f01fe21cc27b839909e2053428484f50e320aa41a888fd06723eac9c8825d00da11b4605808b0612057409487ad0f2a02ac46a8dcd1af234846e743099762455c74b8855061123f634c8137024e019c12880bb0afa0dac0ea85810eda1cd438780ff10e61b9438c82a90af249b434a88fd05721a5439a95d117460c7c5efc407014a588a47ec055015f1b9416b825d015d2156751828d1b0638046b48ec88afb04dc033854987aa0de2184c79d061210de0238de484a3074c16a837880cf02ec09385810d321c64387876d055203fc2bf81370dd20d841b192db086e0754033854900361d8a033c699024e160405d80ff0afe0aa43b687190dd24b6c21b8855026e34d41b183471762019c1288e5f0afa0d4413d92e103ca3ac47408e831d0a2f7a2bec13701fe02ec09385810d321c642bf86e925b634d4154876d086e215403382f11ade378c2be853884a32ec42ee91571cce35ac6f08e791cf6395c0468293289a4dc2033c699024e15fc05d82a90b021db438c80ff0dd24b6c21b8d35176221541b1834706a223f413d92e118920794128806719e2437c6918f2284a3057409487ad0f9a1e5466588d526b202ac128808d1c2523f634c81270afe02ec15485810eda1c6407f86e925b610dc69a8bb110aa0d8c1b0813706a20bc469281e52ba22e8c624815d02521e9c8908ccd19e2393479188fd1ba5349605d871925c1348e69090d499e30a4c1468fd4999b057409487a722421eb401b8ccb11aa34c472680c11c8d332e3ce8309008e37c2624d1571eb2400474b8308886f1b9c39a916d25c202cc16682dd0d2a195421b948500e630d2184c037284502ee07f830901751f9e36e8722861303fc093857f0b0204dc34c876d0e6a1bfc39283d521ee4e141bd86e70dd24b6c24885d3061247640f292ec8c530bfc29c460382be05740aa8ecc85df3db480440ff8d32049c76c80fe8347107c6d240ff81fe068c38d8241800241a207fc127034603fc0e58579026e05e434c871b01f2328419c91d70a961c54a798cce834700040d190690346049c07f81cb21ee1b749c281c90a1e000409b83510e2e15441b382ef04820bce746906720ae40d46658ef6848305e406e82390112078412080531a450bbe1bd817906a201fc14d823903c233c474642419a06) (ReplayFast.packedGroup 6 0x5a634c812722b21a6419393070611049e7c19123185503d67fc93cd1fc5034e002871b0e2e1a6428793f91cc21a649fc80d301ea0b7c05240f59f060b7c6bd40d38d324fe404c8024814b107c21190408133108c1d740259f06456476b8e771f8a3d941ab95070f5a0c9c3e68d9b0bd90016386871b0aa21c5c0008699004a05a40028099014a144c28893d31e06423c8418fe11b6e4234024815709020a4c07296be814b026438b85510e1a05a438d80a527a63c0c74a908f21063f843d18db6814b15440b4854b25224f4c8438f031d2a423c7f08db708fa0a4c3f440998e2e154438685530eca05a438d80f50176060c2ed8099036a07341b18f431e0641d484790831fc2078c2e380a505de0882052c0d31375026607a80bb05b202649a38f031d2a423c8418cf1090208cc3ce409981ea02ec28e81d90dd202640528071024d060e28993f905b23c0c74a9075201612bc7f041698e6a0b540c1811d0a0e140c0b4418385aa144c287816985a6077a002c0250aa61c342a8854b0e2e1cd4002857f0a22140c287873d1cfe060c1208169053a02eca048625072a1bac13e825504b23ac213ec29d048e2fb439a82cb05b60cb432a827d229257420b4c16302d20e4412ac291083e3a6c7868dbd0f0242720b4c1bf02d109060b1825482d3058c1208eb11ea605a481442418522090472e8cf51d4a3a0c024823b89024c949b6418383a606f407a80bb04763b8c7408fd51fca3cd41aa81828477107c74d8f0d20263d1c1ab818383c631fa002c0250eca1c342a887170d320014283851303064f4c66f85db02c608ec7718ff11b323fac7f9804901ca120414c83ada8ea1e0a11dc12d0e6a000411d829d28121bac21b83ad083e42aa21bc24707a20d3a11dc16304760eb41c8c3911e450eb61488163083e3c3402490a91b7a427407283ac84770a440968163000206dc1e8823b1e423c647918d791dd2120425880e50096440a11dd57d02c608ec7a98dd32052078c08394330702482409e423b80920a440b1843701ca08ec0348d49075b12c408d423b8e6a1bac072804902c60d3c11d85ff09660eb41c0826b16162d4c589443782c637246be8d9f26da078c083838128261f1a1d6cf3918ea409a0c1c005004a07341b1818287230a44855902906a60e420c1c41f0b5642a208dc0390b8e12049fd4005804a058c2a985510a961c5c34c811b0306147473f84f527a6001412acee31d0236647f58ff30092040c072848105321e22002c29102c609547908f191cba3c8c6bc848109620d5c07280052205095614881630092095414e8625072a09646b78eaf1d4a12c488184811d6109661ab8d0684ab11b412a90e31d62374c86690d5020612c449e4255848233d47418ea907021e12120c29106ae541c3d687cd04b24c7c2e3902283071c3406487350236075c08c81df004a058c3b285530aa2152c38b80010d32110419d83b316be4f4c948824103063b8c7408d991fe63fb4024810301ca13020c1d5d103be000416d81d702fa0f0425691d124564a74b0f81ab04aa01b406e818284ab12b4ae887350d32095419c80a100e22ec40c1c4a104760eb478d8e5d1e460d5c0c143ad85220eb47588dd306ae1e5c3ce43ad80920a441b08061220611f475443619ade3cec6e642558656101c22e80888483318422c411b8aa61c342a887170d3203d405d82d903b20264052807102361474374812798160aec125411b81ea1a6416c85510aa602ec01293f9023616ac7f8411b8236107c786411b883e3a6c80981ef06ae31fa012c70d0e36152c38b8735000200942bc857f0a22140c287873d023a176c73b8f951f8a3d947dc83570b8e2ac42c28ab8804b1c3438d85510e2e1cd400086990236141c289811d04aa049c000811b0d3200942a8824127a63b5a120c51300021cd438b870d0a0e047466f85530aa21a64024815906c209021c8c3812d1d090612093d31ec90d86029829d0c4a2fa41ca8e0b1f863ee48a68d910f0e02343c9948884831a649e98fc51f863ee48a68d911eea171c258824082371a64000802503be075c16986990aa20d8438b812702350d8638d8255a7a63e5208dc0c90eca154c38685510a961c5c08d851d0bb613d412a8053053a02ec5f480dd1cee0c268a6879d1dad0956abe846d06c1046e0be83c10aa2152c39a869908820cec1d993d31cee3f147b28d9125223b5cae8806186ae1dbc03087ad0cae17142fd87cd159612cc43683ac804b154c38d85510e2e1cd407a82d5004a02ecabe83090a2606d40e683631dae3f147b28fb90b8e3e5479781071eea08f47cf811b02b20e041a9809710ae1f1c12a4363817e1cf208dcf751e5e3e7c7058381020e0d4c0fb811a861315442a980f501761c5c38d80250e1a152c184851d0bb61ba492b83611f2a3b347368f911f261cf4301810307210d861b08edd1cae3b1c7698ec91daa171c1ab85e115850d860ac836106c6399c7b28f6302061cf41c8c4ad1ca50d8e1b18e7b1cd239d42e383810bc22c2a1b1c15906ae1dbc3d687af103a1ffc7758f771ee6171c45643619ce63eec7b08f711f6e0d5c1c0831f8bc22a02184d44b27f23ef476b8e771f2a3f147b28f7508fa1dbc3ce8357070217ac3d742efa1da189216bc04d00963b9a120c44b103e1f3c9b6412785220a647b3411da85e)) (q (ReplayFast.packedGroup 6 0x2d3447a8b32889b12cc9df8a8c889719649d68394875b000c0b787350a961c341d6966d0c864d3a221c3b3086e22645468cab157110de5558abf0b322ad21ebca5d14ca166453643b39456226451743ad8e2e0eb42a5800302de1a64304814d0dca2fc409681130a3a15fc26e94291962324c6398c3d1a9634ec1498019009a0ebe0ae87d0875b1c342a5800302de1cd421f8069269d0e56377961a87232cf45998599168d0d8e5398a770de24dfa1acca2b145e4f0c9bf8a2c86133f8474a835920e90956026804b008e385a0c1c0290305093ea60852f04a90906127824085df435423c90cc83db106420f909483d707b40f58e3a85af180c72b81591cd90a4602680491e3509f607f845884b33eb47ca84111f3d018607a8060849f03a462042419882039c6c842339efe081c76541a3834641ec78983812039068e0d18f0306fa3ba20d1c37f0706402a0c1c02d035505a6750935d1e25049e2b68573141d03fe2df922c81d703ac04b8f15267502960529075084240d2069cf831af63e52057cdf112923c4a056c04905ad02663a7869524dd00960f48eba801f05741eb4005a91e1baa001c0010d321c5c2a585510e361c340028099004a000c06980f501fe15fc0078423024e02b424085ab212502b6265916b095a1cd434c81a3015e3c1c7828c5502d202b4770815d07ae141c0c186ea834700ec6bb804902ae4a0c538842f08da36d2093c57f095a42146d98f01015e11f40939080815f055c057400f899645ac256869901a61cd40078f91190a361c7cc8e3f1cda141c37581691eba060e492852e82d312042e39518801f12b434c80d302d2060c0078d73049e1114217843108da3b52056d50d05225afa007c03b0092056453892832a1a10bc0078793015a11b46c74169895a3b4c0b48183824e452a0b4c1590092440c6c640ff80021c5c38d8005004a000c07a86990aa20264069816901fd03d614b828f052a03d20b4c71b0e2e1a640b481a3090208cca3480f1084636e478381831c5908ce211908e8347068c2118f0083471a640d1946901e2108c6d98e29030707ac191853882d31a640b4818309ba108c78141838d3213743ce81570092060cb5f84231d2a14448464183884636da0b4c699030608cc78081631e3251a40788def008e05a2119c6990092055c0d1946901e205a42118e288347108c8414183884636ca07fc699004a1c5c07f84dd229903fe00087170e36026401280030d321544069800522b2060c3868735034608cc6268ecd1dba3b5ca34807f01e203fc6f2808d02d2342c28385110dd63b6c25894890f26206c22585c30b8e14bc7634233a2b21a64119815909ba3e52119c79d00921a64b5f823328d203c40b48de10a223832119ce770a223f0a0d1c69909ba36420c1c69909ba3ee20b4c08d006a484a069c0dd01d2039c2728d908007009404c80050e3615442a5871700021a640b4851101a609640c184ad000201840018241024f45242214003824e058c0d1803b2a1a29c43c9800304664a0a001c049000602b46ba4233885e003c056846d1b55068e6d480af1de9049e6c28f811d963e2402481590902440a069c1690a22009404c80050e36154438b80010d32034c09381839b463dec8198eef207240dc01a804902ae1204a3a82330f05049e34c8551000a026406981690a22009438d87170002018426e8c051f06058c6ae827d030606dc093803b2a1a4a0c3c9800f015a068a13ec0491ded060e0b18c05030600eca8692830f26003c0568dac830736a44688f3c82d3009404c80050e3615442a5871700021a640b484ad0afe09640c18e871dde40e413e8233852608ca0c1c0610306058c1778e911cb23a3c6b68e8b009200d424083ac85df00dc13e8d751df63bd441c84812a1a1e0c148c79314a509f63ce8f370481096626580dd09c908ce1198fd882d31a640028099004a05a2120c24120b211e482f4241890211f482a41839cd63e047658dbf1f1105a638b871b0aa2034c26e82f281a703742738c4080c308cc0b4402581320014386871b0e2e1cd40008699087e144c287806903be075c22083b30232060c0308025192a034c120948f16bd09060f284dd1b6e3c0c8478e95210e00d40ab876f052e355a069ce6d1b0e3e547668b2f1a6e02340788e04804b00040ef81d70766523c34c84dd08460092030c69900021c6c00280990a26143c0eb870d0e6a10fc034844103be0ecc08c818301a601846d18e871dde40d45978d37011a03c470e4183a91e19ccb3f82e880c31c5c38680050132144c28781d70e6a10fc034844103be0ecc000833b02320f04a47817d0eca000434c8b5f03ca574426e81691d1a419c77b8dad00c23f6a069c0dd1a6e310204cc0050e36154434c8099039a034c1208183260e36c20c1c699030509062a8871b000a02640e680d30846090212ac5c10dd509062a8871b000a02640e680d30d32107c983904084674f347fc416985220a647ee4127883e40fa069c69901a64c1c7ca40d38d32034c9838d7a81a71a640934099800a1c6c2a887170d32034c0b4809904664c1c74a42338d32108c9838e8c81331a6404c818301d208cc34c93068467420c781908f09020a5c3ce4183a60e40d204cc6990132074c9a380a481334c1c04c416981a6001438d85510e2e1a640b493071ced) (q (ReplayFast.packedGroup 6 0x19cc6294549a0a608047a0454183de07cc6f9453f8c52414a298cc3f1721018e1f680628a1343942d58fc68a0b18f432784d089d7414c77e837f2075118e10c800d88c60032269c67300ce1342267c4cf0b26162452a44cf94de161c52f445f88fa117a21ad483086a2462264c0550066302c21a851c869f45fc8c1895a8493523c1a7824905cd13061da840c895312a42b2426384c62d7a248c49103d207bc76044919e6207ec76d447381e249fa22ec1cd0255116659983c3155511460f981ef1bed113626184dc888703cca57443d9dbe08147084437837e04aa214c00301210f5e32c94eb2c35054e0a981ef1bcd00960128f2a8767124c26543ad8ae615b45364391a0a63bf480189511d250d8e1b1907086db19cc1754363a00617848304361817e075a1acc67305760ba218dc6392c690c2611e8776860b0e0c1c0907e85e73c5c776837d1e110bbe1c7939485c724fc2b6896c85c329442b78a4e825704ac6a642dd86da1c8216dd4b720e1049e09389ef0ade27aa16bd30926d50b4630c8088859f16cc37692a90e5e13aa166c63b0c961322148c4171ef90a0631d864b09a1096e7c38fa3083a3e5a12cc305067100960f7802484af374429c8e4a844f452c6428e191851034e1558624814b0294069411d823a09620f8c4f32a9215d4b1b41ed859a0b7432a41698c76193417540f58c7e4b32051c6392bf1003e00782d680c31224239405d850627141f289d280071c6c2a58002800b1a5418c4003800605e438b8061000a1cd4000805d0a0e144c0e080a280bb000c0bc80052962000c0bc871700c2001439a800100ba140c28781c901474f2ca0e870d0472475c375807f0a5e0b9202ec0c9000605e438b8061000a110c39a80010d3215443868f370472475c8f0807f00da037407981dd0232028c02e886b083a089a051c2e5088214bc121866d08a200cc05182ea81332a842b78a9a80c31c5c0018179000a08e407680fb01ba01fc04081cb038603248eb81b1038e0f0422182290e6a000488a83d10a961c3407a95d101320f743ac9497052221ac0b482b906323434892844119be372c030815903e207b417741f18f0e1e743c98d6f1cc6331c6f1416982d210dc32c8773145228942cc8a2682d3376c3b983ad0cb20e4204cc86b01320a0421e81a3082e12440b440f58396070c79b40ad9dfe41cc1c1900480cf18fcaca40058e1a15442a587170e6a000400286912ba21504236843b01fd01760f882f2800b019c2a8854b0d32000c11b84e500ba1c34ae18d470e2e078422182290002571405683dd0eb2085400285790afe144428781c9279603d421442279d3642848558f0d1c6636f423e825681eb0c8c193853110d61c4420e85391c650016056820f2b8a1cd40009497000a02fc0e080c901661cd407a82e305a21954ab684ab09ea147207ad5c50d32154411b84e52b86351c2a5873500022d7c18d827d061210dc1918a2b14420f14226400583ba0b94a0e8507025a0012056c7630c72192416d82ea80cf000c0e581c3019206c4a4b81c70aa2152c239823700ba351c3868717088605e439a80012b8a089c3ac8067279645ac5af866d08821144167865519d212aa033c00102f208dc23981cb038e06c40e194972b8a089c10a83dd0782570c34c84e503c208a439a80f5049a062c17088f11ff2317c12d80670996587c469843f067602b419183d70cb24f0cb0d8887110a211c3f683590b9e4cbc51d40ad887e0d8a033c473015a525c13e8b7900ce10a207ac0f50f7a1d8207ad49708e609f45bc842901ea0a44033cdcb1d12056452c847306460c9c03383d72786586c44388450d3607b41b0879d2d7e3aba113c69909ca570c0f0876319e6089c31c864923a2035c174802b01160a6c13184590346372c9ae88c502b23a5202ec70d2b86000c6a385510a961c5c11b844302f21a6419080bb067255f41518b5f00ba0c6eae295c3046e08a4000869909ca0c6c1ee820f076658e4214ca5916f21a7c437881510ce1dec434884d085111367f290ab0b8e4272214c429089a3dbc1e1845c889b10dc643885323d909f6282827c876715fc651431b8ec6006c16dc1af01d6089a02ec70d2b861a640018717046e0ce41518b5f02f2154405d957d1a8e152c22180030396070c06481b1292e1a6411b95c3038e0b6c1e095c5064208a439a800109ca0c6c1ee875900ba132c21f844106760d8a18dd5c314b206c40e381cb0d32089c3b1831b0c8e133a1b1c4291026204442391cd108a200c3bd844d07663dbc1b1444dac9e11747b7844c89233d2c0ff8e3a8887110c001854b2629110e38b800304261cd4386966d0c8638da21ece211ebe36b21d6c32310ed0c6e5bc822907821a7c433877b08860e541c8887707ad000e38d800284ab00cc605843c83db120423e90c8823b07b483d841520e9017652c832116f21a7c433877b24820f0416d82cb088619541ca849923f60e441eb82b310bd000e001816f0e2e0174096831a80bb152c001816f029a4b2400184f7020200b400083ad0d32124426093cd2afa1d5c39a821d007a09542a8949f29820474a0d807f09ca50a402e8c3d1c3233ea260c16f087e01a42a586088923000c0b787350a9659b43218bfc86a705bc63b430986a60c2474d83571fc90d4e184835506a63a0222ec4b3167a) (ReplayFast.packedGroup 6 0x30dc127807f0afe2162127c069087e1b6437286df0b760f54127429397024f82113cb8101961b6432185bd0b8216fc61a854b1252089c4128047075e10a40df81d30ec6324c438801918664874034843f285200ec3c1879118522f941498bfa875f032c2a5864b0dca06fc2b48cce844f16f42df80cb170230d42a5892900d210fca1485bb183206fc61b860728361adc61e8c7300d210fc08283af044d30de31d81d30c9a0ba2619c15d02c630ca61ac0cb0e2e35425c0c1bf01961c7461a817b0e361b642de85bf178a5b8c2a5921d12522e043d781d31a56010c0288011193a311c1d78c78978b032c38d8d50821b08c414940cb819604323a5ccff083e344a023c0470e961ada065c0cb186e073c5e24c3783a2032a61ac069087e1b6437286df0b760a941b5824e985733b42108d18985350c46394c198032324a031c0631a51011e026804718311d9e15395e489cf01cc03684e68ccb19943b34c27890651325f3cbe7190a05646264be782ae058c62a437f8b5e422a179c2f306fe2f9a60acc0b0a31303e05182e501ea45e413346ab8e720af43558654980b03ec89c4c01890e5342182d021060a3c5a5fec6672b792c56172949b05d52b0e58a8ac28a7b13c4a3687f90a792fe6a29883b10690ec607183b097e300dc01d8ea697cf0e0c80740ad97ce02b47858381202107f60fe905320060bfc7124bed89be123428d46418c8248825f3c0ad06fe0df477244018e061002122c2452b7d12ee25d956c962b0bdc58a4af195e2429a384c53b0a7a1c242374bdfac4e102a5d8c53b00aa30525d6c145073514ce299923288ff11fc86f848121952d4e168956285132d4c835828920592d4e14682971ffd11fe23f84832199153e2a7854d01112d361f586f71a2e4e82168c61705a109260878248962b0bec70a442d87ca10b2585c4f12c565722578c5ad1f3d2b86a2985e910692b66202949c95873fec70f4ab3957a1614559483d80fe20f2558c16b269d01de33980768d030cf41c78680951b200c4b14a7787be0e3cabc4a178c321c9230ecb49142e2c2222ac61d08aa4f2a31bd3dd0e3d16d62da86830c6d22061f783eb147121be13c886e834f069c4408c3a94e71a4ca8b4a69acb2573212cc259055655f252ccd6123d1295e8d28c2094a735948da8bd6945b1b6c28d427784ee1864ab14a2b90ee1c8a513c16d269d10b61f7842c92b3183c4ac929a94431a4c13c85f684cb0994ab24a17a47629ba364c6730d91127e2d9849e93df21a4ab346818dfa09b41f391cf0d0127061c791a0932b13d49614975a162149c788496d8dde34724acd44b27952536347832f2aa5242e2b589728543218c110405787c2015a123c24705410efe48586e9077d242e48586e71299242e957890a92a318fc32386b4929324a48868f32927f218479682071d710efe60d83be8edf04cc09b839a8c134d743b783e70c121e9a1a1c7470686356c273482b90560f141e489b0927b497415c93ee924b33847e3406380c6017248cc6410c921ae2430c1fb04023b42148c8611f3a0a447c6485190a2411c20a905291fb1acc3b648f586fe2f9a46fcc4b06e91c463888c368ff712543fd48db8cba1bb4a9a48d58db6145a469c67301ea46a426882bf057634f2124c2490dd50ffe2d78d9087eb0ffc1fa48d189461372465c70b0dd5231e279851890df1c045e643f5939e0fd450e43ff939e0fdc1ff47e5a17642f42d78fac87ff0ffc4f042c1811a1f9213ac2c104e9087e086821e90af215c4374819903242a210fd0f3043d20e61f18ae0902720e440948c5ad2232a210fc21f0eda206a415c9e30786270240dc82b103521de1cc8fbe90e756841b9486f9f8616b486e486d98c61c7a26dc4db09b2022240ccf9f0b5e429a10fcccf18ba087a149c2931031087e10f85d290d70aec01945d38ba6335210fcccf0326076c05c81d90e6e13cc2b281330c8e19a4631851706d21ae419780a1209e102c10f486190c2104c2088f7a90c33e3c20e8f7e90af16a42d58fc090ab469493948398b5216ac7d0482b8b5216ac7e5481f87d62b6240ed3671a11206e7e685ad21d1204e85785ad1f451f3635087cc8fff18fc32386ba823701a408d8a7119591fa60c5961522491f4638495f08f9f01a42588bf4813f03c404f47cd8d5219521d6cf1d1e52178477642e1875a0b822c0c6672c3e16023e3c49329ed09d613a83188767123c1d947af80d2120423c8d408f470f8c4c788112a551e5e596850b15d90cce3798c9086630cc419980888f130cd419b80888f0b1e142c5859517191e16506858713f51e061f183e11355170e0c985c28eef2d14535923b16091dce1f583fd233a29a23a6c61b24791d161f0964e893f2fe432e849f110d1c461a0833f14f9193e6a18974895315e4254462982f2475a312c67715e115062a0956a8c3f1964a75897283ff07fc70441fda2ca0bdc17d8e1a83f3187c31281f903fa37da312cdff04063b1230fce411e2e07dc7a74609a2422c52303c3d50315180e4e3859313a511461918994887b114421e45ff91b630fc4ff45ed8afe316a2f5cdeb2add096614e82588bb7197463645d38b2e336a2e8c4f50e89173e0b288ca8b8b011c43043ab878a0eaa0a0c1550281170e56e874c84c7187c13140438926010a2c0c6e9181d15f607288d08adb)))) (q (q (ReplayFast.packedGroup 6 0xc8c1e486ef07ad1b7e36f8b6c8e93200c3bd8caf0e891b7e58f83c5149a0acc49a8ae5223e201c4048845112e1b7c5b483fd16de277c5b583230cfa196434f46df95ca2934a9b8b1e8d9702448db8b6a8c5f00045b540758c5e2d9c2b780748c5f21fc271923b149a4b2c0be888b102a1bfc317407590fe138c91d8a4d0dfe01d4ae189e88c5f24d427985792b86159c4f4895f2b8e0e3c54c43f795ca0fdc1e2911516d90fde37b83f7068224d43179521222a2db43658bdd12da2da462b8a988a03076c0ec943724fa14021bbc70306ed1ad612e86b4868f0d1cac3442b88561b7a1e3c33f0dde0f1c98694dc832f46e40cb92390e791b7e21686de8e7b0afc43544bf897e12dc14946eb82b6040c9af46e79f6a07bc78b41e98cc219745bb40cb83d2032a13ec27d13691b961e48a9a8dbf28fc1ef8a488db30f9440f46bf929a1ae6245924b23cd0e2e3fb838a8d6f0f3c95f46b58e06304422046ab81e2499a008c0110d5514ce00885328493004412446b180222ac232ac011144d193e00896028c9b004446541ed802207b2325c0110f99190e00893bc8c7700449a745c780225332188c011062117060088c7c85fb004417e45bf802220a22dec01111d5027e008809e8b7700445fb4569802259a22a6c01116a1143600891b289af0044a7d44bb802244f224bc0112275122e008953288c3004428640a180220282220c011255d0c0e00883028233004408c43af8022522a1bbc01125110dce008934486e300448a8431780224da2184c01108810b8e008887a85bb0044480410f8022043a166c01122890a4e008865485170044375428180221ce480d82fd0b4109f64db89bd135e261c4cd42778e9e2c2a12cc68f2c89093e33186b8844f1bbc3768a9c84034034aa141ffaa7e2152065c0cb127e07bc75e41e983ea24fa0f3c1e7040207d41048df883cf079c0ff8f2c83cf07a40f98dfa836b01fc12c4169878629da08dc49b09ad010e0438042821b1ac452b40cb83d2218201dc085007503262a6848a80d3026c25d40638d2609da023c48f04f9010e0388cbe8077021c7f4401980720c2200bc0fd092630ba008c069087e192c326863b0196005c0218011003200ec268873d05d5004600b863b00321d4400b8010808b0b8c2b78573126d010e325804300d210fc022801700da01cc01d944e808b005c31d87490023010c0088069087e0b3401d8045035a470c02382e30ade1f3c49b4047802e3522022c017019100ee00b80630021005e065804300aa014c02880110dce16ec2de81c5002e1c6c38b81cb06ea23c461688f311ee23943b8831723fd005e00b857f0022521c0654017802e1b9c008803b0392071402380cb008601b402780710022190c31d871d265a1ad40f0833917fe309417885388087043402184610022010c02280190dce0dcc06481c12839010e0658011008604360228019002205a4031c1c10191011600c801101961b9c0e281c900760114023c3752839011600880438aa21ca201dc011039205a200cc011002e070c064401783960046034803b0dce032c00c8047002e010c38b806300a20114029805500222f9c08d87af021a0dcc16a81b50e7a12b4881948117e506d602380170dce0064086837305aa032c021871700c6014c08d80550f5e01a401d804500a200445f387830f52079c3c88c93036a06e43a587cf25ea2fd20dac069007600445f387830f2230a4688841f17d5043600c8047002e032c021871700c6014c08d80550f5e01a401d804500a200445f387830f52079c31d942f0a221d4408684ad0e7a089c0da87cf1a91089e32686e7077a247c02a87af00d200ec022805100221e0c3e98d3b115a089c1e283c311f1089e0348ca70b8e34520f3c05500a6014437385bb0b7a20941bb8c2d11ca23cc47b81e723fe340468a8cc91885018e03181370032507403185c10b7e04b480a411b82360a641468cbc823734041458cd280c7032488a80cb008601a421f8017008e0064a2985510aa615e44128c2d0dce0ddc3c4876d08522aca021c01700325a1200bc04701961b6438d817b0e3a0aa400b941f178a03f4b7180430ff201a421f85bb0b7a32dc32740178032011c373811b06f20b540ef857f008e032c00b80fd10b1005e065811b0032011c36c871b0dce0de416a8227049e0cb403681d518d2005c204913f00c5093e065871d0e36190c31d86b50b7a17049e38047055205ec3fc88770002350c4c042278aa2032a08dc047019605ec939410d802201a42de85bf0a9629c44948d41281a046a023c0cb008e006438d9686808f00646158c9c803301a421f8227049e0a0488a80cb044e0a4c12782dd05a616f42df854b1252011c0e687170e7a35243e783af0d32324c034803b003232c40868d4a85bb0a4c12780cb02ea1b641b886bf05b90dc6149824f019605d436c837105bb1c8416e927286e3032c113863b0e920a4c12781cd02ea125c0698d5f0f9e06dc1b891c305c615bc49b4293844e01a421f824f0502089c12781cd01960a4c2498069087e192ca2787c700da0dc2140c1cd05010a4e31d8643186a1ae41138069087e0b340658d510e364fc414987cf222a0ebe3b6842916f624ec2b78c6716e50a4e0e6824f8192089e0e880cb0db22e04113824f0d7e1c842bf873c849f032c11382930e2e) (ReplayFast.packedGroup 6 0x70474941579e82023c1d0404ba0d200f40b18f8b019a3bf40ac81571b5e12b483081e1097a416c23c843102ca3d04083804b01be389410a905311ea49ac3da4165807a033477e8159071a0a140f0820d041e389427580df0b8a135418e416382ae36bc2569061007a0a140b180e520d212f4538905a82af130c834404b850a29c201ed06920760ab401e816505323e2c1528fdf007201fc04380831812400c025828506d2416c16d93eb260e534425684c50d32595c83786150d1e4e8c71280e10476538c447842f088e16bc3e9906d0f0614d40ab8efc847741c4830836308621814a8e844682cb41c42408065a0d20da482d403da0760a647c582ad20e216b4836803d0902416c14c8f8b0a1e1d5201ec28520760ab403f808701063024801804b054a3f7c01c82991f1636bc072803d00ca1e0c3c885ab20de14947a0821903723bf43ce8e9280cb3e2c032815702ca057477e906d1d260bd410e810b1e82413c9b98e250a4241841b1852509aa1e64232403d85323e2c6d782a51fbe00e403f808701063024801823d055a41c414281e120a612bc712803d04763bf410b8f410b5a41b4138826f02ba3a4c289905b0a4a1e4c3e5936c84e3120423e905b064a4182137c4af1c4a0394801804b0ef215f43c684ad07ce09cc8348cb506c508ee0f0807f010e020c60482ad054a3f7c80182991f1636bc82980e520e2055c1c1823b20da51643dc8527028508ee0ab81391b5e0394156907100fe021c0418c0920060a9414283911fbe00e402585130476416a01ed05305323e2c6d780e5054a3f7c01c807f010e020c6049003047a012c1569071050a078401e8efd02ae0e0c137878d0fb61de43dd8483090250f4836905b0a263a4a01ec1e1050a01fc043808318120ab41528fdf200608f401c82991f1636bc82984af1c4a085c7a0803d02ca05748368e93021614943c987d704e24dcc1b14525a86636ba01ec1e1050a01fc043808318120ab41528fdf200608f401c82991f16414c2578e25042e3d040729071007a1e4c34485ad095a41b442c9068807b012c3eb8787268609c424190610bbe00f483644af81ca400c0259071011a0bfca3b879f0fae4d8c13883830bbe0d8c77e803d20da0594b18429980fe021c0418c092006078414c820d035e083c712853f1b5d0a6623b80cd1dfa01fc04380831812400c0f08f41095e070c0e381cb1d2636bc8378155011e0a642ab8e25030e08543e190530f6e1792257c0cd1dfa0a947ef807f010e020c6049003208e14942578e928a4b07040044477819a3bf408381030ee23d021d9ce9308ee124c246848720da416c830816108621354292882287433d042a481118aae061a066c16b019a084c1d9884f019a22dc71280f31b5e04443c98cc6822304447498cef019a170481d815f29f9082e82381cb20dd03364278e2502223a4c0b5805120a61f340f0820b1e82041404982370532411c1d081850f861f143d587a1170640ec06684d520d2418446c8487227230248d395ad062a0eec21540cd81264c9c066805f05fe562c801835129591f360b58411a70e41a214ccf41012604140f08237038e072c6d7906f0aae41a40c387c30f8a1eac3ca8e4529ae41b4256885881eb0b9405180f5127904468249053022240ec0e18411208d044693e810b19ee414c0d68f410422389414c95db03c207140e081c32bce41bc6d790470aae037c1d081110f8a1e84a2482f1110256a214cc10b02d60532060c29901811ebe043828508da10bc8754771835a3a4a3abc1af1b5d1bae0fd81ad1e8117fe2ab808f22e517b677e85270dd50ece8e08f40861344541e885ed076e17fc18495d308061db2184c3d10bda0edc2ff8733057a216c05f82430afe445415183b309960c2442b80f90f5e1da419c4309a22a1ce418487570f5d17fe1e88c230bda49640c8877124c614c629885fe876715fc3b883d1057a216c39982a3017e1ce425f83b30a3e04cc26d8fb0876715fc1d98be902ea30348c847c78b5a422a3d7c3d10eda574c96e47a388a6132a3b8c64707a217b41db87710afe4a723b8c733061a0f4415e885b054603f43528338832b0d340ca91068bdb0af41e880bf0bda4cc23a8c40f18060c623a5ca8314fe2a1462c8a808953067425446df8d2a1d7211fd125047e458ca8b46bb874232022f2c107070604f229ec68304da1792188c1490a7909161b991f2800b0cbc15c873509161bfc3b494f3293a1a3435d8311000a09fc0188029048a02fc25546cb80a24852332d2792b4118be27885ba8c4f103c87a4329851e03a419490f128f5101e376961a87ef13e44af918c87b30e3c1e486ef21f6109431393a9102101d603a8b6f0ea201d45b7840707ee550458f4075880e01d45b683d90cca18ba03ac6cb163e101c1e2893518ae2da4572807511311b2e203926d0d95101e88a8b6d0e962dbc20386df2b8a27a2365c6cb14991b7e54c83c9126a08bc57283e9071e571c7d4881116d61dec44c89df16d1101e54c8b6d0dde0f2458f86df080e27a411787a315c9101e2038ae5293a01d4b0d8b6a8e971d2c1fb8b1e8e972a6488a8b6d0e961d462cb89e88e970f4437783c92cce477c52683dd15ca59bc34383fd16d643ec449866906421fb4ad1953a8d971d2c3b486ca8e97351c5b6874b0c5e2a623a5cb6b0cfa)) (q (ReplayFast.packedGroup 6 0x15402790b91c7a135444f43818326007c2c48593128900fe2c4801f803e00fc010806d00aa014c027807307020c7435986a10d5a1dac4cc894f09be0e2cb13873311c224cc1f083c514ea23fc97083d512fe326c24f857b12e10e2e01f801f063a1dac4cc856f062625c21c0c06d00aa01cc4c6835792f6139200fc01f007d0c76036831d004105d60ba8357078624ba1b4d019070241e21abc3c902e9014602a805300a10c4e010806d00e615d426f403f862600fa18ec07309c90c4e010806d00e646dc27240518c1a17ca01fc917004201b403984df2baa46e40ce806f00e201b40399495009e014411c840d007d008602a804f00420c741898a91129d0c4e1ab831286c71c042fa431d863a00841ab809112950d5e010804f00aa2a4218ec02100aa013c548835712864e6c18e43578b2216141ab889e864b261446e826d12290c46432963c80430c9400fc04f00a20c441b1889f12561f2400f891d033a162c4a2401f80a2013c44f87c90042007c1ce81ab15ba16444a1436386220c9447189430b0a0d5e924894486230c9402a80510b0e0d5c2c683110a7649244a943118b1a46dc001831086af16544538add0b1a228a192c921199e15e4a4b819311750c764a783139242163c4a1431192ae2b744b342ff833a58e216fc5750e0e1cdc2a582e30b4220d41b9866510760b6e2bc929885a3471c3a042738d0609ca140c323050256ac4c541b5836a0ce214cd0430b5a3df2140c6fb064622fc29e884d0c5a27ba13dc60110922a52139c6fb04da179a138c3d304df16145a242458cb629a4a32423b8af213cc001851909ba06b442b421b84064924415859508b10866297864c84171034860420387920f145448595249220aa0f5c2b9065e54a499d91e483775b3cb684187ad9e2b420c2c6a5014505d647c83c511cd059e2da838a82cb144409986370e45058e5498a2f15062ad4555877f15950566331874c815f1c4c0f580ae82af020404280870621050e079823882830fa41ef89e081db091429b92c8819b1a54201966c811b15e4463407985021672025c203076100360258f8b019a01e4046827b01da00346778239010a027c834408d80963e2c0668efd00f2081471286eb1d26040c103905317a240ec56b831320060e040ac81230f4e1ecc2c8814080ff061ca6d812280f301fc749807920da012c7c580cd0bd901fe0258f8b001a05c4208407980963e2c0bc800d0821012e834804b1e82003403c86ab1c4901e63aa80791b5e012c7a085ad20da0034117807f1dfa51bc089933f0a42418426a94a90f3e205c305816480ff01e46d7808d00963d043aa81b91d26039459740798b5a41b48348493017e4faa025c7550b5a41b42888e93020a51ec3d391210f7e16b4836822f001a33bc8348493013e38940498b23030a0bc41f0839d0812414a01ec7a5264d00360258f8b02ae41a4025807f1c4a00f4518817502f640ec0068e9300fe38940258f8b04363d042d5906f00f232d425684c31b5e1a240a1879280f301e477e804b1f160784830852d10ea34143da835506ae1e4482381671fbd01e603f8e2500963e2c10e803d001a16b40b6807920d901fe0258f8b00fe3d040dd82191dfa03840b181b9037a3a4c7558dae82c7012c0b141bb80963e2c03f8f410b56284c428407f80fe012c7c5875500963e2c288815680ff012c7c58e93020a23ec03f416785be14920abc5ad20d9050e3d5807f8096082c7c5406582e6325a025c03d009641b40bc80651c4a01e6518906880cb012c83680cd1dfa00f4032852d20c201542448c5e80cb012c8368065092641a2032c03d18be01e40668efd1e82041c01e81e100aa418426a80650f7221d41378e930ede40ea032c7a1104e52a430580651b5d01e6834820f20a60834712804b20da05e40668efd007a03ec2498d7f0112400c18a82ff15d5012e03c8f41035a08d40254079819a3bf429381e1020e01e43da87910f521f041388daf02ae08546638e248097083c829820d1c4a033477e85270a8a00f4749810320d203ec1d980891afe1b2c801831505fe233201ec04b1e8200f403f8daf035e06ec1c6812a80ff012c7a0803d071a050c77e807f036610da0a1c04b02863d0203fc04b1e8207840b1820d041e06b471290530c123a4a025c04b007a01fc04381e10476059c14c8f8b019a3bf40ac8273038207146d7906f011e0b448a48513289e132a168c52129b10a6611d857f0ea909ce1c6808300fe01c4043857f0a9610d44a482d10e41059e83681671dfa03342d68f8a82cf00f4836823b095a0e340b38f8b04e61e443d486891b5e391422e8e9284e700f411d84ad02ce3e2c3da85ce82cf041c0b381e104e61ed43ea42738f221ea43e082711b5e535c712821502ad09c60e08e451d25082ea3d8e9282af414c0668efd08ee05f404781570d76082a137c0cd1dfa05640f0852d027d012e025823b80fe021c26f906882cb143c82d4143807a0e3406684628097012c0a180cd02c71d547c54143809641bc0a185ab1f15050e01e8efd02b241841c681e102c638940b28f41041e13ac29684d502861ee43d094a90ead05960b1804b20de41847128093007a3bf40ac8c9e82c700f477e8159009641bc2569061071a078410a820d09d63d04296810702861ed43e0906902ae36bc1b4905b28c2) (q (ReplayFast.packedGroup 6 0xb644438845074a19648188b650cf21a7a16cc1ed2cce445419082d9073e0e965bf859316c50e7e32c94dd0002321c54b8aa30e7e40c41f286c10d8e4e7c43242d9964e3dbc0008a8683db599c88a82d910ce1dec0f6839f16663dbc2a4439facce161c2c9858d169258cc59f41eda22a599c16c88670ef6173c6a78d530cb607b486085df0936217c1cf83a5215a3d540df81b10a11177e32d83e507462e822e7c65b0cf219ec2e78b35074715cc97542d9acce0c84b26963d0cf22cd40f68af707be43020f6cd55222a0784178832106160c3472785c10a720b640f690ad09320e8c433963d078a173a1d1cd4f0cb61cc441784b50ad615cc2e7885f07463d540d785088b9f19e433d8ba08b8b17145c68585170917162c3858d174d17066ea85391c9d16d694585e923010e4e1c98231084d169e154886283770cbc15c95f4830f06ec0c3458387be0e3cad745818eea50e22bec3d12a7915ee0f98e348adb193c964927d23f9013e0278e4889ef13dc1a6828a8a9f195c2d9872f093a5554b1e424f8c36093a138c271167508ee11d86ff2b86153c2c5859516560b7c596454f93b2275c2c382df13b508ee42e823b0b0a16444ed454980022a2223bc477010a10da0b2c13702c9052e0a592c90dc2146211dc4ad0a921a54b1c9263236e1d9411d8b568a931984279857924921cd42b982df0a92153c4eb86ff045e15b4000864f07222b5459894b5027652745548eda8adb1cec54482030e8622143fa930515a9153e2c68549a4920b7c4ec8595165514fe29f85491486153cb198a448a9f14ec2c48a488a9314ec2c78a488a7f267c29d8a490b4e290229dc53b148114f6204949c8a7714ec2c38a448a774924292899f148616945204525a4920b7a11ec59315c500ae15d9570804f00ac01380b3047913ae087811903a9131e0ed84c703b9139e3e38f9489b705ac9c344c3a4461fc488844bd845e0f8c213898f102112de4c787f2800b5274334840927be188c3088004895f196425788672b9912be1e287488953190423295ac86130d041d3401f803e0c22250c01f09510fde00f83f6832f007c0cb449f803e1cf2240c01f0d6911e600f88de802f007c00b4477803e28aa232c01f11b1118e00f8c1488bb007c5a94459803e153a0d3c01f034d043600f810c877f007c1df4447803e583221bc01f10d910d600f8876843f007c10f4431803e136a216c01f11a50cc600f8330883b007c2c04411803e1e2212ac01f04a90ffe00f86c887b3007c4c143b3803e2fba1afc01f06bd007600f801c8763007c60343ab803e265a035c01f00d50e8600f8c628723007c4af438b803e317a0d0c01f03410e0600f8c5c86af007c4ef4135803e04d2199c01f0c550c9600f856c863b007c6284313803e315a187c01f189d0c0600f8c2e85f3007c610428f803e307a129c01f17c108f600f8c1c82eb007c60d4089803e305a03dc01f237501ce00f8c0c80e3007c394406d803e128202ac01f1815014e00f91548067007c0194051803e0222027c5af1c1501161ff8dce807f0f841ef8a36804707bc70440218afe4b1a00fd11500420154011801f122a0fac01f88f9130a467444987f511620c94010806d00e60e442724023807e007c011802100aa01141ce805302ea1bbc5d9833f009e243a022c02100aa00fc038801f004601b4039805111ee239c47280450e720c741f586d311e6351430d9107057a243432584b709bd014600f80510b26241a02ac06d00aa01cc1ab4051803e1bdc1f583d9047a01ec9d086750d0a01444a3407b871e0cf41e486ef112622443f687f50ef64cbc1ae92ff2446226403d423d87d60f641c7833d0dee0f24377867f233a31645a688930fda1fd4997835d244601ee147823d04a501be687896e80a7011419988f6809f1bcca9140458ade15cc47791b911d100fe027803f0042014c1ea80452351014e036807309bd011603680730d4a139201fc04f007e490c010806d00e60cbc272403f809e00fc011801f123e014c37b8341008a23742c4895d119e46e4464404585664cdc1e2804480a724544608589117a242432c86611222125c482404f807e007c3a9802100a6013c158864907aa0ae4216840b008a01bc48188c1078a426c8088e3111fa0be481e406f803e1bdc01f82b10c920ae40228051123e0f141a09169266e19fc46b405180aa014c9724045885a0154029892f11ba24541a086f707fa4cdc44a88930fc21fd402292e5064901163438301083a337201fd53f004700fc028856b004601ec022806f00da0f5405f813703be08e40c8891e80f70e0401040238716014401f801f008a2f5405f802100460af41e8873326624f548b54045808a067449785731235014601f817d003e0084036807307ca0c3c1c583a10752202444b919d062613943a9805500460e44028807b0fa20eac4bb89548743007c47c85970ade226c0c988ee87230ae4197868f24850c4e00f89850b2e15bc189438ba56a00fa1c0c6d10b0657f435484e6862725940c988a8861f0e0401f801f02fa0eac2b5830f00de01b403880730626011488588a487030f5401f856b061e05f400f87530002264418980452ba601ea01fc03f0b2e007a01fc01f070200fc1f5889c807f0e0400f8753007e229c0ce8391081a0e2a1c8c02100da01cc2bd84de8717) (ReplayFast.packedGroup 6 0x28c17291ad2722041c3ad810b0156558c39c864d0bee10ec39c812f86ee038a08bd56903e607bc6ef40ab81460af417293a706da57cc083810b077a10148d69391022e06b49ad819d03661d6c055872508521e12055c7170156147a08bc0a3057a0b949d3836d2be6041c0858117118a029208bc1170e72077c092c28b0a0e1c9208bc7390516140c39241118e72066416c410b880a0ed41a2852f11060a9c9ad95a103aa14440ed41078e5a4aca080d69d2d422dfa072cb9d172654dc57940bda2d6115c33591b109a21254983404f809e392a05bc9950ce64a8405b82bf093e04bc23140b78ce64a8417382eb04c202dc05e80550269038e2fb95310be10386064843481bf1bb44bc40dd878612f206bc7310b6d03461ce8a58812f02fc04b40838692020a013c3d5004d031e39d8202818b0a6c11f40c18e7213da05dc65903d100ee040803a814f0c9400f40978afe10b2041c57f0839017e2a8855300a1012e179830480871f9c36e83ab0e4100e60a4814f09fa04542dd402f8b12524a009c02f0026010c7d34013807a004c4ba802f00263c44025805f1c72037c0fb80391b81012e00980bb1e2100be8568097214a020c71c803d2162004c788802f1d3e040c0258fa70b5e547c85a87ad18021e54a5f8dc08097025c8528487007a42c40098f11005e3a7c08181550092346c07d8c0509be199c256804b0a42151ca25846d2a36452484f842f0d161ebc87584450526014440681770f6241e4092829510020b24823404b812e429424380fb09be12b40418e3900263c440178e9f02060554880812303ee1eb47a4879529ae012a04bc03d2162004c788852908f600bc68f8e9e810700f485885ad1f4e004c4ba805f805e3a7c0098f11295651447a4404b835e370201ed0ad005e124c01e804b00be08a4a6881d480bf3e9c025804d8afe521a025c03d005e07649c490b5007a3d240098f11005e3a7c0aa804b2136085471c80930aae327cb1f90a50a42017a025c1e1092603ec0bc805100263c440178e9f02aa013400b8c09086a325c00690191fce012c0418e38809b004c788802f1d3e41e405388010546037201ec04d007a14840098f11005e3a7ca539100809b013401ec03d037a37040098f11005e3a7c081815503663e9c0f78097214a03042bf8123196a1e9c2c680d11c7103067d380131e2207bc05dc02f22023a7a04bcfa700263c440f7802f01ae3a7a01ec0131e22025c852852d0079025e017805f89263cda01ec02f1d3e004c788910103c21aacaec402f805e025c01790ad01f605c4a5280131e22041c01e80bb00be427a05dc0bb00263c4428990b128be083202fc02f0382370404781c5216a00f40098f11020e017c3c787bf0221017e0098f112912017c073813d027e411c4ba90ad005e004c7888493002e0a1c1b4403d805e0e943da87c1005e00f40098f11020e023c08840bb817642c401785a9074902ee01780970a2242d405d909f0a4200bc0098f1103823704258808f020e07ec2ab94668177144c017803d002642c4290802f1e2206b47a483a503f617fa04bc1ad1e9100e60d78f48805f00e47d3401380263e9c2d590b50b5a42c48568493012e05bc2888e9f02ba143c5f880431a360d4c0a6863b1e9200bc18b871528f6520c85b90790f5a03048524097802601367d3854b0b5a42c2021c0e5012e370201cc5ab0b5a42d428890b0802742b401c90b5002616a48584039838a32ec7a4801321623a7c0b081050086048c3d581c91b82136c0f08211007238e2021d0b10b5242d201ec1c11b8100e6049879f0f8623b4a544013808642b400981472711004e8568493187203ec0618f49008614dc29a852102d6052410882131c72426c08080131d3e071485a81890aae00e484d90a520f203741d580bb278a42dc80c837d0bc22c0a009ce390126078407d8493214a047c01e800d05f6038c06280130f3e11f43d590b708ca0a9c83c945d1fcd00f685282a90756328405d830b278a41e485b901910020df418f4013806e38e40498285009a031c01e879f00261e1c0af9079055a0aa414f90b715861f7480c404382d605349648c131e92010c6e0810b1d3e346c0f082111c72037c08093270f3e038483c87150d61040626a892d2149010e08b811518263d2407984430422084c0cf909b039242d42b185570db242b4a6592e9031e10ac5848d091582010c3ef40e18f5604040af812281bb105c0064039854a00e206bc52d2201025e07480e1208e38e404b933b03da4e8a04bc0e11c72025c0749047215a037468d84b9098a0c0c06b420da8964292041c1e1042a083484d8f49070617943ec88b280733f9c14f9019055a42dc0438071001a00e41428083035a07047a48dc101ce2b343c987cb26da427c17b8f110a26309c85842f7821633dc84d82f70292330c1088e38874b071485a43a386de4a121cfd3f9268e145a185c2a300e50b6602a828a85570aac03d4287853a01ca01ec4d5007907b619784dd222a599c42e876d03da0b641438b5916622d5c2cf95b30af22d12143d115065e0a1c8ad8bd8850f07841978287173e25745794287873e221c41886610ae60bc4ad99119015217041858307218240ac1e283df215a0b4c0e581bf1fea3f1c7aa828726ca50ca1cfc66107450b665be859316c107b688a832103da))))) (q (q (q (ReplayFast.packedGroup 6 0x9d210ac381043501ae2a886ff0eba01ac05142058386085410281710aa2104210ac205236e085213aca010786207210ac1c1014605c428994af041e07140e08205025a08541418493289e521c02f806d04ea496420542838742543a102d4af041e58e466784290b8902d619282830615020e31e865105cd008e1028022803b15fc333813721ee00743718083016a1a8426bc4d703b905be39c819102de0882140c18f074249cc393403f883200fc1a9834905020dd2137c26f167503960728a5a89ab2bcc582859915f905d60ba915c86d70dacb104201805200b4100401180221c6c9c041e9a22a07a20d7d115035d039688a80e4830f44540c34163a22a058a10dd1150435132688a8a52898b44543a544bda22a59d2068d11501a10b8688a82e0820344540804099a22a0262093d115024d12e688a8b788963445458b44a7a22a34e2243d115221d11fe88a8d6088fb44542cd447ba22a3592233d11512d5119688a896888bf44545e9445da22a2c4a222d11515bd110e88a8b06885f445457f442da22a29b2211d115145d107e88a8a04883b44545324419a22a2cca20bd115170d101688a89fc87ef445455543f1a22a27421d5d11516790e9688a8a92874744545074399a22a2d1a1c1d11517510dfe88a8bc286fb445450f4379a22a28f21bad11515e90da688a89e286a744545cd434da22a286a1a4d11514b90c9688a8bb8863f44545ad4317a22a2ed2188d11517390c2e88a8ba0860b44545bf4303a22a2f2a17dd115178d0bde88a8ad085e7445455a42dba22a2afa166d11515950b1688a8b6285274454528421fa22a2ba20f3d1151541073688a8b26836f44545df41a9a22a2e520b9d115158d019e41e874709bd019607392128023004438d84f30af2231c0db81cd02e601942b3927300cd03fe64b94ad0495023639b84ff01fd004638d82db0e8e1c6c04684f303521c6428a81e7035a00449c78560802344540d481350436004438d87192b3e137440c41e7a3721594a42863f0bad06a609a87370e1e06a408c948f0e1e0b8a0d4d497222a00443b6813504361c6c0f3875903521cdc2e388d103922bc20f3d11500221db4b368647296906a60af806503a900463b4871b03ce06a43a392730d460044038816d0666129c2ae855f0e12087a0d4c1e7033a1c640d4891903ce0ef41a692590941079e0f3832f03ce1a3c0d487192a1d079e88a821b03521da4205842b212906a62798747107a06a495884de8353445439b86a90d42079c1498769059a086c28682c5081e06a425042cd8e361da466c82cd00ba103484b85ad1f390b3635486a1059a079e3a384a3107a137a065c1e70196078493e933b03a909d6347833104e90a4688a85970b222ee2141d11514f22c6c4c38bd683f72f240008ac08247041459c812282633e1420d8130821f043ca47828a83ef0a8c297404f852207dc0fd8419084640f2022c0450a72013a022c04504ad05060a089ce80bb0a0c02e83f110710b76321837485b3430c2d68fb482df05bc31d403f807e14fc1f38ad485931b6485942c7a0361334156876e855319dca70831083031e4c0c094bc853f3e541bf908c852b0f0c0bf83e3159d0a261ea8012850b070c0e5851880371a54977801a84f3081c0fa8ede84bb017c28c4255826e4b6c00a851e84831c0c1fb423f847614fa10cc0bf232108461898bbc841b0c4c50a42038cfa19ec51241fb871a0f0420f829083ef0a447c78415083640ba0f7d4372a1604420a5d27d258a052a0f6c6991f55021630b808501021a4c539845d08ce09e401941e994da161c52e41d99692161c59a41af968e161c599419f833e06bc8db8b0c833f067c58841af833e2c4404881af0eca2c3a0d7caef033e2c4437f8595139a570c51d84af2b8a2b6a0cfc59315dd05ee94e80bf00cd00de0aa803681e3492c078850d01b104c62098fa080f301e407bc39902624afa03cc079072e598a03cc3450e720ddc07b807901fa1acc0288437091a04dc5164079a36e03dc1a29541270e4aac10f81bd00f103de1a280f7026e0dd41bc817b002e0a94518871d0e3656b4489915d18060c64931840e8243194c16382c504a903de2498345032204dc09080f7046e0752090c43506e900de02480370241063e1d086bc83130dbc032416b887e30c20b0c3b7181d053e2a58cce827f053c92c82bd077a0d3408880b30392058436e813f080a084c0e086e9066613242a18cce82c3053c15e83bd022207240e0816102f246ba0b0c1430221057e0bb8c96829f06bc088413f822206bc98c4111822204d60ce8332822301e408880ab057a57cc88a876d057a0b940c895410aa649641de8c97181e0a9c6224111815614c203cc2bd274e0b940888883077a02acaf991150eda06440ce807882230af4af98111015644543b6812a822302ac15e95f3222a1db43f383bd29ce06b40d9851882171c048924107854e1ce4220821881571bfc05182e50eb602ac39c93a7020e042c3218405026a0af417293a701460db4af9810702160ef40558009074646b49c8875b0e32558c202873905fa1c6c0ef811104ba0ddc16e8343107a1d1c92b824124fe04fc833905d1d1a388422f8ef6827f11fc120813f029e39dc2d68eac829f1e7409e8288827f3b5c2108f0c827b040c41b4135a24e0f6441e40aba74e) (ReplayFast.packedGroup 6 0x4ac01c414b858e24e201cc123007204d401583c90536162c4e1412b81be048c09a83c90b1203b62cb89b881bf048c01c80ed0bb200ac06f83c125fa052c0068421027e04ac1a18fc68297215480d40df878200ac97e8123007203b42ec81350792441c19d86dd01be19b413185d5247a13fc1c5814b05aa076c0b281d482970f040068421274e1fec7e340df81be04040c24123805654fc0158039026a06442ce802b078204dc88b8199090104461a292a7050e4b72076c02b01da00e409a83c1022255842984111805603b41a2803925b903b601c813500560f241e080ed25fa064492c8669003e04446a2855b087e2234091814b036b162454d414b826a0f2433085730b1229f45528773105a53b2091c3c9007204d4015829b0b0e2ab2088c01f266602a406f8aa3155a2b24080866110a6462c88c40df8b121b9453e8a29157215cc06f40ed826a00e42984093866e2d5201cd1b700561bfc01c807d87b2110201cc3c9026a076401c89b9157a00ac0a58195078216448d68aaf070e16841918149234a03b201cc14b0056007c0ca82bd03b20f241e283c100fa00e41db83bb033206cc0dc80330ba2394408e91ad10a900e620191a523ae00e41da862f0b16044201cc403234a00e47d588550dfe0f042d0809303aa144439280d30f9204462c289b68127100c05c943705aa06d43e484ff137a26bc4df899b04f626ea03ec3c103de100c1e0819503e2022409f811101da073ca1b85ef0842029473b8f2f1c163f1c2c592790e3601f4049812283e30f040de811083df0af41dd81bd0366135402740ed8e7204fc08881cf037a02242f7809d01da10a401289be83b35714015414b805657140a541a1a35a15040f78490832f48fc09f414b832e0f240d0814b0b1626fa0a5c197005606841e4842903b216140a585a1089107662c581a1832e04d41e48abd08520f2409a89b90b22052c2d08aae832f0ecc0154185956e0a6c56482cf150904d601583c1026900ae1dc8137062600ac2798579016f19c40f8402b878a00ac137859321f900ae1e2826f07720c4c5a7800116b20f0405b92a911121df401540b78ad615cc2b781cd03f602fc5fe8197030a125a015c3c504de0ee409b83c10056073405f857f232206848d78255016e43dc2298070834308a42a285b080570f1413783b906262d3c954888710622cd432e800116b219a41e0859522322794054802b005e15e40d0402f805e076201dc7010c2e00ec38f426f84de09c41e28469039a08ec29e446984e219a4346826f0e6a0ee41e080bf0afe04dc26b92c7232218a49c4958484e309bc29483c522e909be29483b9078a46dc1378271026e11a2137d5d504de15fc65944d7817e00ac2bf813709ae0152294c00107730f141e48a89078a0f242c383b88a2b000400f45138bf2140a287c32f0d1e2534385950e8a0f148409d8a608a074eb492244ff857a19b4131916f2a750fce7d194370af50c261f9898906110ad64b18427056a08c42c044fd8d0212ca194c60d065113de00089b48037006c05144dba4f6569493c44d587a24a9c0048160894715cc2b78ae6889357144db43b9818e2a2a1c3c58b14510e0603684d086d317ec224918510a50d7e2fc8282839b2c740e6859316510ca634586632bee175c9c891ab0c25073619489d5039a0c362c88074839b07341868b20839b0ca48db8b25039a15e48994329861a49245904327ab9a14fa186c58716390a0e39280110e3d0736141830d047e0732141c9d705be0a0a186c2f10c8e1024b364283850616544ec428389460a0c11f89d5039b128c0e684f30dfe2b4c1c883e9045e3ea4543428389e61bfc1c885a506d208164e289c1136107ee1418ac106260c0c14d8b49078a2f0444c887f09c6221c418865d03f60a0c5608b09040a187488f8b75020218d41ea96072a510a6e1418ac105360d1496e429b85062b041e781fb058649d4a9481bd076507ee14181fa850f029c186873285070c0c37783c905060f441438bc91ede004c44282510fda1fd41938a6f2cce2c245088275260a047c14d4327860627045844287850e0c0c1a88283003e2dd433083c90dde1cfc442888b0fda20545848301871e4cbc212824d064215f2143c28307ba477cad3428396120c0c5a4833f050618b437783c9050e0b249478bc91ede222c40a88850fea1fb415b82b30c620e3c99782751f5210940ae8327089609ac1c383850dfa5642143c2c9050d0a6e49c8baa850f0a1c1c78b08850f0c0c1e486ef050618b439f88850fda2d244c78811067e4a3c34c82b3084a109c5ed832906b90a0e5a4833f06060f2437782c912c62014404888b0e7e22643a08661178215ac5ba87ed06bd09d619e9598840b0c0c5a483c52bae18720e0c0a90ae1068e288810f0243333c21491b70b89043e0d6949680d701ac07d8137038606b428880f30a26132c28380f91ab2004c2b190e501320f241e1813f039901ae0e081ad038652bc10285130a0e04dc096855100be01ac386871b0e2e09d439a87692492068c172829b021e55f41dd80610241068e0b882051bb210a4143814d0346135213ac06b0e1a15440b881c1035a070c10285d9082204dc28382e521ea57cc328810e80d705c409b8507038206b40e281c3040a01ac2b185510506044413a80128507004c18080430772)) (q (ReplayFast.packedGroup 6 0xf440d3406b8622163418b40658b2a0c42030c3d1032d01467d884dd260e0db2023c7530056016a005c74f001600ee27888350a962b842f481b90a2d002e01d800b293a0894ae793a32bc6006c07780a28077002c11282230dfe03ac01d400ba93a59b4005868d2c721e12005c0cb0ea6016cb36804700164ba438d802b1216204a005c0cb019a1d4c02d8659110e2114818832125d21c6c015800b102611345784047809e1a547d8811c807b17ac6f48355022d00ee82781d4806b00ac14440178e3600d400b803b095203ec0bc849300a20a948fb81c72be900ee6ec8035807a152c0d1871d0e3605e401d91d70d7a00d49ad94b3073600044e7804703fa298c4d583e90a0d011e1cd87152722091c1ea912e807b1c6c01a803d0dfe1b7a01ec54b03461c7438d8179007600d401e823926b652cc04081b103961c541df92c903f2023479b8a90807b1c6c17881790076475c006871d006a00f4aa78143296601746e38e4100020b04863403d82f200ec8eb8035007a52cc18a403d82f252b201dc71b00761c74266403b807a011c03a803b0093163c2c68b64808f00f438a81a30e361c740bc88c300e2018411b838b086a0a945af804905ca020c0e480b3008e250428e8055057603fa024c71b038e0124023863d0ca20a3a030c03523bd01260e381cb1ab100f638a871b0e3a230c038838b0afe0a940bd403b8e3600d438a875e806f152c0904035806a1c6c01e854b036258e409040358e3600d41a883c117a205e401b88b704725504024806100d61c7421a808709261224205803b17460784548807d00ca0eb203ec02b06a501967598d050a5a435a030c035006e22dc0704049806a00dc0bc82392a8222dc5e891ef01c24a7c38e843508520184249848f236e498c31c91131522039201bc237006a1c5438e803700fa44fa01bc0f901e60f045e8840d081e1ce422092ad068a0b0c0d68119033244b401b8319018a10ec80640378782028a01ac71b006a05e4939800c806b0c845e881790e2a00dc0af94ad006900de19083c1027d00d61e095010eb62f7a005c04f001600d40458049006e3df414b80130e323e9201bc04f001600d4045804900ca00dc209800d19063b2c73582330e321c6c7c481311eb60a342938f6b1a0a4e441a880f48117023c209800d0e321c6c0458f88811f004c38c871b1f4a022e2418130809300d403285dd006e002c027808b07d2023c6c48f7d1d9e39bc07380490206055440780130a4e1c6c7d0408f882600347658e6b0e3604f4098408b80ca00dc01a800b011e022c0ea408f8bba36247be8ecf1cde039c0248155040e43bc3dc943c811700ac2098ecb1cd608cc93483f1078606442224065809e0624172405b83b20df201bc05b022600d4005803708263614006802b009e05b43878265029205340f0821704a6380c29c83e707c2111202dc065009d00de027800b006a3df401b8d8900b63b0c703821700cb0b940c481d480b700d40278c8905f900de644816d03c215a201ac00b082a106c009804f0e360a62005c00b009e00d421080130e3616b484b403580160034027871b0b5a4132005cf7f1f6a013c38c8fb3052e1c6c7d780111b16039c01a805b191a002417282511da201240ad8065198a022c005808f0f723cb42df803702c206ac0f087d4806f016c1a8836f006e39c2128c0a305ca013c3878c8d0b7a09941d786552bc613ec1b583b104a10996027816d00120e6a131c2d7159907c6015801283df161c06641d983b2059420f41d9819a0b7c2c383a28367000c278857f0b4249f428c41658b1a033209ac02b2c35033606689f3026a163c4ff413582ca06cc27b40cd82ca04d4046840503b207bc2ba80cd13ce268c2b98be283df05944ff867903b210140b28659026a0234381854b26f60a0c28989e683b313c404685310dfe076422089b483b314c40d9c165011a10144e389c1019a268a0b2c08d0e7205941bb834b0e0603044fd84a1236e14c20b2c9fb236e33444ff4135811a101437686ef13ee0f344da40bb8d2a59b2046c13513fe275c202808d134612bc29e89fa811b04d44ff86ff02ca27cc20289d7138e0f7c37e80bb13f206cc4da86ef071e263cb2581a50fe627d497f808d0976148c295847513ce15e42b990db21121c6c86c41b386820f7c37f8735080a00ac0d989f70cba1bb4947964b034a05f44fa84e923720e444f3848b06d227ea0d9c357000227ea05dc9d7026a27fc0b286950dfe10140d989b501761bb413289f68177271c1ef86ff13e61cd4202802b2c9606944fa84e90d8a0e4425d89590916279c05d89fb0a0610a41af41b393e6271c37e89d707be10141a886ef131e592c3f989f52446023413480e282cb275c0b283df138d059609a816513ad06161c782b504e905964ff840500561cac0b289f50ade1b0c0c289b50dde29d419f898f25ae4a344d18811110a21fc2ac87ed0f160ae44e386fb071e4cbc88889f9084a09348db85a10a96018c190960109ba218c3e34185800246dc4fd416585be27fa09ac40513ae16244fa857513ce25744e3412b84f21b9a072c0e51661048e1e78012807300ac01c92d681db4bfc880827481bf56d40d995fa807321049bb402b8056048c00f802b01be064401c8589079204d4091802b01be06440768038813315cc04c40df81be) (q (ReplayFast.packedGroup 6 0x7e64a8800a83b3228400541cf8d320d0a0e0c919001506f63ff800a837310dc00541b38862002a0acc159001506c6198800a834f326400541a38822002a0d0c7e90015066634c9690832f1a649eb41939226002a0bcc47100150106020800a82eb2aa4005416dab5a002a0b5c5b9001505861d0800a82b725ec0054157acae002a0aad5290015054e8fb800a82a358bc00541498a1a002a0a1c69909610506245800a827b46dc005413ba946002a098d393001504a634c8fb082431a648d2411d8d32476208bcd450015044ea4e800a8223223400541078dae002a081d1e7001503fe306800a81f7186c00540f58d321762079c611001503b63b4800a81a71abc00540c38d5a002a060c6a7001502ee351800a815b1a3c00540ab8d1a002a045c66900150226331800a810f188c00540658c42002a030c6990d2d013e34c84e4808f1a6419c403d865e002a01dc335001500e626c800a804b009456c807d099d00961e88025001e17640f8859306910096007808b09c1003eae280250072469417f8321007a003c005923f05c20f440ca81492236013c3a9805b008e00ec066404f809e00ac2f5404f8b1610b2012c2ff0072013c01283d1032a0af4ae280ab00c206f405981cf286e02241de92590f9205445a1803323e64b42012c3d1004a0f740ca800b0002003cae286ff0ea6016c4d3899d008e266c2c281f11f522694001822909e2055c055839f15e1013e007803d05c257143a9800b07a2013c02d89a1134e021c4438831038202aa027c3d1001e00f417095c5009e02ac03083f2809f0f44012800f007a0b84ae2804f00c2068403282f504b5013e007803d05c210841e895c5208a011c0558061286e3e1c0f98e22807b14540054039880600e201dc67b0c3d00e61e88025801e1bfc0129319254e56dc3b18695070e1a54005822f007228e443c842c80731a5434880390692166401d841c807315bc2ca8039146d0096012801f0dfe00f2012c6ff004a00f60ba8440804b0094ae28046804b4c64012883d06864ba438d8191224e2bc2012c02526321374061811c804b00f40568025053a4c640c8935b009d00f6007803d03224c6201ec0bb133900961db91632cd9003e3a9800b0cfa009419095c50182067400792a7003e034c01282f11f56003c953801f1ca25714060950b234a06540a4923f015d003e005800105e20094ae280c12a1603cc91f91a5032a05241e8800b0cfa0c840ce87591f62029c07a8855001e10a442b400f8bd60e740dc800f007a045c076880b025103d63a980d28183009417891a52b8a06540a480f3247e0f447d58321001619f43a9953f220e07fc00f833301821f24069c047024e0272060c0d30006568204ec61f00b50096005832301ea009417881e100c1009607980f503c20bc400580c1004a054c23980030139030607a81e124fa03cc37f87390016000c32780c11fa618bc17e8fd1036620ec1b340f58016000407a95c5001619f4023861f0ade03dc4e082ff139503de17f89b881eb1d4cae2805a81e7024400540ef87a204fa076c02b079503ae088801e81cf1c2c08340e580560f5a011c2070045038636e8246819700ac62c40c7879e03da047c1e1220102360158406810f00ac4b9406b8786160a032c1e10a0101463f687f501d9002e046808f0196573c035800b0b0e296a005c08f019601acae280e5011a023c065800b00a2031c598405187820acc88f880911160194a9b83e700d615bc53a930307aa021a005c4f12b9e002c2d08147042603842a588352c4a11ac24f805100ca00ac57840e18016168409c83dd0e6a01ac1bb88350676116c07080e58b0e2bca070c06b04e6161c5cc400b89e21d3c005854b21a620d2065c0cb0b1201aa065cb9f018f161c03540c5899a406c1bb8ae106ca4f72047c06b0aaa1e12046c06b0aaa1712045c02b0bb2020e1e8801280d70234035839d07a501ae047806b01062cec2c889e08107023c0358083140616545c24083818a1bfc04684f301060e442bc92608107023c0418591137d020e0468065018e0314045808f02821bbc06588af1156020c4f6898f034a19842b99245102213b427786f9110a21fc15b87ed09c60612065c08b0dfa04ec1c7806501160d040478141096e0e22062c08f07ea10342ec80c5019601ac0458065140628744bb8bdd041a26fa065c06b0b22165c5db40c580d6022c59d89e1045e141c7da408fa49202362e2806b8116019404784f1011a0314506802b0e06110455e86ef071e59c403540c5811e03145e4808d0116019401580cb14d60ff4448877b00d622643778bbd079a2af2065d66701190316ae2808d80ca00ac04780c509e2022c032808d10fe222c27188150eee573c50695c726ee0e3455e854b0aee4b1c96d82110bf215ac0b540c5811e2d14047854b179213c4045806517662af4963856b0a1502f62ba870317f20a0a047c525011d028e2a59380811f17642bc814a8117022c582406b80ca226439f8bbd0cc201aa046c06511325abc5de806b80d62dca045d249139d021e54f806b1589020e03289e1067e1bbc01591b900d605f450a865d251e12ec3c0853b07da2782040c193048101ae035857f00db442412f83ff26f101ae096910904be01b42bf80bc80cb019417d8587062101960358065069901aeb19806a80fb) (ReplayFast.packedGroup 6 0x1734421956680ab14bc4418a16809f15fc05f84d30ec20d640bd83db089e194424f8055025a0464145931b06c2000ca65801701c21864157404b80b6006c1e0801f00da15fc05f804f09a61d841ac83db089e194415c849f00aa04b41b9811905164c6c1b0917b0852000c215840b002e012c2624003800603d2027c0bf0afe01b403d801b049a016c1e080cd00ee10a43928747107a06240af804f0a3e10fc46d80bd20ed01de02d80bf0afe01b403d809700ee03d4058407b854e06640cb808300f612542654097812e0a9c1128199032e01ec28b409780ee14640c4872480ef154c07a8c970e41016e2ba87030dfe280200dc575003e006c07a8013030e00ac2c482da808f15fc05f836d012e0aec15f87bd025a118c0ee81df031a4e2200dc06d017e1bfc214801b00b60b9403b82a50e49006e074857f0852265437f8735003e02fc33980f90036011c0ee88c70a9a083cb364047817e03e439a806d0afe19cc09681ad093e0bb415181f7008e118426595c3098d03a62bf8429132a1bfc39a801f00da02fc33981df03b613ac04b849f05da4cc40fb802905c611840d584cb2b8604a2066c06d0aea2ae42c38aa680db15fc05f867300da442422b812d04be0e02063c00f01e902f616685fb02e502de33c8afb19cd02ae01181f50412379204ec58b0605020e1538c6a80ff2cb42578a5480f307342578a4a80b719cc05f857f162a48ba028c0ff25c1001604e805101da044c03f805b0812001417880cc80b7016c04e8051005603b40414051813a016c05b86030b12014403c833d071e02ac13481110ba6168417f8139141619fc5a640ab87d61bdc01588b109861fcc3bd85ab25ad01e605b860300a2162403c80f680a30fac37b809d00b601e403f802b136202ac2c786ef00a2221205bc9d300b601e44e186ef00fe279404e802b016e286444c888511161fb440a932f049a088c120803d2ab502de03c89c3071e0cf402d86ef013a00ac0208131049a27c41ad87ef2489027604e800f01ea016c015801307a2027603c807f136202744f280f50cf2163c4ec805b005613342fc844a813b01fc04e823f039a14fc25d81ef13b5027603f805b040a01e6000807f00f204f44f2809d0b1e32cc4ec40ab80b601fc01588992d5e277409881cc80f3016c0158079001e03d4091407980b600ac1e7801301da0f3c03c805b0056004c04e80ab10321c6cb3240ab818e0f3c1a291d725560f3c03c8175035a4bc435b87190381027602d802b016e01fc074809d09661a44b3680ab0811027603f80e90ad60274055c23b017902763a9807f00b600ac29f84090d0659b40558323013903a603f89e50af216244ed40cd847e14fc25d81cc817b15fc0e640b7879e004c1e783450e7204dc00080ed002a0b7203fc05b0056091c05b80bd07be0d04a3e883302ca047c3a082d1251a221c442887f10621fb4271911f0c5a18c4074855500fe266c25d89b3019a446429c811b08b616344db854b2b1901fe01584e3223e0adca3e881107be0e4c13a810500fd03a605e805b048e02dc1ef947d1022047c1a0928d00561d0443f84e3223e0ac4316863503de016c0158741110a1fb4443883113720e3c8888275265e10940748105049a0c8499e9601096a27aa08fc05b048e02f4a3e8811016e0e74015811f08120ae40d2856f024e26e433980bf00d61fac3f684e3110a322c88f41a5873a047c20481650976016c12380bd28fa20441ef80b70ae626cc2d59110823f15ac0b2805b048e02f4a3e884b016e15bc2b9811f137226ccafd84bb0e9e09f208fc05b02ca15cc2b7856b048e02f4a3e881106820f7c015838f222208a40898659078e4a3c08f817d06c227ac21488c682cb016c12380bd28fa20440158b4b016e270c45c88b502ca281cb2581a503f613bc27681eb11324df4137866104c907ae1ef838f0682221443f87ed09c60d7488f82b70569059605e83df00b6091ca3e881100562d2c05b89c3222208a41ce840d0a621c0c2a5857905061f940a580f5018502f605b805b135e05944e989771392152c2d0927d019a02f42cf89ca82cb05944e480cd0b0e0b7c4e540b7862607ac2798579026e02da0f5c271048e09bc02d802b113221fc1ce840d04e6274ca9b89ad00020f540f5427380b600ac3668589139509be02d802b033e2d2c50c424780b61bb4123826f04e60c4c50c8589141109ce137824704e30e7400080ed000909be123805b0dde07bc4dc424780b61bbc376827104de091c4d789bb148e25744d9424780b609c413786c70d8200ac1ce805d2a420fec20686ed09e60c4c4d480010e6e08340a08247072109c602d86ef04e20b7c0b289b684e313cc39b805b0dda0c4c37f839104e200040a04271873a016c20489a9095e044a137c05b0dde1bb450c83131385099652389f084b703d4009405b80b6164c066421f843e0e3c0f3425985b60e3c2214215878215e410a400bac5a002a007c699001d094e34c936080371a6400d42518652002a127c281001507ae0f5800a848f143c005401d803a002a049c09300150906180800a84730964005407980f2002a119c7510015089634c8766831f063c00540f181e2002a111c57d0015085e23b800a800b001400541bb8376002a108c6bf0015083635c800a840f253400541ff849e002a0fec69910a9)))) (q (q (ReplayFast.packedGroup 6 0x492402a807e806710a437f95c30cb200ac2b98743110e2114ae684ad299e000400792491bb616840198af12152071410982768067168439a8377022a33a4630803300d607445fc8d8119c901ae37f81e12b86215c6ed81c3038e14847578257109e440479040578ae6187a02ac0550002006c2b78993110e211432c832700aa000400d80bf0ce615bc4c988850fda21fc271888b102a00ac035865900ae161c51b406b8dde270429f953900d50156007802c80930c942c6830a8027012401a831f01ea004cb19800507c6533c1054013806a03d418f8303020200040c3801300f206fc0e881d3039601546ea8fc71eaa3acc11881812865015601a80f50002073c80d4049806a0a4401a8325009200d42c28302806b00d42148579118e533c2bc810f10ad00d602a8035097a0e0a02ac0350b0a01ea01ac03500ea533c02a81e9006a01d4a678055035e00d403a94cf00aa0acc191867d004e01f4a67865b013234fc2a78cf919c6161c0d4831303f9026603e865b1a7e024412285b319f21c6416d92e1036d01f624d849d171d01568c9801100aa579c2e1821b20ea10a40e584e680ab13e40cd80050812036c83d80df00a901d6ae780050b16165416f8b8e806b00d4222808d0122573c013865b0e6201d43ac814306ea0de424d82b31a7e0aa42d9845d252a067a03ac731011a573c013865b0e9e050c1ba837908ba126c15982a8806b0e3c013865b006a01d4000838f04b2161c1fb4075ab9e1c1c2e195ff074a086c211864705660c8c2288309059900d616f838f000a162c00082da804f00d401380050b2a0b12013c027006a0c1409e8027006a0c1404c80752b8a0734ae7807c813300d42c682c480fb000414981e7043e54b203cd4cf21c901269248004806b00d40248035004e01d403e800500f200d4013858716c9002e1ea800a80fb0c3401a80270b162dd4381854b0af24a64141883b275501e6b198b74806b00d409e40698b2a001201ac069000a165400781cd00d202341a0800507c6196401594cf045e162c7d48b5d152e0c4c01a83d501c200441a38f9f251e0c3c0e2817d08f101a6007806910ba01e2034d24900d2026409a887f09c6003c0e6800100fa51942c38a4e8133003c0e686ef000201f65118099194901a6ae7858d00e9009e063802707a20af4049875300fa0bfc045873901ae050401e92f9013617f406e8077255a43d406a80690466045c0c540dd807a0f4439c81410bfa0af40498211008a064c11940d78ea6009c03e80c707a2035c313805b03e101f606e807d004d0376013954101c6225c40a88930fda009c06e83dd018e035c074809900561bbc12084a281d3038c448877b01ae03a4015874081d3035c37781b481c7009cb33802507fa08f2070c001044d03768ef8026818f035c0138753005b03d40164027804e073406b823d1766164c54b4027839a035c3a983d5004e00ac2c4825b00262b9c39b8011270a069c18e819f0282197445e8a34804f073406b850b01ae00ac3a9856b0002035c5a586ed004e069c2b78b70804f04dc49c92490ba5002e15c808b007a0b9c13092a1004e024c3818459018e09fc0a8800b081a08745d840c782d604440798435018d03662cb800481af164c16240cd8856102c16c40c78e4a042c43940bd80620802046c0050dfe04f400780bd018e023421480cd0b2a2b52066c0cd0b1629f2066c3e30cb21bbc949898f02fe219c57680dd2b5619ba046c13d018e02f401586ff000a10a4046819f050617e430786250896165453d408d811a003c43f84e3019a221c42286590dfe0d7c34d40cd8c6219ec56a8a7b07c6258a063c001027902f6002859506e902ae1bf8bbb0ae6319204bc57f132a02fcb0083db06b2127c0968462811f08bc0b440858e0a038a004c1d50012014a041c58703f501ee2c38416804702ac0118ded03e63b4203bc0c700b5018e01e81bb02a207fc0c5405b81da06742984055841207d4702404b811e09d2022c08b01b203c4103402d87a207c2014d2170956002c21c81a0803702fc2bf805b005200b400d843f09964f5407a82530e3d006e01680290642006c1e0801f019a195c02285f90bb60e9417b83e512b60d3c43486c110421722022c029008a0cac196805f005a016c07a871e808b00a402d80450096000c0fe8720808b00b4014832100360f0400f80cd0afe17e4086929d09322c64022404b8052016c0fe8724805b006c014832100b60f0400f80cd0afe02fc39a8429005a07b40908203009610fc094929d03fa126439285f90089012e2658d330a3e03f417c84470249011632b85b30bb61a741d2842301ae2192016c01b00520b2c214873505a6016c00f806d017e0cac19684bb0d2a0dc42529265005a1c9494282f10afe147c23191af08a612fc1258071060e075c0c181e1008900b6252857f0ffa132c22982ab023a04cc49c886f08c500a6025805b00360f04066865700da02fc33980550572018c34982e904ce14bc1268607006200a40168a210be202142fc8077087e236c2e6882110d201ec39a963b05ed01ee1bb846c80ef15fc05f8505025d0156025805b00360f04066806d0afe02fc339804f0c0e015418d84d10a0a4f042fb8bcd048614cc9454055849a10fc46d842306460034001805500ee17e4ab183630c8a0ddca2540778cae) (ReplayFast.packedGroup 6 0x1d60048b8880df0024533406980122ada031c00915ed01860048a5e80bf002459a405d80122c0202dc009107d015e00484e080ab002418f40538012358a027c009061501360048302808b002417b404380122ab201fc009169d00e60048bae806f00245cb403580122b22018c009179d00a600080ad0276001c00b89250066055c058872702da0764033813725b60e5c5f693ff019e00c498b4017801200a40a74007801200040198235046e058401a8007002e07e4a89818f007611646674035801200040198235046e0584003801703f2544c0c7872724e6085c3818cce800f00040198235046e058400b800d038a00d43938bed000207240e58039036601c40034035809a0032019c00d0af200b60048530805315e4006402581920764803400f8012174a006c025000a0004083800d0a12206c249809f02964b2421e400d804a003c0068cd927124092006c009001e00940068001037a44cc298400f801200942e9400d8296002401280050002041c2b6800f10361424095855309260032007d1d7265a18a40b8800e804b00940008029103608d411b81b902c21b6c8fe88d50e4e0a14229815300a500a601295d5006d009600080250a1208d411b818f02c2005c014803b00bd00a600092c7049d0096000802500ca154424680b10a2d009692484df046e00dc40d40179ae2005c05840238012103200fc009081a1cdc00080ad00160834081933b00c5006e330865d004e01b40cf401380721e8a007d4e70a31003600081b1081d000e0018009800204f2001c0010006599c96e800d001e477caa08191057a0f4404980130e8e0024a4c82210542169c152822280271ba436e91df057a0f44045801304460baca4c801b2b4203ec073401b8a9605ba009c6dd2cce0af41e8809301161ce406980bb00760284ad0845902dd003e1e89541057a024c11a813f02c228cc0d185512b410036001966725ba55041e8800d027e28cc021400d8002000c8ef81910116599c96e86dd2a820564999949904420af41e88093032a32e40a6854b0371000e15e800107a2024c00280030dba0034007805b0982499c3f38ceb09b6008a007c003068a000436e800501d60af41e8809301161ce4313803d0292055411180ef242e02cc3e480290c9d003600080eb057a0f44049819523e652bc42c800d00ee1c5c11c8626801b001415e800107a2024c02280dd081e008a001c001220e4b7402d80dc8003000c00285970002000c002800f011a0fa400f8341001a196401580130dde3dbc1fc898f071e3ea494991cb110a1fcc115822d03c618c43f68385151e09ac22540138006006c013802b0cb2023400285730e86221c43f888b0dfe10a442284e3102a447cae38631071a4e92006c00f003e00340098003011a001400d838f004a00b41178294805b000c0028595171d0096001808d000a46e40be808e803f003c006801f0832000c034401f8006023400f8027004a00ac00283e90dde3dbc4e0838f110a222c29f87ed102a0ae4ad8402580ea007e015823f0cfa0c8c02b400f801a003c17b831f0026000c002822f003e05f40b4883e803f00148dc809c801f003407a800300ba1034007801f004e15e42b990c4803f15d4007c00317220012006c00f005a003c001800501ea08bc00f83d104b608540fd8585064a406c26693dd039e05dc7e34003801a00cc001830b006a121a001c033004a000caea8515035d000e0128033000601e42c99667002500961ce8033004a164c0094025801a00ccaea8025006b003407a8001099a406c1568bad0b41009623e830b064a16640fd400d8dfe570c0019249006607a2001c025001a0244019800f006a15fc39a8001000616841bb8835132a051c945967f090a11bc3a78691042612fc42b400d804a03d4191800d05e200040fe901a804b00fc0278323000200cc03d8055004a018417b83f70b460bca012c83f06ea0fbc012406187ce00941a9830b00de4672012c2f100c20c8c0538025004e21a432d884d016e02d202ac2f102c6106402a844480f71324178839d02c60f0c177897d107d00fe02780010066003c92484290dfe0c8c1788163007e01542218599085d015617784fd0755013e02a803300f6003c01a84290e0a1a442bf8995010a0bc49c8857f0002006c027838f03fa07b4094829d07160a7a03dc05507ce0c8c178800100661c0407a800d12b207f409487210bf201ec1c7909080f70bdc179801b0dea12e41a7405580660dd421792490b32110a019c0550b2600ca012c5152cce009c4938024806701540199249010501d600d802680ab4924019805503f600ac03a961b10fe43e49d98aec80eb1bbc0008aa480ab00ac32c80750ade1d0c443884500f601e433e83232c7a015203dd667005619642b7874310fe43e403a807b27662b5203dc03300ea2cd203cc0250a7d015602a802680eb000401980750b122ab203ac03300560e5419f887f09c61d1403a858914bd01d6015839510fe138c19f8033057201ac1d48075071e162457b407580560e544458815110a1fb444388310dde0d741ad8425084e0934190815d2c02009c131857080d70f941ef8af6806701ac2c3806b0cf6000400784290066009c924802b00361bbc1ca844b01ca22142fc83210fda1bfc3928097071a0934388835a80d721740078033004e)) (q (ReplayFast.packedGroup 5 0x4a3c5d280928037000400680410626093400d804280330044006802b0032201440487ed111622642c68001001a017403b803900820c4c126806900370e3c5ed40198002022c008800d005600542c6805d00ee447c91d82b100de00f400c80270ae64c0c443888510621fb4a769119087e02a408b82e902aa00e412683d50dda4cbc03440198aea01f200ac001001a00ac31686610cba006c88f8027026200fa009c001002a004c049871900ca021c06980c307aa162c002838b014900560008013012603ec0798015006200d400680930ade00ac0128741110a1fd43f68003007e162c002819f07be592c37d804b25fd0056000800d0ade1c5c06980c3018217e46188c65087e093400a813302c2000400a812d017205e417481d1093e13d428b40158a36005428f40138002162400c871901e603ec38b85f9003e00ac1ea8003026e004c1bd8027049a0244b57919f0155007e1ea8003036e0dfc1cc867f0de60f948be8895108e04dc047801306f610fc013824d0cbe173200cc0010bf203ec079858900061b64001801f08ca119c0db837f05b60e6433f86f310fa46742f186f107860cfc4be80590daa18cc44888972a4210cc08488210fda200c40a85cb074e02540c28018803f008c00f919d019618b44488ab9151a2d02011cabb09661bbc4b08b02803f1bcc33f802b0fc6032c98e400d801a0c4c01480530046004400f805680530004006805101fe012403682510472019c2004023800200f4056806d011211540ff892309bd007e022805b071e015404686ce801b0034008c2ff0005003600b8007001a012400080110af213cc39b808b0e060ddcb198401127233a40028023003e034c0618249038649f406d80ae801b0034009c57f00250036000802900aa00cc02b82b300b60d040068079004e197c01d808f270201240f2804d09e224c40ad813900a601ec13681668077152c0244033800200a4005804880530d14af68002804b1bb43778034803b15ac0128027002702fc00083d5026e0864023801301f200ec038807304ba0074a734025804a15ac2568573010604dc49c847c804b15ac09b83d5017a0c3a00bc4a70126161c027400d88fe021402a40078002041c0198007002e24940358025028a026c00681b1005203cc062400d801a001c00b892500d600cc04c9541203615fc033409b8e061e6a035c033249201f2004c00900d50126004804880170024005409980120332049c00903f5024600482c8811f002412a402f801200ba046c009030d021600480d081070024080407f801210aa03ec009199d0056004801480f7002423d40798012117a03bc009167d) (q (ReplayFast.packedGroup 3 0x165c0034001800e002c23e800b000600040138573001e002c003858f001a2cda000c0010262003c00580070b1e164c66b8b8a801f1624003400d8a162be2005d249001d0026003924901b1001e00080090e06152c00385792c6624e4141927d01e616d2003c02d0002001c00480130802152c278800d2cce002c01e823900ce4c6c0c48096802b152c2789453263610fca768026801b0034049856f000601fc2c38001001a018c030805f14ea54dc02181a7006d0026008800d0056006402f800900361fac3f684e3110a0054647937d003a010a00dc01900c6004402f8341001201d4006802b003600dc32e86ed2c96) (ReplayFast.packedGroup 2 0x4400280030002001c004808109e2152c09b8021258e009c2b585890cc200acb578887106200543cb400981b2001a002c001002e028c001c009002e000c00280012c66001c2c4800b0b262a92005c00700162ecc2c9858915d9002e004802e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35092 : (runProg 6 (evenMask 217) (s35092,get4 s35092 0) p35092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h40 h47 h48 h64 h78 h86 h91 h96 h103 h106 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35092 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7576,(R u1 Z4 1)⟩,⟨(R u47 Z721 47),Z5021,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1593,(R Z6028 u64 64),Z1593,Z1593⟩,⟨Z2673,Z6933,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z170 68),Z3874,Z7705,(R u68 Z170 68)⟩,⟨(R Z968 u91 91),(R Z5322 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),(R Z7089 u40 40),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4314 u91 91),Z387,Z387⟩,⟨Z1151,(R Z5480 u91 91),Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7240,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨Z1349,(R Z5717 u103 103),Z1349,Z1349⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6778 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3341,Z7426,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7604 u64 64),(R u65 Z25 65)⟩,⟨(R Z753 u111 111),Z5194,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1620 32),Z6086,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u124 Z2709 124),(R Z6976 u40 40),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z214 65),Z4086,(R Z7748 u40 40),(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),Z5361,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6350,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2893,(R Z7139 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R Z461 u14 14),Z4392,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨Z2189,(R Z6578 u40 40),Z2189,Z2189⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7279 u40 40),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z638,Z4925,Z638,Z638⟩,⟨Z1450,(R Z5752 u103 103),Z1450,Z1450⟩,⟨(R u47 Z2416 47),Z6816,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3386,Z7448,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,(R Z7646 u40 40),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z843 65),(R Z5224 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,Z6154,Z1715,Z1715⟩,⟨(R u117 Z2741 117),(R Z7008 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,(R Z4196 u91 91),(R (R Z7786 u40 40) u64 64),Z281⟩,⟨(R u117 Z1062 117),Z5396,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z6412,Z1963,Z1963⟩,⟨(R u57 Z2914 57),Z7184,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,(R Z4518 u103 103),Z517,Z517⟩,⟨(R u57 Z1248 57),Z5560,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u111 111),Z6646,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3181 u64 64),(R Z7342 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4950,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1500,Z5827,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,(R Z7474 u40 40),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R Z7672 u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z901 86),Z5277,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1788,Z6218,Z1788,Z1788⟩,⟨(R u53 Z2761 53),Z7051,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4252,(R (R Z7836 u40 40) u64 64),(R u4 Z339 4)⟩,⟨(R u86 Z1120 86),(R Z5430 u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2079 u103 103),Z6466,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2940 121),Z7204,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4626,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1315,(R Z5659 u103 103),Z1315,Z1315⟩,⟨(R Z2342 u111 111),(R Z6700 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3261 u111 111),Z7403,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z705,Z4975,Z705,Z705⟩,⟨(R u32 Z1555 32),Z5966,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2623,Z6886,Z2623,Z2623⟩,⟨Z3540,(R Z7516 u40 40),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,Z7580,(R u1 Z11 1)⟩,⟨(R u47 Z725 47),Z5030,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6042,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2691 u60 60),Z6937,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3878,Z7714,(R u68 Z174 68)⟩,⟨(R u4 Z976 4),(R Z5329 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z6312,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),Z7109,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4340 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1162,(R Z5487 u91 91),Z1162,Z1162⟩,⟨(R u106 Z2167 106),Z6534,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3039 121),(R Z7247 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z622 u14 14),Z4706,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1364,(R Z5724 u103 103),Z1364,Z1364⟩,⟨(R u48 (R u47 Z2404 47) 48),Z6783,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3355,Z7432,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7621 u40 40),(R u65 Z29 65)⟩,⟨Z758,Z5200,Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),Z6110,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2722 53),Z6984,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z4104,(R Z7755 u40 40),Z228⟩,⟨(R u68 Z1013 68),(R Z5368 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),Z6366,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2899,(R Z7152 u40 40),Z2899,Z2899⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4404,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1205 u22 22),Z5531,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2198,(R Z6598 u64 64),Z2198,Z2198⟩,⟨Z3105,(R Z7292 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z644,Z4931,Z644,Z644⟩,⟨Z1470,Z5794,Z1470,Z1470⟩,⟨(R u48 (R u47 Z2455 47) 48),Z6821,(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,⟨Z3413,Z7453,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,Z7652,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z854 65),Z5234,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),(R Z6168 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2745 117),(R Z7022 u40 40),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,Z4208,(R Z7797 u40 40),Z304⟩,⟨(R u86 Z1103 86),Z5407,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1971,Z6422,Z1971,Z1971⟩,⟨(R u57 Z2920 57),Z7189,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4538 u103 103),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1271 121),Z5565,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6658 u40 40),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R Z3205 u122 122),(R Z7361 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4957 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1513 32),Z5834,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2581,(R Z6857 u40 40),Z2581,Z2581⟩,⟨Z3489,Z7481,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R (R Z7677 u40 40) u64 64),(R u4 Z158 4)⟩,⟨Z917,Z5287,Z917,Z917⟩,⟨Z1799,Z6242,Z1799,Z1799⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7069,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4268,(R Z7845 u64 64),(R u4 Z351 4)⟩,⟨(R u86 Z1125 86),(R Z5452 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R Z7221 u40 40),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4641,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,Z5674,Z1322,Z1322⟩,⟨(R Z2347 u111 111),(R Z6730 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3295 124),(R Z7410 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u47 Z709 47),Z4993,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u32 Z1559 32),Z5982,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2646,Z6906,Z2646,Z2646⟩,⟨Z3550,(R Z7533 u40 40),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7588,(R u1 Z15 1)⟩,⟨Z736,Z5035,Z736,Z736⟩,⟨(R u32 Z1607 32),Z6058,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u124 Z2697 124),(R Z6945 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3882,(R (R Z7722 u40 40) u64 64),(R u1 Z181 1)⟩,⟨(R u4 Z984 4),Z5336,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z6322,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),Z7116,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4356 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1169,(R Z5498 u91 91),Z1169,Z1169⟩,⟨(R u106 Z2175 106),(R Z6546 u40 40),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u124 Z3086 124),(R Z7256 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4716,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1400 32),(R Z5731 u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z6787 u40 40),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3373,Z7436,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7634,(R u65 Z33 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z5207,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u1 Z1663 1),Z6122,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),Z6992,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4108,(R Z7762 u64 64),(R u78 Z256 78)⟩,⟨Z1023,Z5384,Z1023,Z1023⟩,⟨Z1942,(R Z6378 u40 40),Z1942,Z1942⟩,⟨Z2904,(R Z7161 u40 40),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z478 78),Z4418,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1215,(R Z5538 u103 103),Z1215,Z1215⟩,⟨Z2219,Z6610,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7303,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4938,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1476,Z5809,Z1476,Z1476⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),Z6829,(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3420,Z7457,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3792,Z7658,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z885 u22 22),Z5256,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1746 106),Z6182,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2750 117),(R Z7030 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z321,Z4230,(R Z7818 u40 40),Z321⟩,⟨(R u86 Z1108 86),Z5417,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1975,Z6434,Z1975,Z1975⟩,⟨(R u57 Z2927 57),Z7193,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4590,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1288,Z5577,Z1288,Z1288⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z6670 u40 40) u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R Z3209 u122 122),(R Z7383 u40 40),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4964 u91 91),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5859,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2598,(R Z6870 u40 40),Z2598,Z2598⟩,⟨Z3496,Z7490,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R Z7687 u64 64),(R u68 Z162 68)⟩,⟨Z940,Z5298,Z940,Z940⟩,⟨Z1815,Z6266,Z1815,Z1815⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7073,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1129,(R (R Z5459 u91 91) u103 103),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6494,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2955 57),Z7228,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4648,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1331,Z5681,Z1331,Z1331⟩,⟨Z2356,Z6746,Z2356,Z2356⟩,⟨Z3319,Z7415,Z3319,Z3319⟩⟩,⟨⟨Z713,Z5001,Z713,Z713⟩,⟨(R u32 Z1563 32),Z5998,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2661,(R Z6911 u40 40),Z2661,Z2661⟩,⟨Z3572,(R Z7553 u40 40),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7596 u64 64),(R u65 Z21 65)⟩,⟨Z743,Z5046,Z743,Z743⟩,⟨(R u32 Z1612 32),Z6074,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2701 124),(R Z6965 u40 40),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z206 65),Z4058,Z7739,(R u65 Z206 65)⟩,⟨(R u4 Z990 4),Z5354,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,⟨Z2859,(R Z7127 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4368 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1178,(R Z5505 u91 91),Z1178,Z1178⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6566 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u124 Z3096 124),(R Z7266 u40 40),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4732,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 Z1436 124),(R Z5743 u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u47 Z2412 47),(R Z6800 u40 40),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3380,Z7442,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,Z7641,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5214 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1698 65),Z6138,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R Z7000 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4119,Z7778,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5391,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1954,(R Z6400 u64 64),Z1954,Z1954⟩,⟨Z2908,Z7173,Z2908,Z2908⟩⟩,⟨⟨Z493,Z4498,Z493,Z493⟩,⟨(R Z1233 u96 96),Z5554,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2236 u111 111),(R Z6628 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7326 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4944,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1496,Z5816,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6837,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3427,(R Z7462 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3799,Z7665,(R u4 Z145 4)⟩,⟨(R Z890 u22 22),(R Z5263 u103 103),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1761,Z6202,Z1761,Z1761⟩,⟨(R u53 Z2755 53),Z7041,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z332 u103 103),Z4238,Z7823,(R Z332 u103 103)⟩,⟨(R u86 Z1116 86),(R Z5423 u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2068,Z6450,Z2068,Z2068⟩,⟨(R u121 Z2936 121),Z7197,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4617,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,Z5583,Z1305,Z1305⟩,⟨(R u47 Z2308 47),(R Z6686 u64 64),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3246,Z7398,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z701 78),Z4970,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u78 Z1545 78),Z5871,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2609,Z6879,Z2609,Z2609⟩,⟨Z3503,Z7501,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R Z7696 u64 64),(R u68 Z166 68)⟩,⟨Z956,Z5312,Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z6290 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),Z7077,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4308,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1135,(R Z5473 u91 91),Z1135,Z1135⟩,⟨(R u121 Z2121 121),(R Z6509 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3013 57),Z7233,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4688,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1339 u122 122),Z5696,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6758 u40 40),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3327,(R Z7422 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z717,(R Z5007 u103 103),Z717,Z717⟩,⟨Z1567,Z6014,Z1567,Z1567⟩,⟨Z2666,Z6917,Z2666,Z2666⟩,⟨Z3579,Z7567,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨Z722,Z5025,Z722,Z722⟩,⟨Z1594,Z6030,Z1594,Z1594⟩,⟨Z2678,Z6934,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z171 68),Z3875,(R Z7706 u40 40),(R u68 Z171 68)⟩,⟨(R Z969 u91 91),(R Z5325 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),Z6304,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R Z7101 u40 40),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4316 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1158,(R Z5483 u91 91),Z1158,Z1158⟩,⟨(R u106 Z2163 106),Z6528,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7242 u40 40),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z619,Z4702,Z619,Z619⟩,⟨Z1358,(R Z5719 u103 103),Z1358,Z1358⟩,⟨(R u78 Z2394 78),Z6780,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3351,(R Z7428 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7606 u40 40),(R u65 Z26 65)⟩,⟨(R Z754 u111 111),Z5196,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1623 32),Z6094,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2710 124),Z6978,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z218 65),Z4088,Z7750,(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),Z5362,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),Z6354,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2894,Z7143,Z2894,Z2894⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4398,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1191 32),Z5527,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2193,Z6582,Z2193,Z2193⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7281 u40 40),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z639,(R Z4926 u103 103),Z639,Z639⟩,⟨Z1455,Z5790,Z1455,Z1455⟩,⟨(R u47 Z2418 47),Z6818,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3388,Z7449,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,Z7647,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z845 65),Z5226,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z6162,Z1724,Z1724⟩,⟨(R u117 Z2742 117),(R Z7010 u40 40),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z301,Z4198,(R Z7790 u64 64),Z301⟩,⟨(R u117 Z1064 117),Z5403,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z6414,Z1965,Z1965⟩,⟨(R u57 Z2916 57),Z7186,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z518,(R Z4520 u103 103),Z518,Z518⟩,⟨(R u57 Z1250 57),Z5561,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2241 u111 111),(R Z6650 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3182 u64 64),(R Z7347 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4951,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1501 32),Z5830,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2560,(R Z6850 u40 40),Z2560,Z2560⟩,⟨Z3445,(R Z7475 u40 40),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R Z7673 u40 40),(R u4 Z154 4)⟩,⟨(R u86 Z903 86),Z5281,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,⟨(R u117 Z2780 117),(R Z7062 u40 40),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4254 u91 91),(R Z7838 u40 40),(R u4 Z340 4)⟩,⟨(R u86 Z1121 86),(R (R Z5443 u91 91) u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6469 u40 40),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2941 121),(R Z7209 u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4628,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1316,(R Z5661 u103 103),Z1316,Z1316⟩,⟨(R Z2344 u111 111),(R Z6710 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3263 u111 111),Z7404,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z706,Z4977,Z706,Z706⟩,⟨(R u32 Z1556 32),Z5970,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2634,(R Z6895 u40 40),Z2634,Z2634⟩,⟨Z3543,Z7520,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R Z7582 u40 40),(R u1 Z12 1)⟩,⟨Z732,Z5031,Z732,Z732⟩,⟨(R (R Z1601 u91 91) u96 96),Z6046,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2692 u60 60),(R Z6940 u40 40),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z175,Z3879,(R Z7718 u40 40),Z175⟩,⟨(R u4 Z978 4),Z5332,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z6314,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2833 117),Z7110,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4346 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1163,(R Z5494 u91 91),Z1163,Z1163⟩,⟨(R u106 Z2169 106),Z6538,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u124 Z3083 124),Z7248,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z623 u14 14),Z4707,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1367,(R Z5726 u103 103),Z1367,Z1367⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6784,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3357,(R Z7433 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7622 u40 40) u64 64),(R u65 Z30 65)⟩,⟨(R u32 Z764 32),Z5202,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6112,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2723 53),(R Z6986 u40 40),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4105,(R Z7757 u40 40),(R (R Z249 u14 14) u22 22)⟩,⟨(R u68 Z1015 68),(R Z5371 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1919 u103 103),Z6370,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2900,Z7153,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z472 78),Z4406,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u86 Z1209 86),(R Z5533 u103 103),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2204,(R Z6600 u64 64),Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7295,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z651,Z4933,Z651,Z651⟩,⟨Z1471,Z5795,Z1471,Z1471⟩,⟨(R u48 (R u47 Z2458 47) 48),Z6822,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,⟨Z3415,Z7454,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R Z7654 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,(R Z5247 u103 103),Z859,Z859⟩,⟨(R Z1738 u42 42),Z6170,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2747 117),(R Z7023 u40 40),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z306,(R Z4210 u103 103),(R Z7803 u40 40),Z306⟩,⟨(R u86 Z1104 86),Z5410,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1972,(R Z6425 u40 40),Z1972,Z1972⟩,⟨(R u57 Z2921 57),Z7190,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z541,(R Z4540 u103 103),Z541,Z541⟩,⟨(R u121 Z1279 121),Z5572,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6666 u40 40),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3206 u122 122),(R Z7364 u40 40),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4958 u91 91),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5837,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2582,(R Z6862 u64 64),Z2582,Z2582⟩,⟨Z3491,(R Z7482 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3829,Z7680,(R u68 Z159 68)⟩,⟨Z922,Z5288,Z922,Z922⟩,⟨Z1805,Z6250,Z1805,Z1805⟩,⟨(R u117 Z2785 117),Z7070,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4270 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u86 Z1126 86),(R Z5453 u91 91),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u57 Z2095 57),Z6486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7225,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z577 68),Z4643,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1325,Z5676,Z1325,Z1325⟩,⟨Z2348,Z6733,Z2348,Z2348⟩,⟨(R u124 Z3301 124),Z7411,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z710,Z4994,Z710,Z710⟩,⟨(R u32 Z1560 32),Z5986,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2647,Z6907,Z2647,Z2647⟩,⟨Z3563,(R Z7540 u40 40),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,(R Z7591 u40 40),(R u1 Z17 1)⟩,⟨Z737,Z5042,Z737,Z737⟩,⟨(R u32 Z1608 32),Z6062,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2698,(R Z6953 u40 40),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3883,Z7728,(R u1 Z186 1)⟩,⟨(R u4 Z986 4),Z5338,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),(R Z6326 u40 40),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2845 117),(R Z7117 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4362 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1172,(R Z5501 u91 91),Z1172,Z1172⟩,⟨(R u106 Z2177 106),Z6554,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3087 124),(R Z7259 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z629 78),Z4718,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1406 32),(R Z5739 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 (R u47 Z2409 47) 48),Z6791,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3375,Z7437,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7635,(R u65 Z34 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5208 u91 91),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u1 Z1674 1),Z6126,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2732 53),(R Z6995 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4114,Z7764,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u53 Z1038 53),Z5386,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u40 40),(R Z6379 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2905,(R (R Z7162 u40 40) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4420,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1218,(R Z5540 u103 103),Z1218,Z1218⟩,⟨Z2223,Z6614,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7306 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4940,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1479,Z5810,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6831,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z7459,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3794,(R Z7659 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z887 u22 22),(R Z5259 u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z1749 106),Z6186,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2751 117),(R Z7033 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z328,Z4234,(R Z7819 u40 40),Z328⟩,⟨(R u86 Z1113 86),(R Z5419 u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1976,Z6442,Z1976,Z1976⟩,⟨(R u57 Z2928 57),Z7194,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,Z4592,Z546,Z546⟩,⟨Z1299,Z5579,Z1299,Z1299⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z6671 u40 40) u64 64),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3211,(R Z7386 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z698 78),(R Z4965 u91 91),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1536 78),Z5862,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2602,(R Z6872 u40 40),Z2602,Z2602⟩,⟨Z3498,Z7492,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7688,(R u68 Z163 68)⟩,⟨Z941,Z5301,Z941,Z941⟩,⟨(R Z1816 u103 103),(R Z6270 u40 40),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7074,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4292,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1130,(R (R Z5460 u91 91) u103 103),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6498,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3010 57),Z7229,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1336 u122 122),Z5683,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2362 48),Z6749,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,Z7416,Z3321,Z3321⟩⟩,⟨⟨(R u47 Z714 47),(R Z5003 u103 103),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1564,Z6002,Z1564,Z1564⟩,⟨Z2662,Z6913,Z2662,Z2662⟩,⟨Z3574,(R Z7555 u40 40),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7597,(R u65 Z22 65)⟩,⟨Z745,Z5052,Z745,Z745⟩,⟨(R u32 Z1614 32),(R Z6077 u40 40),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2703 124),(R Z6970 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z208 65),Z4060,(R Z7740 u64 64),(R u65 Z208 65)⟩,⟨(R u68 Z999 68),Z5355,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z6342,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7131 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4376,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1179,(R Z5508 u91 91),Z1179,Z1179⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6568 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u124 Z3097 124),(R Z7272 u40 40),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4921,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5745 u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2413 47),Z6804,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3382,(R Z7443 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7642 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z811,(R Z5216 u91 91),Z811,Z811⟩,⟨(R u65 Z1700 65),Z6142,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R Z7003 u40 40),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4120,(R Z7782 u40 40),(R u78 Z269 78)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5392,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1957,Z6402,Z1957,Z1957⟩,⟨Z2909,Z7176,Z2909,Z2909⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨Z1235,Z5555,Z1235,Z1235⟩,⟨(R Z2237 u111 111),(R Z6630 u40 40),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,Z7330,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z686 78),Z4946,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z5823,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,Z7466,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3800,(R Z7666 u64 64),(R u4 Z147 4)⟩,⟨(R u86 Z891 86),(R Z5264 u103 103),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨(R u53 Z2756 53),Z7042,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z333 u103 103),Z4246,(R Z7829 u64 64),(R Z333 u103 103)⟩,⟨(R u86 Z1117 86),(R Z5425 u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2072,Z6454,Z2072,Z2072⟩,⟨(R u121 Z2937 121),Z7198,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4618,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,Z5586,Z1310,Z1310⟩,⟨Z2320,(R Z6688 u64 64),Z2320,Z2320⟩,⟨(R Z3258 u111 111),Z7399,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z702 78),Z4971,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5954,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2610 u122 122),(R Z6880 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3505,(R Z7506 u40 40),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3866,(R Z7699 u40 40),(R u68 Z167 68)⟩,⟨(R Z964 u91 91),(R (R Z5316 u91 91) u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),(R Z6292 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2809 53),Z7080,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4310,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1137,(R Z5476 u91 91),Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R Z6510 u40 40),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3014 57),Z7236,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4690,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1340 u122 122),Z5703,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u78 Z2383 78),Z6762,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3331,Z7423,Z3331,Z3331⟩⟩,⟨⟨(R u47 Z718 47),(R Z5008 u103 103),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1568,Z6022,Z1568,Z1568⟩,⟨Z2667,Z6923,Z2667,Z2667⟩,⟨Z3581,Z7568,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,Z7578,(R u1 Z9 1)⟩,⟨(R u47 Z723 47),Z5027,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1595,Z6034,Z1595,Z1595⟩,⟨Z2689,Z6935,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z172 68),Z3876,Z7710,(R u68 Z172 68)⟩,⟨Z970,(R Z5326 u91 91),Z970,Z970⟩,⟨(R u68 Z1848 68),Z6306,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),Z7105,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4324 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1160,(R Z5484 u91 91),Z1160,Z1160⟩,⟨(R u106 Z2164 106),(R Z6530 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),Z7244,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4704,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1362,(R Z5721 u103 103),Z1362,Z1362⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6781,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3352,Z7429,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7611 u64 64),(R u65 Z27 65)⟩,⟨(R Z755 u111 111),(R Z5197 u103 103),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6098 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2715,(R Z6981 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z219 65),Z4090,(R Z7753 u64 64),(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),(R Z5365 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z6358,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2895,(R Z7146 u40 40),Z2895,Z2895⟩⟩,⟨⟨(R Z464 u42 42),Z4400,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1200 32),Z5528,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u47 Z2194 47),Z6594,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R (R Z7282 u40 40) u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z640,Z4928,Z640,Z640⟩,⟨Z1461,Z5791,Z1461,Z1461⟩,⟨(R u47 Z2419 47),Z6819,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3390,Z7451,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3778,Z7648,Z88⟩,⟨(R u65 Z849 65),Z5227,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z6164,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2743 117),(R Z7015 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z302,Z4200,(R Z7793 u64 64),Z302⟩,⟨(R u117 Z1067 117),Z5404,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z6416,Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R Z7187 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z526,(R Z4524 u103 103),Z526,Z526⟩,⟨(R u121 Z1268 121),Z5562,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z6652 u64 64),Z2242,Z2242⟩,⟨Z3183,Z7351,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z691 78),(R Z4952 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1504 32),Z5831,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2575,Z6854,Z2575,Z2575⟩,⟨Z3446,(R Z7477 u40 40),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,(R Z7674 u40 40),(R u4 Z156 4)⟩,⟨(R u86 Z908 86),Z5283,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1790,(R Z6232 u64 64),Z1790,Z1790⟩,⟨(R u117 Z2781 117),Z7066,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4256 u91 91),(R (R Z7839 u40 40) u64 64),(R u4 Z345 4)⟩,⟨(R u86 Z1123 86),(R Z5445 u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6470 u40 40),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2942 121),Z7217,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4632,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1317,(R Z5662 u103 103),Z1317,Z1317⟩,⟨(R Z2345 u111 111),(R Z6712 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u124 Z3291 124),(R Z7405 u40 40),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z707,Z4978,Z707,Z707⟩,⟨(R u32 Z1557 32),Z5974,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,Z6902,Z2635,Z2635⟩,⟨Z3546,(R Z7525 u40 40),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7586,(R u1 Z13 1)⟩,⟨Z733,Z5032,Z733,Z733⟩,⟨(R (R Z1602 u91 91) u96 96),Z6050,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2693,Z6942,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z176 1),Z3880,(R Z7719 u40 40),(R u1 Z176 1)⟩,⟨(R u4 Z980 4),Z5334,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z6316,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2834 117),(R Z7112 u40 40),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4350 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1164,(R Z5495 u91 91),Z1164,Z1164⟩,⟨(R u106 Z2171 106),Z6542,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3084 124),(R Z7251 u40 40),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4708,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1394,(R Z5728 u103 103),Z1394,Z1394⟩,⟨(R u48 (R u47 Z2406 47) 48),Z6785,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3359,Z7434,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,Z7625,(R u65 Z31 65)⟩,⟨(R u32 Z766 32),Z5203,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6114,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2725 53),Z6990,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4106,(R (R Z7758 u40 40) u64 64),(R Z250 u14 14)⟩,⟨(R u68 Z1016 68),(R Z5372 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,Z6374,Z1924,Z1924⟩,⟨Z2902,(R Z7158 u40 40),Z2902,Z2902⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4408,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u86 Z1211 86),(R Z5534 u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u47 Z2207 47),Z6602,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7298,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4936,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1472,Z5802,Z1472,Z1472⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z6823 u40 40),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3417,(R Z7455 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,Z7655,(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,Z5249,Z864,Z864⟩,⟨(R u106 Z1740 106),Z6174,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2748 117),(R Z7025 u40 40),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z307,Z4220,(R Z7806 u40 40),Z307⟩,⟨(R u86 Z1105 86),Z5411,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1973,(R Z6426 u40 40),Z1973,Z1973⟩,⟨(R u57 Z2922 57),Z7191,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4546 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1280 121),Z5575,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2276 124),(R Z6668 u40 40),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3207 u122 122),Z7368,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4960 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 Z1531 86),Z5855,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2583,(R Z6863 u40 40),Z2583,Z2583⟩,⟨Z3493,(R Z7485 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R Z7681 u64 64),(R u68 Z160 68)⟩,⟨Z935,Z5290,Z935,Z935⟩,⟨(R Z1813 u103 103),Z6254,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7071,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4278,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u86 Z1127 86),(R (R Z5456 u91 91) u103 103),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2097 57),(R Z6490 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2951 57),(R Z7226 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4644,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1326,Z5678,Z1326,Z1326⟩,⟨(R u48 Z2350 48),Z6736,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7412,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z711,Z4998,Z711,Z711⟩,⟨(R u32 Z1561 32),Z5990,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2649,Z6908,Z2649,Z2649⟩,⟨Z3566,(R Z7546 u40 40),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7593,(R u1 Z18 1)⟩,⟨Z739,Z5043,Z739,Z739⟩,⟨(R u32 Z1609 32),Z6066,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2699,Z6961,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z192 1),Z3884,(R Z7735 u40 40),(R u1 Z192 1)⟩,⟨(R u4 Z987 4),Z5339,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),(R Z6328 u40 40),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z7122 u40 40),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4364 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1176,(R Z5502 u91 91),Z1176,Z1176⟩,⟨(R u106 Z2180 106),Z6562,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3088 124),Z7263,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4720,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1418 u60 60),(R Z5741 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z6792 u64 64),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3376,(R Z7438 u40 40),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,(R Z7637 u40 40),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z785 78),(R Z5210 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1689 65),Z6130,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),Z6997,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4117,(R Z7765 u64 64),(R u78 Z263 78)⟩,⟨(R u53 Z1041 53),Z5388,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1948 u40 40),Z6394,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2906,Z7168,Z2906,Z2906⟩⟩,⟨⟨(R u106 Z482 106),Z4480,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u86 Z1221 86),(R Z5541 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2224,Z6622,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7314 u40 40),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4941 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1485,Z5812,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6832,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7460 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3795,Z7660,(R u68 (R u65 Z118 65) 68)⟩,⟨Z888,(R Z5260 u103 103),Z888,Z888⟩,⟨(R u106 Z1752 106),Z6190,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2752 117),(R Z7036 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z329 u103 103),Z4235,(R Z7821 u40 40),(R Z329 u103 103)⟩,⟨(R u86 Z1114 86),(R (R Z5420 u91 91) u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u47 Z1995 47),(R Z6446 u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2929 57),Z7195,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4600,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,Z5580,Z1300,Z1300⟩,⟨Z2295,(R (R Z6672 u40 40) u64 64),Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R (R Z7387 u40 40) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4967,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5865,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R Z2607 u122 122),(R (R Z6873 u40 40) u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3500,(R Z7495 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3841,(R Z7691 u40 40),(R u68 Z164 68)⟩,⟨Z944,Z5302,Z944,Z944⟩,⟨(R Z1817 u103 103),Z6278,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,Z7075,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),Z4294,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1132,(R (R Z5462 u91 91) u103 103),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6502,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3011 57),Z7230,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1337 u122 122),Z5686,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u106 Z2379 106),Z6752,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3323,(R Z7417 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u47 Z715 47),(R Z5004 u103 103),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1565,(R Z6006 u40 40),Z1565,Z1565⟩,⟨Z2663,Z6915,Z2663,Z2663⟩,⟨Z3575,(R (R Z7556 u40 40) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7599 u40 40),(R u65 Z23 65)⟩,⟨Z748,Z5053,Z748,Z748⟩,⟨(R u32 Z1617 32),(R Z6078 u40 40),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2706 124),Z6971,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4064 u91 91),(R Z7742 u40 40),(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),Z5357,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R Z6346 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2881 u64 64),Z7135,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,(R Z4380 u103 103),Z436,Z436⟩,⟨Z1180,(R Z5521 u103 103),Z1180,Z1180⟩,⟨(R (R u106 Z2187 106) u122 122),Z6570,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u124 Z3098 124),(R Z7277 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4922 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1447,(R Z5748 u103 103),Z1447,Z1447⟩,⟨(R u47 Z2414 47),Z6806,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3384,Z7444,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,Z7643,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z814 1),(R Z5220 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z6146 u40 40),Z1706,Z1706⟩,⟨(R u117 Z2739 117),Z7005,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4190,(R Z7783 u40 40),(R u86 Z270 86)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5393,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1961,Z6406,Z1961,Z1961⟩,⟨Z2910,Z7179,Z2910,Z2910⟩⟩,⟨⟨Z514,Z4506,Z514,Z514⟩,⟨(R u57 Z1239 57),Z5557,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u111 111),Z6634,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3179 u64 64),Z7335,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4947,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1498,Z5824,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6842 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7468 u40 40),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3801,(R Z7667 u40 40),(R u4 Z151 4)⟩,⟨(R u86 Z895 86),(R Z5266 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1782,(R Z6210 u40 40),Z1782,Z1782⟩,⟨(R u53 Z2758 53),(R Z7047 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z4248,(R Z7833 u40 40),Z334⟩,⟨(R u86 Z1118 86),(R Z5427 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6458,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),Z7200,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4619,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,(R Z5655 u103 103),Z1311,Z1311⟩,⟨Z2330,Z6694,Z2330,Z2330⟩,⟨Z3259,Z7400,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z703 78),Z4973,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨(R Z2611 u122 122),(R Z6883 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3506,Z7510,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,Z7703,(R u68 Z168 68)⟩,⟨Z966,(R Z5319 u91 91),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6294,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2810 53),(R Z7081 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4311,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1143,(R Z5477 u91 91),Z1143,Z1143⟩,⟨(R u121 Z2125 121),Z6514,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3015 57),(R Z7237 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,Z4691,Z599,Z599⟩,⟨Z1346,Z5704,Z1346,Z1346⟩,⟨(R u78 Z2384 78),(R Z6773 u40 40),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3337,Z7424,Z3337,Z3337⟩⟩,⟨⟨Z719,(R Z5010 u103 103),Z719,Z719⟩,⟨Z1571,Z6024,Z1571,Z1571⟩,⟨Z2669,(R Z6926 u40 40),Z2669,Z2669⟩,⟨Z3585,(R Z7572 u40 40),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3594,Z7579,(R u1 Z10 1)⟩,⟨(R u47 Z724 47),Z5028,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1599,Z6038,Z1599,Z1599⟩,⟨(R Z2690 u60 60),Z6936,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z173 68),Z3877,(R Z7712 u40 40),(R u68 Z173 68)⟩,⟨(R u4 Z973 4),Z5328,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z6310,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),Z7107,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4328 u91 91) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1161,(R Z5486 u91 91),Z1161,Z1161⟩,⟨(R u106 Z2166 106),(R Z6532 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3037 121),Z7246,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4705,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1363,(R Z5723 u103 103),Z1363,Z1363⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6782,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3353,Z7430,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7619 u40 40),(R u65 Z28 65)⟩,⟨(R Z757 u111 111),Z5199,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6100 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2721 53),Z6982,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z4092,(R Z7754 u40 40),Z225⟩,⟨(R u68 Z1012 68),(R Z5367 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),Z6362,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2896,(R Z7151 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4402,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1202 32),Z5530,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u47 Z2196 47),Z6596,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7285,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z641,Z4929,Z641,Z641⟩,⟨Z1469,Z5792,Z1469,Z1469⟩,⟨(R u47 Z2421 47),Z6820,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3412,(R Z7452 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R Z7651 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z851 65),Z5230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z6166 u64 64),Z1735,Z1735⟩,⟨(R u117 Z2744 117),(R Z7016 u40 40),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z303,Z4206,(R Z7796 u64 64),Z303⟩,⟨(R u117 Z1069 117),Z5406,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z6418,Z1968,Z1968⟩,⟨(R u57 Z2918 57),Z7188,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z532,(R Z4536 u103 103),Z532,Z532⟩,⟨(R u121 Z1270 121),Z5564,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2247 48),(R Z6654 u40 40),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3200,(R Z7356 u40 40),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4955 u91 91) u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1507,Z5833,Z1507,Z1507⟩,⟨Z2576,(R Z6855 u64 64),Z2576,Z2576⟩,⟨Z3488,(R (R Z7478 u40 40) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R Z7676 u40 40),(R u4 Z157 4)⟩,⟨Z914,Z5284,Z914,Z914⟩,⟨Z1794,Z6234,Z1794,Z1794⟩,⟨(R u117 Z2782 117),Z7068,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4260,(R (R Z7842 u40 40) u64 64),(R u4 Z346 4)⟩,⟨(R u86 Z1124 86),(R Z5446 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2082 u112 112),Z6474,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2943 121),Z7220,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4636,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1319,Z5672,Z1319,Z1319⟩,⟨Z2346,(R Z6725 u40 40),Z2346,Z2346⟩,⟨Z3292,Z7409,Z3292,Z3292⟩⟩,⟨⟨Z708,(R Z4991 u103 103),Z708,Z708⟩,⟨(R u32 Z1558 32),Z5978,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2639,Z6905,Z2639,Z2639⟩,⟨Z3547,(R Z7530 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R Z7587 u64 64),(R u1 Z14 1)⟩,⟨Z734,Z5034,Z734,Z734⟩,⟨(R (R Z1604 u91 91) u96 96),Z6054,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u124 Z2694 124),Z6944,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3881,(R Z7721 u40 40),(R u1 Z180 1)⟩,⟨(R u4 Z982 4),Z5335,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z6318,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),Z7114,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4352 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1165,(R Z5497 u91 91),Z1165,Z1165⟩,⟨(R u106 Z2173 106),Z6544,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u124 Z3085 124),Z7255,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z627 78),Z4714,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1395 32),(R Z5730 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z6786,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3372,Z7435,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,Z7633,(R u65 Z32 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z5206,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1659,Z6118,Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R Z6991 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4107,Z7759,(R (R Z254 u14 14) u22 22)⟩,⟨Z1018,Z5382,Z1018,Z1018⟩,⟨Z1931,(R Z6377 u40 40),Z1931,Z1931⟩,⟨Z2903,(R Z7159 u40 40),Z2903,Z2903⟩⟩,⟨⟨(R u106 Z476 106),Z4416,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u86 Z1212 86),(R Z5537 u103 103),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2217,(R Z6606 u40 40),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7301 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4937 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,Z5806,Z1473,Z1473⟩,⟨(R u48 Z2467 48),(R Z6828 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3418,Z7456,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,Z7656,(R u68 (R u65 Z115 65) 68)⟩,⟨Z879,Z5250,Z879,Z879⟩,⟨(R u106 Z1743 106),Z6178,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2749 117),(R (R Z7026 u40 40) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z315,Z4224,(R (R Z7807 u40 40) u64 64),Z315⟩,⟨(R u86 Z1107 86),Z5414,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1974,Z6430,Z1974,Z1974⟩,⟨(R u57 Z2926 57),Z7192,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4552 u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1282 u91 91),Z5576,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 Z2278 124),(R (R Z6669 u40 40) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3208,(R Z7369 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z696 78),(R Z4962 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1532 78),Z5856,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2585,(R Z6869 u40 40),Z2585,Z2585⟩,⟨Z3495,(R Z7488 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3832,(R Z7684 u64 64),(R u68 Z161 68)⟩,⟨Z938,Z5291,Z938,Z938⟩,⟨(R Z1814 u103 103),Z6262,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2787 117),Z7072,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4284,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u86 Z1128 86),(R (R Z5458 u91 91) u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2099 57),(R Z6492 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2953 57),Z7227,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4646,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1328,Z5679,Z1328,Z1328⟩,⟨(R u48 Z2351 48),(R Z6742 u40 40),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,Z7414,Z3317,Z3317⟩⟩,⟨⟨(R u47 Z712 47),Z5000,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u32 Z1562 32),Z5994,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,⟨Z3570,(R Z7552 u40 40),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7595,(R u65 Z20 65)⟩,⟨Z742,Z5045,Z742,Z742⟩,⟨(R u32 Z1611 32),Z6070,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2700 124),Z6964,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,Z7736,(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R Z5352 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z6330,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2857 u103 103),Z7126,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4366 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,(R Z5504 u91 91),Z1177,Z1177⟩,⟨(R (R u106 Z2183 106) u122 122),Z6564,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 Z3095 124),(R Z7264 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4730,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 Z1435 124),(R Z5742 u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z6798,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3378,Z7440,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,Z7639,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u78 Z786 78),(R (R Z5211 u91 91) u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1692 65),Z6137,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2736 53),Z6999,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4118,(R Z7768 u64 64),(R u86 Z264 86)⟩,⟨(R u53 Z1043 53),Z5389,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,(R Z6398 u64 64),Z1951,Z1951⟩,⟨Z2907,(R Z7172 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4484,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u86 Z1224 86),Z5551,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2225,(R Z6626 u64 64),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7318,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4943,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1495,Z5813,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6833 u40 40),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,Z7461,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3797,(R Z7661 u40 40),(R u4 Z144 4)⟩,⟨(R Z889 u22 22),(R Z5262 u103 103),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u106 Z1755 106),Z6194,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2754 53),Z7038,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4236,(R (R Z7822 u40 40) u64 64),(R Z330 u103 103)⟩,⟨(R u86 Z1115 86),(R Z5422 u91 91),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2000 u40 40),(R Z6448 u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u121 Z2935 121),(R Z7196 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4608,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,Z5582,Z1302,Z1302⟩,⟨(R u47 Z2299 47),Z6682,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3244,(R Z7397 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z700 78),(R Z4968 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u86 Z1544 86),Z5868,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2608 u122 122),(R Z6877 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3501,(R Z7500 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,Z7695,(R u68 Z165 68)⟩,⟨Z950,Z5305,Z950,Z950⟩,⟨Z1818,Z6288,Z1818,Z1818⟩,⟨(R u53 Z2807 53),(R Z7076 u40 40),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4296,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1134,(R (R Z5463 u91 91) u103 103),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6506,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3012 57),(R Z7232 u40 40),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4686,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1338 u122 122),Z5694,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u106 Z2380 106),Z6753,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3325,Z7421,Z3325,Z3325⟩⟩,⟨⟨Z716,(R Z5006 u103 103),Z716,Z716⟩,⟨Z1566,Z6010,Z1566,Z1566⟩,⟨Z2665,(R Z6916 u64 64),Z2665,Z2665⟩,⟨Z3577,(R Z7566 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7603,(R u65 Z24 65)⟩,⟨Z752,Z5056,Z752,Z752⟩,⟨(R u32 Z1618 32),Z6082,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u124 Z2707 124),Z6972,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4080 u103 103),(R Z7747 u64 64),(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),Z5359,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R Z6348 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7136 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z440,Z4388,Z440,Z440⟩,⟨Z1181,Z5523,Z1181,Z1181⟩,⟨(R (R u106 Z2188 106) u122 122),Z6574,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7278 u40 40),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z637,Z4923,Z637,Z637⟩,⟨Z1449,(R Z5749 u103 103),Z1449,Z1449⟩,⟨(R u47 Z2415 47),(R Z6812 u40 40),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3385,(R Z7447 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,Z7644,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z840 65),(R Z5221 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z6149,Z1712,Z1712⟩,⟨(R u117 Z2740 117),Z7007,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4194 u91 91),(R Z7785 u40 40),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5395,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1962,Z6410,Z1962,Z1962⟩,⟨Z2911,(R Z7182 u40 40),Z2911,Z2911⟩⟩,⟨⟨Z515,Z4508,Z515,Z515⟩,⟨(R u57 Z1242 57),Z5558,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6638,Z2239,Z2239⟩,⟨(R Z3180 u64 64),(R Z7337 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4948,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1499,Z5826,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6846,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,Z7472,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,Z7671,(R u4 Z152 4)⟩,⟨(R u86 Z897 86),(R Z5267 u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1787,Z6214,Z1787,Z1787⟩,⟨(R u53 Z2759 53),Z7048,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4250,(R Z7835 u40 40),(R u4 Z335 4)⟩,⟨(R u86 Z1119 86),(R Z5429 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6462,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2939 121),(R Z7201 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1313,(R Z5658 u103 103),Z1313,Z1313⟩,⟨Z2339,(R Z6698 u64 64),Z2339,Z2339⟩,⟨(R Z3260 u111 111),Z7402,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z704 78),Z4974,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1554 32),Z5962,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,⟨Z3539,(R Z7511 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,(R Z7704 u64 64),(R u68 Z169 68)⟩,⟨(R Z967 u91 91),(R Z5321 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),Z6298,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z7087,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,Z4312,Z384,Z384⟩,⟨Z1146,(R Z5479 u91 91),Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7238,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z615,Z4692,Z615,Z615⟩,⟨Z1347,Z5707,Z1347,Z1347⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6777,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3339,Z7425,Z3339,Z3339⟩⟩,⟨⟨(R u47 Z720 47),(R Z5011 u103 103),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1572,(R Z6026 u64 64),Z1572,Z1572⟩,⟨Z2672,(R Z6931 u64 64),Z2672,Z2672⟩,⟨Z3586,Z7573,Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35092 ok35092)
