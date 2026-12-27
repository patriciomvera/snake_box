import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s40144 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 8117315071340380995604) (lf 90117)) (node (lf 99517145063587) (lf 13691297868) (lf 999917870841004092) (lf 99517145063587)) (node (lf 12027664485213765386246) (lf 983094) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332555735073) (lf 87967574491168) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1384581) (lf 3195205) (lf 855785094336938006) (lf 1384581)) (node (lf 1417261) (lf 1135030260460388448) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8486466156383682871372) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121098341) (lf 124807857881148) (lf 8121098341) (lf 8121098341))) (node (node (lf 7674638256168252850316) (lf 3506547) (lf 6789194540624220913696) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 8265105209906579554348) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 8191075021639542636556) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 1144009971319816199) (lf 6789194543922755797030) (lf 12550627475)) (node (lf 1531963) (lf 1144009971320422446) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 124804099702798) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800631) (lf 8191048001141289992206) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335429) (lf 3490079) (lf 972881983049498644) (lf 1335429)) (node (lf 30239724199971) (lf 14630469639) (lf 7969930297422576746566) (lf 30239724199971)) (node (lf 5973286983) (lf 126451891093558) (lf 5973286983) (lf 5973286983)) (node (lf 15101305049) (lf 1022413883442593828) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476770955) (lf 3244369) (lf 999903580947988502) (lf 11476770955)) (node (lf 97318390243469) (lf 1135033558995271782) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 131955757547606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 1022431477776384068) (lf 811083) (lf 811083))) (node (node (lf 14161240211) (lf 3408255) (lf 104464342548512) (lf 14161240211)) (node (lf 12550840499) (lf 1035922480349102124) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 8486529217773582450784) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175177905) (lf 7969786150348663422988) (lf 16175177905) (lf 16175177905))) (node (node (lf 14832377997) (lf 1026919680013271092) (lf 8191327237512327004198) (lf 14832377997)) (node (lf 68723570860085) (lf 8265060178308352278580) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 124807321649172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089211) (lf 792711603769704462) (lf 2089211) (lf 2089211)))) (node (node (node (lf 565253) (lf 3457325) (lf 7674539171474529533974) (lf 565253)) (node (lf 335911) (lf 1106040) (lf 335911) (lf 335911)) (node (lf 5167996995) (lf 139650460008506) (lf 5167996995) (lf 5167996995)) (node (lf 1892579) (lf 1022431475763118118) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835723) (lf 3490139) (lf 7231844337501482516506) (lf 112711552835723)) (node (lf 97318524510375) (lf 98967589650476) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845455) (lf 139653010145376) (lf 16040845455) (lf 16040845455)) (node (lf 2056363) (lf 1022439175700070488) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 963864884028997637) (lf 7969930276531855818784) (lf 963853893275631750)) (node (lf 101716973740197) (lf 102266258800686) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1135039055815180400) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 8117540246923703418892) (lf 2007267) (lf 2007267))) (node (node (lf 6375563279) (lf 119855693643830) (lf 7969885249331675054128) (lf 6375563279)) (node (lf 12416589985) (lf 8265123228703135580212) (lf 12416589985) (lf 12416589985)) (node (lf 16980386013) (lf 124804636573718) (lf 16980386013) (lf 16980386013)) (node (lf 1720444884832141422) (lf 936853185627815950) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 335879) (lf 3359035) (lf 738672806287671318) (lf 335879)) (node (lf 3959791659) (lf 117656804851798) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140427) (lf 1026922977675739194) (lf 51132727140427) (lf 51132727140427)) (node (lf 6912794663) (lf 101161714024504) (lf 6912794663) (lf 6912794663))) (node (node (lf 2214731789) (lf 3260777) (lf 936853186433122330) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 837764096744439852) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 8265123247394833252438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177933) (lf 675616913946230796) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416393367) (lf 810743599498428462) (lf 7674674287159932289060) (lf 12416393367)) (node (lf 11437512781245968695318) (lf 9298122879135705120814) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426882121) (lf 1022424876948422668) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131109) (lf 675618013457858574) (lf 8121131109) (lf 8121131109))) (node (node (lf 2617548835) (lf 12483354682) (lf 7969930289725995352120) (lf 2617548835)) (node (lf 1613893) (lf 12482723894) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 1022418280818081818) (lf 15101321431) (lf 15101321431)) (node (lf 1974497) (lf 8191048004439824875540) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 855780696156143636) (lf 155655)) (node (lf 125906229436579) (lf 981896878013235276) (lf 972886383914582086) (lf 125906229436579)) (node (lf 12027736550504384708614) (lf 1080981565829988406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944728738600452128) (lf 138001461280800) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1646737) (lf 3342661) (lf 8117396137233185439766) (lf 1646737)) (node (lf 33538393350157) (lf 1080989262411497479) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121098313) (lf 124809065988156) (lf 8121098313) (lf 8121098313))) (node (node (lf 3422724115) (lf 3449251) (lf 7305703374689027883040) (lf 3422724115)) (node (lf 11879686289) (lf 8265123224305089069100) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 8855446081551400173658) (lf 6107586627) (lf 6107586627)) (node (lf 1958119) (lf 7305649320498383061004) (lf 1958119) (lf 1958119))) (node (node (lf 14698373275) (lf 918833288956182580) (lf 855785095410679846) (lf 14698373275)) (node (lf 11585104750433446215706) (lf 1026919677798301748) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 50033349713947) (lf 1022435872199081998) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783975) (lf 855771899660337166) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335431) (lf 3244321) (lf 7969930269934786052116) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 15301910628) (lf 8117540284307098763344) (lf 88859811120682653817520134)) (node (lf 598085) (lf 1144052852273938486) (lf 598085) (lf 598085)) (node (lf 15101304993) (lf 1022424878559035428) (lf 15101304993) (lf 15101304993))) (node (node (lf 13624270987) (lf 3408215) (lf 8117459187627968741398) (lf 13624270987)) (node (lf 792728653582860428) (lf 1144046255808168048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027415695) (lf 123159932829786) (lf 14027415695) (lf 14027415695)) (node (lf 1958125) (lf 1022431477910601798) (lf 1958125) (lf 1958125))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 990879885126238240) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1144008871808794668) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1035953266674679908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974965) (lf 7231952416195958210572) (lf 974965) (lf 974965))) (node (node (lf 120957017735316) (lf 1080962875541815348) (lf 104465416290352) (lf 120957017735316)) (node (lf 1423205656064114740) (lf 123157382692916) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1810525) (lf 1130517865612050452) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 8117360104038119899150) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1613957) (lf 3211569) (lf 6125039690877872898070) (lf 1613957)) (node (lf 3825606697) (lf 17046683653) (lf 3825606697) (lf 3825606697)) (node (lf 6107521035) (lf 963872582892437562) (lf 6107521035) (lf 6107521035)) (node (lf 7315693605) (lf 1022418282294476848) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 8191075029336124031002) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 8486313016404165951532) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159822) (lf 138553766936676) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194661) (lf 5903597691702104670220) (lf 7584194661) (lf 7584194661))) (node (node (lf 1677910037) (lf 1026915279751708679) (lf 8191327234213792120864) (lf 1677910037)) (node (lf 134702591025317) (lf 9298077843139431333934) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 1022395190134030348) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651))) (node (node (lf 1288081172622131214) (lf 126452763508790) (lf 8191291214212866113584) (lf 1288081172622131214)) (node (lf 104465954111648) (lf 8412724202890844700724) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690034775) (lf 1022425977131155478) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783967) (lf 8117459183229922230286) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 598033) (lf 3506491) (lf 747680005542428694) (lf 598033)) (node (lf 3959775267) (lf 1080983766396960858) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1135009369001230394) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846534) (lf 1022425979412856888) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5436088337) (lf 3391851) (lf 8191291202118238208026) (lf 5436088337)) (node (lf 62125695688749) (lf 8265060173910305767468) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432081) (lf 9371927891819419615318) (lf 14027432081) (lf 14027432081)) (node (lf 15906676909) (lf 8117243009348296425484) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563877013) (lf 11678048302) (lf 104464610983972) (lf 14563877013)) (node (lf 1515577) (lf 9371927869829187059758) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 1022438071088152588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7852564533) (lf 7674521152677973508110) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476983971) (lf 981886982408585274) (lf 8191345261806441168952) (lf 11476983971)) (node (lf 11953940559313576148996) (lf 1135009369000722486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114587355) (lf 138001461231642) (lf 17114587355) (lf 17114587355)) (node (lf 3227907) (lf 720657308266528788) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 7674674278363839266836) (lf 286731)) (node (lf 125906229502117) (lf 1080976068271767559) (lf 999913479236993104) (lf 125906229502117)) (node (lf 14430036163) (lf 1026940568519524406) (lf 14430036163) (lf 14430036163)) (node (lf 123710025212065) (lf 1130517866417356832) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7379454317793767374980) (lf 3260743) (lf 891795194289553430) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 125353386246244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629957) (lf 1035940072535146572) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282196226605524254760) (lf 124809468690492) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 10134659219) (lf 3391869) (lf 8191147090228696973344) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 9298140892434703007788) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134467) (lf 9371972930014716657754) (lf 14430134467) (lf 14430134467)) (node (lf 1958063) (lf 855775198061051916) (lf 1958063) (lf 1958063))) (node (node (lf 10805797013) (lf 12080685108) (lf 990883183661121574) (lf 10805797013)) (node (lf 105015911211163) (lf 102266661453876) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 1022399588717477908) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528305946681) (lf 7969714093854136991758) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597579) (lf 3227941) (lf 8191345242015231868948) (lf 1597579)) (node (lf 8486285992611741450374) (lf 15436144742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 117660227125306) (lf 13490512069) (lf 13490512069)) (node (lf 15101206689) (lf 1022438072698765348) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 3227993) (lf 8191291199919214952470) (lf 1155085)) (node (lf 1062944631225090188) (lf 6641611587432091074604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845521) (lf 14630715482) (lf 16040845521) (lf 16040845521)) (node (lf 1941675) (lf 1022435876628267088) (lf 1941675) (lf 1941675))) (node (node (lf 12147957909) (lf 810742499852582956) (lf 936853186835775520) (lf 12147957909)) (node (lf 33538930286613) (lf 8855247898978539700270) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 1135032458745413732) (lf 122610110882003) (lf 122610110882003)) (node (lf 974931) (lf 936853185493598220) (lf 974931) (lf 974931))) (node (node (lf 2214813719) (lf 1135006071070359604) (lf 972874282441343024) (lf 2214813719)) (node (lf 17114325167) (lf 12080578612) (lf 17114325167) (lf 17114325167)) (node (lf 68725987057741) (lf 1130525562193559572) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675216444) (lf 7674674275065304383502) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 319495) (lf 3326257) (lf 855771900197208086) (lf 319495)) (node (lf 11879653543) (lf 981902375571374166) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 8412697184591615311930) (lf 14698520779) (lf 14698520779)) (node (lf 134705543946405) (lf 1022424879364341808) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11745239183) (lf 3514795) (lf 792718200839471130) (lf 11745239183)) (node (lf 96218744414351) (lf 11543167020) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 138553901154406) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389501029) (lf 8117206980551277395980) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797333) (lf 1080958476085460999) (lf 6789194542823244169252) (lf 2214797333)) (node (lf 1098979476296319140) (lf 125356003328046) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 1022405085738827788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 7969660050658608447502) (lf 2056403) (lf 2056403))) (node (node (lf 6509830161) (lf 8926462006) (lf 104465953161272) (lf 6509830161)) (node (lf 97322144410151951708749891) (lf 8855464075059188760628) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510338135) (lf 1022438071759241238) (lf 6510338135) (lf 6510338135)) (node (lf 17114587327) (lf 8191327224318187470862) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 79791760605869320014184452) (lf 3244349) (lf 6789194535126662774806) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1135026961187028999) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 119860458373196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 1022438074040942648) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456911) (lf 3375473) (lf 6789140497428692369440) (lf 11879456911)) (node (lf 62125695672337) (lf 123156845821996) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206673) (lf 9371954913417183887446) (lf 15101206673) (lf 15101206673)) (node (lf 9298240007367613317292) (lf 6051252709085342334988) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822190145161576596) (lf 1080959577006932014) (lf 999889283538452516) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 1026916380605972526) (lf 66524279119913) (lf 66524279119913)) (node (lf 123159866687688) (lf 1022399588314824718) (lf 123159866687688) (lf 123159866687688)) (node (lf 138554908639412) (lf 5903651735997144842254) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1351717) (lf 1080966174076698682) (lf 120959030493244) (lf 1351717)) (node (lf 125907840344261) (lf 112158239719478) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051161) (lf 1022435873004388378) (lf 53332690051161) (lf 53332690051161)) (node (lf 3383707) (lf 8117288049742616723476) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 936830091722719252) (lf 548899)) (node (lf 8412526040113556504708) (lf 14362386518) (lf 7674737355146901635140) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 1135030259721961526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321425) (lf 1130524463487221792) (lf 15101321425) (lf 15101321425))) (node (node (lf 5033271307) (lf 3375437) (lf 882809990636142614) (lf 5033271307)) (node (lf 90673421238059478307602444) (lf 1144039658738401380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 119861129461846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 124809066823768) (lf 892971) (lf 892971))) (node (node (lf 10403111059) (lf 3506557) (lf 7674674284960909033504) (lf 10403111059)) (node (lf 3557187619) (lf 9371954890327439704108) (lf 3557187619) (lf 3557187619)) (node (lf 981902380672499858) (lf 9372026973210245202010) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194321) (lf 792710504258076684) (lf 16175194321) (lf 16175194321))) (node (node (lf 14832328853) (lf 981883683739484212) (lf 990896382766972966) (lf 14832328853)) (node (lf 1126004372998013082) (lf 8855274923874838855732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733373595) (lf 1022413882368851988) (lf 121510733373595) (lf 121510733373595)) (node (lf 1040507) (lf 855774098683625486) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 693636810013884438) (lf 7158066364012550996100)) (node (lf 1384489) (lf 16107233392) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 126456320278586) (lf 14564270277) (lf 14564270277)) (node (lf 843875) (lf 91266109374502) (lf 843875) (lf 843875))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 6493974574551758274586) (lf 81000834017446539126980612)) (node (lf 11142328842871013457958) (lf 9371729710346070769708) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 13624729743) (lf 126458870415456) (lf 13624729743) (lf 13624729743)) (node (lf 1958059) (lf 1022439175163199568) (lf 1958059) (lf 1958059))) (node (node (lf 3691175955) (lf 11543085061) (lf 7674728328156437577760) (lf 3691175955)) (node (lf 93091568025198314593337380) (lf 1026916379263418414) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 9298240003512342544486) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 7969876222341210996748) (lf 679987) (lf 679987))) (node (node (lf 6375612439) (lf 102263507337270) (lf 972881984928546864) (lf 6375612439)) (node (lf 1564857) (lf 8265105214304626065460) (lf 1564857) (lf 1564857)) (node (lf 139103053766861) (lf 1022407285433204758) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980484317) (lf 990869989521588238) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1368199) (lf 3473719) (lf 7969714098252183502870) (lf 1368199)) (node (lf 12416589993) (lf 1035945571099918422) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 9371927876426256826426) (lf 1663115) (lf 1663115)) (node (lf 1099004218327990436) (lf 990888681689284656) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1140973581) (lf 3457383) (lf 7969822186842263846938) (lf 1140973581)) (node (lf 131404458745999) (lf 7896044227642150830124) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716473473078755400) (lf 139654083887216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8389500973) (lf 5903633720499123699724) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972959257) (lf 1135001673023848492) (lf 8191147092427720228900) (lf 5972959257)) (node (lf 1098979476296204436) (lf 138550143057966) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798001593970114710) (lf 1022418279878557708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691))) (node (node (lf 1319057) (lf 138547525812278) (lf 999900278654730296) (lf 1319057)) (node (lf 13624729795) (lf 9298194940028278063156) (lf 13624729795) (lf 13624729795)) (node (lf 8523604059) (lf 1130491477735243802) (lf 8523604059) (lf 8523604059)) (node (lf 2089201) (lf 675621311992741908) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1384583) (lf 3350935) (lf 7969786155846221561878) (lf 1384583)) (node (lf 11745452171) (lf 1035951068658057312) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 131955086458956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121098343) (lf 15235268668) (lf 8121098343) (lf 8121098343))) (node (node (lf 14026940557) (lf 3359091) (lf 8191093047033168429088) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 11543707692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353741) (lf 9371972927815693402198) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 7231844329804901122060) (lf 7584210991) (lf 7584210991))) (node (node (lf 6107389979) (lf 1135002772535476270) (lf 999903581887512612) (lf 6107389979)) (node (lf 11511308765289616048152) (lf 1035923579860729902) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 1022408384407977998) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 7231817309306648477710) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 1135009369605242938) (lf 972891874627551292) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 15033172022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332690018337) (lf 1022408385615937568) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260681) (lf 7231862348601457147924) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8191102047635353419796) (lf 155653)) (node (lf 125905424130211) (lf 13690830855) (lf 999920069864292412) (lf 125905424130211)) (node (lf 12027736542807803314182) (lf 16912449590) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332287299617) (lf 124805307662368) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1646725) (lf 3227973) (lf 7231952421693516349462) (lf 1646725)) (node (lf 26941055131661) (lf 1035953267547095140) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 981896877006602316) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584129097) (lf 114355853721660) (lf 7584129097) (lf 7584129097))) (node (node (lf 1204243) (lf 3252619) (lf 792721499374354464) (lf 1204243)) (node (lf 11879702673) (lf 8855401020266358947884) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 9372026971011221946454) (lf 6107619411) (lf 6107619411)) (node (lf 1974511) (lf 6789140486433576091660) (lf 1974511) (lf 1974511))) (node (node (lf 14698111123) (lf 98964972421172) (lf 792724797909237798) (lf 14698111123)) (node (lf 33539064422427) (lf 9372080992216517935150) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398278219) (lf 1022424877082640398) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798679) (lf 6493974567954688507918) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597573) (lf 3522847) (lf 990896381559013396) (lf 1597573)) (node (lf 56628540203047) (lf 14630838362) (lf 8117540278809540624454) (lf 56628540203047)) (node (lf 598087) (lf 1135033558256894006) (lf 598087) (lf 598087)) (node (lf 123709890961569) (lf 1022418281489170468) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 13624254603) (lf 3260753) (lf 7674728322658879438870) (lf 13624254603)) (node (lf 130304007577765) (lf 1135039056419192944) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 14362280022) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 1022435875822960708) (lf 811051) (lf 811051))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 882793492458733600) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 9298194935630231552044) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 8855464099248444571744) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 8191147079233580695564) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832279693) (lf 1026919680147488820) (lf 828759092486406192) (lf 14832279693)) (node (lf 68723570860077) (lf 9298077846437966217268) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029609626) (lf 1022424877485293588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056411) (lf 855780695753490446) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1155205) (lf 3522861) (lf 8117261029244364079126) (lf 1155205)) (node (lf 3288670245) (lf 16912449541) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 8043744288718243676218) (lf 6107537483) (lf 6107537483)) (node (lf 1859779) (lf 1022435873809694758) (lf 1859779) (lf 1859779))) (node (node (lf 11611021453) (lf 3539291) (lf 7305631313796454940698) (lf 11611021453)) (node (lf 97318524510351) (lf 7896017206044386557996) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159878) (lf 126459138850916) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1663147) (lf 1130525566756962392) (lf 1663147) (lf 1663147))) (node (node (lf 117657945956486) (lf 981879282806915077) (lf 8117504229121800667168) (lf 117657945956486)) (node (lf 101716973740181) (lf 8412553062806469427246) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631495) (lf 1144046255204139120) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 8191327223218675843084) (lf 2007251) (lf 2007251))) (node (node (lf 6375530511) (lf 119855827861558) (lf 8117459201921619902512) (lf 6375530511)) (node (lf 1515697) (lf 8855419039062914973748) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 137998776107030) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832141406) (lf 972881982646845454) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 598023) (lf 3391803) (lf 855774099220496406) (lf 598023)) (node (lf 3154468899) (lf 1135024762902249558) (lf 3154468899) (lf 3154468899)) (node (lf 44535388921869) (lf 9298185936127558189114) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563297027211302) (lf 124806918275128) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3309929) (lf 972881983452151834) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 9371783753541599313964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 8855419057754612645974) (lf 14027432137) (lf 14027432137)) (node (lf 16175177901) (lf 855766401967898636) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563877015) (lf 95666437537838) (lf 7969822192339821985828) (lf 14563877015)) (node (lf 93696104703966975552176150) (lf 8855419035764380090414) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882073) (lf 1022425976460066828) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131061) (lf 855766402102116366) (lf 8121131061) (lf 8121131061))) (node (node (lf 11208532131) (lf 963872580610506757) (lf 8191291218610912624696) (lf 11208532131)) (node (lf 55530505150531) (lf 981886979388424246) (lf 55530505150531) (lf 55530505150531)) (node (lf 17114603743) (lf 84669039607834) (lf 17114603743) (lf 17114603743)) (node (lf 139654890127584) (lf 6051252713483388846100) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 286727) (lf 3178773) (lf 8117360107336654782484) (lf 286727)) (node (lf 99517413531813) (lf 1008918475777507404) (lf 999907981678854214) (lf 99517413531813)) (node (lf 13490512067) (lf 117655797940278) (lf 13490512067) (lf 13490512067)) (node (lf 12986944728738332016672) (lf 1022424878290599968) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1384601) (lf 3162439) (lf 8191183113528157863958) (lf 1384601)) (node (lf 59927477755949) (lf 1080989263955099748) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306960662733) (lf 8855464088253328293964) (lf 130306960662733) (lf 130306960662733)) (node (lf 8121098281) (lf 120952923586620) (lf 8121098281) (lf 8121098281))) (node (node (lf 5570207763) (lf 3187075) (lf 7674638256163890004000) (lf 5570207763)) (node (lf 16174686381) (lf 8486484153190006341676) (lf 16174686381) (lf 16174686381)) (node (lf 6107586579) (lf 9298167939321234718810) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 7674584201973245181964) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868947) (lf 918833285130780679) (lf 8191183122324250886182) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 1135006070465806388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 1022438071222370318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783959) (lf 7231844330904412749838) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3277089) (lf 8191291198819703324692) (lf 1597575)) (node (lf 96218610196643) (lf 15301927012) (lf 8191327260602071187536) (lf 96218610196643)) (node (lf 5973352521) (lf 112162668904506) (lf 5973352521) (lf 5973352521)) (node (lf 15101272273) (lf 1022425978070679588) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476885643) (lf 3424599) (lf 8191246163922941165590) (lf 11476885643)) (node (lf 1062946280693907620) (lf 138547525812344) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966988999) (lf 125358956118106) (lf 14966988999) (lf 14966988999)) (node (lf 1941731) (lf 1022435875957178438) (lf 1941731) (lf 1941731))) (node (node (lf 1243022086067363844) (lf 112159246352389) (lf 999887084515196960) (lf 1243022086067363844)) (node (lf 837768498751226002) (lf 9372080991117006307372) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151126) (lf 9298194966416557129828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 104463000371212) (lf 958563) (lf 958563))) (node (node (lf 120957017735308) (lf 1080962875676033076) (lf 882802288551755824) (lf 120957017735308)) (node (lf 1423205656064065580) (lf 125356405981236) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332555817037) (lf 1022435872601735188) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 8191147080333092323342) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3244337) (lf 6493974572352735019030) (lf 1105927)) (node (lf 401449) (lf 17046741118) (lf 401449) (lf 401449)) (node (lf 12175256454401242972170) (lf 9298122885732774887482) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7852564549) (lf 96763667513392) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3408225) (lf 8191093043734633545754) (lf 1171471)) (node (lf 105015240155279) (lf 9297969755648862617644) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065127054) (lf 139653278580836) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389533805) (lf 6493893502061884063756) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214797335) (lf 1035922479140667399) (lf 8191345248612301635616) (lf 2214797335)) (node (lf 134702591025301) (lf 117659421818926) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 1022398488668962828) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 666610814203101198) (lf 2023635) (lf 2023635))) (node (node (lf 1288081172219478030) (lf 126452897726518) (lf 8117540266714912718896) (lf 1288081172219478030)) (node (lf 1597507) (lf 9298167918430513791028) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 1022431474689376278) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783935) (lf 8117504219226196017166) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 335897) (lf 3522875) (lf 855775198732140566) (lf 335897)) (node (lf 3959775243) (lf 119854821228549) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 1144016568390189114) (lf 51132727140365) (lf 51132727140365)) (node (lf 1108016365720846502) (lf 1022431476971077688) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436219409) (lf 3457387) (lf 8191327230915257237530) (lf 5436219409)) (node (lf 62125695688745) (lf 9298077842039919706156) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101206729) (lf 8412724221582542372950) (lf 15101206729) (lf 15101206729)) (node (lf 16980484301) (lf 8191029985643268849676) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416458905) (lf 963865986695086126) (lf 936838887815741476) (lf 12416458905)) (node (lf 66524279136309) (lf 9298167915131978907694) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297584074776) (lf 1022439170599796748) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549861) (lf 7969669057857863204878) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013854883) (lf 1008908577555300359) (lf 107764890763324) (lf 12013854883)) (node (lf 11953940561512800755716) (lf 1144016568389681206) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17114587351) (lf 1022424877887946778) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 855771900062990356) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 8117396136133673811988) (lf 548875)) (node (lf 6641602578041397330052) (lf 1080976069815566412) (lf 990910678028746840) (lf 6641602578041397330052)) (node (lf 15503777987) (lf 119854821228598) (lf 15503777987) (lf 15503777987)) (node (lf 123710025179345) (lf 1022435873407041568) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1138699) (lf 3293511) (lf 936831191234347030) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1135032458745249797) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793800333) (lf 1135019264605880396) (lf 121509793800333) (lf 121509793800333)) (node (lf 909421) (lf 138003608223804) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 3416479) (lf 828750296393383968) (lf 10403094675)) (node (lf 1466419) (lf 9371927868729675431980) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1035947769116541018) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 8117315066942334484492) (lf 1974385) (lf 1974385))) (node (node (lf 10805797005) (lf 12080701492) (lf 999890383050080294) (lf 10805797005)) (node (lf 102816351084699) (lf 7896044232040197341236) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 1022405086275698708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8120901689) (lf 8117288046444081840142) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1335443) (lf 3260709) (lf 5903651740395191353366) (lf 1335443)) (node (lf 1035920284480454790) (lf 16107044869) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 119859250413626) (lf 14027399367) (lf 14027399367)) (node (lf 8302034753247350751392) (lf 1022439172210409508) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42334217707533) (lf 3277145) (lf 8117540252421261557782) (lf 42334217707533)) (node (lf 1062946280693858444) (lf 95669054717996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966988943) (lf 138553095848026) (lf 14966988943) (lf 14966988943)) (node (lf 1958115) (lf 1130522267685158992) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 94566925910060) (lf 972881983854805024) (lf 810731505810817156)) (node (lf 64325524332597) (lf 9297969756748374245422) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748167) (lf 1144039658134372452) (lf 119311441748167) (lf 119311441748167)) (node (lf 974899) (lf 972881982512627724) (lf 974899) (lf 974899))) (node (node (lf 2214813711) (lf 1135006070465789959) (lf 990888681219260464) (lf 2214813711)) (node (lf 140200551866543) (lf 138550545711156) (lf 140200551866543) (lf 140200551866543)) (node (lf 1567305453124927564) (lf 1022401787874983958) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 14020088513050138345532) (lf 8117396132835138928654) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 581639) (lf 3424565) (lf 7231844335302459260950) (lf 581639)) (node (lf 12416524455) (lf 1008923973335646294) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 8855419042361449857082) (lf 13758980235) (lf 13758980235)) (node (lf 1099008066820260036) (lf 1022425978875985968) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 11745222795) (lf 3457381) (lf 855780696558796826) (lf 11745222795)) (node (lf 105015105904783) (lf 1135001672419295276) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 139653412798566) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693645) (lf 8190993956846249820172) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410069) (lf 1080958477629521964) (lf 792723698397610020) (lf 3825410069)) (node (lf 1098979476296319124) (lf 126455514972206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571222) (lf 1022407284762116108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 8117234003248553295886) (lf 2056371) (lf 2056371))) (node (node (lf 1297089471455625232) (lf 8053506055) (lf 936849882932019256) (lf 1297089471455625232)) (node (lf 13356277955) (lf 1026919679140855860) (lf 13356277955) (lf 13356277955)) (node (lf 8523620447) (lf 1022439171270885398) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 8191345238716696985614) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1106053) (lf 3277117) (lf 792716001816215574) (lf 1106053)) (node (lf 11611234443) (lf 1135026961925505114) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 123158993305676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584145509) (lf 1022439173552586808) (lf 7584145509) (lf 7584145509))) (node (node (lf 14026940559) (lf 3408241) (lf 738678303845810208) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 125355869110316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948497) (lf 8486529212276024311894) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 1080959577141149742) (lf 936853187104210980) (lf 1269787)) (node (lf 11511025036863824265240) (lf 9298185929530488422446) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 1022401787338113038) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023543) (lf 6493947546356924235790) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338083) (lf 1080966174210916410) (lf 122058542137404) (lf 29140078338083)) (node (lf 918844288368394372) (lf 1135019264605519926) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690051153) (lf 1022438072027676698) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178761) (lf 8191075026037589147668) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 972858889278554132) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 14362402902) (lf 8191291225207982391364) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1035953265466703926) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 1022439171941974048) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1812062219) (lf 3457357) (lf 936853186164686870) (lf 1812062219)) (node (lf 97318390292645) (lf 1080990363332509798) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 123159664394326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 124809469476958) (lf 909411) (lf 909411))) (node (node (lf 12013723795) (lf 3539325) (lf 7969822190140798730272) (lf 12013723795)) (node (lf 3959873587) (lf 8855464070661142249516) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1135026961187274842) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 855780695619272716) (lf 16175194289) (lf 16175194289))) (node (node (lf 14832328845) (lf 981883680853491719) (lf 999903582021730342) (lf 14832328845)) (node (lf 1126002723126591642) (lf 9371783757939645825076) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 1022418280415428628) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007707) (lf 8191093037137563779086) (lf 1007707) (lf 1007707)))) (node (node (node (lf 106501) (lf 3211559) (lf 855768601662275606) (lf 106501)) (node (lf 2751782949) (lf 983045) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 131953878499386) (lf 14564335817) (lf 14564335817)) (node (lf 811075) (lf 124805710315558) (lf 811075) (lf 811075))) (node (node (lf 9887797121270329483268) (lf 3391835) (lf 6789122479731647971354) (lf 9887797121270329483268)) (node (lf 11142328842871013457934) (lf 810742494550982700) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14966939791) (lf 131956428636256) (lf 14966939791) (lf 14966939791)) (node (lf 1859787) (lf 1130525566220091472) (lf 1859787) (lf 1859787))) (node (node (lf 5838921751) (lf 11543814188) (lf 8117450185926272122912) (lf 5838921751)) (node (lf 93091568025198314593337364) (lf 95665565122606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 1135033558257041510) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 8191237151226128269324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375612431) (lf 1089590) (lf 990896383438061616) (lf 6375612431)) (node (lf 12819243169) (lf 963869284357554228) (lf 12819243169) (lf 12819243169)) (node (lf 14832853197) (lf 1022413882503069718) (lf 14832853197) (lf 14832853197)) (node (lf 1139548161054703836) (lf 999877188910546958) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1630343) (lf 3227961) (lf 8117288050842128351254) (lf 1630343)) (node (lf 828759099802173604) (lf 1080981567239487574) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14698504387) (lf 8855446063959214129210) (lf 14698504387) (lf 14698504387)) (node (lf 9003074083391570215076) (lf 1022438073504071728) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731791) (lf 3178857) (lf 8191183115727181119514) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 8043618180232095678508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 16912449656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315497005) (lf 6051207673089068548108) (lf 7315497005) (lf 7315497005))) (node (node (lf 5973155865) (lf 1135001673158066220) (lf 828752495416639524) (lf 5973155865)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 76972458213388) (lf 1777753) (lf 1777753)) (node (lf 9224480056518695862450) (lf 6124994650483552600078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15100813457) (lf 139646903238710) (lf 936853188446388280) (lf 15100813457)) (node (lf 14161600707) (lf 1080962874669400116) (lf 14161600707) (lf 14161600707)) (node (lf 8523604055) (lf 1022407285701640218) (lf 8523604055) (lf 8523604055)) (node (lf 2089185) (lf 855766402504769556) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1646727) (lf 3547567) (lf 8117360108436166410262) (lf 1646727)) (node (lf 12550758563) (lf 1080987063388209159) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 13691191372) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584145481) (lf 107758783856700) (lf 7584145481) (lf 7584145481))) (node (node (lf 11879587985) (lf 3391859) (lf 6494001599448057430048) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 138550008840236) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 1035945570093285462) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735143) (lf 7674566187574735667212) (lf 8523735143) (lf 8523735143))) (node (node (lf 50031738707987) (lf 1135002772669693998) (lf 7969930278730879074340) (lf 50031738707987)) (node (lf 12416622761) (lf 9298194936729743179822) (lf 12416622761) (lf 12416622761)) (node (lf 123159866572952) (lf 1022413881966198798) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121147447) (lf 7305604285601620901902) (lf 8121147447) (lf 8121147447))) (node (node (lf 88253503491431971867082756) (lf 1144016568389681157) (lf 990906273405468732) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 15301640246) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332689952801) (lf 792721501991600160) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3260685) (lf 6789194534027151147028) (lf 548869)) (node (lf 99517413499043) (lf 13691314252) (lf 972885284402954308) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 17046683702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 137999447195680) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1253521) (lf 3260741) (lf 7674674279463350894614) (lf 1253521)) (node (lf 33538393350181) (lf 1035953267681312868) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 9371927886321861476428) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121000009) (lf 124808529051708) (lf 8121000009) (lf 8121000009))) (node (node (lf 1543675923) (lf 3408249) (lf 855780696961450016) (lf 1543675923)) (node (lf 16174686383) (lf 9298122878036193493036) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 1135024762164019286) (lf 5839151171) (lf 5839151171)) (node (lf 16175194287) (lf 738667308729532428) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627467) (lf 98965106638900) (lf 8117360117232259432486) (lf 12550627467)) (node (lf 11585104750433446281258) (lf 837768490630168628) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 51133398278171) (lf 1022425976594284558) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986798647) (lf 6789122473134578204686) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1138823) (lf 3178785) (lf 999903580813770772) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 15033475168) (lf 8191327255104513048646) (lf 88858040197222780681601030)) (node (lf 5436416069) (lf 138546787582006) (lf 5436416069) (lf 5436416069)) (node (lf 15101305041) (lf 90166597746724) (lf 15101305041) (lf 15101305041))) (node (node (lf 10403045515) (lf 3342673) (lf 8117450180428713984022) (lf 10403045515)) (node (lf 130304007577741) (lf 1135039056553410672) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415751) (lf 138552827412566) (lf 14027415751) (lf 14027415751)) (node (lf 614443) (lf 1022438074846249028) (lf 614443) (lf 614443))) (node (node (lf 1220629) (lf 3473791) (lf 936836688792485920) (lf 1220629)) (node (lf 12148170899) (lf 1080958476622889004) (lf 12148170899) (lf 12148170899)) (node (lf 65427317907527) (lf 8855473106447699329120) (lf 65427317907527) (lf 65427317907527)) (node (lf 16174948529) (lf 828739301277106188) (lf 16174948529) (lf 16174948529))) (node (node (lf 87971266199692) (lf 1035926879268028468) (lf 7231952435987167510576) (lf 87971266199692)) (node (lf 68723570810925) (lf 117659824472116) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224362949183415074970) (lf 1022425976996937748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056379) (lf 7674638246268285353998) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1220741) (lf 3457327) (lf 8191048005539336503318) (lf 1220741)) (node (lf 3825541157) (lf 16912523388) (lf 3825541157) (lf 3825541157)) (node (lf 5167996939) (lf 8265105217603160948794) (lf 5167996939) (lf 5167996939)) (node (lf 1859747) (lf 1022438072832983078) (lf 1859747) (lf 1859747))) (node (node (lf 13758505101) (lf 3244381) (lf 7674566195271317061658) (lf 13758505101)) (node (lf 105015240155303) (lf 8043591158634331406380) (lf 105015240155303) (lf 105015240155303)) (node (lf 999913480043151502) (lf 131956697071716) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9224444023323630321834) (lf 1022439175968505948) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 117657878806662) (lf 981879282806915079) (lf 8191291205416773091360) (lf 117657878806662)) (node (lf 99517816152213) (lf 8855274920576303972398) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1144052852273938552) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 8191345237617185357836) (lf 2007219) (lf 2007219))) (node (node (lf 1288081172622163990) (lf 123154228576310) (lf 7969930285327948841008) (lf 1288081172622163990)) (node (lf 1515681) (lf 9298140896832749518900) (lf 1515681) (lf 1515681)) (node (lf 1135030266232520908) (lf 104463671779350) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1720444884832075870) (lf 990896381156360206) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 204817) (lf 3440955) (lf 8191093041535610290198) (lf 204817)) (node (lf 3959808043) (lf 1008926172358901850) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 9298239979323086733370) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407143297191) (lf 124807321944120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3342697) (lf 990896381961666586) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 981902374564741206) (lf 15101206733) (lf 15101206733)) (node (lf 16980484325) (lf 7231799293808627335180) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 8117396144929766834212) (lf 10805780629)) (node (lf 11437512781245968597014) (lf 981880384332185646) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 66526963769417) (lf 1022431474018287628) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566565) (lf 7231799294908138962958) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476967587) (lf 981886979388424197) (lf 8117540271112959230008) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 1026922976333217846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14967070935) (lf 124804905009178) (lf 14967070935) (lf 14967070935)) (node (lf 3162371) (lf 6493974571253223391252) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 8191147083631627206676) (lf 548871)) (node (lf 125905692598437) (lf 1026932871938015239) (lf 972891881472720976) (lf 125905692598437)) (node (lf 118210990497987) (lf 1135024762163740726) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025212121) (lf 1022425977802244128) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1646745) (lf 3211591) (lf 104463671459862) (lf 1646745)) (node (lf 33538124849165) (lf 125353252028516) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 1026932873280389196) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160192310947151912) (lf 124809334456380) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1812127763) (lf 3219847) (lf 7969786161343779700768) (lf 1812127763)) (node (lf 16174686377) (lf 8855419034664868462636) (lf 16174686377) (lf 16174686377)) (node (lf 12470404365078690807826) (lf 9371954915616207143002) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2089199) (lf 7969732107153134878732) (lf 2089199) (lf 2089199))) (node (node (lf 120409073868939) (lf 918833289090400308) (lf 104464745201702) (lf 120409073868939)) (node (lf 11585104749883086422042) (lf 1144013269854765108) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 1022439170734014478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 7305631307199385174030) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 3178789) (lf 8117540251321749930004) (lf 1204363)) (node (lf 127005338427555) (lf 15435874309) (lf 8191345275000580702288) (lf 127005338427555)) (node (lf 663625) (lf 8855355991966666555450) (lf 663625) (lf 663625)) (node (lf 123709622460577) (lf 1022431475628900388) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624369291) (lf 3490135) (lf 7969930271034297679894) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 139646433427463) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730823) (lf 126458467762266) (lf 16040730823) (lf 16040730823)) (node (lf 2056429) (lf 1022438074980466758) (lf 2056429) (lf 2056429))) (node (node (lf 10268876947) (lf 119855827861509) (lf 882809991307231264) (lf 10268876947)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 9371981942711529554020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958547) (lf 972854491232043020) (lf 958547) (lf 958547))) (node (node (lf 120956615032972) (lf 98964972961844) (lf 891809487940714544) (lf 120956615032972)) (node (lf 12819325103) (lf 126455917625396) (lf 12819325103) (lf 12819325103)) (node (lf 68725987057755) (lf 1022438071625023508) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 828740400788733966) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 122887) (lf 3260721) (lf 6789122477532624715798) (lf 122887)) (node (lf 466985) (lf 17046683655) (lf 466985) (lf 466985)) (node (lf 1679563) (lf 9371909862027747311674) (lf 1679563) (lf 1679563)) (node (lf 6778560549) (lf 124806381404208) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 3440993) (lf 855775199000576026) (lf 3154255887)) (node (lf 131403519221903) (lf 9371756731943835041836) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 131956831289446) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194637) (lf 855762003921321996) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410071) (lf 1035922481355735084) (lf 6789149506826970382372) (lf 3825410071)) (node (lf 134702322458773) (lf 119858445107246) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1022399588180606988) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 855765302590472206) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 131950321729590) (lf 8191327243009885143088) (lf 1318945)) (node (lf 4765294659) (lf 9371954894725486215220) (lf 4765294659) (lf 4765294659)) (node (lf 6510338139) (lf 1130517865746268182) (lf 6510338139) (lf 6510338139)) (node (lf 17114718431) (lf 8191291195521168441358) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598041) (lf 3178813) (lf 7305658333195195957270) (lf 598041)) (node (lf 11745468587) (lf 119855693889626) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 9372080998813587701818) (lf 51132458639373) (lf 51132458639373)) (node (lf 1071983720075411622) (lf 1130517868027969592) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9731956877) (lf 3506539) (lf 8191345245313766752282) (lf 9731956877)) (node (lf 62125695688721) (lf 117659287601196) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174948553) (lf 8486511197877514797142) (lf 16174948553) (lf 16174948553)) (node (lf 16980484269) (lf 5903651734897633214476) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563942553) (lf 981880385338818606) (lf 972867685371576356) (lf 14563942553)) (node (lf 66524279136297) (lf 8486529190285791756334) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987383320) (lf 1130525561656688652) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16980549813) (lf 8117243010447808053262) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013887651) (lf 1026922978548154426) (lf 114361960628284) (lf 12013887651)) (node (lf 112713432342723) (lf 13690830902) (lf 112713432342723) (lf 112713432342723)) (node (lf 1144037465621479638) (lf 1022431474957811738) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3416479) (lf 7674566191972782178324) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 8191183112428646236180) (lf 286739)) (node (lf 8412490009117514285188) (lf 112159246712908) (lf 999917877283504216) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 1135026961187029046) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321433) (lf 1130522264463933472) (lf 15101321433) (lf 15101321433))) (node (node (lf 1006739467) (lf 3342663) (lf 972859988790181910) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1135032459483644004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1144026463994839116) (lf 130305886822541) (lf 130305886822541)) (node (lf 893027) (lf 124807724646468) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 3441021) (lf 855785095008026656) (lf 12013707411)) (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 9298194960918998990938) (lf 14698569923) (lf 14698569923)) (node (lf 7583965233) (lf 8191102043237306908684) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832378011) (lf 963869282075574277) (lf 936853187238428710) (lf 14832378011)) (node (lf 1126004372998078634) (lf 8043618184630142189620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610379350227) (lf 1022407285298987028) (lf 122610379350227) (lf 122610379350227)) (node (lf 13872496543863466033208) (lf 8191075022739054264334) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3309861) (lf 6493947550754970746902) (lf 1597587)) (node (lf 1035923583082487942) (lf 16107217008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 123157785346106) (lf 14564270279) (lf 14564270279)) (node (lf 1859683) (lf 1022413883576811558) (lf 1859683) (lf 1859683))) (node (node (lf 9887652990688889487364) (lf 3293529) (lf 8191327228716233981974) (lf 9887652990688889487364)) (node (lf 1433647) (lf 783720901215895596) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 139652607492186) (lf 16040730767) (lf 16040730767)) (node (lf 2056431) (lf 1022438075651555408) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 837764097616855084) (lf 990896382364319776) (lf 1237015)) (node (lf 31339638464533) (lf 9371756733043346669614) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 9372081021903331885156) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 999903580276899852) (lf 811091) (lf 811091))) (node (node (lf 6375612443) (lf 1144013270325116980) (lf 999895880608219184) (lf 6375612443)) (node (lf 139650796044462) (lf 139650057355316) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890977997) (lf 1022405086409916438) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852565098911132447113276) (lf 8191183109130111352846) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3408183) (lf 7305631311597431685142) (lf 1171591)) (node (lf 11879653541) (lf 1026938371845161046) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 981886981401952314) (lf 1663171) (lf 1663171)) (node (lf 1099008066820260004) (lf 1022431476434206768) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 783705509597364358) (lf 3408231) (lf 8191147086930162090010) (lf 783705509597364358)) (node (lf 105015105872015) (lf 7527109346167288709164) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 16107110512) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315693613) (lf 666609714691473420) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893717) (lf 94566926450732) (lf 855780697229885476) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 131953073193006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1022408384273760268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 8191020979543525720078) (lf 1859795) (lf 1859795))) (node (node (lf 1319065) (lf 9060679734) (lf 972878680487854136) (lf 1319065)) (node (lf 13624713411) (lf 8855473082258443518004) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 1130525562327777302) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833137) (lf 5903633724897170210836) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1187975) (lf 3309885) (lf 855780696290361366) (lf 1187975)) (node (lf 11745452195) (lf 1026943867054456839) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 125358016593996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121016421) (lf 1130525564609478712) (lf 8121016421) (lf 8121016421))) (node (node (lf 10805715085) (lf 3457393) (lf 855774099891585056) (lf 10805715085)) (node (lf 11216124826914795126824) (lf 126455380754476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709085556937) (lf 1026938370838528086) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 720652910220017676) (lf 7584211047) (lf 7584211047))) (node (node (lf 6107127827) (lf 95666438078510) (lf 972881984123240484) (lf 6107127827)) (node (lf 11511308765289750364184) (lf 9371972905825460846638) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123159866687640) (lf 1022405085873045518) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523817079) (lf 6789095451536813932558) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894275619) (lf 102263507845178) (lf 972886377069330492) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 14362001462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690051105) (lf 1130525562596212762) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 990873288056471572) (lf 1138821)) (node (lf 1368103) (lf 14630469637) (lf 8191327254005001420868) (lf 1368103)) (node (lf 4899528773) (lf 125352379449398) (lf 4899528773) (lf 4899528773)) (node (lf 15101321377) (lf 1130525562998865952) (lf 15101321377) (lf 15101321377))) (node (node (lf 9597722763) (lf 3490125) (lf 972881983183716374) (lf 9597722763)) (node (lf 97318390292621) (lf 1080990363466727526) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 125358687682646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 138003609010270) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3359103) (lf 8117396142730743578656) (lf 14161207443)) (node (lf 3691405347) (lf 9298185928430976794668) (lf 3691405347) (lf 3691405347)) (node (lf 48934106587159) (lf 1144034160576233562) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507191877809) (lf 7231916387398939181068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805747853) (lf 1008905281503756340) (lf 8191246172719034187814) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 112162266251316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 81370504724500) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007675) (lf 855775198195269646) (lf 1007675) (lf 1007675)))) (node (node (node (lf 172037) (lf 3309863) (lf 7231817313704694988822) (lf 172037)) (node (lf 3288670247) (lf 1089656) (lf 3288670247) (lf 3288670247)) (node (lf 972891882211819716) (lf 12483231802) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 811043) (lf 1022424878693253158) (lf 811043) (lf 811043))) (node (node (lf 11610988683) (lf 3440987) (lf 720660606801412122) (lf 11610988683)) (node (lf 11142328842871013425166) (lf 6862999537914772619308) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14966907023) (lf 15033368672) (lf 14966907023) (lf 14966907023)) (node (lf 1859755) (lf 1022438076188426328) (lf 1859755) (lf 1859755))) (node (node (lf 84023517546404981246148614) (lf 11543085063) (lf 8191237162221244547104) (lf 84023517546404981246148614)) (node (lf 93091568007182266614972436) (lf 1135002771930923054) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804250415303) (lf 1144040757646000230) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 8117459182130410602508) (lf 2023669) (lf 2023669))) (node (node (lf 1812127759) (lf 1105974) (lf 999903582692818992) (lf 1812127759)) (node (lf 1564849) (lf 9298122882434240004148) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1022418280549646358) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 882809990099271694) (lf 2089087) (lf 2089087)))) (node (node (node (lf 139271) (lf 3277113) (lf 8191075027137100775446) (lf 139271)) (node (lf 1400875) (lf 1080981567373705302) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 9298167921729048674362) (lf 14698504331) (lf 14698504331)) (node (lf 1892455) (lf 1022439173015715888) (lf 1892455) (lf 1892455))) (node (node (lf 3288473615) (lf 3211625) (lf 104463939895322) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 8264979109117012951084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078755344) (lf 17046683768) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175177957) (lf 6493929530858903093260) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893333) (lf 1144008872278605868) (lf 855785095276462116) (lf 10268893333)) (node (lf 30239992635415) (lf 8855401021365870575662) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 124803965485068) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 6493929531958414721038) (lf 2007157) (lf 2007157))) (node (node (lf 1843361) (lf 918836587625283642) (lf 990896383974932536) (lf 1843361)) (node (lf 14161633475) (lf 1135006070466347060) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 1022408385213284378) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072817) (lf 8191029990041315360788) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1187973) (lf 3359043) (lf 8191147084731138834454) (lf 1187973)) (node (lf 12550758539) (lf 1080987064931844192) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 138552156323916) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584145449) (lf 124807723647036) (lf 7584145449) (lf 7584145449))) (node (node (lf 14027071633) (lf 3424627) (lf 855775199403229216) (lf 14027071633)) (node (lf 11879702701) (lf 139649520484396) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579089) (lf 9298194958719975735382) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927727) (lf 7969714092754625363980) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738707979) (lf 1144009971319816197) (lf 8191327236412815376420) (lf 50031738707979)) (node (lf 12416622745) (lf 9298239972726016966702) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 1022418280012775438) (lf 1794139) (lf 1794139)) (node (lf 8523800679) (lf 7674539167076483022862) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 1144016568389681159) (lf 999913472794427452) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 15435874358) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 1022413883174158368) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 8117306064141126238228) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 792714902304587796) (lf 90119)) (node (lf 125905692565667) (lf 963882479503720524) (lf 999906882167226436) (lf 125905692565667)) (node (lf 12027736550504451858438) (lf 1035945568885194806) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 12986944728738600517664) (lf 124807321747488) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1384593) (lf 3293509) (lf 7969822184643240591382) (lf 1384593)) (node (lf 26941055082509) (lf 1080989263820882020) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 9371954907919625748556) (lf 130306155323589) (lf 130306155323589)) (node (lf 8120999977) (lf 118753900298300) (lf 8120999977) (lf 8120999977))) (node (node (lf 1812111379) (lf 3424633) (lf 7231916398394055458848) (lf 1812111379)) (node (lf 11879686313) (lf 9371909854331165917228) (lf 11879686313) (lf 11879686313)) (node (lf 5839151123) (lf 9372081014206750490710) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 855774098549407756) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698111115) (lf 837768495663366196) (lf 8191147093527231856678) (lf 14698111115)) (node (lf 11585104750433446281242) (lf 12080037940) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 52232909905947) (lf 1022431474152505358) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986667575) (lf 720654009731645454) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204359) (lf 3211553) (lf 8191237155624174780436) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 15033491552) (lf 8191345269503022563398) (lf 88859811084653856798556166)) (node (lf 5973286981) (lf 139646433427510) (lf 5973286981) (lf 5973286981)) (node (lf 123709890896033) (lf 124805576097828) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476787339) (lf 3342675) (lf 8191237156723686408214) (lf 11476787339)) (node (lf 130303739076749) (lf 1144046255673950320) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989003) (lf 139652339056726) (lf 14966989003) (lf 14966989003)) (node (lf 109412288176133264657432618) (lf 1022439174357893188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1243006692703223812) (lf 3506559) (lf 972865486348320800) (lf 1243006692703223812)) (node (lf 12550824099) (lf 1135001672419835948) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 9372081019704308629600) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919390896) (lf 855785093665849356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 990879889287708812) (lf 1035926879402246196) (lf 8191183127821809025072) (lf 990879889287708812)) (node (lf 1423171021246464044) (lf 119858847760436) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956382669815962) (lf 1022431474555158548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7969786151448175050766) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3178801) (lf 6051252714582900473878) (lf 1351813)) (node (lf 335909) (lf 16912539772) (lf 335909) (lf 335909)) (node (lf 6107521091) (lf 8855401027962940342330) (lf 6107521091) (lf 6107521091)) (node (lf 1876069) (lf 1130525563401519142) (lf 1876069) (lf 1876069))) (node (node (lf 13758734477) (lf 3318163) (lf 8117288053041151606810) (lf 13758734477)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 15301804132) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941613) (lf 1130525567025397852) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 1026915281966759980) (lf 8117540257918819696672) (lf 1253401)) (node (lf 101716973625493) (lf 112161863598126) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 16845135932) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 5534689832924518449166) (lf 2056439) (lf 2056439))) (node (node (lf 1288081172622163982) (lf 125353251864630) (lf 8117504237917893689392) (lf 1288081172622163982)) (node (lf 1450145) (lf 9371927873127721943092) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 1022424877619511318) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 999903580411117582) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 335889) (lf 3473723) (lf 6789149499130388987926) (lf 335889)) (node (lf 3154468875) (lf 1035947770123173978) (lf 3154468875) (lf 3154468875)) (node (lf 51132727140421) (lf 9372026955618059157562) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805189808295) (lf 1022424879901212728) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 3359083) (lf 999903581216423962) (lf 3288604689)) (node (lf 1450033) (lf 8043699245025388494892) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 9298140915524447191126) (lf 16174948557) (lf 16174948557)) (node (lf 15906676941) (lf 7674521151578461880332) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393365) (lf 11678031918) (lf 8191183121224739258404) (lf 12416393365)) (node (lf 11437512780695877238806) (lf 9298140893534214635566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438467608) (lf 1022435872064864268) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566517) (lf 7305586271203111387150) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013838499) (lf 981886979388424199) (lf 8191327247407931654200) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 102262634922038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612375) (lf 124807321698330) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195139) (lf 6789122476433113088020) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 855785094202720276) (lf 155659)) (node (lf 125906229469349) (lf 1035940073541779532) (lf 990906279982235728) (lf 125906229469349)) (node (lf 14430052551) (lf 1144031961552699446) (lf 14430052551) (lf 14430052551)) (node (lf 15101321437) (lf 1022431475360464928) (lf 15101321437) (lf 15101321437))) (node (node (lf 1646761) (lf 3227975) (lf 882787994900594710) (lf 1646761)) (node (lf 90671650296583557193433100) (lf 125352379449351) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 8855473095452583051340) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282196221107966115880) (lf 122052435230780) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 5570256915) (lf 3375485) (lf 8117360113933724549152) (lf 5570256915)) (node (lf 16174686353) (lf 981879284820557868) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 1026940569861783642) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 8191093036038052151308) (lf 17114718383) (lf 17114718383))) (node (node (lf 981886983751221386) (lf 12080021509) (lf 972868784883204134) (lf 981886983751221386)) (node (lf 105015911276715) (lf 7527109350565335220276) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 1130525561790906382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139654554501334) (lf 7674566188674247294990) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1335435) (lf 3195173) (lf 8191327227616722354196) (lf 1335435)) (node (lf 783718705347707014) (lf 15436128358) (lf 8191345279398627213400) (lf 783718705347707014)) (node (lf 729161) (lf 9298077849736501100602) (lf 729161) (lf 729161)) (node (lf 15101272225) (lf 1022435873675477028) (lf 15101272225) (lf 15101272225))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 8117504223624242528278) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 1144052852743716988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027382927) (lf 131956025983066) (lf 14027382927) (lf 14027382927)) (node (lf 1941707) (lf 1022439174492110918) (lf 1941707) (lf 1941707))) (node (node (lf 12147925139) (lf 783720902088310828) (lf 891817190561988640) (lf 12147925139)) (node (lf 33538930286629) (lf 8043591159733843034158) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038389123694614) (lf 9298240002412830916708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958515) (lf 999876089398919180) (lf 958515) (lf 958515))) (node (node (lf 120957017686156) (lf 1135006070465789957) (lf 936845484885508144) (lf 120957017686156)) (node (lf 17114325179) (lf 131953475846196) (lf 17114325179) (lf 17114325179)) (node (lf 68725718605901) (lf 1022439171136667668) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347516) (lf 855785093800067086) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 188423) (lf 3309873) (lf 720658407778156566) (lf 188423)) (node (lf 11342766245) (lf 17046757502) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 8265123232001670463546) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076771388835266596) (lf 138000520937520) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3154239499) (lf 3490145) (lf 8191102050933888303130) (lf 3154239499)) (node (lf 105015105904807) (lf 837764092583657516) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 15436021862) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 7674485122781442850828) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972893719) (lf 1080958477495304236) (lf 8191102056431446442020) (lf 5972893719)) (node (lf 828761849185206420) (lf 123156980039726) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571270) (lf 1022401787203895308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 7674512145478718750734) (lf 2056419) (lf 2056419))) (node (node (lf 6509830169) (lf 131950455947318) (lf 8191345257408394657840) (lf 6509830169)) (node (lf 5033730115) (lf 8486529193584326639668) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701911) (lf 1022435872735952918) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114718399) (lf 8117540248023215046670) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598057) (lf 3195197) (lf 8191102048734865047574) (lf 598057)) (node (lf 11611234467) (lf 119855828107354) (lf 11611234467) (lf 11611234467)) (node (lf 59929625468941) (lf 117661435084876) (lf 59929625468941) (lf 59929625468941)) (node (lf 1108012517094375590) (lf 1022435875017654328) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805715087) (lf 3285391) (lf 6493992592248802672672) (lf 10805715087)) (node (lf 62125695672361) (lf 119858310889516) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079633) (lf 8855446079352376918102) (lf 16175079633) (lf 16175079633)) (node (lf 15906480301) (lf 8191048000041778364428) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139161) (lf 1035923580733145134) (lf 990882084149493796) (lf 14564139161)) (node (lf 66524279136281) (lf 8855464071760653877294) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509769) (lf 1022398488803180558) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443547829) (lf 8191029986742780477454) (lf 16443547829) (lf 16443547829))) (node (node (lf 8338730055520019054755) (lf 1035930177937129530) (lf 118760007204924) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1035940071326974006) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1130517866014703642) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 104463537242132) (lf 548883)) (node (lf 8412526037914533249156) (lf 1135019265344110668) (lf 999920076306759772) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 1144034160575987766) (lf 15503909063) (lf 15503909063)) (node (lf 123710025179297) (lf 1022438072430329888) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1812045835) (lf 3162443) (lf 999881586957058070) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1144039658604183652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 9372081008709192351820) (lf 130306960629901) (lf 130306960629901)) (node (lf 893003) (lf 124808529952848) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 3473789) (lf 7305739403486046912544) (lf 14161191059)) (node (lf 3959857203) (lf 9298167914032467279916) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 9371981937213971415130) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 6789194529629104635916) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094669) (lf 963869285229969460) (lf 972881984257458214) (lf 10403094669)) (node (lf 1126004372998078618) (lf 8264979113515059462196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610379350171) (lf 1022408384810631188) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024123) (lf 738668408241160206) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597603) (lf 3326245) (lf 6789095455934860443670) (lf 1597603)) (node (lf 1035923583015338118) (lf 16107044871) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 125356808634426) (lf 14027399365) (lf 14027399365)) (node (lf 827491) (lf 1022418281623388198) (lf 827491) (lf 827491))) (node (node (lf 9887797105876965343236) (lf 3342681) (lf 8191345243114743496726) (lf 9887797105876965343236)) (node (lf 26941189316623) (lf 9297942734051098345516) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966939847) (lf 125359358771296) (lf 14966939847) (lf 14966939847)) (node (lf 1958091) (lf 1130524466708447312) (lf 1958091) (lf 1958091))) (node (node (lf 3691192343) (lf 837764092583575559) (lf 999903581619077152) (lf 3691192343)) (node (lf 33538661720085) (lf 981880382318624814) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 1080990362460094566) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 7674728317161321299980) (lf 811059) (lf 811059))) (node (node (lf 2214780943) (lf 1144013269854748679) (lf 936853187909517360) (lf 2214780943)) (node (lf 12819308705) (lf 8043744285419708792884) (lf 12819308705) (lf 12819308705)) (node (lf 15101305051) (lf 1130491477466808342) (lf 15101305051) (lf 15101305051)) (node (lf 16980549853) (lf 104463134588942) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1237127) (lf 3424567) (lf 7674566193072293806102) (lf 1237127)) (node (lf 12416524453) (lf 1035945570965700694) (lf 12416524453) (lf 12416524453)) (node (lf 1794251) (lf 9298140900131284402234) (lf 1794251) (lf 1794251)) (node (lf 1062975421309026468) (lf 1022435874480783408) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 3424615) (lf 855785094605373466) (lf 1187857)) (node (lf 131403384938639) (lf 102266124582956) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 138554572243056) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389501005) (lf 5682272791614206427148) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825475609) (lf 94566053412871) (lf 7969786163542802956324) (lf 3825475609)) (node (lf 1098977826827436180) (lf 11677925422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 1022413881831981068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 5682272792713718054926) (lf 1859763) (lf 1859763))) (node (node (lf 15100813465) (lf 138547391594550) (lf 990893079265771576) (lf 15100813465)) (node (lf 14161584323) (lf 1035926878395613236) (lf 14161584323) (lf 14161584323)) (node (lf 6376087639) (lf 1022405086678351898) (lf 6376087639) (lf 6376087639)) (node (lf 2089213) (lf 6789077440436839301140) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1253511) (lf 3326269) (lf 7674638250666331865110) (lf 1253511)) (node (lf 12550791339) (lf 1035951066443415559) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 126457528238156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6913040457) (lf 12751495228) (lf 6913040457) (lf 6913040457))) (node (node (lf 11879456909) (lf 3482023) (lf 7969732118148251156512) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 131952938975276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579145) (lf 9298185951520720978006) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 855771899526119436) (lf 8523751535) (lf 8523751535))) (node (node (lf 6107127819) (lf 95666572296238) (lf 990896382632755236) (lf 6107127819)) (node (lf 11511308765289750265880) (lf 8855473078959908634670) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311374549144) (lf 1022407284896333838) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147495) (lf 855768601125404686) (lf 8121147495) (lf 8121147495))) (node (node (lf 29140078370853) (lf 102263642062906) (lf 999907975236206652) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 14630469686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690018385) (lf 1022407286104293408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227913) (lf 855774099086278676) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 999880487445430292) (lf 1204357)) (node (lf 30239724216359) (lf 14630821978) (lf 8191345268403510935620) (lf 30239724216359)) (node (lf 5436416071) (lf 1144039658134208566) (lf 5436416071) (lf 5436416071)) (node (lf 123709890961617) (lf 1022408385884373028) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403029131) (lf 3211601) (lf 990896381693231126) (lf 10403029131)) (node (lf 95119232770189) (lf 126452897874022) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 126458199326806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 1022425980218163268) (lf 909355) (lf 909355))) (node (node (lf 12013756563) (lf 3383707) (lf 8191183119025716002848) (lf 12013756563)) (node (lf 3691405331) (lf 8855473077860397006892) (lf 3691405331) (lf 3691405331)) (node (lf 52232775721031) (lf 9372081016405773746266) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177937) (lf 7674638245168773726220) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832378005) (lf 1008905279020367879) (lf 8191291208715307974694) (lf 14832378005)) (node (lf 33539064504365) (lf 8043699249423435006004) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 124804502355988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072827) (lf 8191102044336818536462) (lf 2072827) (lf 2072827)))) (node (node (node (lf 303109) (lf 3326247) (lf 7305604289999667413014) (lf 303109)) (node (lf 3825541159) (lf 983047) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 1876195) (lf 1022425978204897318) (lf 1876195) (lf 1876195))) (node (node (lf 13758472331) (lf 3473755) (lf 855771900465643546) (lf 13758472331)) (node (lf 11142328842320922066958) (lf 7527082324569524437036) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040648847) (lf 138553498501216) (lf 16040648847) (lf 16040648847)) (node (lf 2056395) (lf 1130524467245318232) (lf 2056395) (lf 2056395))) (node (node (lf 83573018345606) (lf 11543830572) (lf 8191246169420499304480) (lf 83573018345606)) (node (lf 93091568025196665124454420) (lf 1144009971319881774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 9372081023002843512934) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 8191291194421656813580) (lf 2056437) (lf 2056437))) (node (node (lf 6375563287) (lf 117656670355510) (lf 7674737344151785357360) (lf 6375563287)) (node (lf 1564833) (lf 9371909858729212428340) (lf 1564833) (lf 1564833)) (node (lf 15101305037) (lf 82470016352278) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529118) (lf 891817189354029070) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204807) (lf 3309881) (lf 6789140491931134230550) (lf 204807)) (node (lf 3154485291) (lf 117655797940229) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 8855464078357723643962) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 1130525564072607792) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957263) (lf 3228009) (lf 999883785980313626) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 8855274919476792344620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078722576) (lf 139654889193596) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980517101) (lf 6789077436038792790028) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805780631) (lf 810743599364210734) (lf 7231952429390097743908) (lf 10805780631)) (node (lf 11437512781245968695334) (lf 963865985822670894) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332287348761) (lf 124807321583628) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389599349) (lf 6789077437138304417806) (lf 8389599349) (lf 8389599349))) (node (node (lf 1335331) (lf 12483338298) (lf 999903583229689912) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 1022413882771505178) (lf 15101321435) (lf 15101321435)) (node (lf 2072801) (lf 7969687075554907602964) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1253509) (lf 3178821) (lf 828744798835245078) (lf 1253509)) (node (lf 6862972516324592599178) (lf 123154228772960) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 139651667968076) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121016393) (lf 108858295500860) (lf 8121016393) (lf 8121016393))) (node (node (lf 14027202705) (lf 3473779) (lf 8191102054232423186464) (lf 14027202705)) (node (lf 132503030849709) (lf 8043744281021662281772) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 1080981566367072342) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523735087) (lf 8117288045344570212364) (lf 8523735087) (lf 8523735087))) (node (node (lf 10404369013426299748362) (lf 1144009971790233646) (lf 8191345250811324891172) (lf 10404369013426299748362)) (node (lf 101716906541208) (lf 1135002771931463726) (lf 101716906541208) (lf 101716906541208)) (node (lf 52233044189267) (lf 78071969841166) (lf 52233044189267) (lf 52233044189267)) (node (lf 8523800663) (lf 8117261024846317568014) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414891845003001860) (lf 13690830853) (lf 990910671452045372) (lf 88255274414891845003001860)) (node (lf 56630687883331) (lf 16107044918) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332555800609) (lf 1022418281220735008) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 8191093040436098662420) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p40144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ac9b648fb922623ec39d49a793de0e844d347f98ff201c2944c8af101b24344064c878b5e321a400c80125120bea56ec3a115b94e4e56683a115c54e46213856ca71f01c405a938da6e61fd2458c8b112064e2e41481d2a70f16b49c353898b5e16b450553878b5e31ca9c2ccb3197e16ac63e538382c604fa9c0c85b10954dfe1b0937d92464dee4848856a6f3242447ec8fd0e754dde48188b0a6eb227c9b9c90d10014dc61ad92b8a6df05b49b6c0fb01214dae1d183a112614da607e80908ff31fe409388ef10214ad62b68a9980e24ad44594831920620c254bca97153202429b3c0f301214d960b78090a6c70c3c1868090a6c30bfc9afc70505c14d763d1870d08ae1f4c3a5859ea6b74cf42d286c50a2e1454139935984de00e29abc329064e4bc29aac79b063605e4930858d10d721ac43d88c2a4df1e7446748b98c1249bc45c53398f0e4ce2455c90911554d4e07f8090a6a321ec435534f85fa0b72966c2fd05c1236647b88d8923b1e7496647c1923a21843cc87c10e660e129a6d275121d4d2e2219346a693140c2e4858aa68f1e740bc85cd0b1d4d1697686c4a687062498f53418312490a99fc77d0df61efa99ec6bb0eaa169299dc4570d894ce609d8366a66f22ec97753358e221b12999c4e7098d4cc62268498a65f088c15f532d8f4a48cc1cd9235064e0ca497a481d92162072995d2b500e148ce3d286c304f609f491953299052216e481885a90bf231c42f53278a0614aa98bc6f7262d4c9637b87be91d723ac35353238dc6115c98553218e0a0b72979c7a50eb20c9c19492f30b4d24463d285a10eb20e723f6c7ed12214b8e3cd84430dae4b8a3f8c7f1121e1eba98fc7a504ee0eb41cc531d84ee1b1298bc79b11764c5c9775309a61222aa1cac7a504ee0ecc38783950e9a1f4a98cc6ef26314c6e1389319818e0aba98bc8b90f7e1fc4394890f0f594c5648f88b8a5df1e6c2c7858d0d3a4bba935c7a5031a117493593128f8b1e643e253138f4a09f40c6839aa6231c0c94c48cf8f021f0a45dc797123a24843f887ed121e22ec98847ef8fde233a95bc071256e0de2988c58f0b1a1a5c39687ac8aeb04640a245718dee49f22abc571011a15d22a8c5570e961542987c6ff261b1e643c087c0a6171c0c36253099212248a983c45908aa00e2982c7990f5a4b4c981c7990efa1bec3e046638c72198a980c6410e12105c3c68670a5ff113497352fd849e195297dc6410c8a08c2474c8e90f7d239e353890f123e239a460c7ef11814be63d287baa5ef244c45d52f588ba4bce22d8038a5e3114c2278038a4db49b445d43dd815a0f74090803891af235c49152ef8e621efa976c6430c8a00e2975c917113723dc44d52e9849a091c8ae48f1a46e23c2973c6ef25314b96221879925c724843f688bb123a1fc448785af0f5a1cb42c552e18dee4b7e3cc87c0a5bb1b9c36252db8c7e1dac3728654a5b307ac11b52d784ee0b8296ac63f0dd24a62969d2c51239235e48488d6a583097c17482b88f8f1f1c96082b8a5a30c2c15552cf818e0ac2966c31b07094b2e132831b07194b2635986a925911efe3cc87bea5931dac32a52c791724b1648f890e908b23dc42252c38f32099415f87c72583211447b8924a57f08bc3858232a57b044409952bb80b208bc3858012a5730ddc03892b790ba4ad647787f886b3011c12781e3042d0d3e1a7874506b14ace406890d104d4ac628785a0822b045c08a875aa55f0c841ca52ad8e9a1d642a752ab8a6214e43ad52a98496093488052a7808a059c04852a583c60852951c05904da09bc11852a1884644ba94fc251049e0aaa167c2cf072207a413f529d885a10a489c44b7896e4a6c20c84ab07a6126294dc4310866126294cc7a504e21b1294bc709252b1134362529380860a9c24780c88a8f01642a3529180b2094c048528f84920dca946c59d0d894a2e22886c4a513243442452878112021c03a8547846600dc20c45438a8e150c3ad52858c821e843c4875aa50706441ab5281833a0d5a417c90d105d004e127805903c608ca000c013000e000403884010fe6222e485888a89eb13d4048527f8f2e218443487f10fde243c460858d0b1e1cb434b87b4a4fb1e643c087c6a4f723f44848864a4af1e8c2ef9256a4f302142b952778e22133293ac91f10c149ce3cc831b0f020e3492987c0a4e3497c302526f923e2322936c7ed124149ae3ac85a6a46348c42d352438f4a490a934c6ed055d492e31b87690daa492a933c32106ad194e31f8652a4cb1e8c22885a4a47b1e8c91e52638f3e1bac22887bb0e861692930c1790719497e91b88c8a4bb04ec0e2525b87de00e292cc7a30a1e179492bc4570b3d49563d1850f0bca115c2d3524f8ece1b641d287aea4931e6492a48638f32493c3f8890f2492218c3f6892124ab1f0c3e287290d261eba924c3870e5e4922929c92124a3244c431524f8f32218448e83870e661f0a926c3170709492e0fc864ea4930e2434c87aea48f1e941ca52458f3222e445d87f10fda243c49087ad0d261efa921c271073149060bc82650b1a1ce41c6523f8f321f0c49087ed1176110c36d923b0e6a162a91ec4570a1e169a91dc7990dfe097c3e088e98d4e248448988e8a4731e6c0bc8388a46f247c48e52358b4a1d641cd52338b4a48c628a85170071) (q (ReplayFast.packedGroup 6 0x196a935d26b25e60e5aa1dc0850af550e61d7941ea86f1b9c1fb543588a25052a19c189285950c637687baa85f09c4923542d88a216ec2d2542b86421d6aa14c8c1124e1f0aa13c7750ebe504aa12c9210fda1eb2a11c6d10eca1eb2a10c6eb0b861eeaa0fc271255d507610282aaa5cb1144972541b882e130aa0cc3d707e5505e1d693d6a82b1bbc063849ea82749142c586970d3a1eb496987bea82348dc2c5869d0f7d503e1fe8528a81b0ff4334540b8cd219bc354870b27ff4bf49ff822ea8134b4c3d754078e1619a2a02c1e70425500e0c4932ca80306242d253ff83c619529fec31727f70e849fcc7af269a0e1a9fbc9190f594fd697b858aa7e70f949f8c88900e14fbe05384c6a7db1b9c1f886528e77230439d53d18dca4f429f5c0a501a94fa608c93e782c204fa9f2c16f0af54f8e138839aa7c30b84171827504654f7e42787f4a7b34f642c753dd8fea213c17c53db84220d429ecd2c70f694f5e13b9246a7ab16ec24c53d3827a205c3f553d18ed6194a9e7c4e5089a130a471c5ab0886238a9e6c5ab26914f2e18b838ca79316c49e3c6d70f594b3e22b92cea7631d7c9cdc6d70b5e4d6c96387aca6db1fbc302535b8a0616bc9a4c4430b154b962da859ea59f16dc2cf52c586120c1c04852c3823204fa960c7f5109e0bea930c6d70b624c12926c5510a9e144c09f52358bba48c6287859e923f09941c6490d8c7e194c32b873f0ede0954362829b0425131635b84c492170f4c20c490981521faa483c03b26d9240e3d1935a8f8f1e643e347e584c21f92053c055014d240631f93b091ff1e8c91848f98d964b9247bc6ff258512de02d84b691eb1e9491a48ef8f3a4982476c79d249923ae371939a82d709640b548e58f324b12471c79b2691238637c92c091bf1bbc96748cf8f32233a1c4c79d071107f601f81fc83ff00fc0ff41fb807e07ea1f3c04107cd0f9602083e487d301041f440b9807602e205ac03b016902de01d80b6817700ec05d413d809e04f2094c03d0251089e028822684530144114422580a20892095c03d02550fae02083ea824f00f4093440380a6100a202c0530809100602984008813014c204440780a6101a3e1c7990f851fee48f87fa87a3247c1e8401b91de006a442c8ef110920ce4778832900b23bc40248d191de2382426c8ef1099228e47788a2912323bc44847e992061fa2447c90311bd220e4818882901f240c407487b9206223a421c87b1085208e43d8822915b2344456489d91a22272410c8d11041231e47b88ea916f23dc47a48799212241a429c90910a5143643c850c911321e444448a790f22392452c879116d225e43c88a4912b21e444a4881918e238a43ac8c710e9213e463884e907b231c41e4835918e20d23f3c90d0fcd21f6486888090df2434437444b9216112a054c90b015120e648588388e77240439d47fd91fe1cea3fdc8f90e751a9e47686a68a1b229c286444b912e112a1e8c87d07a101c63fe80708feb1fec03847f38fea01c23f5c7f300e1006e3f5801a8fd31fa400d47e78fce006a9d6c1f10c9d0e163ce8384871b1e741c643878f3a0e1a1c5c79d07151eb63cb87ac8f6b1e5c3da47b38f2e1eca2c7c79b0b1d164e3cd85928b171e6c2c5458d8f3616322c8c79b0b21193e31b864ea757190c9d6538380ae4e0a4f7c64113dd4d8627393aaa6371bbc98d535d84da4d8299ec5e926b94b6602c92d8a577093c95d52bf80b24afa97ec63f25f94af602292bc8aeb015c2ba52b18f464ac2957c7a5255d4a9612792a4859f02ac167529381f24a4a117c059045d08c602c823084670164119423780b208da20cc05b08311f4e3d087d2846b016411a4215808e08522d1c7a30b4516863d185a0873b1e941ce45a78f46169a2cfc7a30b3d16963d185a4a4c716e493141ef8c8a07ba1efc64307bd19c632086708283015c0a0414580ae05120a1c0570285035602a80d48193010c0644133808a04ca09fc057027d195631f86548cb318fc32c466f8c8219ba336c6410cd919ae320866a8cd319043344213808e084a10dc0470435085e02382168433011c10c43f580920fd21f9c04907e50fe602483f887ef01241fb43fb80920fea1cbc7a5072d0e663d2839887371e941cd524f8f2e493a32bc63f0cad196e31f865a8f771e7c3dd4029808e00a297dc7a3267948e602c92fa8fcb0e8c0bc927f247102a63f2801a814f035405380a90d894f1620c864307b61d6a9e1c6bd04fa09ec3ad93c18a22144c01c53bf8d7a1aec05792eca77b460c8d1835b20e54eee0d781a9013e03229dcc05500b20b7a9dbc6d503f20a429dac5d30bb2342a9d9c05b0aa14ec632286bd042e0ab29d7c6ff0df62dea9d6c43508720f7a9d5c70327531134264402980f200a410b50c19f16414c0de90c0a74f431c82d81bd1f251fc63cb87f0a74b1d9413293a38dfe1f063cb87c0a7431d9436887af8f2e1eba42bc13b1212215c1b0484191ee21023d8c7970f614936132924ca58b140c2ea858c8f831ebc96287c090c317543df47f18fe221829cfc32b0eb54e763ce826507094e6e18582b2a73301140239266a72f211443348fd9212140447e539588564e3293dd27b0e754e369c68070a6db01c49c680ba93df1c0433548d391ee234a3fbc9030fee01c2489c1610121205e485881682d7) (ReplayFast.packedGroup 6 0x1f4a17bc7f5109e0bda416d51d1059559e1f28889101155960458578aac703fc27f5561891a13faaafd555024d55762dd9434a7531c349d4555b8d521adc24f555995f2157457655578dde52d2aaac8891029554e0b68578aaa319cc67d554f88461fdaaa6c6af0d860aaaaa5c37b0791552637695478eda1eeaaa2c47d091e1b12aa1c15d022204faaa0c245007e013c0a6932aaa7f113424f55278c5613faa8ec839044d546e076950ca54310bc899951d08364a842168429226244b41e983f32a72546ca93411f823e1d6aa9ec105024d546e21791330a6e14fca8d9136aa77079c10b553989ca15caa9ac06900de106ca9a55318252003c05a401180da01a400880152a6154de315857aaa6b0fdc1f9864708be07f44188803017554ce4188803016954c605a94df024d54be24283f2aa5b041c093552b87a60fcaa94c06900de0adc04a822701724dcc41d551daa3a10bc8995527895e3e222a2c5452a4b04740a25523901a049aa8ed51d085a44c2a90c83510255476315951d0aad547e1ad81e1045154760b19051085a44c49508537095e44dc0e18f88aa37070c8285519a5be545e9298384aa2b09c49f18321064e0abc158951384aa085aa88d30729cd543e2d685cb2921005e99580711032225409e80170801543604e80c8aa1711342df9414aa1332e42d68cacaa0f143c2a954278baa509a294c7790aba17242945505a40247e42fd9126aa071a4c96f55018e660e12a7fc0dd01b6442a7fcc0e901be3e0a26ec03d008200fc7fc44d989b201a426e54fd9d56198472154fb8a0632d2a7cd10f2396180c8e354f78e9a1d642a9490b8862242aa7ac1e103f553ce15082148f6f1edc3b583f7093152763e2925f0c111ee63dc85b70b7a52743f154f187fa14baa77c221121153b63a2839aa9d7057c0a147b98f7232baa74c2e701620abaa73c7090d8953960de8f88a9c7214c19d549d8fae17a4a4e54e18ebe1ec2a6fc8051021537613b839ca9b70f6c28c54d7a656535aa6cc7750f85535e4598568a9ab3284a69c55d19a94f0e9e19246a6eb039427093750171534608c8140a99f1cc434e858aa9970c541b0534b924e24643e287c30d261ca43d64b0382760d823f2c775290d1ee63f28b030f72183c9a554c5918623049a8892729894d2e2d485c3299630ec63c934b1975350e4678bfe8f8f1bfc3e347b9a99616a45ff8d430f7233642e188cf12464deca678739146a28e463c8cd50886163c0b9931f16aa48fc57b93e324861d5c1908329064e0efc1dc8baf260e0dac94c8361098206f40d88f84a99f162c2218c78a997230449394cb17fd5336384878d082e19a2a65c8cf19b1532618a9378960715f458154c79242494447754c58f8a1f0c34f87330719530e1d088eca9831bfc3e247e58afa1f5c3f254bf8eee4de2a5ec26511dd52ee13288c326a223baa5cc1b1264d52de13682aea96b09b436254b382f20e2aa58c6d10db22c6aa57c70f07661f4aa56c13b194152ae19093c3255d2c0e5818cd6a94f49b42c754a384464ce2a4dd3070d892c0e5818caea7b71dbc9ed54878f5a4b4c3e1545f808e01141a75459a7860e6a581cbff16061e043de87c325c631e42df87e2a8a71e343ad541b89ca11349fcc70928352c963b78652960733645ff945f16061f6c2d4946328e232ec61d8179290e4fe41d08bae96072ffc3f283af28a6526c3ed85a928e62c943af870d0fa61d34923839704e205cc58194590b19514e3f283af28a5517e2d48bff2946529ca4d879728e25164a2f8c3aa94f528c3f28bff0f16529aa54c09d0071529e3ed85a9294e1712a20c70f2881529e3ed8cbb28a251c41de94a70f5a243c93a9315291230eaa53c6c70da21b64a438c5f15be529606382110565528e3f287db075e0c8495783970d721f4c39e87730f16528a581c8bd118222ac48c8b0328d31b643d64b2599fe2c5609d90a096072c0c58a94691649528e0b985a928e2516466a81990b1a32ec1a988bd19420da443c94a18aba1e5269bc7850ef634da3f2c60f0fc9527e37f8b76a90b0eb4a424d438f021dec6a1549d8bc61f92a31c31b28c5526e3c3877b19fd49169229336a9330c841cd5497842219523f2c7e50fc5525692183bd2635524e1908396a92322ec3e1548f8d4a163aa46c13b0aba14aaa45c27d0731522618d8179071a1a949a354878d2e1a6418d8179071a21ac9a3548584ee4aba3f2c5a90b8a1f9466b5483827642723f2c7d10fca32baa3bc26107462472a2ec8790f291f965ff947728ba1f945aa948115ed517e0bc831b28bd520606386ef28ff09b417e82aea8fb06c484e547b8d2a1eb2a3cc871101e04a2a3bc5eb0aae335465d8c3b17fe51cc65094758276157484e5473828a15d408d8396a8e31d7c66a546f8ff6243aa36c31b267151ae047808b0af551a609d855d264d519e0ec8090a8cb1d7c9e45463862a2e62a30c13b264d517e9aa858d0d461ceaa2ec26526aa17aca2c545b8d860abaa2cc5031941515e09d8787264d515693f8386a68b058c0a1418d84a608d20c5c18d03160e449a252c7a58e163a913c523244d514e3c594518e1a1f4aa27c08509fd51361908352a897115c2cf5449877a1f4aa22c62b288a511e85a81b71fa15116318862b2291510e0af813ea8830ec43e9543f901a1fcaa1ec2110dd2))) (q (ReplayFast.packedGroup 6 0x1bb43a087bb1bb606840d18e031b26041c71d8dff2c730cc40a981289c770ee47034ddb9c76201c43a80291aa20f146ed4e3b900e21d437686bd01620abc1e18ddb8dda1af415782b12caa0cb43a0875700521eec14087a706a6067c439c3ab1c0500a631f86ed0e821eec2e1864307f21af4b3086410c8a0a040148ddb05620954b2a963903320d1c09788731bca39f46ae8e63008210a4070965902ae093440187f700a2012c71d93bf058e08c2439c6ed0d7a376c15880292caa1e9c3a087bb2c7206641968281077a0eac43988051abe59646f356398eae1d041e183529ccb190473296269cf319cc6484e658d0219d46664ddb8dda1d0401487bb0f4e066c0d182a11bb658e25e9c63f0c822f3c5e9867917a1376e320864505020f0c17e8307077a08c4b228e652c9a597473c8e272c96376ab2ece3b1bba592e083965e9cf353d44188871075639e2b1cc3bd1b4158de19b94f4805318fc37687410f76170c32183f90b821af4b3082810f4e0abc155819b017a068cb33802899ff05640a88daa805300a467f96312c72051c0ac814b02a236ac6c8857b0aae57a421d853b2c6d58e6b1c964b1b36368c6cb8d991a4a10a402880e7065a1fdc43883aaac9758e4b2e807904ae4bb47248e671c6e040cb25565d8c7e191410b832d2cd2597408381051b6559a602b92ed02065972b33c6bd0c82191494fd29f046533feb1c86410c8a39347318de51b3e39f412580e704ae34940a8810708520cb40948811265601441198e3a805358e43ab863f0c8a1d041b4815706a6085c0148359011e022c11c92ed0af6040c67f8e4d1b3e39f471d964b81ce10a402887f8aaa320440934cff82ae0da4b1c96670662592c67f8d9900a210bc07392c10e265542b33c3ab10e2216c407837902521e4c6d5566581da598e04e80d4acc3011c02182b0acbf0544b26965da8f20eaab2dd32b0f2621741bc565981c2595e04b80b4acab18fc3229512aca705a42bd565181d603746c355518f26589a67fce6f1d120cc46d54cf58c7e190467f955119e9588631f86410f2658825edcbdb17ad593e19b8baaac9b59346cf832f1b29593619883351c4d592e71d83311b2d59263129560ac8f3a143018e88ac8b091c1208e1eac8710b42148ea0ac7f58fc3f9564181c203a46b25531901a54c2b1fc80d025558f624983f8ac77586c6515639807a01046d156378d661aec2615635868e3492b19c051009a35e2b06c7152c1958c612582411c69583e21a960eac5f58bc7098e1b0bee383ab17d62f1d6217e475c562f8c0617ec760562d9b56180c6d3562b82de10d42bd56299b4a148c6c856278c7e190466a9625998e19cc667562398f631dc33a8c74ac432f5c5e98bdb8ce62f6aaffcbd10cea2f52692c63f0c8a57fa691ce710f263af2690cd231a421a046924d238cea19e4691561f8c9a382ab0ec0e72581586e31f8641193e19d464e56198e921d542aa84ab0aa55816b0b8e172c0a384ab0bd6170c06180475e56179d6a17fc75856158b92584e281858cac2318fc32183f6920301f404380f901fe2402b07c6410c8614dc20c560d856e0bdab05c4852c1310dc1fa560786b636d2b02c5fd1c1d57ee02295faac0701c444483ea94f710dc07c848909fd29de711864d1ccd29d631f864114ea29dc3398a7aaac303e4ab053dfa7be0bcab00c35905b957fe12b8216abfb37fc6fb83351b253abe7578ec10a46374aafdc113013e4bb2afcc76b0f7557de0c38183007157d637b877525bd56463b79590abe717542e58c44abe3310c2e78c4e95332a642b355ef8d521ac417055ed912222caaf5c3592bb21ba432955e982c6579e29f95e5886a15da547c7930c9a2a3aaf1c3d307ed578622b84c8abbf209c4068128abbb04740a255db84a608ca95ec15d257957660f182128a53140c29455d7864e09ec92355d58d721ac439355d38dce0fbc32d55d18dde0ac2797cf2f22e20a1c8da55cf8e4a0f22ae6c1890b764cb2ae5c0ef27d54bce3ac92f2ab931b0c13d827d11fd571e2818592a8bb517449155c5889a139c9fc55c388a2167aae0c78d295556fe0198216a8271dfc28185ad28254dfe18a937eab7b1d642ca859b24660e72addc5e70fa556e60b08142ab6f021409f52f38b4e117497955b58a1e153aad9c4170f1a153a430c77f10c156c62cd932ca7171fdc9c555af8dd20aba972c5dd25c956b607182f3016a4dcc42455ab8f1a19a2ad4c3e108e1569e1308384ab4b078c11755a389ca4cc2ad0c74d06a1567e10886e90555567691b92deab370c940978352ab330acc157820504e600e2acbc76707421ebaacac8f10f7d4eb61f093acab27143ca1655918dd2525aa55c7a52955563e5788aef0b5a2beaa9cd53907e5563619a81faa52f4a5c20c558b8282047608e811b0eb5562622687112aad561e13a822d0e160b72112c2250fd5561608281288947128c357849aab07125c24186c4ab030c9c13d839aaaff04a41b9957d90be204aabdc41d079a049caaa83e4aaf3198411355778dd21952abac16104a60dfaab9c661044e101c44a883ea52b0fdc1f986e72529089641c8225056a0352ab8c03b01ca1faaab7c6b10d86127aab6c06f00d6019c458c8b10acd55ae1a38132aad31dbc32d44cb824a0cd41aa8baa898b1314265551d80a6013c855484f8e0e) (q (ReplayFast.packedGroup 6 0x10bc31196eb02061fe4029804d2d7646b29c8d391235a035cb7781db236210bc31190070206009c00f9685012205840af91a322061e4c07480db0ad246bc7d0851f096646d2b42c1db236210bc311900702065a148d780e901ca440c78c81a1236617f40938815114a5b0c2b65685811a4e448d681db236210bc3119007020600cc21b91ab079a5a1444596bd2daf5b4420256bdadae5bba9c8c623200e040c09380d72dde076c8d8842f0c46009c00f8815114a4e448d58431012205840af91a322061e4cb73856ca7235bbc08c90d103b646c421790072722440cb6e96bca72320544528811110a228cb77938d236a035c0ed91b1085e188c0af96af086646bc07285f71e324e44b7983eb0d021362b77c1db236210bc31190072dd6040c839804f0ff25bbc2908523236a4e348d656ef824e2054452842f0ad2159c3c981d12daa468ab72d1a30f2615a2b69c89500e15b4632e86612da55ae622f80b6ad2f191c326821722a54e3625584bd235e037c7d041db83b6440c9c691ad086a5ae483981632d5e5a5cb6856b9adca46b2b4bc0ed220612f48da81b920e65a4e08c81a4a71b076c881938d235e10ecb49907302c65abc07996d0ad27076c881938d235e519e0dc96cf2d7246d29c6c623200e00f4b7581db220603a4aa788290846014c9c69073006606c40dc90d1236a46a40c181d30bde1f442f683b90a36533400b823327794e360ed910301d2188c0e981630bf646d429d814283b7188c8038027003e05b472791af03b641cc027938d235a519c081843923565bdc21696eb02061fe2b43c0972d954e360ed907302da009c00f8435012203bc7d0938d038646d29c6c43502da14dc30b857283b705b4013801f271a46b421a853f0122076c2b9538d8232434472791af02da188c803803d2dd6009c00f8035271a46ac21c969701223c6406b80972a9e200c05b845f07e54e36029811921a210b401e96eb2d0e3c6404b80e5271a5b2ab43c11921a25bccb434623a00e051c0368151029205540a9910320e646c48d1811921a25a4c78c80970c4646acaf391ad079a559c8d78e4f88765bba311c0351c9a393c21c8623023a0fdc3b7837eaacf11a4ab396caad27401c0aa91b102a2440c0368147004e00ccb4b8435087210ec8d691ab235e0f34b799693079a5a6c20191830cba08cab79c4672de5188e2a085768567188c0b6857a85530aa435882b2adef55ec07296f588ce3c64b79c1a123655bc602987f8adbb03a40a896eb02061fe4029804d036a5b748d656ef82da03f4b5756bd81b65af2b75d6eb049a468ab76c1bd1f41548e0d890d08ad315a4a9188ae904b20940e955df8c06577c0e956eb877246a2b74c16f06fd5b9e30185f9235e12ac8da56e5adca12f4b6856e5837246d2b71c3cd08015b860d182aeadbf06f4b6ed1b5097a3e82b6dc027003e10dc9b456d991161014b6bc51b02855b561e29102ada708cc8c156d19f425b3e0db81b320e6046486856cd87a610c41f956c9833e5b248d956cb81ca11a405b56c38f265b0ab64c19d03223c6486880e508d65b1e04b80b6ad8b1e2c2f59450ad870f148d156c1883e1002b5fc3bf23515af68d796bb895e3e82b5cc4b31f415ade41381d2ad6b0f342938400ad6704440a056b1887618b42bc554f80a6553ab57c01f004e02421a4c01d004a02421a0c34906821d6ab56c41f09b554c69b99530ad57054c198928f2afb55f409556a987aa0fd29f9c053079a4fcab53c06f050e00440fe88311066200c40880b5001e049a1a5c341042d0d0e099834306961d6ab52c7090cd55a8e1e983f30a7a13942ab40a382a254b2050c0a101461b12b50c43b02c614ec2b9569f807a074c4138829101a1fdc0048126abb3093caec569d810e023c064803107e51fe601e87f8ad370f343308402ad33058ca685697808603d4048550d891e5432b4ac4a9096a1b12a93c43b2a4d5a4e1f2887d11195a46262844d0986556cb47c7112cc55a363af87aea95f17aca57538787ae0fe29c2d387270a32a42d88c70a70f4e1c9c2568b897212fc362568985860b343625687820e55eab42c80b024d5a0e07c847d0146032214cc107066a04a205cc28701710a3e147869905315a063fa885f06e559fe02884230cc21fd441e8228acfb022c04783f7006a04cab3dc03700660fdc0468132acf3041c944c155024e4a242b3567782324e0a93cc08924f159d622b85a4ace708ec0f081feace3095c32a400591224cac0028400acdf1db43b58216acdb365c3308da4acd735943018d669d333a643018e96acd30294976565f9be2180c6f64ddb8d7a376ab2ec6031cdd5936b268e231cc60cdc6cd4e3b81b6361a6edc2b12caa0aba67ac7151c1d21ce6c981551c2500a637687410f761d243aa86bd0c7e190c14085c30b820fe401488731bb6382c71d81990346375c15882af1aa2595404b964b068e02d47078dff01b21c94ab18d75087610cc2598e131c1a386c2a787930a3e33d271dc0291bb6380c6c98e3b065a0cdc1988df71a4a37fab13ce652c4e3314b2cc6791985592e23480e5017538ee6ed80290e821d5c3ee8e6517a638ec1a94ddb8dda1d043dd86bd03420f1c157487380521bb43a087bb0d7a0a043d3880710ea376cb2582b1055e59541e3832d10e5592e0cd81a11bad376e401880f0052) (ReplayFast.packedGroup 6 0x2ea2b8ad70d197e1b2c65d830b0dae4c6c639570dae265c3465b57138d921b44b88ccbb0fba32fab87d26d0f7d5c36363876b0f761f7465d86cd0b8631cab85c7dd19755c263ec8cc0ae0f1a4c34c9518a6cb09649b257058e1619b2b81c3f500620322b7ec25504255bee2a08140adf30fcc78c83f6ad9310ec2bb55ed8e22035240cd5ed0acd005e3c98376800b023c04482a129e600bc064400380a6148c00b80050006206409e56a7809e053c3fb4b2584262c9410a56a384821934a9cc1e103f954d635784c8a11f1c442634883820e055409343e58dc61c9a006c04111061fdc00683e49ec303c49f540118022423c2139095084a424c3158011211e109c84a841b1ec215eaa94c33502553d86008908f084a424c213909502da413c20e970321213b860b6862d0af5370e35486b9055519de426882a80230044211909088f703e4b64406d89125b32008d6fd002240e425584af212e07047b04011802201b47ec40ab815a02ac362416b894a1b12036c41b2dfa37046e1806d085e4252036c11307a6016c024816907e6578cb519539026611ec24385330ede1d6c25683232df21b12008d7051dc210bc84a80112dfa5bec830805b009201b4034806f083654d4827816d2e1220ecb66845f2e0e200c40781270256005419a907f02d64a448399069050e5a9c33b9529044e3d8415a93eaae1301b4034841b26e62034093812b001e0cd405a907f050e05ac8395535ae065bf2008c3d32dfa5bec83080ff20e60a1c0089534ae0f4e442578f60ae0b5bf40c9904f2e0712ac2579701a12e06ec7b056ff864600e2b7dd6fb2dfb10b484956fb87a610bc84a84ab212e106cb5195e30ca2016c0248dc31b8212b425792951ec20794b7e803901565beab7ecdc31b82047cb7dc1c120715be60558038adef1c0c22686e10d894da60af9368a8571e94a1556f586460c9498356f38b86551ab78d3e325325bbe0c2818125d95bb607880a685c7095c15442db85c61ae416d56eb8df20aeab73c6e52bf15b96a1786ed0e8a1eeab6fd2af0eda1ac43dd56dd92521f12b6bc70f076209dc1e382e0adab0efca2856bf8bb65afab68c20703dd50dea1b849e8937126c24f86e72bc5497e992925f0c155b2e28785e70b3d5afe467925d1042249ab4bc30526bd55ce3659596aa7b09cc057552f84ca49ca9c6c7010cd146b60a4953ca3574cac8c1c8b30ad52eee1f996cd07aa130a402c0e92715076e0ed8bbb0a362014839808b028543469b996c697772eec8d596bf23625a5c8d696cb2ae620148398111200e00f40ed808f2dd6040c01a81270ad2204440a8793114a468c2b3825323060144995938d236a17dc2f891af2a5e46ca5ddcbbb100a41ccb5f91b10222401cb4b91ad2d9655cc0ed810304ae5b925ddc80520e65afc8d88111200e076c8a98bbb04a6468c1a78793066a2ec25ddc1db04b62eecb4b91ad100a41cc2a491b5023243440da96d497775afc8d883e12d2e46b40ed808f006a2eeca33873d19461e4c8d1825722a61964b67c64d19392eeeb5f91b1100a41cc088900703b6094c12791a322a60d3c3c9833517755afeb4b96bf23595b2e402907303b6022c0478035085a46bc2178429236246ac29f9538ad93122406456bf900a57a48395697884620148398111200e55cc0ed96972306093c8a98253234604648688299100a41cc08890072dd655cc408881310be20cc405888b03b65a5c8c182532346093c8a98335080e100400c81ff0cea0de2b4bc661080e22344069573100a41cc08890070206049ab42c1b521a1579e24483f2aae720148398111200e046486881db0116021c04796eb005a01b40aa81532362468c12995e704ae460c8d6915303c215dc28d853b236a393c0e08fa09c9f035415a9572900b076c045808f100a146c727814f2d09393e40281db011e146c0458e4f2d0b15dc8d85467ad4a106208fc121023d393e402804f2dd6148c29091ad236a4e3425e84ab1f4246bc215946721a2044c803803d0fee200cb678e4f2205548e2359391812a4e42a33c8050a4246d429191ad097a5bb2402c8052d7e440a9c8c0d9016d3c663738654853f0a7c3624e4f832a46cc0c98f1908d6025405b4805809e076c04396eb029606c48688113200e00f4a3391af01d210b43f5888b03725b3c8da91a91f424fac16a84bd230646b433084068c4710d404841db83b6188c881811120e6044ca91462383b6059431196af02264344088907301de5bb2311c623235e076c019841b100a46c421a8439235a46ac1e6812f033e0674b6491b31e32200c23588832d2e0f9a402c1db022241cc08990d1100a46b40df96de900b076c08890730836188c8d780330a46201444596d1080d20163ff96c88c47076c0b2811120e6009c00f8e4f01fa5b6c8d880912356106c21991ad0a460f34402887f0c452016019888b2dad188e0ed803307d2191c3269153025e085a0edd6eb0206009c00f90070c46076c8d8842f2dde4e44b42815f100a46bc07e809108665bc48d64805adde5a140af939103b646c42178623200e5bac0818027003e1fe40938053009a001c0068811235a3e84402888501de024421891ab2d965bd41f25685a722076c8d8842f0c46401cb7591032d0a46bc301969ead87014c9c556bd90125aee44b84daad0b401c9c881db2362)))) (q (q (ReplayFast.packedGroup 6 0x19d458f5805af621282c01c3b327ad52d637680292969600621c83faafff0124023865aaefb5df432a57fd8f16153abfdc0ef014d5fe615481a3069d448e28b942c9deb3bd4892846922455fde228849eafeb062413b9498afe7226c23854bf8c7252fabf8c7510eaa5bdabf7d2f52fdb1aec3ad51ab885e46aa97ac32325e95fae2db97caafd31c2433457e7adfe1d6abf2c4570b45069e0218045034d5f8e3c38b02afc310b426d42bd80a2013415e57dfab22343abeec05900b619c2bedc6d7088611d2becc1892e855f5e11188e0afab05ccba155b58f1656d2be9c6e90cad5f46020803b08f15f3e3738656af9b05ccbe5c4570bbe168a9cfc035006e4e7a13cc27904ea00e2be4c45d08b65bfc01c820506a15f1e063956f26315f161f78652ae8b1c4422b85df0b4209d4ba257c38b221a941c4533b8e224ceab79c6eb2de55f0638884c2af7f1a849bc57bd90ce5eee42282b9043a19aabdcd5e909895ece2df80c703ae5ecaba4c3232e915ede38387890cd5230e0898132917b1e7445e88c326f24d44351838caf6b10e41f941d783ae04c4bc857b38dde1ae4aad95d12cc2082c27a45e38bc65142ba4c26f2e915ec635786c305615a162269684af5f0f8425157ad84ea08b40f7449b894610c424d575baeb6063abd5c04700860aa2bd4c18f022606babd3c0c5017e0352231c4630e2d5e960dd8fa2af471394a9f57a1806a063abcfc11f031d5e761548197069d4a2e370928aa9931deca64507b8f1a27ba7d4cfa9036e41eabcdc0f701915e661a7835304aa1dbc10a5797a22242e40df904aaf2b08141585053832e0d1c1544f8b9f16070c8294f91a0b2070c7c84f879f0e413c0e1912aae033e4c82d81c322953eeeb8081b9036e3eeab8ecf5f2e395e4e105834eae3b447c82681c31f093d7eb8e908b03763d7abc8c5bf018e06babc7d0bb223e06fc8264f499faa3fcc0e18f48af1b06ec7ae578ba39e06e483d57898cd60874470568589ca1322ae4d1a7037241c2979c2770731496eae492f307353506b4291b49a731dbc92d4d2f9a8234bc33a8d38af0f1a0469d44818902125436254dd87665372bc2d3e7027e04c41a957838d521adc24c578187aa0fe2bbfc1af01ee4eea92dc6e70ca6496c32a577d841200e2bbdc6532ec60fcabbcc3d507e55ddeb5d8070aeeb195432c843107a61b9c1f9577382d204cabb8c05b082a00e2bb7c6731a7d5db626784a2aed71c4416e53ef8d721af436193eeae8b5d142cf5769ad9a194a488c9110d86168abb3d2ad27061562bb2c3f30ca54b26aec92c8aec7023cbb0c2130ca95d7e3678294aebb128c24f804925e15d6e0188518a4b7082492d57598eea1dfc65153f590c2140c2ea93f512412166132831b04460d7c15c884510b1568639e95a0a83b09bca0e5757ab72050c0ae8352aeab1a7c96f57538eea1e0460052f58eb20c9497a85a6aea316dc2d0d74f2bee16842d1851708ba00e2ba7c51508b6167aba6c451018e1bbc25052c7888616bc9639422ae970f6cb8f5749840a07baba3c64114624bb2ba2c7550d895d0e19093e289f313e4063956f09464eb446f44f589f613d2ba0c45b08ba57dc01c973f825e06a2b9ed73d0eb2167aa48c5d902f216bca48573d8b46167c3a1851506a20814afb573b8f5e4d3448e57398dc65cde13882aaae6b1b7c3768af6ae671c1413682ff0dc60b741ac82aaae271b441d08767062e4e84a04890f0d3e5c4ab98c26d0dc61b12a85c4e52a155cbe3d792d3119d5cb692792d329814c46371845726214b9628792e4aa271bbcae89513055d4f6622185af27b15cae5d3844317394ede1d2825f05d2493c9db88439086246aa04d40925bd5ca6acb934d2985569e18b839f2b4d5c6617e830b16a959663409658ad3f0544b4f55118c825442a2cc7a528b14f0e3d293c283171e940c540ad8d7e02b2a12c6cb284959fe3659718accf1d14a1740038842000a2b4c1550ad14fce20e93f2abe70904b3f434382ce0d0aaf8c6ab2ccd55fe0a9957e8f6f1bac3db54458c3251129e2c05b278949063ce9240802f056c00b55b1abe657c292ec5db24b916562ca95b0ae3f1c1cb8f530d8dee4c32a94c1532a514da602b936885c70964171429982a60a6205cc0e301715a6e214969aac6f08ecb1b572782a2049aabcc2412af15636122958c8f73171c3dc57258ba6233a1e8c63b07a15c8e21c8576abf31b9cafc56fb82c65beab58c16d2d615436076950c8697095c1a556b382ba5acab50c6132d4152be3c594aea9eb08eca7a49018d5624026edc6ab1bb555ae0b3956aa9e70954a7954ff81be53fa7fcc0eb1ff152c636594b0a5971e74965568f81da5a3aad2c24f2b49578e21895e2ae4310e4b08484f8f12213aa1ec76f28794aee0f192baa54b011c952571f8f1219a2056c11f015a063ab8ec1b703723ed2a12d42526195bfe19296feae374bc49ab818107355c66a04930cabf3170cafc5359818e18fc228890309421b140c1818707de4d62b8bc17312055c569a8891b0f615c4e93a8384aba71dbc10888df2ba609cc1378039064a04bc1ab57118b7a5b9ab86c4510b76168aa52d4a515e21b643679710a94b5c3465f86cb19765c24b868cbf0d9632ec18586d718e65c4c65b86c72e2a30d4a5297172e0e1e045fc571786362fe2a52c3a1294a) (q (ReplayFast.packedGroup 6 0x201cc85948d2bea2484928991732321a0418d8c7515e65204a5e8b50b233623c3408bab2de631d2c8bd5f512424bdcc8ac4430b564d1ac85d48d0dee201cc85876b0dca5b9ca1087df0b5231cc22193f51936644e33c940b1971642ea4687df31fd6166c478baaa91b201ca4696e70fba1f7c2d48cbb2a5b172c937892125ee4944a44548d900e1dec18d98590b9649bc491937b321652343ee8c790dd650842e196f30e7a2ebc1b5952d06be19d457b821d199a031c337866b2bc6644635b84a0b21f16a4a44590b900e61642e5926f1242494497b85ab2911641e3ce86ff04ca231ac2cc7dd0fbe32eaa96c76106360dac0fc95a7073e6304432548d8fba3312403d48d320e642cc86876b284231c4b7385a90dca1dacafa892124a2248c9bd8853124a22dc44d86f70f4e1dec18d86cd09a61c5cc2c865303e20f8423884790d4a038c1c6891d0512595c4018807101e21d41d5836b0ec60cf41b081492a5964363408caab2175234c825909a46e63cac83d48d0fbe32a2c82c7dd195d64063ce82610d9e231ab9ac68116a15236b8885bd0fbe5cd4afa98ff124622acc82817332021abc2d285a30a02143c2e386810ef6523464e590182e616f492a9900b20b57d4490925112464dec2de877b06360e34965826131f61bb4c2d86810f7663f45a8873d06d60d7cb2c98e7843a639ab9ac7dd2e2216f43ef877b06361e7465d8cc50c6e1d842e9926f12464de428096750fbe1f7465d85d324de24849288a3514721e7c18d8173030e060c1c692cb25da09741308b552e6a4ceac81c7432ce96406afa892310f21decaa387bb31fa1d741b586810f2a157464e58ff8d0232dac7ec6811755632e3cf98cab1f71a0457958f98b261a9447758f786360e349658ab784c22adac7ac55d0c0963ce2e9926eb1e3176c67358efa6a224a443488c10a0617543df869d0b25625e3bd875f2e0d2a4e2e593cc935f00fc4d7864f2b222a4ab83c31b2e0e1ebcc4b98ccb1db09b416f58eb89761b12c74c78d31cf1c2c33558e5810e02141bf58e38d7219a2bc9c1912f260242c70c347035d5d56baa838cb1bf4a9c0d758dd82265dcac6dc7010cd963660b9952eae831bdc13097cd24e554be37f952ea7731abc36196610d6e0bf4aa693b9040a5d02a0dc5e12835635e05f8453093d633e37392f1319e00e2c6ac841052556be13895aeb1a70624bf558d18b6e4962c67c3ef0931532e1b594caaefb1b743b7977cb19b5c1ca045897921e1a7c93a891cab6b625cada58cb8e2252d2c64c25f05d20a4aa29c64128a556ae38595aaa8171e34a05532d86360e320d3c189034e06ac99680750191046e08d8144aff35fe41c258c78f46115c2f2925526760b4c13a9277082257dabfcd34d0f69567610897f8aa0704cc04582168d2b540c34a869b2b3a1eb2c62c21d07fa19bac3dd87b26b1630e31f86e9267559fe37b967ea24705142ba9122b183214c19c582b8b7660aac5fc5bd28054b3638792ccb17b1b2c3d658bb84b24a9ac5cc08506215e661e19798b16f0c2c98d58b589ee0fb424c546f8c6e51bca1158b388220f7aa71d4e3122962c62bd8554ae730c2cb9c559f85fa567aa05c6532d9a502ac47d88f2be9514e2879452b15f11442dc98350e86167ac56c31b0b3e16942e381733137626c3e158ab844621949bd835eb15316a4b7358a78b76602ac52c3a52811509637b9424b147143c2f298a1b1324952c4fc01305b94a2e382928aab3f09b4acf589d86520e5ac4dd253071962663c684172b66625eb3b8558b12b1a7c1c6527b8d4a1a8493d88eeaa071e5c47d937912422454a8148bd863605e445e526d8eea4c92430d26d10c160d63759834aa331bfc1329518b1270e340b99674af7f05e43ce94bd117a2194bdf8592b12356ec35b96cab11f248492895a684f31c143d186e104f162362f69214b11749640ca9254b11316ec92c58878d720abaae1c5bb2b85621636e8652aa07540c3d6588387de0f7ac40c18708ba169ac3fc6e3055d61f69ac830b30f71ae498c58798df6198a9d1c3a304c21b649d15877a75a23aac3ac2fd079161ce2a9962b0ab161c62dd974c91db0e84476586f8d92231ac36c1a9035e027c0c7586b831e0692c34c251062152c6a5887acb0cf1d0431f92a506a161960c493e2b0c709b499d586181e64faac2fc3fb30bb10dc393585b8b7a5522c2cc76b0ca9615e130973aaefb5ffcbbe5855886e130ac29c5c7290d614628785e70b4d613e36185a4b09b062492a584b808e01141ab58498b7a4962c23c70f2b7561162f49450ab771e2cadd584382e64952c20d10520ea06dc7d1583f8e9a1f4ac1ec919278d60ee3c69458b07305e42ec94c50b1933862ed8ce0b06f088c33158358b721eeac19c7033063139c393582f8dfe4b7ab8ac6f70d965022aced59d121d23b6b8a88eca63b1c1498e57318e0a5cc2c16c4390af560ae06381aab0531b8402480433025609e055818eb04b062493158238f421c3c98e58218312524ac0fc4510b765b2ac0ed7a726c109e622885bb285a4bec28a851704f21b12c0dc6e109ce54fac0cc199069d605e1909802b02b3f1484f81b72269604e2739811889a1272c07c2ff301b09b498c580b89ce1134a0a56f1864209c4b7888df040a5c6ac04c43707f5601e30091c4963f5dc43344b1b9636) (ReplayFast.packedGroup 6 0x1eb4586890f246e49bc98185c70b9e2c2cae28afe8d2b1a5428094870f5a171c48785a7246e49d4be648a58d2a1404c56859f0d32614a2d9c75f07061dec45288fd0b5256442d986d7178516ce47e9897074216cc2dd8b9c927b610ca9745b391fa0e0c2f788070b8a16ccc4b83a1175e0c2c98c86b9312e0e84b8b8bae91fb1d7c1c1877b2e822294ac888fd312e0e845ce48fd91fa22942d9989707420e0c2f788070f7a1dec063893d042223ac3f1493d88a2031c49e82652a5e62b40b98517035a60ac0b28132927b5d3402494810f461ba4598896130f923f645285b3312e0e84a4d8c710dd2031c49e876f04225ffc4758a692ba522963af83830ef622943688cf70706229447e85a92846642448748fd914a1b4431b85b30ebe0e0c3bd831b0f3a2d8cbe5971924de26bc492892311fa6482b8cc5cf2e315f3696f817331295c6692c8c6e935f0c6c3bd8383114a1d7c2d98b632f9618dc3ce926f12464de4b8c8c79140228145a385010dc626babe5c75f0da223146384b6396c61144a1a974d086e0fdc1eb98ad04ba0994b8c931896c71bbc06394810da2231431b8b63305e24944699907087e1284c3b8cae96c72314c058b62914b1d7c1c1877b114a5d0636b8cf6914b526c4528c750b7632aab8bc4e707c92296a4d877b1149526e1c1877b02f2543a9dcc70329354b9622b85a699ef16c45e1c5d3290d26be136990e927b602c5e148c58b9616b4a4345b3b12e0e843af83830ef657d43659425124a16a42d685b1116e1a0437b85b32b22229649e8c751956099422894352e9a62b421b851507ed16ce4c88ba7173a2eac4c987a3286a1bbc26793590e2e1ae417393188a3b1e8c99d4383900e0e0cafa89210fda14742d99573197d16ce28e8807197e16cc28e948d15e116ce1c1851d0d022ea4ac88cb68a3b16cc0bc85b3070657d4490925125ee0c6c1c686a50a3a1cb42ec85928a3b1474462831b070657d44909251071a0984134826b0d461a641c3952f0b661dec491937b06ce21e4403879d26f2142c2848503135e0dac33c836106be1e543458689029e089c2b388a5107d26beafa892511a60eac43887e9008226ba28ec8c506360e0cafa892124a20e3434c952f0b661fb43bd875f2b2e5c5c28e9591173a520459648c586360e0cafa892124a20e3413086a30b66248c3bd879d118a1d7cb8b93790a062b94576867928362bd2462c31b2bea2484928838d04c216164038afa86cf014402783668a3b16cc0ee83832bea248c3bd831b0f3a231428e875f284a5c5c2d48cf702e616140d59379018e18dc63a4cf7aa5e1a0449ecc7529022d42462c3830a3a5234c7d451d8b660e0c0bc95f512424944403831b071a1474130991e8a3b0c6cafa892124a20e34351952f124621e49bd877b0f3a0dac3b18681299219e41b0835f0f2a2dcc695851d043a63a467b45b3870657d449087ed2e821d7c36594252b2e16a42d988c5127a56443af8173284a16a436595f512421fb4acb97cb174d24f6afa892124a20c6ca97838d04ba56443749661174e264c59687a32e892316ba08383118a1a043af8173284a16a4be58caa918b16ccba0875f070650942d486cb2bea24843f6959724a2248c3bd831b0f3a54bc1c686a326f21a0428081dd175632ac5a893b9324516ceba0875f070650942d486cb2bea24843f69597291a2b0457797cd15de16a4afa892124a2248c9bd877b06361e74a97838d15661a8c135826926f214042d9868115e61dbcc8d45b395de24e449e845f25ca16cc4628aecb23719e457a991b2d9a194c35799238bbe167ac8dd7052b56087499c8aecae83201c1c18cb32e82646c57d591f900e2ecc57d952f16b2567cc8ec6811991646e2db88070d02332437497cd0b6e1e8c5228a472a5e5d145ac5741900e32cc2db97410705231646285070a0a1fa2c8bc1fb0c9d162618d879d305e54bc49285891245643e15780bd31b31e8c22b933b0b4a060c976586382762b0abaac6370da6641a2c4d3790b12641ab8bc6d72e2d0e0e1c188072eaa32fcc4b948d07422bc4ac88ba8aeab201c3f08cd7312e52341d08af72b222eba1c1c8070ef60c6c3ce991707065d5465f8cbb294a2bc465b875f2e2e0c2c31b8c732632603c12e8b4f0dfe60bca9789251246646c4635755900e1dec18d97550fc22bdca858c78aeab5c4c3b086d3321e5c5e2d79487278e1a542c3890f246e49d4baa57138fc233121c1d91707065c4c65d8ca9144e28945788c7306161b8ca4084510b764c645a786b92e2e54bab89c1dd0fc232bc57b8c79290260acc6c8b54904b19d46684383900e645c3bd831b0f3a647431b87610da60e0c65f8cbb19522bc43d186e3104a2494491892126f21fb428093c70b5264845a7826d0cea32e4a56c641267520963d19303305e32e45a7864130c50e0e36987610c6e201c3bd831b0f3a07743f08cd7195e28dc5198af7312e5c4c2db8baf323e2494491892726f64de4410850132422d549dc98ad0b3e48d413582690706171c65094ad2d7e14142838361039602a41b780db104964861329907087e62b2c8fd26f2606176c66698a31941647666287e1196d646e2c49378b22f52344038cbf321f1f8466b590b88ae177c2d3548d8746625a403d48d2bea248492892f7100e642cc8b990f2dcd6466a058c76b22f))) (q (ReplayFast.packedGroup 6 0x1db4664570f81de0352472c5d52e1e2392c3dd5e3098d5896b2c9624b0f3335cc8e8cda9a6319e43398d30a4e349b42699270b0ef1c342615867861661fac2ec24b27b94d2e2d592e326961f0c460873115255e7e46588c925ee48dc54987310f854fde055979ea66f22ec99b950f0f8a2304394869327ed614e08c9843814a063ac1ec7ed284560c62d69422b05709d428e582788be5b32c09c439009201540789364afff0ca41ce57f1889a5f3627384988e771e6c47185030e755f2e209878eaf8b04cc0d25791b1822452ba6c5d727354cd613b9334ae832304c1e5719820a1fe2b8bc443118d571622798b4ab671d5cc33531d8f4a4c72ad4c6e72f89005e1268016a827172ca0954538f46514aa96c77d30f154663709812a96b1e7ca5a434b83ce0d2a112c0510449132e1b484ca9c9f090472754ad810e13faa4dc4430b5611d2a46c6792816334aa1dc1510ff150d618d98ab0d45503e0ee85bf018e1bbcbc881ab0226609a9ffc4e709854ed60b981a4a75f1f4485a4b2b873e2caa99dc3b906a14a2e2e8813b216949be2f4944aa0f707a411b4cf7882619a25e1c3b130892df62e3944096e719e433a8bd096cf16e45b1c6eb2a8d2d8637297fe96635eac3d185bb30f517762ee850f08ae4964ad9861f27f12c76044943a95cf49d496549af9196181249ec0c7055123f61d896c4900f0f849e846a386364e7234ac42f15310bfe17f83e48b6732a42ae8c988b0b0874c7443f587a60fd226ad25125ee63e21d5c2ff0e4d0e0e09d8ca484f31574652410f900e0e0c2f78279021e0eac35144458e06131a1d5c807021e0c6c49092510b0a098413c88ef19650d9e2678726821f09e41c188070ef616cc5b18279100e0eac2d9892124a263dc3ce831b12461a543b0877b0c6e4de4087850102e64dec1b389270fde21e44928383285a161413086d508ae4954c5685a70b52171c652855d0a0a1e543028b5918fa290c1b7836d0d0a1354c83844529de4ce234ac279100e0eac2d9892124a263dc0b9892311561e8c1c185ef0f7a1dec34a85bb285a5c34280850f0b8e1f8c37084e730365fc40628ca527de1574a07469584f2201c1d585b312424944c7b817307061614130925516621c0c2d98279100e1a5437f8b588d2b09e440385b30ef60e0c65285cf16b223f466882230f8e0b9c34a48fd9242494449288450b660eac13c880716b21a5447e82e72d9a0ae410e98da90ef0ba4436c4d30d9a1c5a2d9c38331e60eac13c880710da16cc33a892124a20c6c1c681730f3a248c31b877b0ec24de428082790706201c22b92550b4e171c455937b0ef63344652855d267204ec10e852d07fa5c122c2c3ab04f21612436c26115f51a5613c880719921b7463e831b124249441c68173124e1fbc1d583830ef624f443b87270b52133c43645b38d2a16cc4b0c6e10e0a0c14c184695924249441d58279100e1dec2d98705060a1a542d48afb04c221de66488fd127a1b74c56872708b610dc1f946958b660c143828279100e1a544b0887718f925861828705124249441d58279100e24f666488fd0dba6174a0c487787060eac18d892124a20e340b98279100e21dc49387ef10db21b44909251124a226c57d88fd0db656a247eccc915f61b74ad386530ede2eca43bc4cf0e4e1b74664486d887e169c2e386050aba495465246958f460eac13c880704ba098458e863f0dba4cea286c6cd15d50eae13c880707561d8466483ab0ec62b9a1d5c6950f4609e41c188070ef626bc5b1893d075616ec37784512e9a50d421b961107ee0f5cba798ad04ba110625886c487571dec403838304f21a544d78b63124a248c18d937b06ce24f447e857d05021e745ac95192a5e0eac4368877199218dc9bc810f0636290c63e9755088211142868961015123f63bd8807070609e45b1892310f24dec18d836b06be1e5410e855d11fa088c6688cc9194a41ec3408cd691fb2dcc5b086810cea23f25b1d2df24de60bc9d785cf31462d8249ec9af0d2a24f4573d59104f2201c5d9493d924621e413c8383100e1dec1b587950aba2d6449e8ca4935f09b434a87a3318626bc34a8279100e1a0413687a319ae1b8c33a94ad19a126be13c880719912586110933891fb2df483d8b7a8d2b1a5413c8807196654b41c146958d2a0e0c2f7880727091a8e9da926e8d2b1a543bd8807070609e4a4086a31242494497b8cb329120e0a452c44d09411a8e937982f0b962d9a34ac5a9301616ce1c185ef100e2c3213cc5b3291a1d7c3bd831b04f216a435185bb12c21a52351c279070617bc40388fd0b8909e6351875f0ef609e422b88a484f30e0ca4685b304f216c4572469588ae1a52351c2790b6652343af83830ef61a6c35189618dae2b92351c8c5290e4c142e78b0b299a2bfa34dc5ad0b622b9a13cc5b3312e0e84a46875f0706201c3bd88fd08a222943d589af15821dbc5988961127e1b9cbff84510d4618e434d9273315a2bd40b9874b04f24ffc4f74b318bde2c363de87e2914b0c6c45249af8ebe5234c4b877b0f562bcc31b868115ee25864b0926f2606173c57a98a315d9258649d893f08a21e8c18d879d124a248c9bc8501285a62b4c9081870306097455992ed251523f62d9948d15de0e0c2d9877b0ebe52342f788072b1e23f4349869902f249ca47ed425118a) (q (ReplayFast.packedGroup 6 0xc7c1e7c6f70dfe2d5218fd48506ce23e436887750f3218dc3ae87bf0d02248c65d8b55146628dc455923b17fe160c22384490cea4de4666831d063e506c3f38ca1111a518409d8561080614ba1c1c27111be13e40238a392f65006600c83cf070616c42d683670bde23e43b687430d02112ca198417195d112e2d4938514022814a01441786ce1dd4a4288f90da216a431b876f0eda1d0c39e98b70dc250ccac78b4d247610fc33a95090e0219a4af197cc87071db41b388f90eea105c5ac94c1104a248c4558382882f521400c43cf803252141e743838e7a0e0a1e7c73d0eda0d9c3ba834d16b2530449188ab11f220941c1c709180619a41fe8417194a0e0c2ae852c869b0d9c3ba88f90eba1b44a43401986ce006446789210fda043c2f787750f7a23e43b6875d0e8630fc36894652846231461585a9186649940c1834d076a19d461c98a30aae30c40a29474869b0d9c00c810f119e24843f6876d187e519461588f90d02258461d401986ce23e42c489210fda1cfca329423274200645f085ad06ce17bc47c868107461db45f6834d169a32bcc07958e869b0e8c1e7834d147224fcc078968879f60a451a434d869a2b4200cc58912421fb447c83670e7e4e84a1185ad28ca006433a8c39145e32b45188c7707460d3457a401986ce23e42c489250e7e24843f694652742508c2d686810d0e1b44469863717c20e8cc838019146a32bc51c8c79069a2bda00cc26506ce1dd447c832d0eba1cf44f7821d0f8e23dc06780cd05f6212c4238831089600641e799168e7f1db46014589a9b20d9ec0c88f92e260d9c368875d2e0e5cbc6004367b2426064c93971311f21b442c487410e7e30f41d18af90dc60c2cc958917121e226c91b992d16ae1c14c07973104da31ec21f82af0b6202c41b38474b25b1bfc2e987c4b25728f45209819324e23e43ae93c9284631ec2d6834d19616486c0c99272e2623e43a18381323e2d5cb8394c112421fb4a1185ad324232c2b83d7130ba6649a8c8c3a32e0d3ee68d98fb9056e4642c94c173087e1692c93d927197959feb3f8498b24f1f842c455018f8a1f0c34f9500b24b06242d359218b6250cc63d57898b5e31ea27cc5bf09f159fe273844d0e061b843b787410e7e578c26396ed0e4d16262c4971319aa32c437b967f2ea630f447c876d19b628f452092df12421fb4a1185a9280559feb898cd511f21db466d86d10b1232c431b875d0e863004ba99425261a59fc2d489250746648457c8b57290231ec2d892571979135e17684d70e2d52463c08c128b135c4c2c4876d16191626b8988f90eda1d7439e8589303233545208a3d187a647c6008b57261e509449285af108a31ec33997b3199e2be438497888b1318dc66d86d118025d4c2ec972f292231ec2c483a316ae520457c57938dee1f12b89d7932e2632f2c91c25f05d25baabc9d8192f26337447c87450e7a648cc2294512d8a32c42e38ca30b5a140ca11890f262a16340b98179072e30f2c91ca3d148223e4368875d075e0ec461e8b5718020994b9d831b07462be41a68cb10b5a52f49a69422b23f521461e58c584c261f61d1973ab0331db466d57938eda336c66e875d0e861cf463d97931962611422b926f0bd2169c2d48173278e243c93a944116ae0ebc61e92cb18015e4e22185af19ba1d749e3890f262a4d6c65197132d8a32f41d7934718795c4e3ed8cdca6b7175c9ad542d8e861cf4c22926f0bd20ee4c0c85a6869b031c3a187410e7e1cf4c38942d2aba0d3421b834106fa5e4aa07c5eb288123e647c876f198d2df63c0970691f361f43b7940f19962fec5be8b51261e24843f6810f186e1dec3ae87430e8223e466287032e2632dc9e48c7525fe2bcc36c88c5286632aab89c76f2e2623e6c3e876f281e332c5fd8b7d16a24c3c49188ab124a21140878c370ef628ac514875d0e861cf4a1286790b52330cc8f8cb724ae32ac2ec88f918ea5ecca0d8af3193a238409d8503318a14bac8fd87d0eba1dbc5be8b5117f61b2c98789210fda043c61b877b0e8623149e48cab286631d2a07c76f17f6503c1d787db196e5b1464e855728e651d2a07c76f186e647c3b7987d186e2df45a882650eba2fec3ec8cc50d965cec1d18af306361d0439f8cab297a4d4448d86790f5a330c2d785ad0e0e31d4a078cb6b23f1dbcc3e8b7d16a209943ae8bfb0fb23314365831b0e86115c93785e90b4e16a40b987ad269a0e32bfac90f29bb4c5493a9240869b16ec063955d30e210dca6e81af069a04c4bc9d2c5055153760ea81d92f252df63b78bfb16fa32aca6e8ccb021e5fd461b54dd8ede2fec39e8b7d178632aa5bec76f16fa332c0879485186d2df63b7987d16fa16b43ed8cb696fb1d143b794dd30fa1d7439e991f121e4c545be9922b23f1dbcc3e875d323e1eb2c91c58d0b1e1ce428186a50d2e32743d6890f295e49d41c68c36a9bb05cc0bc94dd186d647e36586d70db2331463a980f15e5647617d884910de0e9abd9c6ef2f65646ead2866aaf675eccb78590f80a60144a9641a783ba50cc0d35909863e1fa2c7dc4110ab163e63a192ceb1ef181c302815701d25a02c79c3af3041630e3ec8c5eb18360843e887450e8606241cd86c30b4d62d6370931ca59f177c96758ad8e4e1abc26158ab8e0a625e1828726b12b14ec2ab587d8ede) (ReplayFast.packedGroup 6 0x115c3a59924b2136424b628c46b21317443ed8c5a88df1f0c929891e88cb11bc23288c682d712b40b5462380b6188ac83c13f316163e6226848907a6131ac7bc0f701fe55bac77c0ef318363941e458b58b9a174c68e5433831250cc3ac8396b143062492d586fb0a21adcadd55b58f16143cada586582c25342611c20518454e5e37e9396b09f0e8c130983d8dfe1f02c14c4eb0c65606612c8310a9db1bb413894ed0f75603e36c98a4b00b16bc9e3548b81aa4faca4557ef83663f1abf6c70d09991a7e2ea850331de13541c689210d3e1efabf3c43308315f3618b87672ff15c4e39787aeae0f00643d186bb08ba5f9a2d3c7a32fda169ab3fc0190f46143c2f3878b2fde6142ae0c6d93189545e31b986e8fe302fc25044798fe20e2a239c4790d2e11ca994d32903a51f063e095c10e5e545aae0d2df0e521f02a3ac6cb0f5d4e5e3518223272e0ae29a7c26d269d518600c95a5045e094c1a84fd9864e09ec1ce4f4b9fb206dc7a55429850e418aa07c44f316950067db9121036e423298ec6dd263a4f5c1ea87450ca53eb67d681b720fd4ffe1f784a0a677006499d52efa62a48dc977534f8e1e4d3a9eac09f00714e76a14858ea69b0064023804506a9490600c832130965702611c20915cf4a9433548f98bf648323b7d34d273914a61fe85288edb11349ff4687875e5b121b3c24305e6212c41887f7001607ea00ccae728021dbc3b693d500320d9c47c832d0eba1cf46118cbb187628cc51b85ad2846243c98a92750b9a1a1c9208ca1281e2d525e1c7d121392b9ea0080190e7a2b9c3ec8bc3195d2b9e3b694612802006447c8743184632bc5aa926f0bd2115c2d485a7284605cc4878ae717fd518600c940127aa1f6461d542d82f252cc39c858ca8372bc4a3b8bf8a8231bbcc02540d8a0605e42c9476f8fb600623b6c76d0ede00643ec9878a7ab4f54c608018a7ab00643ed876f0eda308cc3c93d51846006439e83af255e1ae43e988f900320d9c196875d280228cc51b8cbb0b5a1a1c2f58ca0a8030d9c34088f8a7ab308c1b388f926f31a04657525789560f7a611c7d900311a1ea1189190fde245443c88ab0b9a1de42ae86850d0e5184c7b879497eb578c84747c783ca09fa2dac4510b6a126200cc36711f21a0400c8cd911f22fd43ae83670032308c92b93790f8e5334ba68ca6a6f319d4669525791f20d9c33a801919a6495c00c98f91969495e39e87010cd20ff41b38c2317ea1f1c00c8cc128ca24643f7891510f222ac2d88a4d149223e43438685065a1d74a668ca70ef215742e8879531ee48d609d852c97eb23e41b386810032336491a8bf5003232d447c8c2306ce19d400c873d19a6330438086690b5a0ff492b5313a99a33a292bd423122a22ac29494cd194d48d63f0801906ce23e43408cd897eb23e41b386750032334c39e97e906ce23e4340801919b21dbcaf18bf4984700643b68cde97eb115c37084e727a9211e2db92348f8f006463f87c70fb631ca3e3cbf5108e23e43b687430bde30ac61187c7270a31c4a118179121e4c5493a858d268e1ce4352838c8f8f17a41b3925718de15742f785570e86308c500884718562fd439e87072fba115c3e385a72bee48041d1942d040a2b9292bc7430bce6282611c5c70b9a174463898a118dd2fd63b68c7c908f1db463e80190eda211c63f8bf50fb64e125fac7430699211e423801918fd211e42398f318e123debec8ae4908f23e41d7884f0b8e508c4879315108e05cca4948478b1a140c412d6c518dd160e2c18c388f8f1c2439e8cf68bbb0e8ca0440198032174c1b3801911f2177439f8675299a1f1a2eec367003223e42ee85db1936628c33a8cb88bbb0d9c2ee88f700321dd447c87430bb620945a5982f108e495a412c3670bba23e436888f70032171c3ba875d0e86495cc8598990b52508c4879237305e4c145a945dd80320d9c47c876d197e2fd465985db194a17744124bf58bb200624f7c5d9195123de47b8367003227bc08785d917ed27be47b8019290a176461948f786ce5214c7c826784ce30d2423c9210b5260f23e3c5d919591cfe2ec85db1931162638184c2852f0a5c07182908b07043c61144f9a62a5042225c10f17e90e0e20884c2869b16a40c4984f2931069e0878bfe803323e41b381a70032043c3408bfe8033069c00c87e106ce099e0878bf8834f0d9c47c81a70d02099c61d431d8e025032133c1a700321f8461a4263821e300a0d3c1a70eda006465f876d0ede1f84c3c41a7869a0d9c47c8019290a069c5a786810fc22d520d3c1a70e8a619447c83670eea069c3e189210fda4e8497b892511a6248cba181730da20e0400c875d04c61a04c5b83831975098e37f828106ce23e436887750f3218dc3b6832d0eba4e1420b85af074e21c45f689ff1406098c4638583088e11249bc831d3211098e352826304ce164c284850b0fd1069e00c81a715e20d9c47c87e1063f1a0457b41a7a90a0d9c47c86d1003218dc3a28743063e4c4c2d4844b034e2d3a225c7750f321bfc12f87bf124a231c21f9400863f0d9c47c876d063e4e1422585af0d021f8463c444b8eda4e141b3841711f10c7e1b388f900320c7c65484178d021f84657431fa90a16a41b388f90da200643ba8637063e1b8420b923b087e139cb3f44178fc22d3a18fd4850032))))) (q (q (q (ReplayFast.packedGroup 6 0x52a60ce94a8b27300546d196b31a42371ab06c0152c1a368abf3c0151b460114c9b960d833e54a66908e0aa95312843dd93849d2b0154a544e7d8e4a558a733c43b2ca5394621d85789a4300546d181b1036e37ac71e8d829a1718fc3208d20989f0444976490192021aac3a087bb0d761aac4808c4f09423a943aa859f2709313e75389011d4a39446f585810d761d542cf80151b461af43ab86ab0e8206747058e7d07361eec2fa8a65189e342c1d083a317823a5458483b92699394600a8da31c7a360c75381910376382a71ec05528a938a632086432fcd240600a8da31202067c70549019d4e24040da8dea920300540cc8da2802b0054cc48e67024a09241228e5132f638a200ac9011d4266247338153002a371c082998d0252204471e8833327138f602799891cce054c01e88112c864caa00ac9011d4266247338153007a015ccbe95291022665ccc58d83009a1fcc4178e3d1c520cd414c81291bd6040c00a81fb27aa66146b053d58c8a190c02193d49c7b2404750999732fa6624cc58d83024a1d5c3a0835333120494cbd8e51009a399c0a9803d0c7e19141ac82191c7a0a04b06598baa52204402b99891cce054cccc8e29008e59a46f58107331604a2cccd5291022666472889011d42665ccbe80573312399c0a9803d066a0a640948deb00120054b3487f3008620bc6b0828703f5666602b99891cce054c092997b1c520cd414c81291bd6040cb34807f027d665e07580e91ca20f1c705552992023a844199529327303ac06f99391ca2360c71e999584a2664e1639238aa532404750997d3312399c0a9803d0d661aac995805300a2013474f8e3d1b0654a4047843524723a8c16387931ca21c9c38a8cd4aa5300f44808ea132fa66247338153265601346c180531d3e653c25e8ea31d4e17dc0288e3d3312399c0a9863f33260d6471483352a52267c0e981dd1c15664e09287570c821d040098354b2fb106c215841f32fa3a8a480c9011bd666447059987836a06cccc35991877e3a52cc7c09701c602d2cc6d9893316399a480d9891cce662ccc481250eae1d044808d61331a38a41aa8e7d1bb60a34560598d9202662409286bd0c7e1aac322997b331a0abc10c49019202064c70549019202038406d8d611b06010c02a84b32cd23a9c0dc8dc692036624733824d1202662e1988e7c92033a54cc5884b12020ef4cc481250eae1d041aa8e291ca2663c73e82851581663e35e86ab05552406cc481250c7e1914cbd8e51331a08641ac8281120238f417982b5056e4fac6c1598db3120494ca1598bb312399c0a9880f025554a6413880d2a5166261dc8e94b30f3a9c2598d82b30b0a3473e598385964faacc0c46b017564e6750863f0c8a03ac06f80e501d239446c18d611c1653ccc9c8e7d1c520a04b1b597f80a209043f9597db29e3a7acbdc7570e820d4cb2a59398d761aacc9c951ab2f3036c0738d7ab2ef19d43398cd4b24f649c0d881b31ae165d602a805905c93a6674c8e06b2e7190432282510465581eb038dfeb24f36d40de8d74a8ab01143228643014a044c01c5393812e56b2636c1790b9a16b4a2a4b2ba72631b45958bdea69b1d5c9a68741324d581eb038df8b2e303849c5596db2da3832cb7c42f085a3ac2b05c63f0c86582acb6c6611bf165ae32086452bb565a6144828d1c41652631f86413292332acb3c64d1c5d5bbe35e87572ddd659631f86453269658e6b0846b1d4165866fe82851c054e4ecb09392a5a31af435592d0b2c30e941d18b9ab2bf357473e84691d09657631f86432c220fe42df992e9a4f321c693595b9aa237f41438df6b2b30adc6fc4db39b6635cc0db8dd6b2af37dc6ff832f1c0565561289238b2a709141248e20b2a3092407382fab29f1904321853f0831653670f864d1c79652e2d88c7e95c7493cacb8ae2b293334c33a8cdcaddf5bbc1cd561fac3e37daca3d6471c055dbe2d58d1e9a6b5dbc69a59458222027497659438eae1d041a95941848a4e2a643d9410b5a321aca0cd0d0b6232123f8c6bb0d561fc2c9bc6450c8664dac9fc3351c5d64f618b83a1067164ee355874103421eeac9cc1a1093164deafb92fa9a7b1a043398d3cb26b095410a4cf599ea37f2c99c2af042964c6718864d1d4964be35d863f0d56190c21b992b893e0fe2c93d59b017a4bb2c92ce2b0c9a3a7ab34c1192cd16486198833522dd642e18a835ea9570064c2594aab2133364c61ccdd2a5b1a04665536788764d9a46bd33f11ae54b2a9ac6a92a6962862e6858ea84f140ca13589989ca1312bf6c78b0a1e2a9abb3c4572fd94f36386844d099926be2d689af25ee1fb49e6872d30094cce381805b00aa113499955b580ee01ec2bd4d378e0e1e24bee4d0980ee01ec2bb4c67886a10ec2614b458cc244fa554caa90b9e17546844aa999de172c6714663968a61343314aa780ae016c2ac46638cc62d145538aa90bb6174c6774aa9b1a62d12553c5c715522a9cc504c2d8e9a5d9a5a2c66318ce2d142e98c5a968b16dc3318c6724b2176c6234663b212171cc8589f30fb6316c2e88c470a1e496492a85a9313230e4ada83fd0fae0ec41de8c6517fe2d1466a8d370ebe1bf411186750cc6630c46a87ed28d24f243d68adf185a1b1c59855b5ab6a4952c85c3af3213642cc8459178bee44c2c85c5c728a2) (q (ReplayFast.packedGroup 6 0x894b058ea72c5a038401d8e3b32de01243018e6b049a53d4a948ea900a61fcc40686b30d7646b46e580572cd2131aa94cd83002953d605c8015044a582c070965f29ea360c75454f5812e00ec31f86432a9e200cb5c4ea78172038401d8e3b002a0894b05863f0c860fe4af1845f0332597c04b80b710063a9caa78eab0c063aa2753cea7049a597297dc0b72722025c6c48e3d1be148e66a996351ab13a9e12682471cd658d47164deb8c7e190434086791509313e02b8c4e85e7074c33b82f2844b00546f582249d4b039c0708d569d4705640a58dce844b1acc00a8ea3002a02e40e6804900aa0894976809d014a06aa71fc05300a238fa112c225002a584404486b30d7a00b4cb583c307720b7406a4dc79b8e00525ead96b2c8908961128bd49c7705646f0c1571cdd36f611c92392c89368e0748e3a97ab18fc35d80150d6661ea112c22517a92f6e65c8675196d2f5600a8dc70eae1d04322863f2c22023c35d9415042a0d54c9797a72c9a269c35986ab312d089600a8d8301721aec31f86431c7a0fe4a0a8de1257a585c3a487550aaa18fc32096252c76089465e87e119a908965ed82250f2639a42918dbc844b06c46e740b9802a02e41128bd51b4537863ab863f0c8a1d041a88215011e58426d1c6b30d7a19043228dc72c22023cc9797a7078e0efc11982dc97b737c43c98de097ab02e400a960b0d6618fc3558645033e584404783c7078a650c393821717a759344d3c64117a62f6ccbb868117a9089605c8ea5002a08944d397212c1636246b786b30eae1aac3a083c7078a36041a987271afa0cc4b1049a79b8e269c30e8d833131269e11289a71b8e362c6b786bd0c7e1aac3228741078e0f14ca18d810f7635ec98c8d7d04320cc46bb828515962b142d68ac6934f012435586410c8a190c3a092fb2bee06246c087bb00b2016c6bc8d850cc20f14ca189a7154108966f58da281733a9400a8d751bd654a46fb8247007e015402486410c8a383c2168ea72e42384c1128dfd19ea583407580b910625a9c6da811125da0274cad95db1bf253d419692bc817303ac71e8dd71006228405c95fd1c2d02e631f86432c7a0fe46a8845f012e02e2afed7211c2618fc32185fd28aa1382112cea72e42384c7078055009218fc32086450c8666546fc822501ca3544b1e809d1c2e00e42fe81111b6a0f0c6ff879306b632f46108633097a65b2112d5291bee66546fc81e101e23a9cb908e131c7a383c2168247007e015402486450c8657f46a8809d007204446da814f044a0d6c70383b91bfd57f66fc80511bae383c2168df7048e00fc31f8643012e57f43f993732d735ae41fc55fdae42384c0ad83c31bfd3a9e707842d1b263a9c6a880e52bfa5af40a981551bfe604c70956bdaa5237dccca8df900a2091c01f863f0c861fcc9b996bd1bae5154b6356bd81e25966cc18e06abfb383c7538d5101ca364c21695291bee091c01f805500921acc35e86ab19ea1c9ccad82ad12a257f4b348db5029218fc3219455120d57f64a88d511b26375cb2b88032bfa1fda753cd931d4e57f60aa96bc9d4f015432186450092027401c81031b26383ca948df70c7e59640758dfd332a37e40f09665056a57f4094880b107255e475355fd878657f2b2cc6430c7e0fe4a948df7048e00fc707842d2fce4cac45987f71142117c24997211c2e10b431f86411c2617f427096590ad95f9e31f80531d4d5af6b908e12ac1b37fc3c9960caa5354a46ff824d1bd6383c216863f0c8a190cb908e1302b61e4cb0694f332ca354414083f92bc6039422f8e0d00a6241ab06c6b30d5633d43938cd4aa5337ac707863f0c8a190c12b8d252c6a08541968d932e42384c0aa95292c7a00f4140842d0d7a1aac6a882af01ca54c4cbf99931bf154a635d94151b8d2f6e3208bdb17a5515622f83f8a7ab08f414482b72b594e9636a83a327493abe1ad957e9d4f578c7064ea5802a37ac00a80cb0d663a8e35d8d83098d368e0ce819f1b453a860a4971887770eec6af4e9f8d661aec2634deb886e58426e4c3a30f69371e31f864307f1368e35d863f0d56190cc954d838c7e578a690ceaf1a42147c2908dc89a433aac2938dce9203015c08c93d4802b348448086151a42240431580151ac31aec35984c8802b35846e38055002a368ca2a8d829ac337ac7508055002a368c69095291d4a24042f7804502224bb4049809d1ac2658c07280b71012225cb568e9f1c1710d4ca74deb9a4218ac4804d839bd666440d88e0a9a4366447058d831bd6661c6904d839a4266447058901002a368c71e8d83037618647534d219d46664470595291d4a24042f780151b463a8421580e91a4237ac71e81971b063584cb196bd27213486cc88e0b2c1a00546d180451a4158360b999912a5206aa690cd210366371c6c18057328954a600a8da3033e382c0cc8deb120206d43078ea6920300546d1954332722404a5486bb0d561d046e3960d2fce3a943dd93852c321262a54c7490eaa015c02d8554920364e4480853b1b8e54a4c9c89010a76371cb068ea5002a368c35d875503222bae2d294a895d32bac34d8ae8a9531aec355874129515426a848cd0b2fb1aac3a087ba9a17342c65e5939802a368cb598dc72c1a64e497d81912a5164e600a8da32d66371cb068ea50d761aac3a099391c16) (ReplayFast.packedGroup 6 0x1d541db819f03222bac6b443b7844a358c1db8d6b077638a420043bb844a358c1db8d6b07763532200c4bd1aca037c6a443bb83a2354400083e10d761aac3a083bb1a9e06542508d690f7649649c243bb837a12f46a443b7844a358c6a681d11aa201a43a485c7076e5b54c4599490ba627ba1dbcd4b020a1d243ab874f0c821d049e284351ace148426542259a9a08946a58105077616041db81c31a910ede2938001079a07446a8806500d2572c20088951abe206c16a813d1aaa0d6c1db8d588b0306fc6a743bb844a35341dd8d490b0235940758d57332a35546a5810503a2354403383c132f63564b268eae8b0335ac1dd84b31a91132eb0d8568877708946a58001079a35340e88d5100d203746ab83bb0c9a354c1e0997a877700041f48889102a46b2112c2251aca03ac6ab81d1078e3542112c1d11aa208946a480dd0776355a112cd4d1c7a353c0df858083a3038406d81d12c82352411284cb1a9916062598d6a899712cc0dc8d6a844b03840e882252c82036c6a499951aaa12bc6b1866109960154b3485808997000431f8641008e132c541458183a2038406d8d492c82353c25981b51ad5132e3268d5283a3089407480d703a2368c04e88971d2d0fae0f0806900ce20f441a8881045259cc1b5868e83a3036c1f58581044a191431f94f31aee010c35986bb099a0744b50804307d61914112863f29e6036c6bb858103a2015c6c280010c9a01a406b87570e8220244428d7904a265ac0488d7d02ba132c6b7488580020f34326969b111a21f41f4480980860fac32282250c7e53cc06d8d770b0207444808d850002193435e87570c8213ac276880932d635e46c0839b2d3619844468c39105e59cc1cf96a29013036c1f58d8900020894322863f29e635dc32687570e8235f468584cb0bfe35bc0d18d8a83a3036c6c280010c9a1d243aa863f1ae2202421d84eb1b12155429181d119d5202606d8d7100020894326863f0c8220246c496190a4633cc33099731af1202606d8d7100021934112806701ae18fc32099731af25a6c3308893150a20f49b2951f1af91606000822501b60fac322863f29e635dc32687490eaa38a421984ab0b0220242a9861f0e4a5582404c0db044a0fac00086450c7e53cc6bb864d1c5210cc25585811b1a653c6c485f90c7e189465b45819b1a18fc6c59259101224046b98581195520266c681b91ae10fae25786ab044a20243a0819b0f76000402a95fb0eaa1aec259859f1202010c04e92ed02066654322863f29e61d243208559110a0fac6c88daf1b2a365c6d2864d0cc2149c67948859ba206e476243eb80ca01a4000863f024e202c408888b110a2f546558cc90b5e0faa5eac00107c26494b4d994c8d3f1e0418d869e9013089404e84b31012035c0da8de7112f0b2c06a4809844a035c06a82cb1d3508960738ea532f203a472a8225037212cc72e42259b7624042598ddf036a3972094c2390496091c40440b981ce074a00acd852c1e3632007c12b101a5ada000c0152e4204a4000800f048265ac721400f802a089431f86432c7a003a035c63f0c8a58c4a799644801f0004120800f02520054112960b0172225c720860300d5225ecb5812890131af431f86ab0c8a64cc710406b80d6019c11c863f0c8a65ac6cb8d552c8a349410a832d050254c4b5b43f981e2660a007c001025258d45ea400182520054112960b32de02e431f864300023ac4074800f1b4e58f41fc8d670332117c6f896c71012225c27087150786395a6d3c0012a523aac00780b9002a0894b058eb101d233fc6d5803d2a9e39ba007c0150c7e578c09483691c7639ac0008d6701720054112960b1d6203a4cb78e691b8e117cb08800f1be206c4b638dcf10061fdcaa18cfe801f0054112960b32de000471d8d6702520da47358e691b8e117c05c8eb101d218fc322808f033233fc3f9937301760a0410a8e2f051a591a000c129002a0894b0580b90002180c00780e707863952007c0b9000204a400a82252c1665bca948e6902b218fc3218da7007a1fcc9b9880d07f20054112960b0172180c22f84931aca02dc00797269b4f02e4000860302520054112960b32de54a4734815906d218fc321963d07f2369c7358d6508be3a9e86887f28003005431f864328aa089400a960b32de04a4a9480009cdf20a40e980b8800339a405c815906d20054b0580490c7e190cb0883f900f6124cb208e6b0fe601c49b9889709b63aa46b296c71bda02dc9c880011b0e148cb348dca9cd700f401f803b2472352a734d96b1c7d38ee00a82250c7e190cb1e4d83820e1fe2094c015044a360c09480b92c1618fc32183f90926359c6b28d590f26180c2df8cbc9b071af431f86ab0c82191411c824d048e09047118e37253e0852094c015044a582c0948e6b0172038401d8e3b32de360cb618e68825339ac05c80e1007638ec00a82250c7e190c0948e6f1b560fe4af1845f1d56553c40192fa9b4f369c0cc8dec9cdf1e4c65e80150c7e190c2df83f8825339ac05c80b11c760054112960b32de360c094879332ba32f2094c1291d5539ae05c8e3b002a0894b05996f0c7e3a9cb168e6b1cde04a4af18eaa8253093405c80e100760054029954f100600ec3f9880d0c7e1914321961107f2023c22f80b7120e003c1408129042a64fa735c0b9002a))) (q (ReplayFast.packedGroup 6 0x42c41518a108c630ab437486ef009a3dbca8e83f5214e15a415686e30dde18bc77582a308d22842317c04d1ede184cb324627886610c48588469214d184e0268f6f00a241bc16a90a08c23252c4a8867912ad1776853858188620fd22b4c4af21610ab60268f6f0ad203440268f6f0ad203cc85880ed1dd603c483e808700a241bca8e822f046a56940f4866520ca0ab43938287054625422b4c04d1ede54746ea8dd30ad212fc05342a385461c5483e4569809a3dbc028906f2a3a37546e982d12d150a8e389804d1ede0144837951d1baa374c0788251058e0c44151968b25460144837804d1ede03c41638dd31baa54741518665014d0a8e389805120de01347b782c704a203c418882a30786422a151c2a51dd601347b78281000e017403095332a3a002c6ea8dd305020a8cb45829b0ad10a8e14082a30ad3425c832832f03f51566ac68299aa420a621ddc715085a4f72059c6d90bb900560e880010eaa1d5c31f86450e8202cc00a8db5033a064c6c881231b82132c6b880dd1b7653cc6dc92810c350ede72d80dd1b1508960878b90802b02cc0e8800107c21aec31f86ab0c8a00540ce81a31c2e0894a7983b71c1e126406f84671aea132c0978b9d0786655a1dbc1d1016600540ce8225032e375cc9386450c7e53cc00083e1033a587c3ab81970d7a0e6c70186ab0e82068c3dd8641332a132c257996d025e30e45e783a11a5508960598015032e07440ce87570d7a0e6c0d186ab0e821eec6fe80dd01d635d470784cb095e04bc70186bd0d5608941558df732c22b0457d83a115ad089631f86412c6a0d64b03996d17f9005605981d100ca01a400080150326364c08281271016222c1128dfd01ba03ac6ba8e0f095e12cc70696b51c3508960e88e031b2602cc00083e10eae18fc322874129e615646fb4015816607443aa87570246132c2c087550eae048c11280b30086019435d863f0c8a1d040d0993b0b4a005406f80dd0c2618b41db94f332e64a041dd81bd1be50eee00083e10c8254249c2845f0fe24bb402d966d00b60004082957b13263a0419b8e2a876f06f46ef40158eae1af41cd87550d7606842d280013276132c032863f0c8a35bc6c58d73020a0edca798d7b2ca218b49c2845f2af606fc00a43b7899606846c58d813276010c3ab86450c861d049408626844b02cc02186bb0eaa1af43ab863f0c8a190c3a0822529e60eec2b481230c220684c9d92810b4a0e6c1db8d6f1b163604313cd77066e264c5c88ba7176600e41d185af017a02fc57243b78eae02cc11283bb0ad218443aa86bb034216943a086450c7e53cc940993b0002037c30983b71b5638bc744861b8c9a593a309c1bd1bd90ede32280b30c7e53cc00080b12c3238a41db8d952c525b3a1dbc00107c218fc1db8e811c566494b2743b7820a148c1db461183a21606c938dd68ad3191431f94f300020f843a081d10eae064c6c98df71c0615661ab83372c3e2eaa1ddc0b303a2035c3aa87570996048c0c99658844b1d543a080b3016207443ab86ab044a37f47098d9301ba03ac0828d751c1e12bc26596191c1a048c0c1852303361eec1db422581661aec3aa87570342064cc9d85a50246132c11285591b12148c1dd45598a36037c06e8e551cae38a42918e52844b01a42ac83bb01be037472a961904490eee6bd8d85077659422acc755016602c4034874907fa155411280dd1ade04146c480eb076d132e02186450c863a521dbc06500d2000431f957b193a4a242b48ca5193216ac36987610f5a4bacbed42259cae366472d8105251232942d68c988167074403280010d7a1aac11280e3076e132cb0c8e290ab2394c6fe8dbb1cae148c2c0819f1b320abc082957b01662bb22c0c00107c21aec35584a10802396a2acc4cb076e5864714822501b2074406b800107c218fc320855932e60f046da8d751c2665b470685231c0e33cc165961f27d658d40d2455989960edcb0c8e2903a265cc2ac83c71bfe1904709996d0f2630822acd973078e581a265c4cb04490ede11283b7099703940e88e0f01c60f1c72a43b78b02089407180d91af612bc265816d08760edc2ac4581878e132a2b9c00107c21934ca68a7706b636e22acc7490eaa12cc2ac85728997089407180d903a235d46fe84b3095e0744cca996d1c1a01546da843b01ae00041f087490eaa18fc3208e1b0ab2149c6798a572c3e4d9412a997b02d24d9a1dbc22501c6036407281d100020f8435d86ab0c820edc2c084cb0c5a38a430f86131b6a35d46fe8e0d1c2e386ccca852708da65b42508c80899703940e884ca8b03132c3a487550c5a184c6ba84af0ab1132e3178e0e876f1d243aa83b70bc2154a1dbc22501c603640e88001076e132c30886310b0236d430d86271a4210046e84631800219047098d891cae186c31399951a423af4a7e846d1901184600083e10d761aac31284a08b0317bc07180d903a2019403480010c6235d46fe8e0d332a0f34291996d10321012265c3b7044a03940e8800107c21acc35d86ab093a383c6e58ea91d62148c26586110985132e0008eb5080311b463743b7844a03640728e291b96361c75884bd09963ae2112c2251ac60edc20081d11aa218bc6b58d4d0e921d546b3855309971484b1d440183a2354430d84008777586471443b783a2354400083e10d76) (q (ReplayFast.packedGroup 6 0x296a2f1cfaf056e4622011c5dd12ba184c57580230bc625c41d789cd13e2518c1d094c31322219452d937b02761e1c1b0862786d633522f1caeb0d96008c2ee86130bc6259c36597290c26008404083af045e19e4bdb8c388bc7184c4ba9729075e27d2011c0470092008c39e87890cb22574b128cd50fe22a1a011c70d003a184c03e80d528a2171cc2285e32d8a2bac50c807f003e05040408613004208bc2ee87670c4e140c4af802314fe1a744e2495f8bba257466a89cd0d3b0dac42c402392be008c04186cb12fe245c48788b7262a162c21f869d0e2e133ca3384c68c4f189c42c89c092ff62f44afc5ad143d216609d907507864202332c78510b11776332861312be29dc4d88073136a257403f801f004202041de83af07725eac1178983027e261c2ee936b2779199603989b50fb6267453b89b1135a2574b6289970ba225fc3c4984513324ec44c4866514ad25fe4d6895d135219e44d2496f80e6184c4bf86752f6e25ba4aeca3d00e625743ec89b492bb1f64021804711d601cc4ae8a7700e62abc1d2807f00fa011c040808313b60dfc1b5915b03f2353454b499184ca4e5a4a7c7f113ad24c637c97bc9013184c1328261125d1fc63408675153501ce0398a3c8bbb26a4174893080e726444e485dd1402358c309807f00fa010c02380810fe20dfc039831110122a1c4a389a105d20dac8d19151051a3c5a404ca0110121a04040807f06fe010c02389a9129e07e41b5915b05123c0a404c07d1402184c040831100fe0dfc34089a9129e0dac4df40738fe2043c4e480730dda5984138880914511fc63f88a29940228d23f8c0730fe1264650080731a96264451489cd0fe31a043f84a29940201cc08789f110131a044044991808e01141a78d4b1322358c37f804312aa27444fa825f24e60f149da495985d25eac4ac4a25808e012432c4a018fba27260398a44937f011c542864d22a1264602280472f560f0c1a74665808e0124be7465b874235ca039c6650cb601cc4c889c914024e8c17489bf137128064e489910cca196c309896517aa258a4e4c61312ce26444dd86650cb6010c02389bf05ce0aa449a810f12a9196e3ae87650cb628a24dfc66500e61b2c37b804300924c3c4929425116e16a4bb68716932301cc33289bf1a9624ec36586f7137626443c08d6e937f010c02382712ba119966ac8d4b140219944c88767137e287c6758a24937f01cc36586f70b5e28449829425137e53344e44d638c26259a6acc9df1376043c51e46659ab2011c02489210fda28049e4862f0eba19926acc613325a259a039ca351ac61b5c3098d7700e635644c88a3d12ce24ec1d287750dfe5022039cd7700e6352c3098967127628a49d289de80e701cc00f801d00465df26bbc043008e23aa6b1cd63146935ce132983c9ae30e8c3e04d6f8ece62926b1c043009254645004d598ece26426a6c6dd1a99353e00c92669a9b011c024865694b7296ca668a9a9a9700649cc4d49a64a4b4cc5e4ceb808a010c0ee85b7035d320693a92370ba654025fecff32056180c8174bd58f02464232dc04700921b9c32d4a2f809e3a82317c7652791184e3178aeb147a1d7c3098a2f1376043c4ef94851322493c1d281f906d60c54bc84a2f945232045fe890f246e245443c937b17aa18bc5758a3d0ebe011c02486590cae1cf43a186a90dba1dd44dd8a2f132228d4335836b062a49b410e87950b8e0d8c2ad81350a42154c50c4c818c5e28f4a4289df021e26ea5fecaeb0c261b6451e875f0f5e0e8c5fe8aeb0c26493c4c84bfda90a277a5eaca3d1452011c02486790cae1b7451a46138c2624ea5b0c33122c52bae53b8a44950b010c023804922be3ca414391a494ef28f42ee8a290d021f7451a4a6d85c24afc16d4a5793421a044d44a11888616bc9fa49f9809e4f4a4f6c7312649275e33c8a8292a30a248ac494b8aba1de43ca48b99172238a4a4c6cb0f6524069a386a52859221636b93d8907b07040de905c90373e540df8f58903343c419b91128e9f42fca7290508c5f292c317874f003e007440c85e9031d206651e807f003e00740c7813f08ae221440c881b1432157441e488580fe020c2bb88470af5206e40d883d8fb6289240dc9bb00fe007c09f88192516286240cc78b2a0d1d3e317874e901327b42ee89f88fe3271c2ee89d68e9f28f43eb87d9148a28d43af874f121e49d44ef8a451376184ca3b893a8e9f011402198bd0b5206b2332c659145118be3178a4a8c631b4436c89468c5f0ecca4287d7263e06243ed862f0b8a520403f808106fe26ec51e8991148a24ec1b583a523a118bea0b874d072a1c3c1d98277008a010c0108081035e0f1cb6b82dd097a19a41194627938226641b58a6c8c270bf4bd545dd8ed62d821fac31707426332156c05900aa1b0c35b82e485470144026906f1ede0ab4309862f1dd618c41fa86e10dce4a94832856920fa0a1c4a88949054619348588487214d15a6078986887eb0ab4a8e85690dba17741fa90b100a241bc31882ad0ad21b7495290650c5e3bac234864d14190fd6028906f0c620ab42b486dd254a41943178eeb2a3a10cc39183f520fa429c143864d129115a60268f6f2a3a15a43178eeb2a3a0a8c50886270c5e3baca8e8a1108d254ac85346318c5e3bac156951d0dde1b8c31884330c4e) (ReplayFast.packedGroup 6 0x27c62e5979e91cb1dfc47249df8b964d2a4bfc76512fd25ee360897a8bc716ac2f149db8f4a4cd24ebc6d91b9127462eb9456939b006494149cb829256124e4c1072c71271e20e96e2938b0c841a8489781e2225a2b4c2c70ad12706321940e937f1444c5949bb8bd25d9a4dcc3b1269d1f061d887c0936b1b84ae249b1803251324d6c019285526a600c967c934b0064acd435780320d5a1a9c01906a51dc600c87708547013c15149a18bce5fb24ccc0192f09265e2118e4e93071b9c598497f8f2e51ba4bdc6b127dd259600c975692bf584494a495b80324a02476c76711d924be3b194c88007053c00140ad8d7602b247ac04127e51f0613692cc8ccb11a4332475d8fda494418b95970d320e1224fc05500b6131449785ed08ae131c3818a39144e016c02a84c5125e17b422b896f11ea126452784c70d721bcc24f875d0b8e4cfc49087ed0f8200ac03d83f7148e1dac4c148f580aa016c52784c5125e17b422b84c70d721bcc24f875d0b8e4cfc49087ed0f8200ac03d83f30ce6291c9e88a2a8f834f24502877d2aba24fc05989e1031223d23aec05b00aa131449785ed08ae131c3848a30893f24bc02d8055098a17b422b84c70e1228c4513805b00aa13142e38a4f12de127c3949325124e1fbc3ae8a0509a616c44b2475d8eba1eec523449f8e52016c02a84c50b8e293c992892510821d7449785ed08ae131c38186f30d72423c4b7849f0162260caae87c112f6256c367825f05d20a4c0f886730caa2a523e0d55d0e52171c99289250d961d9c4af8969132624fca4c825f12fe27843d487c092bf1cbc39485c702e6166c4af846f12d1260e02d8055098a24bcc1a85ec925f24bc4bad259144524be5138975125e16ac502492f92ea289c527805500b613142e38983125e110c4c389e09307015402d896f130625c497c498380aa016c52784c50b8e015c4cc84c7130610fc361899d12424bdc2c7817307320efc4cb93a6933b4cfc46789ca93331c0c3f1499780aa015c0d8898983663db24c3c179298a4d1a497c9dd02f260e4a62948f125d260e3c697dc92eb25d402d8055089a131c38486f312de423c9998a4f098a171c51c8983124a1f124c1ca31093e031c4bfc969108a01d402d8079062224fc17488e10cc2470a4baca2724b225d44bcca230b5a291a4bac05500b625bc015807b089a1edc3dd497180ee016c02b807b0e7a1d0cc58496f8d521abc263496b820a0524abd49678e7a1d0c2aa496580aa015c8578fcb036e18224b1ceff228611a489d48638742218a4afd265031227824aec15902ae1e524accee508d6428a4aac5fd2289253e27293cf098a5a3caad4947823256dc9f544c1898263aa1aac01906a924ee29d93448a97058409f81430a96047249ac0011abe11a474b493389825bb2497c7310e72531c3e1400d884e0032489c289331d202601d8ea68feb0f3420e83e88fe300ec07287f4868f095c1a395bf2ad51b563af8cb08d471d7c3b38bb08d3b10ec73e466581c25b1a318c2b72331184e37182af0d721c9a2f1c4d311c6172498a88c931e90a5e2ee8ccb0daa0a0466f8381149a2b8c1cf8261062e07e43b486d5122e245448788d31082214c93a924b05220a5cc9e833f071610a412481531b0517763ee990886a300641a8408381ba038c7684081829e05348f2407f82aa03a4aef407d80320c941ab407382be4b0a024c86926a2230448d85910d2e1eca023c27705b9011615482af03ca085a021c3b9285d008600e80571225007600e801900420c4cc25402195d6011c3b286d10c2601cc021802112c60994bfc802100e6012457583a3008a24ca010c07315d601f41d1802080fb012449d804587865eaa021c07300922bac2d4807d07460114021893b035e0f04bd5407d80e6011c57593a1121e49d403e402180e6011c57593a1121e49d403f80810c26008411786a312dd01fe30989750d46274203ec61313761a8c4b340738bba277a024d45f0039011e2ee89df003a01cc309807f00fa01140218021008e012404080831ac6178ca1e8a972f5608bc4e3834f11d60b9c1b48a872f6e1be43328a828bc7358c575801d008e012431885e32ad2251c1d189c70d464d4448d8a8d2d1a2baa2f1c93b0c622bac1d18d630c260084040822f0d3a1fc4351935112361ebc3af85e315191fc64e386dd13991a7600e801900e601fc03e808101061c4c5128a97151a5edc4a7463195d6007402380490d8e55a431845e3808e012400e95690dba51c457545dd9a960072011c6c30939007e3b398bc803b00740398a4a803b184c00e8975003a1a7401182e705d25eac4aa401d8d3a008c00e82e714ee184c404401d8fe2177401182e70c2601fc00f801d075e5eacb62892f028225ac1d2924f122a214c2ee87630c2601fc021808106fe258c18a836b02760ce41438ede803b1a7400e861300fa03543f8802305ce0ba41d797ab0bba184c03f8021010208bc1bf893306d6178a42bc6cb2e511fc634e802305ce29dc30987f1101325644bc47f18d3a1b2c2ee876300460b9c30987f110ae25941d0973b2f56202242bc6cb05ce010c02382e92e520aa449a47f18c26258cb9489b88d3b257466a8a771546184c4b880230bba01fc03e801d0042020406a822f139a0dfc18a836b0ef6178c1d789f10742530ca1a886510ae)))) (q (q (ReplayFast.packedGroup 6 0x2be46008b572fae333a978c5d324e149f6940927d0b1e1634221873918f62d1c5f692f118ed4ca63b586e508fe0efcac086532ef65d8401a808b2d3a5f1223fc47f0dca1dacaeb87dd2ec25d8c3ef808709fe194c1ea83992d9a021c4bd447f8dca1dacaeb96e7032a11fcbb052c98f1a155223fd67107925bf432a43d587aa0eb4aeb82772dce1dac372863f0f4a4ca4329847f25914ca631f87a52b110f561d695d725e609dcb7387a503360f5417e90f087ab1dac372863f0ca65dec1ea92c98d8a4b249949760a66b0b9c05890f0a6530c04bb553078b96529c78252fd862a4bc61b58223247139be1b78361029e1e524edc3ad282e276caeb8e6ea067110c37b92f11e093dc681d90bf036e3dda3a7c74f036606c47b1483d903620f40d881b51edd206e7b8883d10353dc67b8903303864322833c23d0492419a200c46d080204ec5f652fb87be358a97cc70d0bd60e0a97ac43709fd2d4e07b9818870b0e8c13086d92e260e122dcd2f516a24be42e98b5724da249c3f796e70b722d1c26998f50cf22d2ca668b52a5f362a45a892f58d022d5a4c3c5cd0b56110c4c352f189a62494976c6cd1136201c23852e794fe4b9a975c76724c11a7e0bc869ea5a7140c2eb858ca59b09b4962c63f0dd21b126b8c2611ae14afe36c984e9c83015472052a3886e558a94fc1e504254a5635a86bf098d4a4601680d48c4f189c5ff483d836620f2945c08b31713dce7b990b9036e40d2941c033005a09fa89cc1eb0465411609a93a7036206dc7bf4f2fa27211b477d4b8da78a411420c44f18f7a2bfc2784b07862e0c6c5c644f189e22c2257fcb070b96173c57f4b07962617245834f0f8f021df43bf8c069a1b0ba44c84c4d989a172462c456d885615b2678c0f1012133866748ce119e2175c6864bb98b0261541fd48f18e2e23c497041e783ce0862580c261265913c62ea8b0089d713c42758090976f2ee42e585cf176d2ee65e085d517712efe5e68bc70b922efa670c5d919c125467978951050a0a34791495192a23c3a940cbf7195a2bbc65797d7169949f6b95858f174d49ce126815726520de2935c28d24cf193457952658112023c1884f2d850e3cb214bcbb515fa0a5c6204ce98ba617442e68ce8a4b71ac43549974a4731e041af5045806a00dc1954beba08a06dc7c04b9b97d60c545cd523385a612a436251c38efe176c3e151a58e0657825bec76707422df28c8c5d32f25405e8b491d1066a405a8c4c5d302f24cda8b8c3230429377e22d8ddea2c7092c54c515f9dba06dc76551598dfa60da89dc3212e86010c0cc89b0a1e309c493450d1a03e0cd48b84f3d86d61dec3ca45dd8bba1f7c3eb96e70ed61f743728f3d0b8632d46608c7f19ba33642f1948d194d17763eb85dca14f1f5c66550a38fae3362815c5370aad3f2e22185ab31413d6697e822e9e7b1f5c5278daa9b4b177c6d24f39811a513a5cacac507462e52673c5cf0b96339a794c6fb0dee527a78bc26f2da1045e2d2811702653c4e1a88323045d3c2e08296389e1300ec071932a88c71b3445b8463118d3c163ba85cb0f7d3c0e1cd95810eae0ca46e0475d87421d72774c5bd28613b96b6281409ba706246e94edb8b961a4c3e187c51182533a768c03d02a2039c3f543bb84960eea75cc19b24b13ac612a83509d5f09dc1d682e08d27172c49387c30b96249cbc986930f022ffa349c7dd0b96249ca6c86931d5e3092349c5cb124e536448c85ad0d250e1e39c83868d271f0c3e288cf0e521a4c3d68c249d5f172c49388ce9d4f4d84b32981a9cfb028406449e38f365c5a4cac0c72f6250524a0c03f007639f4782894113c60e7c4ca4ea5891202fc6dc4ea1889e0f7a74dc03b00823ca43c98f389d2f1b9c3d286c504fa56a401c4e959e7a198478949cb8d9e272a72bc03b0082395a740c44327e9394e3688e529cfb00ec01f8f091e1a148c76d4e6f86522a0a735c0f70621214608a97728d231a4445388509cbb176c93e4e5789a611ca72ac32100864f6a729c7650c9d272e01d803f319120ceb1b8337106620444e54e4f847a0d6c627c3312afd007600e8c4e9c8300749b34e3d803a5bba71dc01d326d38a600e967e9bbf0074b834623803a188a6e9c01d24d5372600e97b29b8f0074c6c4dc1803a4ee26ddc01d318d2c7e00e8b1e9b730074c674daf803a496a6d5c01d317d369e00e983a9b4b0074ba84da3803a5bc26cbc01d2f91364e00e97709a73007469c4d91803a5dfa27ac01d09e9363600e97448b4300742d04d8b803a4bd26bec01d2e8d35ee00e973c9af300749b44d77803a5c6a6b9c01d2de935be00e95d29ac70074b7f4d59803a4d626a6c01d2805352e00e95cc99d70074afb4c2d803a56f25eac01d2b31165600e859496630074a884aeb803a5162571c01d27852abe00e93c0831700740c54aa3803a4eea54dc01d277d2a5e00e92c487bb00741ee4a95803a4dba546c01d26ad2a1e00e9232920700744814a85803a4d8a541c01d260d29fe00e92f094ef007497648ff803a23fa52dc01d252100e600e8038812300740484a57803a1b8cacc48e58dfe2392525c4691dd1291614492c0947b0a241428f0a946b00743a98329064e09c49dc4a29803a10ec9a94a25811e1224b4e820d07f5287e07898ee94330c84a554a0187425f324fac7591859) (q (ReplayFast.packedGroup 6 0x10a42119218903320647f18fe7065e3fa2698cd312022406419a916a9a634044198832f1ff5143636586cf0a1934ae69897871a55360e0a88d82a0234584808833723a541fe017939e9fab0c1c1e44dcd8876373277dc25322713b3e7678efa9beb014c6fa414982923f540a68fe6a0e3434c0d89074a0bf08e411a91809dbf052c0ab8edf20be420c935907e9e6f4da40a581570e2a41c278ecf371e393b3e0738ece9df73b3c07580e31df54e8e01897a0a74319cc3408c2083d707ac1955041837e415a710c7152081355eb0f995b15e534a600082a91aae39349358e208d0747240dc90768cf71a0c344867b1a514d8e1269362a32b476c84d835b23294e7e019818ea7332a8c043821aa6d3052c0ab9084a553048c53b50b18c864e7a820d041036206d485851c786b657ca81ed1c726d13d6e0278f5a9ef33de40db903c9eaf06ec7ab529d83d600e28e3d2a9238e4a72874c0e9085a4e2a820d0e9037241029b7c04101d24dba836c04f20d93b2e0738ecaa6d34da47f64e5f9cbe3b2a81ad035036a41f29cbc1b10372439a81bd08b036a40da179c0e705e53f760a88fdc9cbf03ac72f4f378e2a3cda055c0ab0071079e0f382190c8a1d6a9bfc2392bd646029b7c42527154dae1428af2a6d31c547f251c7899e1c548e35367849239b61988e6ca6cb00fc32684292c054a7694e8a2f20ad41b6029805120d93d6e028804d1eb54d8e1239164a1e701641288090a0c3418482f833720fd206640c8331066a43ca830c331066a41829acd0d3037a41d2056c0ad09914d4e358827504da2c929a7c03d2c7d4d2e1268bb6a6531094ab3414982a605440a4904ca2bf457c77952b3884a0fa2678c05519e14a3e1a480c89ee308fc87d474f8e9e3dc2933c20b06f60d3a78fc25504b20d3a767cecf01c203a478f4ecf9de603948854e939d263e0c06c8ef29d933b3c93380e501be3b22933cefb01b23e3a767c0e101d2036c76751c7a216412c2168a2e9ff306dc0dc8faa9fbb055c0a58fd69e17015407680909d9753fc7fc8fa49d773aecc0391ca9d77180c2ff91c69b1f363c7a64d6d886e35b2759cf832096070c8884e9381c2036c7654d6d81f235b2452c8a509fd39d61ad96809cdb054cabe83789cbf03747c74e1580b610c40484e11836e4102702d13900260d5a6dbc0591b6d2c863408673164137d60268f669bdf0a1c9334dd981ba038c7644dd58fc615e41dc96c49b9b17ac2bc4db79ac600e40f183569b6306ec0db8fdc9b5306dc7754d8f836e3f6a6b6c34908f5316632286ab0eae2c941aa412b82a204ac95980b8801f05440074bbf81e64bd25dbc42f2cb5001e9b980070169205e07c84fe8ea715240a246b5934a04fa21ac6e12fe104f635a813d086a17ec9a98da9033206d46f74435827a1ad499485ef1d7636c43018ec3086a594a09ec6b5265217bc09e87531d76180cb158ec28ea717bc2fc85fb2c563aca09ec6b5027a39d42fd8e6c827b04f49a7813d0d6a3aec30186011d863b1c092875306a6205c9a28dd4902f3a4c19881510d821ab478581b70362204c74e8d8f1bea217c1fc819b1cbe0abc6b6828930c64a3a09ec6b502a24ca43d087a50a362edc75d86031d8614fc6ea81051d2658e44058817036e04f474e8d8f06b60ed416a8e46976f17e42fd8eb30a7e06e46e64b13976e2efa35ad34b1c3a38442f98e191c2a4ca43d187a10d821afc35a86ad0f3e174c2e68ce918b2347c264853f1b6e06fc7048dd907f2066c70282af07462c4a9abc1630af14d4e2fd85f51d6d4d3e3d185ef0f42338262cc7a30f421e9462c534b8d6a1e84356879f0bde0f1c39387e298b3173462c53378f421e8c2f653358d561aec24e4e159c3a17dc70a53298d6a1afc26152f180324b7e1a2875aa303092c126824123014576198833722b949f6aa280c8955355543fa49f5858e201e128822e87ab5b9c2e183d488ff0a24aac44738aba27421eac5dd0fba1f7cb7383d508e609c43dc847f07720ef455490f103364f441cd96cd0b730ca44fa447fadce1f7c1ea84730ed61f742ee87b90dca490ca17819b030243c41e18aa92ed227d2239c6e50ed61f7c1ea847f0b7211cc63d8679323116e6c898cbc88e717742398925232111ce2ee86f72dce16a445b8473266a21b223fc3d52dce16a43ef85dd100e02c487882e70dee5d4c9708925124622dc9bd927d08fe21b42dc527d997a21b463d5271a26640ce7e18877836e4272403d75325c22494491937b100e32f42398c7a900f11fc23985b98b7231ba239c89b09a6201c23945b98ba615749388bed20662e7223fcba917f240cc64d43d587aa5b9c2d487dd0fbe177423f83b924fa2aa42dc8cbd17522fe43ba95f5193604ec1b5937e8b731bdcba992e1124a248c45b937b10ee16e45f68b9d18de40ce09d94ca8b7322dc37b86cd09a640cc38b85b905d2556497845b98b722d3243bcaf918f621dc5ab4aa98aae0e045548cbb19aa1ee45d78ca10c4e15748f34aa98cc62aa293ed4cd07aa5b9c3ee87df0bba3ca4994975325be2494491884526f64cdc9a7927d250319e465c527d9e525d4c96f8925108a4cdc49092f712464dec45b81730b524d2c94085cb24f94d2e79485b926962b4456092fd15e94d3e5ff8ccd175e4bf45aa534b8b721b3c17486790e2e134c63b533799aa) (ReplayFast.packedGroup 6 0x555689385fd224954e689585ff2401486e2e4921aaa6718047e0cfc1036e426aa8fc7192a3d4c2e371930aaa63043c66c53658bf6180490b4c2f974654846174e2b99ae16c463c48f580024d9447a8e2a9e233c4476650cd9eee0adc866552b866a0a1c55f5529996216ac63d53bf80020f8406393beaa43174c929d5a724a65362a8fc71f0d8949f607c927c815741fc9d181190155547621d8726a1cb439489a5511a13e06dc7e250e5a13e06c4872476d8eda546ca84c70309993c8e07380e11e4554060b4982c9df310e477c54ff88520002a2ec7750ec65c941b5945ca9eb1d8c5d954e58b7a38eaa67c20b0121532616f83b4a98f4d44b6e54ab80aa016c26254a79fa606cc876432586460c9413f8dc0a93f1d9c5d4548f8e0662b2a46d2e3267d4bae370983289f313e4464512f8c0e1fbc3494feb98562e449758c3892d74144897912d12d63faa9acc41100714c5e3659316a18707047c4503fa6b23e8a7c6c3cd083a10127bdca832f813d9e92a85c49eaf222c2024beb97d63e3482a81bd21852fae5f58f7b036e40fa5f5c1b303623d9a40dc83d10362fac0dc8f56a2a3091c126918106b24542704c44d30ed37a66f48e08a8ef5eb467550b98dce54fa820c75f2811404e710903521723cbc38a90409f7738ec9c24a358eae28d27c3cfbb1f0d36362db8d8c97370394cc0418d831a404a41ec17310792c1e5838b9aa31316b48c44eb99d72495274fce9f1ac13f8e2168fe2a5f3115497c4e29886e579a11dc23b2a71113e22798828edb1c0c3b6469d8c561a724d0c9a11c5126fe22a89bea8df1be4bdd531d8c7e4c721b3c03f06cd35663748d589013038440449018b9a24021ddc0eb07750fd63b383f4963f1e3458f4d978032365a6c6c7a31b19368e3778da29aef1b0c6bb5309a13e43940df92169edb5c047b693089bd33a740da8de8a853485cb8081b9213d4216a148ee29edb06e40dd8f6c9eff06d40dd8f7e9f633ec40db9084a8c712cc6d9545fa37a5e94882545b969e2d642d68b4c9fcb44040a98fe49f93014c0268fc8845708ac16e53c580a64f124bcc979144d516621c8bbaa8af1bac452537f997a099c66052b7a6fe4ada94bcef72542241a855cef7050e43d2330d0ab0cc241ba844d29703d2519a7d9d089036e3eca788c2b71e2151560639384a573107c95c544f889a5e0c261521b99ce347a58cc42d0d1d13c62788aff16313cee79d922d1e8a11a490f51c9a80e5c14646d2a52b4132266448c8ca1170f8400082d905a61202608c10f18213cfe0ab814b2115383690887152379258e70689629e77472479d84671e7d4726235846d2435431635486b105b93cbe8888715228938367068f2ea17342e438a90c49f9b3f3407480e723913f3688880eb2289036e07480db1f99513607380db1f5550f60ab814b21114c267e9914b036e42da778c28505123bc280ec77f0f7e4c242965013ab4a08dc19183509ffb4074809832f1ff950de0a89012a53b016cb528413253950d637b8f0f281f565438b50438d921b3c5794eeda2e2086a76cced9281e06d40dc90429db3431c82d81bf229539e67768ed9037e3c02646ce79191950b61d28fe6a46700d41fb51079de643bc883926b22053fe60ee855696432c845794eb3a466029a749cff91d6537666ec8e929ff33fe4bc6907ca06b40d4bcb4ef98876128a706c46b08ce3be26b2ce0d1ac94dbe1d7942e9d5300049c5936f083a3aa2a15c59b2eb54e9eba58518a73f4f640d750c187ae1462802c1e9045d3fd6226908e9c1b3834802832f1fe936cec938db29f1f65646ba4dd981ce37627bec6ef055d3b2e35499109cbf3b2c72f4f6985425f4a708cf8f1ed206cc7084f699efa06c47b45057a1c23f040de909a94e70e8c61c4a1783da285c2d58a72865716ac58841ed94162a042d78a6483d707ac19581ed05bd411628197be9f0701ec03b85789ef343047bc81b303623d927b9d0451f053d767b99057036606c47ae50579f0606f48254f8fa0ae3e3c0de90c4a08b412c0de90b893134e7c8228989274d18c631891baa81f43b4a01c1b1216d4fde25e82c70ce14fce2dd93f69c9f041472740adabc202b29f7c457089a17129edc09f0191008e3588022a07b397c81e4453894600c422994369bf338ec2ce8df8a7b3165c2e253d3a782068c99a53c5809e42a29e1d1b5220606e483953c18d561aec24c53bf8d561aec250517186a645c41a752a98eae1d5495453bd9ac60d4a97dc7db0aad38366b28337066245426fcc1870b364bec3ad4c078c82386c6ff8e0d1b6a37e4cb6852706b6301a6fac04f1be94eee21c9778a743023c9d053b986460d529dac089010a15da9d2d18120da1fda78ec04100763c729d0c08b0aed4e7e82290429c43388481a5369ae9e4e8a81ad035037206c486a52b7849a092c1239150a433023cab24c1ba742306c33c8c1c8c6318c47e24e9fac1e3a7a8b5c157256d44e61289138a2c31aac35e82b0a2a70a7415286c4a1071aac35e82aea033440c38a9124a0231abca2d4fdd8d52621a644c6810cf232220a4cfdd0291401e427870f313d0d26b578349031d3fee54184c69acb454c8d18335200d2f3e716926b1ac92b261d18ac8973f2e8c5cf85ad17410a7e153829e96e71c4c5b98681179d3fa61d08c389fcf2c9c1d08ae09fc7))) (q (ReplayFast.packedGroup 6 0x1c440c1886300321e8c1dc83bd171a5b9caa398090d6237e464682de971b02043f14b4380763a545164ad5b296337a4fdc15b2695258607c93da9207053482c48d796ae15745a548639e7255ec0998817035d217604084570e661c44a5a87e28fcb3c3c3e147a98eca1d9c5d547339a9a0ed233fcf290f89199e9329562802f17fcab240039bb237d4001842f2656217400b8fb28a2f446c19790f688ff17fc001c00320924154826904703c2056caf94003885e053c001932b222e217400b446598be33549298bd08103353404043bb84ee0eb4b4b4201886e10cc1ef408181020804aae86e12fee0314c6b84510f462584b7b87030dc21264b3280a104fe25ecc7c929b21121cf4b7c420189ce02020e3c20106a102ce1d183a51721020604081ab0352071c05941e786a256843ac8ddf0b49028636280a10f8d02ce05996b32a36079c192c3b90e9d096e631920d0c0244ca0f3c7a30e0602cc19284572a36131cb6685a50a2e1d644aa85c722521f7412d835102662cac0f3808519221f9473e4325861e559a12dc5a50e860f24c428727254a1ac4a6441e7aa365acc89487dd1656262457d8cdb1c223de42338c2e838f02040d587a32aaa02ce38184570dc6240a040c7a31fd6096c2328feb04b625540e381e700321c0c2ce81832856171c89481870f460c9415a8305079215d423f8dc70d8e1b741c680b3287a652c57e92292166472c04083a3009e27ec1dd4651845a0b7a059cf0f0f8624843f686510b6202cc37d8bee8ca31d84a118cc681671ea42d88c2b01662b9223fc57512aa1c0c2ce81832856171c0b987a304ba0b4c13a84c719d6104c3c7875b062611fca1e994b228e42cc0db8fce88ff235c787989b18710c96381832504f1079e3d181e708cb0ee44aa85c718c6416c91641e78e0625542ce81870f46079c18283258e421b1419287c706a1079e38189550fba0f241da90050d621b740f3838da39212f420982df045a33aa0f3c6dd19b6334433a8cc8838f096c4aa85c722523fac0c187dd2af62cac0e383c30772079c5c78c6283cf0da43818173071a1c9caf790c52a36034412998de838f3fac12d91290fba2cac4aa87030b3a171c0e38b8f0d46119418283c90fca079c28e82d304ea131c675841317ad11968948b8f04f20ef46314279876a0f220f3cb8f24c24c148f586d915a9071e7f5825b0fba060cabd89550b3a1e8c13c8305079215d43818955285605cc39386b10dba1dc41fd81c703ce0b5425e866c83cf131c16f81eb0cce1d6a0e3d2b70e061c9c36e89550b8e44a45958733124e208449288d9056a1c4c3c78b43171a079c46b990f0196546c0e38ecf12823aec76f8fe327b909e689487dd165625542e381730aea450c13c83b50f260f2463191331ec254ca12dcfeb0306096c27684f315460e260b392a706f604ca12dcfeb071213cc55184ed0e06115c0c187a302622a14048871f2a3e096c0f2820f0b4233acc2f942c87130e2422b95cf1fd605cc3ee87a308ca0ed4a8f82cf04ea16842e384ab2e0a218a232d43d32962cac8ff43899fd613cc9ed8aa309da1c0c22b95cf099e060c0b987dd0e261e8c8fc82b5060a337c38f951f1d66097416782750b4233aca1584ab07be5c141fd878f0712006496f86548713174c39989270fde2494b598f5b02662d0c85881470ca20e244a084650df6174ca4e86051d2a11fc7d4446595f61194634839f17b9119637d86391bb21e64617867f08ca61748af51f9876a573a7f5c6e306163fac802c7030e4d040606181009fd747e43ee986506d205cc3d1845726461c0c27684f329425cc413793eb07f65b342d085c7076a56447f590050cda218ca1e994b2a22451a802c25320093fae66f82798e66450c49194f50eea21e413c879497af30e41d08bac90c72f5c4318fea97af1a8ca9094d9267e2f5aa90c9210fda4f245ce54a18306115c991826f0b4233aca16d42b24ad47e618583c90f46115cb9883b487131ccc4909251071230fa648cb8f23f1318e909920f0c0644d23f2c6c70ec250b45d847618ebe1f921c6c7270dba1ccc491838d10f2318c6258c690ec21dfca5047338f8653643bf8d04871b248c490887924a20e34648872f0e662ef4a508bb0971f16c48f58b8f074a2b528f5c3a107462afa648c31707192fbe5f78c91021e30e246bc703098e0ff446b8727043a2ade35882de871b247c55b838c968730e45918bd92a4234ea12dc3c9059e096a59ccb7516722d0c0878b70a28731a45bf952f184921869df93848b271bdc43085928803423479591f1080247aa893d143229525564aa9126a28717c489e8f0108024172894d1f9228513f627e9128aafb44dc90a85ff242d55ee044808d02662a8aab2d5110966483aa9cd6b3015606a2a1ecca70aba3372916d1330bfa44c282dc6010bfe48549069555096606bcb599032870b49443f68384810350f4040905aa25347fc89485f92405450e8ff91290c0647ea893d127245a17e42fd9228a24f451c8a585f722852556abd895489fb449ca9c44f789fa13dc04855558e3255928fcd5550bfe18048fc556984de00e2916d22d0c0648ba819c5ff20652556ab4895522914c8e3d19322aaf717c42fa85f3228155a62ff86012455559e3908e7caacb1c7c90dc0f91cf9339e673921b1a0d449e2f885f5224d) (q (ReplayFast.packedGroup 6 0x60413895d71b810b7e9c282df274638a226ec1af0226217216fc30b0e260a040cb80c309ba0b7c276837b06fa024226ed1cf229648bc90f903104960564073842f00820bec960884b0012203c093447f800617b21a3c003270a1b8c2f68719068e4a642ba84a91ed90d1e00185ed09fa4e141858713050211fc323959105be0d1c8f491cf229648bcca88249085e1a4216fcce705be2c4c1d08c4c88ff000c2f68719270a0c2c37187130502602467491e91d8e473c8a5922f243e055c124953901ce10bc02082a325810d1e8f48793245d0b7ead88ce707422c4a167c4372d5107a621b84a0802f3aeca7c80172215020638892cc802f17f48864003802e06a40d58b8d24c6000c1e183b90102546cb59874e8103059cb739549068e553408b4003802e2e3493196e7035606a400183c90102546cbcd802f29e6079c95e874e8103640ca184003802e2e340d581a90006353493196e72cea1d0ca1887bb2a361aa43589675270e5acc1de9129076a0b7c95281e901022bcc1428ebb1ee507a64c48e110bfa180487b40818c9a3de200bc003002e0ee412d401780060b3c00b800312aa166c0c381831a9a0f2404086e71b720ed413a8dc681030f24001801712aa166c2ce8187010207a43f186eb1b8e12641698bf4871b19e461c43258ece2ed200bc003002e0b3e1de825b84b6318c2fe85ff2261005e04080172dce1f8a13cc4232441005e00b8197000625542ce81831a9a02043f181e931960b3caa386b108ca11fc00c89550b3a632c38881970b3644a43d1838d0f1e1d6c1a28279064a322475d84d3221511fe4aa859d31961c441c68b2088cb33541c4cbff19b2043c61d42cfa25255ec09983fb0116086c1c4846510660c94167446595e610063408af8871333545ff8cd9021e2b7c62394d310650c9651e86031de10b3e75d910684f320cc59041eba4d20aa4aa4826f2a0507a639983c8802f02043f18017069e552477680871545005e0018955010206bc1e4859d0306353400b951b15464e6404294d1076a1c4484781eb03d2104ca3b41e981120fec26e81491cbe25542e39129250e07a47ad9181207a3aec59087151f620a146988bb722f507a666c8ccd19aa19d42328b1a802f000c04087e3079225542ce8d4d31960ed2001c081064a000c93187e280070c940408003096607a2001c00307860c9404081e9059e06bc00180ff03060c9404084b109c6005c1c4827908a21e8c3738d590d8a04cc13a928a87130c8c098835104aa024213cc3bd08a2138c01b84010962171c0d782e7030605cc2678d4d07ee04ccc3884a125161ac4172822d052e0e24666933f124249443f6827888035b9c37583f70941005e0408d4d064a000c16784ab0b3633ac2278bdd090e114425887a30d8a097425584cf035e5acc6fa82e703060ef43f18b63306a04cca81873d028e19a423f85c7002e0e24200447f835e5acc22f8281290211fc00bd43d002e44ca23fc5c70cfe24944228401286a1b249748b39002e5bac06692968803333466a8bff2a6265dc62f42cf8006060c19280810f4629ec5ee81e9032e031c53d845f099e12c4255954504ea4a2c0a083bd059d0e268219434859f25ac00bd0332ac9000e192808103d20c9400b84510102000c25086eb0fc509e65ff8af7160231949278b98800712ac25885c7064a13a427180170802114404087a3090e1b140d78183071235341e482cf035e5acc0c181730fc65b9c5b19835026659ec39e89a92cde051c338894104f250f4aac87e5124249440018b012c4a30ea001d1811bea376423f800284f309e44c188330ca22be2419c8331e420a348ab4983a3aa463c1ad909490670a241428f0c8ca32bcc340953115bd09e65ff8279184265dc60e42798d022bcc5f28c1f311e2e2200bc3250102005c0f4d8af0fc5005e1928081032e29ec200818708be133c6a687a3096212ac5ee954504ea1f1c0f4827930ca0ee4328801712d519468dc917510660a148f7440183064c64c3880c7130609bc21b81af055213a4a818131299d0c9604084571e7210040d481ab0b46045c40b80f90966023c0d581a901021944064802f2d660c940f387e32dce0852328d5490fc5100632884010966218e5e8957c880319440408f3903061004ab192a30786023c5ee8b4310c6199c191871104ea0d440f182e49687115c3d182fd04de2d0c0f18f13026606bc15286c50e1208d25a1c26f08ae1e8cba48133035e0a8415281ef0d8a1d64258859e880319440408f39030605041e48b4312c21f8c0d796e72ad6602420095593082605481990aa88035b9c2004c2f85d22d6a5f7c68117f510062008f33240a49ac8ba4bdd88ae1684675859b24ad2d0e32880811e72060c0a084571686167c3a194312afa50a42e98ad497a32f442fc85f122692f4690985f522652d0e04081830ca20f2442e8a7b08ae1e8c2cd84b109560f7c675826f0d8a1bb43f1485d835e55ac1544833a13a465c8f79021106645d2328c0811e72060c0a08d4d10ba218c19683b512c2194425980f3095e0fe416a85a125ea0ee40ef970516862e3e2e985d1194d2d0e8368b8f224e3c8c2ff91e9168627ea5c7d14923ce3d0c85a922523423cfc791803b238d19466a683b50e22115c5c7974f0b4213341de82750866194420c4b8f810212ac6a6885d076a) (ReplayFast.packedGroup 6 0x3b56682836b18193b4e3af98bc86130c24c604ec79962043c5fb42958d9e0ba412f82949a5f556c251890b279d34ae6958d2e97735e045dc4ec382c2562a75fc75f187930466088d0e84c7098c66d4ebb8eea60ba75bd1f723ea1484848444b8896328a385c70b045a19c274ac5210a3e42a21c3c3872f850d8ebdb821d06c522163b388849c37037cbbb4e19a1a247626fcd0bd037e413a3ddc7bb226d1cce43190be8ca319442f887329bbf02549ea4dc7807a50fc4e44b43807609241448b429b870064aee4dc1849645426d4c00107c24cd2616cc2d0b490d0677683410435356601e803b1da933a63d494b099cf095c1094c918eae65941ab4c8d90c216c4632cca50aba336a430c86118dd318e39292f498bf30f42ae8c308e471c8c8984c4d985616c461f4c1f974a15745d84c1da5e6522a5fac48722652f964d893a327792f76871909d037a3f0a5e8d2cd04da58025a1c0eb1686134c9604a45849229125ccc0e304922e220f2c1e532690dc61b89132972f10dca0c4b8d886e5de21c7d581071e09f4091803897130a24400891296c72724a6f891287ef0fdc85c94188d6f1abc35b8726968703ac124890696433f1c87381bd21412c4e5898a468e671ccc8e74b1b829e05540ad8fd6962716c45024aff9fa206cc8754adfae62555256ec48d027a560a4d4d7ef21cd1eee3dd894093070c147b04941a72e40ea431c1bf20a121862ae8c7a8e4743840d8909a8e3b1c7439147bb8362428227ec2012ac1121ea3e90e286e3438c0d98fc285bf36c47aa400385be000c71e83710e821aac3dd8ce10bda3a447628861186a563c1d18cbe86e3000c16f8ce10bda3b1470d85ff1d810b7e71d800380060b7c65e87dd2dce63fc65d42df85be0dc46a68ce086e30b7c2438371263e06a40d596b32cca206a1b8c2df1a9a121c00184fd05be0dc40cb87e31a9a606c9c248179e0236a4769480f9f8e42840db91368dd71e941d682fd282e0f2415490111fba4b341a54371890e000c40786eb240244ac80f837123fa326c2ba90971f0e148c25791f686e30564074842b001e074cb4f8827105220349bb91ad0ada425c1b8986523b1203e16f8487000626c4c328c9b17f204ec1dc90a08dd70b7c6a686eb0006563c65f83a517511bae0d782df1a9a515234dd7e519c1145e105893c89fb48bc65e8cc1197e25aca138c9a89e30bf406a448785be35342f6447fa24242340d890dc88f31d7cb974441890e11021a3cf3727150c7e1a3831f074a2b721a3cbcb172e0e8c563431f962e0e7c62e42df80064dfa0f5c767062e11e2001c2df08fe07ac00181ab035225543ee831f068e2d8c95e8ed8863f06a437689831db1000e0f5847f05be000c0d58ce9101e06a44aa87dd14f613f4b738733063e0d1c5b192bd09e204cc01982190a2e166e8759149036242d2278c7330116086c27885178bfe556414290f889e3218c34d8af2868f5a0c07c8f39102e546c0648433099a00b4354954702650c7e0d489550fba031ca1895491e72205c099808f086600ccb37954d1b86632cb3284cc83d711fc16f80030dd6255427e87dd2dce06bc089831f0b36145c1a3865103d60a242789559245d145e2cd81af0226255427e96e7086e0fec1fb95e316c600dc09992bd2a06051c0b393c519d24d8c01d914b245e45fc8f480e112810c7e0d7811312aa13f43ee96e70a2e0d1c0f58adf063d0d1e08983bd01fe0d1c0998b632a92551cb6f95630cce1abc4d44347811a515c79c431f868e13f43ee96e703d61ccc1448af3063e2be256fc5f50be22bfc77e8289221926a6219984324ed218e90e864d22f9145e0d7811312aa13f4b73843707f60fdc5b19421006e04cc4d481672a06218c2fa85f10a2e2c4a431cb63035e044c40783470266059c27e96e70e660a240f59559042a45f48f3832f15811bae23f880f08fe0b7c3758adf08fe218a56fc95501f21e7c1e485751eda12d425493eb1d66632ca8646eb88fe0b7c00186eb10c70ee443146eb832e25543ee8a7b01f2027c3cf83c90aea1bac9f584a9096a0b4cc65927c8dd733a40a487330dd60a8c06e8adf2292417488f913d1fe60924213971895bf17fc0db90b49307551c95e485d829e21724b5c5b3196125061978bb690bb056c826483382ae052c8434691906645b479691b085bf1a4416f96b30351138e18784e28fcb38643f28eb68d2311fc348880f877a218a348c2df035611fc4aa80f90352203c04e84b50d220f2426e80d502ce546c13682dd14b613b43f1469188fe0b7c0d5880f0006255425a809d01f233a406a82d30d2243b4a01914a8d23255434895452709203e16f847f10351f963018ebe8e471c8c185921a8e6747342ff91108dd73e542ff8fd08d374734142917c8d233b0c2ff8e1c85bf11fc16f84dd12a919fe142859d9f3641940db90f889c711343818435061a385426344dd89ce1f8a16fc2df08fe25544b081af022613742ce818509c603cc25480d5075a4f5c4ed95d70eb21c7c01c820109fd167623f82df12aa25840d781130006610c2ce4651a39e472c2fc910e8b3b11fc16f895512c2137427181ae8b373d147a085f91dfd138eb598f6c89bb000c9c243479e0217fc7a1432b8d360cac57442df8fc6000c16f85ed12a90b7e273830b0dc6000c1a3847f09fa0ee426e82df0f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c9ec90ab055e42c422f84ab0966423c73483b905c236f447a480985ee06941dc8809095612347518e690cca256c84795f12c6224da4adc6bd0d560aaca8d935f1b7a24de7038873000201040e887f3101a36840518de690130bdc0d283b90d661af43ab86ab0e4e1f8c4048357211e4c6405e85c5255256ecadc480985ee1aac35987270fc638f40d283b90d7a34941558937222e55d416e9665101124de3a498450b8924d67098f8f11ad20266c08e99063d199685c87e285ef189431081dd0b7e65bc2f780010c7e190417b8935033219941e188091c1e35447178dd708d2659404b8c8905024dd2404cd8532de17bc3ab81d103a6209c1de9373101265941a892bd1b6666547428a8f1c9120261408d891abd15ce717800107c218fccaf8e230ae628344044665926a38f40cc82f70b8217bc54486651aa2380c6eb8cf51bfa2e646ff46659b0a1af435582af1d5665bc0e9882726e6199449b95b3230239240288d551c6a244c6ee49379b0a1aac35987270d7a0abc755996f00020f8431f86410c8a1d0495e8219256e256c7248d2b134e28f41d0893695131aac35e82af0bde00041f0863f2c6a34a46ab824b0c1e550c35586b30e4e3aac710895bb2de18fc6da8e491cca2a2249ac2f70b7e16dc3ab893507860d4ccbd964d0fc2269a49ac87332de17bc000804107c21af43ab863f0d5619143a08eab055e24d41a98219256e183c3ed895b2c9a355c9c58985329217644cd49358d561acc39386bd055e423c6b5860f0fb60ee44c299490bb224d46384a8f800218fc0288e371c3e2a3c7214e278c7e1904b1342f78eae18fc32281a305ee53cc1ab87e11ac30f0c5e942f78b7e183c2f787e105ee285ea8d8d6085ef3aac0d1887332de000402082812be201ac50b9665056a0bdc9c582f300a238d250bceab10e665bc0008041142e58cc9c54de5a11e0d4a6c0ce031bca06cc6c04ddb800201040e8938a9b3f380c6c081bb1d2135ae6d4800107c218fc320995f0ae632246454a179f1e0bde439996f19ea0bdc6fe41ed83da285c9c485b1141135766908a1a93472614748495b8eae0d4c6ed8da900020f847268d9f1c4e3574caf952b1cc5186e00087570c7e1914a79819d12b638c430d8dac930b000431f8d6b24d638ca2b9c0010c9a389a1aac05900ae1d5c31f997b06aa59344c2857313453a1612682411c6d20260008d5d1bca10a4404466580023a146ae86651bc9445e05f819b2551441e2dd986aa1ef174cca450ed8d7a1aac155800107c218fc7468e5b1c6264c49b550eb8002010470b916b1ce13666000804103a2366ca1d92c11b3128f631f8d291bde1c5451e50e1850a0a246a950d98c8a190c2e28ceb03493a7ea8d8e9e9b3705440ab8d9aa1a359345d44cff99fe665471f4dcfacbe06c495e8dcb9b96180c6e74df79bee587ccb08af2a123015c02a8db29c5b49ac7164e2fa2c2000431f90909c5b38bc3018e2ca17b0ee49234def800218fc6ae8def1c4d3bc635d86450c8617149ec8ef119d53a2674485f91d2142e63a487550eae1d042e285e90b4d42c60e88dfd01c63542855d3d9033636a26f6c5490285362600096572c9637b26c3d66b1aa135d66ba8d870c063622847c00107c21aac322825716493aae0e88e0f01d637f2751ceab0001392600080410fe64e2c9b98e0f1bae5a1c6a84e239c0605647444de19c92654c1218e229b6b3a8c6da4d85a11e37847094cff80a601346c2487399fe21ca854cec51d6a17ec70b50919bee380c9358d5087571acc35583aaa11f056c0ac8dfe9c93654c7244db59c26053c6da429f80f601d427f40a1853e02827b8c2491ee12f6e5ed8cbca113155c0015087997a330465f94a50ec114ee35986ab0a7541c638293e0a0cb46fc2919076a0b7110c9ce503d861a13da3e3c03b13f50dce1318c3e84ff1f1c9dc827e85f3092417c938106e514ee29d903ca0b3109496050558f464a32827d431077e599a826c4bd0aa941267ee82a920224b5410b5047a0e2441281ed51d26ad40ce86c81b1210d408688a835b21f93eb67d69112a03f0234047837ea037535465d4fe39fc646ca807c7d107913aae20e84271d55240e01b83f290bb3edc84681bd21b920ce42e88331206446a802c4ab31b53fde32087a308ae539a7f8d2192dd13fae94f92dd04353f8e38a91fa9faf0b4c2604fcfa3a242341ad918c9f1f3e3c6fe4fc3849a091c8ad4f199e32055ca1b4f19a23a054c7f846958bfe1a52575c5531e321d645754c218eea1e046104fb38eb215527d8d18d23520adc7db4f3d8486092411e914c9e1b541479e8f0c9f530ca40914f9b80722abcc7d4f198e7a1d0c2a94c218efa3082101d5a90072080c78c4e9b9d3628ea270c71509c13de63c9910c90bb056442e4f7388760aca7a2d1ef0f2647427a1d5a525764b5a79fd15d1fee0cbc8074f379e6e4752796c0291e592db633c868116d92a662158a988ad710ac2b54f3d8bf217dc8924f37a0360cd48b64f2d84e21bb47ee90110d893ca69008523212d28ceaff8cd4808b1bbc02248b98b92134c45c42f7946e28cc17b4f0da3fa180c8954d0d98d22c9c66a8b7f184a343469d4eff8ec63cf2474c7990dfe097c4744d498eea1d7c6a44c2f985e2bf277ec51f0a4e4252778c05500b654222c9c5030b253b7e31c86fd13c5) (q (ReplayFast.packedGroup 6 0x2bc0149965134638bc29d83c31cce0d443eb92bd0aa6338229dc02913461f74000863f1ad6342c2fd8bce815f00743a4843d05ee1acc057800703461992057c725015d10f6003819f087a00a4003801d05ee170c0d181990a9e399c3ee800107c21aac3228d0b0a762c9404794ac8a9f42c400083e10d661aac32287272c86244c49b8b25047251acb178d8514ea392229dc00107c218fc6ab8d2910123a2221ec007033e10f4003801d05ee000402083e10e921d5435e87570c7e1aac32286430e8242c40cc82af0b4e1994733853b2c6a2c9410c92a51b0a08e4196812f0b8a00e454d845f012612bca7f854f1c7e1fccb5986110fee4dcc41480b7180e074c2fc8d668a771af435582af0c7e14ec69489a31bde4384579857315e119963ab87410eaa00743a480070332169c17b8da90b89184600080411ce62edc7604573800217e4cb3443d8346001e21e83c7000d10f600387570c7e10f401481a111ea34a41ab8def21c20f14b268ac0887b001c00e82f70e921d5435e87570c7e1aac3a0843d055e23d469483571bde43844c28e3d032a0c7c2d383c52c9a1734562443d8342001e003843d0052659464883c3126910f621e82f7003a001c3a486b3034a1844cbd8e2f1b365124717916100020f843f18983060a1c94caa8dbd2c8658cc6ed8d9f21ee261221ec0070ae61c9400385730fba0bdc00e80070c7e1914a79819b087a15cc308964d0eae1d043aa87490b4e0d5c35d85c51752445cb178e0b0ed918461e180068ae718fc32294f30eae0d5c6b0443d85ee1d5c3a08755003a1d240cd85a700521af4003863f0c8a53cc46f85c4815f51243f140078002010435e863f0d5602bc15790b111ea14ec6948def21c22bcc21481290c2219343898d531b2a0bec0a88849000e5872057c01d05ee1d243aa86bd0eae1d0405788f50052066c98c85a70b8902be3a080af0eae007417b87490d661d54355819b0b4e19942b940af803a0bdc3a487550d7a1d5c3a0819b0b4e10f405788f4887b1d5c3a08755003a1d240cd85a705ee1acc355843d0ccb1c9c24687dd0b8910f635e86ab0556007435986bb087a592424684332a36133221ec6bd0d560aac00e874905ee1acc1dc87d30fc6170c50b40af80524c642e2401d815e0f1c057843d095653fc67f82f7147a21cc73381a30332361439283bd12b66594140802905fa1994caa801d08be3a1400a8a8892b710f451e88730eae0d440cc92bd28c521ce51e80af087a650ccbd872517a5007635d86bd003910f605783c710e610f22b9c75706a22f4a21ec0af05ee00041f08a3d0246068c0cc93d30ae65954cb28131134a2a5c2e28a9b00020f842f284bd0aae10f22b9c00107c20bdc0578e3d147a048c9e981990346132c7b3855689974584717875706a2132c7e185728997373c18f412392b60ef40cd8a77312a1d543ab8123099636ca53bce990eae65ec1a990d0947b0f0c05742e182de3902057c2f705c202bc0d181990b7a067c51e84b3153604446d94a3d80521d243aa863f0c8a1f5c49b82150432023c045812f153617b425e9906926f1aac35987270c7e28f2489c6ab0d661c9c31f9635147920268708610815f0b840cf80ae8c2318fc49b40af85c20bdc00083e10d661aec3558199015e399c2ab965327a654742e298510fc502be17081a321621af435582af03320bdc31f8645015e12ac75186111b0a20243898913043204bc2598a9a92271af435582af000201041f0863f1a5237846f790e115e64b0402999248c230bdc17081a3033202bc2558ea321621af435582af0002010431f96351cd214ec694824b1bde4384308871305f64b04424815926e637c44898d668c2312ac7348ea303460bdc3f187d10c22117c53b8a89920e357a308c19905ee42e2057c6b30d561c9c40486ab0d661c9c35e82af0c7e58d40b38d291ad6092c87087e30fa218440578db502223b92308c6410c2129deaa18db4815f65bc858800100821fcc7249373328e361ccb48d88803b007425980ae8a771af435582ab00020f8431f8df685c314ec3ee82f705c214ec01486450c7e51ac10a8b1d0b86549c74f8a3d9a5235ac87089379cca2bca29dc2e10d661aac29d89372a3a0aca506c1531b8d24de35e86ab03420abc3ab88f506ae0f145e948f58eae18fc3228de5043114ee17082f711ea14ec35586b30e4e00041f089372a32436249bc19b28c523d617082f7101224dc17b82e10fc620240b78dcd11ea256e85581a491eb0b8417b88f50d7a1aac15582e105ee625488b8e9e926f423c84180bd0336625495448f588765582170c5c705ee1af43ab863f0d56191471e82e103420abc47a83c506a6086449ad64d0fba269a47ac6bd0d560abc0e685a90eae18fc3208645078a0d4c10c964d175234a46f788f5099e182446588c90fda48dc49a87d932924cfc61c8ac917b124d631f8ce9176523d635986ab0e4e269a170c2e110e71f7471342e185ee00041f082e1101221cc0cd95191de121ce35586b305ee0b844048727034a123407c85c510e6546c064802d1b663ae40a248738b8e0bdc1708809034a1aac3598727091a17143ec85a9210e12ac751871300020f843a0875706a64adc31f828125a202f41ac8a771c7e040c25998ed0bca366449a4809a01e1f8a170c87305ee1acc35e86ab1012) (ReplayFast.packedGroup 6 0x3142000c00120a9285e0008fd693f300047f549db80025fea4d6c0011d8526a60008adc868300041a049a780022b7a4d1c00125e126160008dc288830004220496b800260aa38ec0010e392596000915292b70004a8f494180024c8a49bc0012615028600080a0815700040554935800249f2499c0011d65244e00093f2922300044ed490780024b9a47fc0011cf92146000885091eb000474b454b8002152a45cc00112651206000848089830004260416b800205aa439c0011b75218e00092fe90130004c1147f980025bb228ec0010a391fae00097308fab000498847bb80025bda3b6c00113591d6e0009688823f000408f475780025a2a3aac0012d290d0e0008342823b000408e47498002555a3a0c0012b051cee0009544814f00040534115800204522a1c0010a851cce00092aa8e53000494c46c580021b1235ec0010eb51aee13293ca8d671b6447446ab92ba4e2a332c3cd08090aee17482ba8ca31d7c66e464b81d22a6217fc70505fd191646891828c2300c401b845b11fd15ce2b986108c8734642eb8d028c83115cbe0463f9f5e3e741ad8f628c6b176482d461ba2c61e5200ec6e304e20072308cd070bae347a234c7c32982536423445838b0634fa2eac5d90245169e2ec93168b2736dcba442df85be3d222b9c5d931e1153eb8e87930a7714ec7c881bb03723daa29dd4472291138635198bc899737e40da81b92071091e3dd824712821cca234c77f16bd10f621e8469218642fa234c1b503763dda21ec9a9226d10d621684e0876f16ac45c43ab8baa164a0f5c3a103d50d562ad8650865730b448842f78bde0caa159d4ab1ef50a6e08d8964848f06d443141e581fe318a0e8c6e3146905563af94f482530a6c0f241238b5e4b8c992872908861cc4ba0858a821305bc6ea40af8ef639ba035c4931d4900763d28f02802b1d3494e40078e124fda002c6d91ae10006091800732fa389c00280071c76007400083e1086a4e12002c01d002a389c002816d0d661aac2bd83c72a3900560578007000a00540c8819d1be6389c38983c7000e35a47468e5b0252074200ac01d0c82001c31f8e3b17b6000475e8427008218d46d68e2702aa00540358d6908d23ad43928e5b0252038c1238d23147e333c6638cb129ae1fe4325878302121cea123c3c5000901ae0038ebd1b5a05540008e27084e0014020863f032603d40358df321da041c47a8127017a2034af88e4532fe0edc1e280d5269a0efcb9941d181c62e22057c00700020f841aa406b800a001c30d8e8c800b048c00240299eae1faa002c01d000e00041f08029000a4f0421d9653000e001400083e1277e00a49e0843b003a1aac322946b0af62c940b78c592c9a10d44d34005800a0074003863f0c822f6c15980150b560bdc71d843c800b001c70b81d10052007400083e10c7e19042ab8b1d28d6146c5ed84cb0122188c21d8ead1d6a42a402983cd312a37440a5806b27820012035c0530002001c21480410c82191423489c71ad2222c3f5823300d5001600080070852385c0e883e10d6618fc3558645015e1c9c1238b25000a14ec14083ab1ad258d4caa8e85120d091e0008429000e01041f099311c620f9c12393f08a77001c31f8005035d132e0008007085201043208645028e05a40b781631b5a39c46e88105049a27e41ad82331c8900a600083e1000e00a41aac4351c4d00a600e86410c7e2f6c01482b3002a16ac17b8355087b32ac33a8cac86ab007401494e505650bdea7295288567001c7dd4029802a0acc0148001000e0074320863f17b6581470b8ebd0bf23b142558ead079a014c0ac81d1085201041f086451c4e1c9472d824b00e222241f499310432423c1968d2321d50ace0008007003a190431f8bdb2c0a385c75e85f91d8a12ac75683cd00a605640e884290082389c3928e5b049601c444a888907d20acc28d94d70cea1012159c001000e0074320863f17b6581470b8ebd0bf23b142558ead079a10a402981d102b2010471387251cb6092c038888907d2192c632963b273638ec4b54123804e009431f8d7d148219d451540af8c8218fc6448c8b32ee323a00ec7e11c4d005631f86412c45001e003807b002a0acc00380af0fba0072057c0072952005402d805900f21af43ab863f0d56190432282f7033e06840ca839b078e0abc10a83571a5237bc870831f129a5564a7e401d8c7e02bc00e4015800e01dc03d82f70af6001c03c86450c7e0054014821505ee10f403b807500f652a42e185bd144e4a3c7178123053e1f542f64123800218fcca38e2d1b0d005600382f700ee01ec2bd800700ae015429d800705ee10f400a86bd0eae048c3e887d9248e009c012807b053e5924883412385ee001c21e87e302464ccc9ec4123a122001a00ac00705ee01e400083e10d661af43ab863f0d56191400a87270246068c0cc93d307360c2c1e182150995048e35586b3000e005439383c306a9005600382f7087a015402b801d002a0f0c091853b833236ca00ac0571b6a016c00a80590096015400080412c6233d47548dcb036e35d221ec05b00ae1d243aa863f0c822a9c7c18d2114c2295433a8a5885ef001c02d80570e921d543078aa71a123572057cdeb1cca2a4200ec63f0c822a2ccbb8a9c800f1d243aa87570e820bdc00e8007087a068c0cc819f0b4e))) (q (ReplayFast.packedGroup 6 0x44608881412df60d0a554caa9024d318e3818a7a98c3123461a956097a30aa47ee901117a114d606c803b272a548a1a1c5350685315e65585af1991314647f86dd2e0530d6b3284a90fd6546a616d1e7066240ba5fcc60323cd241e2fd85f923c112b6256931b077a575a256c0c70dde2efc13895131aee241ca4a818500720fbc24e8bf90e8612b25fcc3ef0dde194a256c4ad089d2efe194818127c52ea612f82e928dd23163c088c49533183454c49898bae31ba3dac6d70f521ed21a4c989302a0e441a44b95a79a3ce25bcc1b7038643fa3c8c5c5270a2622295c3610f2214aa5a7c13b15392c463af80af300a5dda434c5d720891a5e2e685ad063609949aa872d0b9a16b40bc94dd123e243c43487ad11821a5c9a3411d823a4e0a578c25116f12b6e33c867318c1289e5138b95074a0e8456d4a2798ae2c441cf8bc493df10eca9b4843953218ca148c6d916de210c148493d80ae4eca432c11d0289150e2668bbf0985079e2a1893d198104860f38c3510ca32ec65f854302423302432d7090a8721945a781e7186a289c2a18dab195232f44f7877517522bc45fc8cb707aa5b9cb7985a9247e31ca5fccc2d19792ea62a18cbd03ce30d4628897f9caa0f522a1c1e7186a21945a786ff294a289c65f8543197625fc2d48d4d19524e142ec87c5124a234c45b8ba915e209c4063931911be0b9c0f895a50e2e133ca0a955b09462a346bb8da307c23c5ca4f864f196d2ea62a18cbb10ca2d3c37f8a2703ce30d44bf85a91a9a32a42ec87c5124a22dc4228841197e048ca52825f05d25cb447082bb0e2e0334bf088a1113e20c49b99391052659cc3408cbc92ff150c65d8cbf17f250943af8cbc8a8732fc0f38c35294a289c2a185a912fe17140c48daf0b8e318a4bfc1e7186a52945138d4b195217646314543997e21945a786ff0f7a079c61a94a5144e35346409385316e2bc44bf83a51752006419085429903289c0f38c351a9a32a42ec94a518c71d8465e4543944e079c61a8d4d10ca1e9475385ed0a861134273981b2cca11124bfccbd0eea4102432c86503ce30d44bf8cbf07aa32f4628ccb7185b1a04b85497f97f224f466088651752079c61a8277144e0eb49a19247195217644bf83a515e25204639812303a232ea4bfc93d198232a42ec8865293e5294b97493d83ce30d43eb8cbf0fb2048465d486583ce521461a41e787024dfc0f38c9b18c61e2c6458af1197a2fe46288cbb185a2ea4a5287d7197e1d7c4328b4f04ca32049658cb910ce4d44383991b28de246c17387ad127a55342d496cb270921963c583b12b3e5104a409847196e171c63992c71951079e6458af1197a314465d8c2d1752079c1328b4f2b3e63fa0f3c7d7197e2fe465e8c8b15e21dec18d8c2d17521c340f3932d11de05cc65485e92fca4b94ac885a90a0225fc65b41e78fae32fc5fc94a5197a1d7c6458af1185a2ea409d877b0636314465d8a2710ce21949a8937b123651b41b087ad043a0da42d489b9169e320465c878928de646c173979d127a079c9c24c8b997a2fe4a5282610fae32fc3af987c990332f462886791975318e6168ba902e605e44d08ca898b3552437696e098a35c243de838126fd30b66288c2d197e1f7465e8cbb2e2263fa616cc51294a565c487923718b230b46604c59a94a565c4879275122a4decb948b4f18a2506c1d89847193626e410e946d17f1314618b832d294a32a40bc8c51197e527c9fd4c5187021f5c9bf4c2da60632e4c5191c3193504863438cbd0ebe1c3464d8c2d1952175c9cd8c7310c62bc40909280985b32f41d785e9109e4a02090cbf9193604ec3c483af28e642341d28ba929261db409093a698232f4c603c7d718fd2f4e6378bed18f62f4c5edc7dd18f12f4e5ed855d17a52f6e3bf868117b631cc2e79325124622ac63a971113a231c25edc5c12dce31d25e9c7df18e52f3e2e983a119021d744878921249124062d68900976f1b64c2b4b89835606a4b32954313111a9e35388c111c522b646087ef115a5854a5c8606951f0c8c5474b79ab4a3c4a5bbc767249e0e94a714b6f8db21eba5b6cb6d32ee2ddc3408b7896db2dc45b68b6e95d7139435885bf2f46568c06295e312f52b7e139956895bb5e6c0d24ac9b13257b49e74aa784a65daa321c6430bb2176c67147298dc61ca254dca83070600e254cc7e114e902ce0598ad707422b02547c20506a12a265f6810f185529d63ed85b70b8229d46598a750b6e2a246574a8b875a4c7ca0b95d7030206149ac85b895132a2453a85b70b521b54a128bf6951329d42db8cb494eb17042df85a9151229d45458c3f18fa1764c1c817908861cc49ce4a8b95322a6a53aca890c1e16dc2df85c10b522a9c66b8c7d0dee110c9fa8a8b0886176466b86cd0dee336c3ba926d124a248c490937b25ee4d242c7873502e6278c98f825d151e300c1cd8a750e9a2a7409a8aea954f2a242df85a9153231e463d85d91a912a262e085bf15112a763bd94ca951316a45444a9b98f230ac0bc85a69533176409192e31a852a3e221812316b248fc9ce97d515f52a2e39f8ca502463282544ccdf18fe336466e8651278e243c98a935b14ef329c33c94cd19a529d62ec8baf02462eca37ecec718651a9e31c86fd0d4d1cde39b89e294ab3adc77e8f28947b1d946634a359822) (q (ReplayFast.packedGroup 6 0x12c0bb8123140905de0bb804b00ea009c0ba84e509de01dc0158973142616bc472404b809605de01381dd02ea015402b86191079012e03a81ed0d9605d4267802b0dee009403b877f264a249445b87170496249c410802709ca17bc025805500ae05dcc69896d141224b4176944514de0c642b1842f271607120f6c02702ea13bc51c417780561ef41da8027131a177c012802703ba015402b880e80eb01d4523407b82ea016402a83ad04ee12c4172407982ea13bc01340758fbe009a012c02b0bb200ac2ed85c7004e0774012805500ae29442db8f6d0fbe05da013c025005605d426781e71a5e009c03b877f0b9e288c520850300ea16a44bc87dd14725b9c26c4077804a286a03ac4f90c09009e0128a1b00561dfc01385c7004a079c6978175099e01d403b8b130c0a232491b87c280ef00ac3de807509ba05d203ac175004e00ac3de84b100ea016c02c807b0fba5c4427f98250cda1edc66a8a9f0ce62a42013c02503ce34bc03b81751ca200ac02a80570ba614ec1df9214804b05d41db805b00ae0094ada8550804b00ac3de8175099e01642e38025039a07740138079053e0d242ad85e51a524ccc0f6849f0c12232491b933f14ce26bc50743498bca016401587bd004a077402d805712ce1acc1a4829f00f2009c0e685c702ea133c99981ed093e182446492371339127e5328a0b291a29e214fc02503ba009c5408079039a171c0ba84cf053e249c3f786090bca4ccc0f64349a8a634a214fca8100565c944ec4079804a077403c802782ea01d403d849e804b1784012802712e25082013c5e1004e01e6586802a804f05d427380258bc205d4253829f0a32009401385e5031e1e943ee81ed27b201dc03a805500ae01e403d834912b514660ba83b70bca00ac3de807700b6015c03d857b12ce146499994210fc514660ba805500ae0a7c3ee8790893f25c43ee942109fd0ede3158619127905de2d4817509ca291c24f8975143500ae527807700b60164013802500aa015c03d8d3700561f5c3ed87d918a626ec3e885eb031e15e43a78bdd078e0edc16d8177197a27544bb89f70d2e29ba0bbc9dd0aba296433c8a5c80571f6c0bb817500ea009c015807b0fb20ebc27f8c532d8a50cc3e485190ed905de3ec81771a6e05d4267807700ea016c02c805500ae01e403d84ff18a626ec38685c70fa2218c18887d706fe0f240e68809154a273c4d58953074a3f3a404c92b127e202453c8679197924fe5508679155520262d688089257299c33c8a6e9013182465c88ca82ef0ecc0bb449f8b5e28121dbca8114c6157455543198276270c9d889d482ef0ab492d880882eb05d4a55805b00aa015c4f4892b147205dc3e887cd197a0c6453785eb098e29842268a1509a63f041db431980b601544dd4177949e05d418c892b295628e42e3805b00b201545088177093e34a42d48ff513c226744928921108a1fb400f94231456264c4b48a31137a3954beb893e93c31b2c4f087ad121e48dcbc949e18e5a288cc1c89e09423171c508979314a616a424f4a5392421fb400f9423129228ac4c989e12b220e8c49f4a118f4e127c2e285a90d96171c03a805b00aa06249a1896f0bca25ec7fb94991e1e521c3b38992940f0e845d849e9863205d4a55892b0f4e1f8c3e6875f0b8e016c02a85e90bd6131c22681ed13d262f448c87ef140e282c53293b114a5281e69b8a070cf2283a503c4d30cf263d452c49e9942629a49d88a5c929b29cc4a649dd94fa19e453c498d93d2270ca97896c92570c640ba87d90f4e016c02a849f27de111218cca41148e1f7418c46b380b6015c3a68fb286330c64015807b0d661b943b597648f6f34fc52746b3947213663408a2a87ff5cdc13883bd0562066c9214319805601eca10844d0f6d05de2dd849e82eb05d40bb87df0fc22a920bbc1751a8619e46a541759a9605d433c8a4082eb52ac6a58d510b8e4cfc0ba85c70bbe178452e8a5126664b8c5034175a956352c6a886fb02ea28442ef87e114d105d6a5585df02ea10fc02d8055088a28e20bad4ab1a9635442e3933f12424bdc491877d0f3218e430e85ef00b601543598a13142a11143af86c3141224ac025805500ae140cae3817317d605dc0bc81751c220ffc26c88a113ba52fc3f4831929322632359c05b00aa4ccca858ff512a61acc4b94d518fb6293a6a5ca3100b601646a4c7090cd9350e3ef8aaa9a7f278408789bc9a5f29042ae8a1a9a534c042f64beb80b6015402b8bea9a4b115c2cf819525c91e163c291589a4706acc6e81ae9a433e2c0dd81b91ec9347ebc79037037206c486d46a788861a9a68cc0f901912b6e56d8c3886ab0d548e591cd0bea44322a1c90b0a85342ead396f3176109fe4d8827e9a1313946974d038032358c35e4cffa36a46c42fc910299eb1bbc13786c498a7015402d94ab279a0a7a2e4c6630b92314a674d2f9082261844dd4cc9aa8606b265fc5cd29b932ee55d83a3171532e63f684e093db172c45f892513da162a65bc7a107621f0413682fd0982401c1554ca994ea18ca64dc1bf211932467e09130960305e4c8a886b1601323e3888eae991721acc8a4c818bfa1c8a639d1051f4606cc86947afa1ae42040de8fae8a83425c0d8912a823b04742a093448edf1dbc3d746a18d42571a1d5c44307550d0e4d881912925) (ReplayFast.packedGroup 6 0x4ec4678c2b12461db44558501063a14ba317d3af213915c6637836918f61d7c3ec8c7f28261f840f345639856158663d8535821e2fb2296c5ab0a0f110c26992ec8a0b15c449188790a0a2e441ea98fc8a0b1a0477f86790aba14141ea8c9d299a330a282cc5f186e30e43b586e52842502a20bcad1021e2be21b4cbf7082e0d8c65a836919660744619892d0fb232c436a8caf0d9614145a698c515de215c4f045058d960744619831b0ede0e8c57786812b2232aa20bc3630fb632d21b4c7d7196a0d8e0e886fc86c31f8430741d186c264141b081d107aa27a20e8c36103a22d34b798c7117ee0d8c65a87810fba1f7c6588caf03ce174c366868109a632ac0bb897f05d22bba1b1c7d706c332c41b183610da2395420b8caa86c70d845df8363196a0ebc3ec95d7285e490c657874d030a00e43868cf7196219e4656436383a22d345d38bf7062a32c475d836b12464dec54e92fd247204ec656821d260232621b0ccb303a22d34577825f0db232c436a8361195e1be41748369174e0e949278679122e1a2c3448cad108222dcbaf871701ca2fdc927890f246e24549bd81d1169a1dec18a836b261e2ddc65a8a2f06c50da65fb85350cf232d446f8cac86c332cc5778cb10daa141c1d28ba703a22d343ec8cb51d7624843f694690b521f841a1897706d206343c6836127190d0e1e283bf06850da66598aef03a22d3465886d50a0e0e945d38bf70fb232d475d89210fda51a43f0938503ce16a449188790ef614141b4837d06f60ee43ca84f70ab6096a282ccb315de32c43f081d1169a1b5428383a5174e2fdc3ec8cb51d7624843f6946903ce14149c287a51362550c975871b077a1c943fc953300b1141e0e88b4d16de243c91b8bf7261e1f6465a4479a6f6207a0e8c1d1282e52145d38bf7196a17743ec87db196632c465786871932046c2d989dd25f604ec42b9095074a2bba0e8d41706264c7c1d6948517ee09dc3d2878108f22bbc17e8bd103265dac1e481d1043a0da4657923926fa4b8223cd485174e2fdc2838cb30ece1e041d286d908f25022283c7dd07aa32c4c868cae8a0b1b7c36e86e1196632ac3178c70871f236442287030efa1bec12f822322b20afc15c83fd01960b9c4b7872686c30ff45fb88df196a0d84a668c9886c352145a687810dfe0e3c0b98a1d144204ec2ed8e5d1246249c9bd88ab104232c4297852d03961ce428385050ac6158406780cd06c24ce41b694ee871f5214190801929260e6cac088e505360ebc35c827d28c232d439f874b0cda104c1c7812f00711cfe64c8bf7290a2d343c086ff0eda140439f813b1cba248c455852f07fa5fa246fc32100321e941d78789250a524c49e811f274d14d63679485169a0ba433c8cad04be1be400c8a21261e509449286811082211445b868b19560aec15c8717043a53343848c990e7e19b409d83fd2eea40740f885630a6a0a4a42bc7a7270a237ca408c33169a215c5d3857913d3643465849e191fa277636586d519621eb448a88ab13b3079c64c85b30ef2174433c8cad2e3e2fdc1fe9234925b30cc49686fd196924b66598ba7125a2d34a619351123655cc3ec8cae925b1d9c1d0831b19621dec1b5875d10aa0d7c10e89b9176e2bba46fc83d11be12b4368d4390da232d246fc97f195632c43ee9378907b24b425644798df632b4a66873f08f232c2368ccb31caa32ac368876504e22764492892111a61fb4a1185a9270a031c41e88df275a3b2a4ecc1e72e4a2fda4eac7630eea603a4e7cf232222038c78046298d721ac407980a68c4b058c4a6460f8c1e1894314862113791d2603d87489387155c4aa41eb84ca07aa012c0251a0526f60128ca8935f009454c4843804a210a256c025095926ae0128ade9353009454d499d804a29d24c9c02515150076012801c8c230094308498d804a40f24bcc0251ff525de0129088840700941014975804a3e6a1c7c025071d0cae012832a92e700945f24971804a62ea001c025000513de01284f681570094055496d804a5d724b4c02527792446012891089d70094275406b804a01aa4b3c0251ba5254e0128da491eb009447a41d1804a07424a6c025145124fe0128a56927b0094920492d804a3722495c0251b5521ce0128872920f00946dc48f9804a36ba472c0251b4d20f60128da2901300946cb47b7804a34e227ac02509e91e460128d8c8b4300942d046b3804a362a330c0251af5173e0128d768b2b00946b94579804a35ba28cc0251a9913e60128cea89bb00945ea44d9804a165224fc02516610f760128ae2876f0094557418b804a062a1a4c025152d0c6601283dc855b009454a429f804a2a320f6c025150d05d60128a8481230094541407b804a29fa03cc025254d00e6012803880ef00940484075804a286202dc9a90e76255202cd02120a1015e4838bf923c5015602a92150c06484202ac5f911f1012e9079365226900aeb0a858f088631ba013c1b91f11009603d8025005601e44f989cf021e3352012c1ed0096015402c8175099e00ac01280770efe01d4365817705ce0b6c1d6805b2e0a009c02b862b0c3229544a686790cc204ec4ea41ed82ea133c015802500ee1dfc03a86cb02ee0b9c025805900aa1c44c7641778dee503a03dc04b00b601541d6807b055a49da025c02b004a009c0ba84e500ea)))) (q (q (ReplayFast.packedGroup 6 0xe426e953d2a860ed445c8246893f19cc4d5849e8ce71c2467b450789a61bdc1b4844327ea27b461897550a0e2d2a2c7cbd30dee0da47408c9c80fb0ffcb79820707fe01f41a782111362163c3398bfb186e043c6634673869a163c1ff86ed2a8e16a4c2d85290cdf18dc37b86cd09a60da422189ed113622dc4f1949b10da0974a74458f869a0ffc03e834f05570844337407d87fe01f410882050696163c155466f8fae429c32dc68119b9163e37683ff00320d343cf83c309fa0edc35e878d2c4913f6018802d017a1372225d6f3040d0aae1ff985b0fae1bb4aa385c119c20aaa206c36911c6329a155c3ff0dda551c2e0985b0fae17b437683ff2a8e17042ab87d70b52616cb79834d03ce304489d83b9242a50f462f86f706d2110c9fa844a8187148c905407d87fe0d5c3ac8d4f00fa1f5c37695470b825bcc1a6871326fe0f141dc83c306fa0aa4155954d033626ac27e80c318220504269872281870ffc1ab87590dda0f0caa6807d055626ac1be858f0552030c03b93ab0e9a00643cf840d255a152c2aa458f87fe499c1ff86ed2a8e082c0d18307055115c6aa181a487ff1f5c258834d12fe0ffc2c7962487ff15c425886ed07fd163e2b884b112fe163ca1792432a760d2c0ca8fd48b1f12c4376857104e22efc3cf83bd1e5a066cac0849e8ae312c44bf86ed0fbe0d3482796e512ee24441de97372b4a4c04b12456396e62ec22b0c58f0886081a297c5cd03cd12c625887d70a5e0d341b49711318514be3eb84b1069a2ed46208cdd0a5e081cafc952c8a5f33741a686ed0a520c5c3408ccb0ac22d6c296852e8ac316ac26984430d9a0bf4a5b80b108ea226498a99148a6b5ea40d5452f90ce52f208ac115023e0692283c8b711361b3423a871701620b9ca5b44b18a0e30f42838bb109621f7c1b4834d03ce172c18b817923225314490991524a2081ca5e948116ad12c6774876b0e7a0d3429798af30e25574af184b10cd25892297c6ed069a141c2de8ee90e861dac3ef8529198e158461e85d309a61b245d886f70f7a0c5c3e28925124219cc45b92510e2e0b9c29784570b4a05cc9e5825d05560abc1ac819312ee2d5cc748cce8a5f247cc9497548a0f141c774876b0a6a14ba2b0d25917a5141e28385358d020d32283c369069a1bdc2948f0506d22494283852f8a5e30da283c34d2bf25b9c10385a90a0e14a2297c10f17f50d361a685298fbe079a237d21126ca44da1afcc2d24010d762f685490889015e02b911b223217dc88f434d8fba0d343768cd506d224ac77485bd30b61f5c61d8743175e336418b87750ba61f0c490925131260974132851d16a90d362f786ed146e173466a834d0b52170c103844306ba30ec13885dd12fe1ee43ba8cc5273a05cc98f974324860e6ca8a8baf077e0ef41dc83ff2a76030c0d196650d0a3704313911f011e13fc80a8e5f1b050d761a685c3040e261c851434d99aa17343769547175e1f5c66c8775069a30ec0bc8987062e081c237948116a90d36a1887450dda551ca7684ad282e05cc10383cf088616ac98342bb8d721f3c95740f381e624ca103c35d18560c741038c7f0fae31f43658c7b0ebe1f6c0f3834d18de1e2c15d8b472e522e741af83bd07721f3c5f68697318a0da457289a12f3a646c33c8c7686bf081c63f834d10490d761038c7f069a1a1c637434d840e31fc18e834d18fa0d740f38c7b0ebe0d7c61583af0da219e4c5e8c77122a213c2f4971f115614a41b4435f869a31f41038c7f06ba079c28d8861063a174436592fb05762d1cb948b9d17da146c09d829b0c5d0d7610387db18fd0d361038c0685770d3415d8c6e869b081c47e8c7e8577081c63f87d7040e31fc63d8c7d0ebe0c7428d83b10fb6079c15d8679317a31dc48a878911565c7cc22852913b10aee2d4933d2709081e1038b4718f60aeca428a88857731ec5ce8775040e2d1c18e856118560eb413b9343248e0da45f683130e9a17641b588cf124619e49bd8c7731ce0d7a103cc7b063a14bc63e86cb069a1bdc4ff8a030eea1a2c34086890ebe31d4103959115ca4afc12f82e918562fb49879425124a248c49085a9108a22dc9bd88ab10f21fb447082bb0e2e146410e80df06d217642d68b110e12533439c835d0cda53c46374207863a1a0463a852f18fa1dd4365834d0dee2e744ea865b2bea2b94615892304e21e949bd8bed177e0c541b5835f043a081cabb97d30e7a5b3433742078dd2081c24f452f863a31ec3408c750a5e0f542b1452f863a31ec3408c7527a25b3496d86e50ed60d3415a82091eb235221a6cc77063a19e463d431d97b631e43f08c7b0a6a31fc54481e7063a31dc63e8c7b0a5e14d463f85d3267e24843f6875f0eee31e41a68369270a4914a348173003a2b921a6c75f18f2143c1a687d515c90d369279469069a2e7229ac7d918f114be0f38c7b18f231bc430852f0ba21d7c18e8c7728264cfc33a83691246248463a88790fda14d4615857115ca51a42d485188ae339545f68eff17390c7663c831d299a15c2368c5a90a324e122b8c52f18f62e743f081e710c251745f6431d98f20c743ee8c7c863b533418e452f8fb231fa18ec7d918fe15c46378c7b063a1d2c5f6810f185614bc36c88f68a5f043c61585db0ef21d7c1a69486863b2fb463787d918fe176c63d8779021e) (q (ReplayFast.packedGroup 6 0x1e4c217864508e103ee07d8141055a146c7008e831d0e180c21580e91d0e380408888b0855b03ec70082ad1afe051408c81b31bc50ab61568d5b013a225c73b42adad6603ec0a2824d81625a4a0a0c0fb1c020f0c7308e830872058c07481110c7a18ec126842d055a389412a807719e203dc6bf8d5b009a00ecab88095083602a40818140855b093401f841b2d325acc6f18d9d05330a6423b40fb8786398407d8e8708720ab4211824d04aa38e47129345044f00fc31c8637080e106c1f5889281f703ec0af83c31cc23a0c088863d0c7210ac21890f300ee38e411c825500a23894238803f11b6229c440807110721fc406f82271ab635fc15a9662886310ac0af863b0c7210c473f84712db2236a010c43701fe008224fc427089111de31e8637066a07fa238c6390c6e1e4c126842f0d1d112631d863707d1111e0dd8e8e88470944156441b8a7e39fc0298111080e108cb6944078c7618e428d853f07cb102473f43e38c7618dc1f492b30fea106c7418e7f0c5a14fcaa9411187c638040a58dbf02a236740ab8e6102b23a1c0a38d4702210f8e1e28e6102a605346ce95431b7d0f560c88de287a340947ed81c31e990cfe8f9908d03863eda19cc2c71ec109a68ef81c31f5d0846aa1819d0e9d07e659081f9038206fc7b141f99eee070c81d41f588a21e8caae9871135611020bed9510cee02e20bdc7a50f7609f413d83b709ce1b84af184110a924cc4a8c80390346066c7d4410b8c8e15f41ea817b18822ed4323829702160e8418b8c6d2a1633020bdc57d03a2337c5da817b15fa0e940fc87a50ed2042c0be865b19b105f697587bb05ce0974148417b895a042e0858c410422191c66e86810cea336466987010e525ce4185835907ca1294c6d410b98fe042c4878bb50c8e111c282410b821619345da81f50c9200fc10882810c8e4c5463f8443149a09a428285af0742111c4429349122e05ec0be8509067d09a65268bb50422042c63f92750c9a07d4324803f062e0a043b486470c6e1e6c19c82690ff6142428585870afe141422183170742111c1c5891704d60cfe44d87e908e211dc40180e5016909a65268443262a15f439883d50b5e111c2c8891702f605f444d847108ee10b407282692cad0ce65268bb50422042c63f8443262a19340fa8649007e0c5c14087690c8e18dc3cd857d0a060f543fd85af088e14942c8891707a205ec0be889b0fd211c423b880301ca595a134c80310f61fa41e8865f080d042e63f8449262a127c134826b0d4a1a645da83170ed2191c5268a490a0a16bc1d08447122e245446988530c9e0cfc19c83e302a6006c08581070b21006e00d95508a0b15f41ea449f840e1b4c5da86470afa0f542d78a0088932ed4323857d121e31fc1ea84478b5e0e843da43d587aa337a108c647052e2ed4323857d18fe177422382110b8a2bf40fc8cdf074a45bc10c958102e614bc442444799ba1a043f08cd88803175ca0643d583a200c414b43cf83ce17342e88c98852717bc22182110a5a27b20e8c7df006217741e781e707aa1b2431b81d10dee1e6414982070422134c22189ed118e226c45b847510da0a0c20042938bba5bcca108745282e1a040f386c90dee1e6457c8bb116ae07e4c96825f05d22494a8b88d3108222dc223844924960a4c994871687ab07441e787df0bba079c2e58031093e081cb7983d50bba331c1c0850517f5127e2ee81e70dee0844269844313da4bb445b8cc715e621b498382e902e64c7c5a843cf8a5217740e88031093e081c3ee84430bde08442e58cd515ee1dd41e7931f02e64e721e7c6db0886172c1e78b550f7e23a4490873525ee2a4a24fc5dd03a2172c2f780310fae5bcca1083d50fba1cf46628cd515ee2ebc0fc8675199a1c24a668ae70aae53542f6917c881b09f40c2839887ff638c1cc434da98e569a158c2b10fae30fa158c7db05620d3447e8c44869b1f642d882b1069a134c47e83b11892519433c891918721fbc42785c718be18121a6c2b111fa311a1a2c50f31020092158cc3d0fb21f6c1d881e70aba51942d889190fde0ac430284d318750ac62e385c90cf2213c61c42abb0da047c0d442118b56079a060c5bf09ea16d4bfb83f1018a01da03ec0c109b900c637683ff2a8e01f40d1947f07fe5bcc10383ff00620844155834d0dee01f409786ed2a8e068c15884dd05ce0664ba185c10b52616c0f3866f10da28d445b844313d90aae1558030856300c415882ab869a0aac1ff42b180fa0ffc018834504221bb4aa381992e861f5c2e085a930b65bcc00c834d0f3e141c28886bd0ee61e340f382070d9a19bc1588b39146a0b9c2218c5913da330c12e8ede8563084436684d30cde05dc2e58a3480631bb41ff954700fa068c13782a900620f0cad0426f84de5e52018c3ff0dda551c03e81992e8604bc3eb85c130b65bcc1a6879f0122127c3428031056209742c786a7081a141e28385288d4f26fc20883fb301202244bd440d881a079a2c7c019292d10361038c410d9a1e7469e8d1119f234b43538b7485630ffc376954700fa068c3eb985b2de60d343cf8c5905621b14173821113461bcc1db85290a0e304443688f325ee1032283c3ff0dda551c03e81992e8616a4c2d96f3069a2f4c283858e8d0b1e7c37683ff00fa04bc048954703325d0c0cf81a30fae) (ReplayFast.packedGroup 6 0x1c2014c0211b7e3a1c0548d5b00523a2c0cf8e010362057a054c0211b7e06740cb81e51c0100a62d48071014639ec05880a91c4a00a412b80fa80533984049806d0222050423885ff11b600a470040fb82ce55ac08996db035502a60518e7b00e210dc0548243048a392c73080ff12e102a607d85ff0152380207dc093022210bc0a08e6101f622cc2b340fb80da028c73d8071086e00846df804f02224cac78480d712e2392a054c3d500e200846df81bf037a03ea049c071004236fc29085231d1e12ac73f406d814639ec038803d1b3a00fc712803b1ab6024c74380f9091218e45168437004236fc0368a25172e39fc03c92c90a4639843c98a5e812703e421b8169144a01da038c0211b7e024c7008071007a00ec6ce8d5b032e0792038c0211b7e024c70081b91d1e02a40938e8b0b2e089c743860d1cee0434741863b0c721f442f684bd0a3639fc20f8409112a01c2093c10d0152024c7008e7707f2392c0938d5b1d060444300846b01723a0c0498e0101d220ac4518434824f02a408680a5012638041138e87014639ec0108dbf1a8e03b40dc80d51cee3a3c8458a1727b61ba4c00410d81263804010815d1b7d02a60498e01004207946df4093814639ec1138e8708723a0c0108dbf009e044431e863b02da09346f1810d0126356c01d80e5012e1f9c05487ff024e35fc077807704721fcc20f96c7304e39fa093c021037a36fa049c093033a367207ac0211b7e013c088863d021a00f431d801b013635fc093880b111618e40df8e8f097a0f92049c0a31cf6089c74381a11d1610e41268de301264eecc0094192dce16949c2861701e9024e12680931bc503d60108dbf037e3a3a049c0a31cf6125407a80211b7e013c088863d021a00f431d801b013635fc0498d47037e3a3c06a8a171ced09360ca80a31cf6089c743816d0872093430b857a849b028c73d82271d0e10e40108dbf1a8e3a3c0e18d7f1cee03bcae582d30e22257c5dd83d32d21089e1138e01077e39da113ce83085600846df824d1b3a089c0dc8e8e844f00f40108dbf036e01c46bf8895044e0a62126ce83004236fc0d88de303323a2c0cb824d1ab50a6625e8e7e849b180c074842b007611acb5d8070844f18ec31c8523080907960d88de2814718ec31b80a308520fa20b0c8a7107d057e0cc8de2820700846df81b7037203ee2238d7e8147028c70080fb084a107474181031cfd05760db8d7e820700846df81b7084503ee0518e0111120104038c0211b7e013c08881b1036e378c6bf8e7707f2392c073824b00e1028e4448815004236fc05191ad1b39028e43f8041005300846df804f0c7a18ec0ce81911ab6378c04b810d0151008614c802900e6378c08380211cf6044431c94eb0a36028c4468f8d1cfe14fc743955f093d028e01480211cf621f424f83e31d0d00a670080291d0e59dc49d8de3036a3a3a014c0292a8636740108e7b0222109c224887d111222bc40a85670146146c2184029aa8636740108e7b0c7200a474384270bf21124747887f1112222c40a80a32e4e378c08185750ea6146c3328e7e8053057474185ef02c610ec2bd402180523a0c07d80211c02057630185fb1d0e24ec7474021a9d6146c0af80fb2a86367401e80211c9600a474180eb0c7618e431b824b085a1c5420d868d1d0e236c2fb888b1d1e10146f68e7e81f700a474180211c9618e431b80fb11a2092c21687150d1903ee45980fb29d6146caa18d9d007a008472580291d0603ac088824b085a106c2b38e8681f7008472581111c0203ec41580b881f700a4741863b112203ec9a2851b0a7e5b0473f40fb80523a0c743842b11a203ecaa1815d0a3656e42388e6082bb3a1c6ce96791bc503ee0148e8300e64fa4b3b85751c023984743851b0c0610ac1f58406805300a474380fb1c0201cc21b93832a8600d471483f3090a06b207dc0291d0e0734b3b93832a8600d471481a4805310dc0108e4b0222089c70080fb02ba550c6ce81e502c23984126802900da39fa014c24901ce014c21080292656146c408814502065c9a126c0211c9610dc11380fb02ba07940b08e61049238040738111049a35fc1568e7f00a600a428f844789663a3a156c423049b356c0108e4b086e089c07d815d03ca058473082491c02550c0738111009a09340a2851b005239fc2558446805318ec31c842100510796aa18077258603e40d2415d807a00ec6ce8d5b02ba03e403b40fb8472022c04382271c0210dc0108e4b0c7a18ec961813f0286550c6f1802d0206146c6ce80fb007a398452d8e39085e01440f28ed11afe026c0544227886e008472581110c7a18ec0af8d7900e603f411c8de329d6510caa1851b005a040c6ce803d01f6398452d8e39085e01440f28d7f01ba026c48441e58c7a12bc4cb8e7e81f736746f1847111ba2034441402181f610dc0108e6103ca38046bc823904aa38941138e8708e2237441784770533550c6ce4227844e5ac20f2c0fb004239840f296b31b3a0ab474386252d3208e412a8de305323892156c0fb004239840f282ad2d6636744098883086315d46f14423895e35fa0f2c0fb0042398421b82271d0e108c2f785ff1d1612140f2422781fe058c31290f30472095471c82271c49008612c80208847146c1f5842f080f04442b343eb916a0ab644084708283))) (q (ReplayFast.packedGroup 6 0x182c61e834d147e28ec6518c0113f60c6c58140e1b09201063eb81d10fbe32f40208c6b1a3a00c459480e1192a2c0461340e18fae170cb7996e7021634ca020c1d100820d8c01887dd19aa1f7c65e85cb2f262be44909251187a342c10340418fba335437b87df197a1b3426983630b961a4c298844313e216ac460889d008210a49fa89ed08ea162c302949d116e02c439a80e102b221b44f182e70496097414194d724d2255a191ccbd25c23b6ca4841c78646071a100c4cf17fa17ec2fb8fee83171b6c91d40f386861f8438f87250e3252143ee87d9040210ec190832d0f4a000c1f289b106a2573c07996b32b4a3d6c0c5839b0b8a3384242848d139e0d2a0c5c3e52b9e1f6421d87e10402000c38f8719094a23e42cc818a894b521419083e506a256943ec820109b2401420343e58fb210ec3f0820100061f741be83b906f613dcc1085c4876f0df41bd8076873713bc2f6427b964a0d5a100c32104020e6c2a4843b0f4a4b0c4ad84a5094e1542100c72506421524358827104f608041db856f0642152410086b104e209ec1db827d010e0dec1a889a507ca00e21dbc08f086e2c9499d42018a92524c13d827d076e1b0c2c38181007208042b74587a9260c84aa58191139a095c1a943e580ee083c1f289be8aff12cc25785508a930df409889b0887710ec190854906a605bc1ab82570adf13cc03b454982d227ba29cc2591d6114c622185ab09a65fcc4f6452f8bfa079a296c15b02a640b2292c6a9156d148e90b81c31f89147eaeb90488a234334869450b85b65a3c16e42af84da0abc3568bd08a1364848b2833723ad14168059001056e3d4a271c5af040d13160be827103260efc1cc449f86da480a238c18911f10e0e2ec92ee86db40c419891e8849b00ec12643598332000a1a5c53b2e3a27ec28280411a41078e124823f230d05f615484c50a120d2c4d8847104e2078c3a692470736138caa18fdd20220814089948506da61fc7be90f12b5e0e040be81910e9640441ac87e30c1e167a1b6c0a530c20e0c01c97cb09850d66aa18e931bb2550c154820b065a3f74124836d0f1a0d647ad849f0a0b14ec3e38816893f05a424f436d8fc617bc30795430f1e0db40b4862b0ade040403b436d9eb6141469543598fc6183c3c6857306b211047b6417d8552081419690111fba0a0466a8bff06da05f4331864307060efc6ec8e93323a3e1a1c1c0a530c20e0c01c417d99aa0dbc3f183bf0bde142c1ad905d02fa41f2285d0ff02fa461a271c34b098a26c4154820504e2078c3a6839b08e261fc87890111fba0644a4289b12a86044c3f1971d014a4facc308039010a130c20895e51085131613881e30e9a0e6c3a5847130fe3df487890112b5e505c27181912a8613142cf88c3010a4fac26282071eda1104c3c441f883e2f1a283cbc5182a0dac68d441f982e0dac68e4359883e262464241e39fba56bc15487a50a0e19ac334835903c60064ba1876d023e0f6c1134509a90a5692283c4e308e209c4c3f90111fba56bc15487a50a0e127400c9743041608143b6811f026206640c8818500720edc1ed89770a1218ac261450992ee13ac4de450788e243c4138987f055256bc7be834b09c634ac3f185ef065a13146e08359177e0774c6995430dd606acbb989bd30c237647ad85050c4e5c72282c8330cf63224b8e8f6d0a7616bc3c98a6b2569138e138987f09c611c487881dd0fc5138e138987f08e243c40d784c586c21f8a1a5c2712b5e0aa41a590bc893f579433644719fba0ebc238449d8ac628ca24ac0732a8606ba23bd3eb30c24ed442142df9e9236c47a381b905bd11c6c1f942e88df21dc899445982ce230a229c6e1093911266938c872ede325a223c435088316bc1b4443586e6337a0bac4350fc205a40ba8439061a2534187862306160f1c2ab871b0e4213149989295088a26fc29c853111fe11640128d228097012c23785f30bea44c221ac7dd086a05a40d181750872546221ac7e10aae06647b344318dc26042213c059232a1804054405580aa44ccc8b9136884b039495c4423a8f20e9a134c2692101107e2ed8c6e883b3d840d5441ba1323ef40db912c88133b3477181b71ded101e3c7876c880b4d1c43594b287f309841d185cd02f249fc480838b11821cbc48c89d687ef05e42e694e107e749fc487931512010fae30f899c87d3105c56b43e589ce6022053c703014d0f8e0828c4e82bb031c0ae43458f460d12060c6e701810f566749254855b113422042998d8218a2126c0e3148908e64c684e280f701ec47a4227830a00e20f2d39f0349057e0f287a702be0e941d08ace83cb2b4c5f4839f171505b649581d082bf32ec5c2415d8dde01ec0f49414824f01cc0934141966a2e0c1d28ab8824f0e5c194944282233cfc80b410da3e6326c86e4103818e0aa44ca9411086e0d2207fd8ab0fc503ee1eb83f681f305a4b9140f58e8e1d442a940a9a332427c1ad91dc814702742294093acca0692038c11f031d01b614e82a50ea900a63898f388043122421b80f918c6314453d401b80e200a46ce80a31d0e024c0818e010036356c0c980f51bc5006e0518e87005236740388093004236fc082806d009e044431e863b0c7246b400d880b012a222c6bf84af07c9028e0518e7b00e210dc0818ee11c0100a6014816913de) (q (ReplayFast.packedGroup 6 0x10de0208bbc885301045e2441980822b2a202c04117b1100e02085c4880301045a443eb80822fca1f3c04117450f960208b04879b010458b43cb80822c8a1cdc0410de10e2e0208cda8713010460143638082335a195c04119a10c260208ca484f301045d9426d80822bea129c041187d08ce0208a42836301043b8410b9cf206c40da810a83633bac0d88eee81c7038c9c741ed83da3f64195839d08b61174112c329007103fe78681e681db10b42178278806b00d421e82472a8606940d49665013a03b407f80c904da0bf428583c904a656e49f38033299a08ca07fc04106c2123424b80fe806b37a421e8247109e550c0d281a9013a03b4b6287db028a050c01a808d18c2106470480c92d8a0a6c0a295b9061200b427883c882ab094cb7440d981d6228c42684df00de0bea05ac1971035025604a80d9100202d2090c0410e261f8a06dc041044a2ed406d87db0241036e0208b91176208945da80db0f162ecc0aa87d928822ebc596829306d219e4c518bac82ab08945da85eb01b701045d9879717622e1c3bd8b91044a2ed40aa8ba50276036c1b487db03ce155c60f85d10bd20d3685a834b8aea54949724225976208945c343178a123ff217ad75925c10b5eb8e89fb0a750b3e3bc855d11590b263d0881b087a1f2c4c24287850e0b2478d82851e0d0b26146828922a90a1e8b491a9050e3caa162c19f03221692160c04f029a39d2150c5d10b9a339214ec5d124550a4e2d681790b9a32fc48798bd0e5a1cbca5d858c8507097c42084630529019e033911480831f7c02042678f36036a128c1790ac108c62ec8368845b63a4ad5822d1b25005600a8668838f00bc0e383b702d225a20fec3150ec61e6c3bd813b0a062a7442a92f70d4223ea0f0c77903c107ee1508e6a83c31d8c18b886883bf125466441d1a10244540dc91de838f01dc1db81c680931ec43d9872d0e5e1a64024838a81b70c6c06d40dd8eba215454e40db8a0649ec2008503117902f637c84d6813f075c37780c709ea09bc4b6406d8e1e4b5a033cfaf036e4202032c0651eea436c0dd90ba80cb01947c281b51f6901960d981c1223d00c601880db05ea027406b80d50062036c1498fcc80630bd406b809f03f602f4018911101ba03547ca4031813e0bd40f080651c3a0a84152829d21f205ac89f803103360fac0d190c914f63fcc89e81070c9a2aa2018ce1d013e0bd4063829d054a05ac89f82a121f201b487f8251006207ec14080692296099c4b281d1171a44f47b483cd08ae019c62b83e680cf01a4033888710fe20d444581fd0806077c32e823084cf01b487f8251013e0bd406381fb04ce44f421b8709120608c2133ce1d013e0bd414e82a502d644fc0fd806d21fe094415090f90502019c32687090462077c0fe883711121fd20fdc06d21fe07ec88880dd1f2a0b5489b41fb85fa027e0fd8f9501ba444403690ff05ea07841288e6b058a387416482c1126a027c21e41fb80da43fc17a80d71c3a027414180d483c30bd4392911101ba3e5404e81e109ce34620f0c2f50e4a444406e8f951c3a031c61a41d18c8e1934167913c80db01b47ca80dd05ae4442036c06d095e2d12036c2f52cca0ad403684b505ea02740338e1d03a224d41408755054e43e413381e1105a07ea0e8c2d3226d01b670e80d705ea01b488884b5043a0d2c24784890e76599413681d104ae4d4a0e8d13d21f2195c0e8864d05e22bca1a5ce1d01ae0bd403684b5013a0874064834b04da0ee416e434bacca0bd2036c09d04b20d2c1a6806d2f350d36247847d018e1d6c188434b89ce1c7217ac9cf05af0ef489b42d1a7d606aa14bc0410fc50a4e16591368507027416b82d11269099e87c911f065e44aa130d543027e04640d441d1a1fe078406e8f9505ce273c7e681d1227a099c13082b52cc9099e17389cf1f9a03747ca809d08f60a042448069107620fc41788950476191cb048581079644fc5a2840284c355e4257913e83a343fc13081d100ce5a8c417884905e90986326842921fe090c17382b71f2a0744b518837105e229c3468b45095e21247e681d104860bea0e8c2852255036e06d914501be3e520d3c19526d105b638989bc81c308b401c404182da010407081a728421f743b5826103a2043c5f742618f7a0e220d3c20702da03843de8041034e1f741c441a7808203840b68267034e0104070868109620fa41419859186d069e0b680e10082099c3ee8261052601040d380e0852701040708261021e112c3408bfb05075c44149836884c30104130971103a203843ee87bd07120102130c7dd1876112c070836301c2010414981d18d0230da070c03103a21f5c2ee829700621f5c57e85dd01c21f5c29497112dce16a40e88c41176a0da41308317073e110c20241d180621f7c3eb80e10bba079c0e883690b7a301492c8557287a25dc653829b077e520a0e8cc4115fa2c04602410b83723b5a070c7d718fe0384a10876b199503863eb80e12de631fa070c0310c8e177414b40418fae33740188af90fbe32f402085d3021501060b687dd19aa0384bac92e1124e20844909251008216f43eb87df16ce498c5d8817312ee569c0e68c4924ba2f9a085c0410b7a05b407087dd19aa5d6497089270fde248c9bd8925116e1bdc3ef8cbd0fae2f4c269886d05e25d6465e8977039a) (ReplayFast.packedGroup 6 0x35e57c8017802e0ba45ab4017802e1c4c06b80e586c20a5a06bc0170e2603940b081db03860f0c14b85ef01ae03deb32841c81af0a0494580d717620264aeb82612dfa019c19781de81af0a04945832d15e21ad43a7806701ae0c4412a8f1f03be0a340cb840881af035c07b8409007649cc950905121fa07de11f82c083bf43d483181b71f31070e0ed816101ca005c14083c90386599414381df013263845d841df8792095cb3295d731c2084a0edc0170e26077414b4161877e0ef400b83b501ca1b3c1dc81612a8626c45d88d65074a07c424a848d08fa097c0ef930f016263544924161802e1c4c14b85ef07720ed407281612202412c0a681db0c321854885910d085607dcb328e5f1eba08a409d835b0ad643ec45995a52a8243ba114c495074a065c4d88bb083ef05340278ecf1de600ec14690ef2b4a43ec7b8937083b7412c0a6804f221e3a4c81a966530c23bcc885803b051a11ac87795a521f63dc41ad842517e24424226849a82c3005c38982970bde0ee40b08e93206a5e2cae4966530c2055c767868303a620a4415885b1146076c76e846b2fc1076e0ab81b912a256948c381e306b60dda0b0c3b9002e1c4c14b86190c2a20cc0b091c520ee06dc7d284bd0bc241946514161802e1c4c14b86150bde03a40e9882b1146058483c91cb036e3e9cb3284bd1e42470423596ac82c3005c38982970bde03a40e9882926ee15b2072c01705021c4c0fb8161052e186430a861d07720ef42f791af2362468c0ed910301d2056c0e9882910b64ddc2b5851b028a41cc09d8495184e2cec072837483ef1c4c0fb41c38e26517cc208c73220a3e8c14b86190c2a550c2ba804d0bde46dc8dc90090a3655b40e141f7852e46a494583c703e63d8401a847f0bc2050a0f9d1211f6e50040d992c321b905861df83bd22064f0c8da8d41128e06ec7d040e584be1be417486cf249e1d9c9db891705225c5442288b703e607dc3be82b90e2e2c640b0822881330e941cf8528802f2d5c00b809904f60a0c17480e518010a0e12f82e90e0e3004498891c84f719dc00b4099802e2d5c33787db197a1e2c3c492fb01320e7c1d18bb1092a12940c682230c4e465a04cc789002e0e045ab82e90cde1f6c65e82810e2618b404c80e59322333a04cc78b194617441498c130bd247ca00bc66f187a5b1497d8b5705d219bc3ed8cbd0f420a04389845b2bae02645d880190642524c957876d304221940c090c129b6005cc3080e504f661041e28191136109ee35892650cce63dcbcc8197114903960ca81992f32610200bc6c30d721db400c84c712f63d84ae5808704f6005a04cc66f08b62d5c12f86f905d21f6c65e86cf06661e5c9278767074a4edc48b89190522006c4208845116e00fc0fb8283118e0a5438b809901ca02dc2168803111e2c646518783308a0a84beb89d318261fdc2d6855f11590cce22d8ca305d2125418a87870e1a6114a398509027621643cd85031b8a423433a83330ff919be1d783bd0fb61f441df8cbd16ae0ba43378c3d0cef0e8c1c54675908a2ea4beb84a48cdf33fc0ed9383278519ae3ed8cbc8cd341d47b18ee3210a0252332d3e92ffe4f9a28fd41f05c6147a231c75906523a8401c445b8fb6079c231866508b619a42ae8c008cd3116c2e887c90f964852332c78b25f5198e2d6836888c71f2422d878b0f9651cc2e88b1488b7116c3c4878b0fb632f467686790fb233ba22dc3af0f121e2c3a6845b181633eca0b9247072e2d7c83d818904460a843e4919a88b71e243c58c9f0fb21e2c22d86791811116e22d87d908c60ebc3c4878b0e9a491c1cb907b031219e45ae8ce3044616b42e68531a3321ee48cd44638e9a600a22dc78b0f12118c29887d90cf2116a32fd8d7120d149e29390b31d2a42da293c65f245e149c911465f9d2a489a0e7c1cf29ad196e7ec8399072e1ae413e8329163d05960b2865b1ff105960b287030af61adc633465bad8a0a5a327d0af14964292326d1bd21ce477c5cc8f348c97134c10343f98b5a0fe2037c06f066239b42b2800e8387054401e864a804f070c013464983ba06a2323d78906d119160268e1a8c87415c38a903e84f71d6495794932bae01d4358811f0332430413d463d8966008a2a0cf4f0c063d42265c4cb0a82437a2c9c02f0066164a21ac5df3051010602084348ae701042b944478082111a283c0410a0d0506020814083cb01040f2415f8082057a31dc04127dd18de0208a2686e701041b945838082160a316c0411a1918a60208ed484c70104131462780823192312c0411899187e0208c8c8c2f010469a460d808238aa17bc04105ed17de0208ad4863f010418f45f58082516a2f9c04115d1112602084488bbb01049ec450d808214322e4c0411fcd17160208b9e8213010408445c380822caa2e0c041270916f6020958e8b6b01044d945a5808229c22cfc04117d116460208c148b1f0104606458780822dea2c0c041166515be0208b268a930104649453180823412294c04118d1142e0208c4a8a13010468d44f180823452277c04119bd137e0208b5889b3010460c44d780822f2a25ac041167912c60208c28894f010462e44a5808234ea24ac041184912360208b7e88fb01046a2447580822daa231c04119f911760208d0688b70104680444b80822e2a21dc04117bd))))) (q (q (q (ReplayFast.packedGroup 6 0x177420381e482eb0c1419a8f610e4a1f840f3830b078e10146c8817512a910168d28402866b0ef41e380350e4a1f840f3830b061e0f1c21b84030b821c0c6c88335035605d43908404886f1f841858305061e0ef41e387a30e361c843fc88ff03ca550c3a744298bca155a212c40312ed101e0ba825a880b1f9447f433586160f1ca8d833487b759940d5436783ce55641ac83a318bd0cd64c181aa8597573c40c8d310c020c5a163c9b1076903663bf858e8133026406c4255845e3e1a11ac8191f5a3d2c19a9061036e3e5a117d71d06620b7a0fdc51903121ee447c406f866201bc9a741c982d2188a0a5c419159a2aec1d38ac50f0221bca8796b681cb1d7c2b285ad0b9a1eb448c842d26d9026604c8bb081b317245d840bb84aa07ea049d06b056e3d8a043c19b3022100a03fc9ab1ef901860c080391352017e20983db080d017622d945080a70094b328009006a61847b093eb139e0f24044808523e6428479a9137237a052c1448053047a090c8cd95a522f1014e01d9211226e014c0e9938b104e20ac9b980d909a202ea029d2110bde0154084982d0e2641649034025aa86251c049400b8e260392004c05100a6002c8ce84af010e03440048051233e0a8c02e806300c208bcaa1969f20050026028800b1c8e014c8ce8087001201fc01290cf23360b4c3ab82cb230e0ad402780cb21fe0724410823513ce464c2d2805d00be018c030805107420e8c9c98367128a3c54153914e846b01448cd8179076207744fe869313d508be0298051233a0a8c2f786032342058c311853f2431021e028800b2336002c02882a32cca3c5401290cf2a86400c1de91870772464c5b1918a80170a8c00582d5010d002e029920b0546002cadc94eb028a00cc009c9f50791002e25c84af0546550c012800b27f2004c117803313ea576c87391f3204a46f48ef9179050a1562117c4b9095e4fe4151944327ce04fc0458235058e0f22043c08701aa00bc0168237299a0512043c087010a08bc019813e80ff0094151931f00fe03bc948944280ff009498f82a32cca15c2012c0090546614c01283ad128d009601282a30012614c03f84bf014a0464aeb89a90ae901fe15180090232614c03f95d7012101fe151802509861c444a3402580a2014c2579861233a0b549054009884a495415193e908ae1094918925505460664c4580250012014402983c90672467480190ff231612bc29f8405233e01fc8d0442586960a8a012c2a306960a8c3d1805100a6143c92a80a527d2550c4a3967731a201cc16a91a121fe462c8ce84af0a9a10448cf80250c0610144cf43e787ce10a42d584d6883b19348f9422b8d621aa41154405a0060cc48c9423f847e09248c2437586ea193a1f2c3e515b20e84561439f8a160f941cf8436879730e4202839f079505860b0906e879b171c2388ce086ef0c9c23142f7a6a65daa15cc2f705720f321bac95908da119c77343658b9644ba1adcecf096637621acc62703cd0b46b3282d086670c0c0688c8e864706441ac431389125a746b643118a46427a15cc2b90be50bd65668a9d16510b06c37819531210ae617b85af16110a562e285af0b622f02148d743138a414c6a7428383025cfa13dc4fb018a25b2130d80506d1095e0c48402845306bc48981a483b7257487441cf8b86043c0af41c3813217220e0c1c3218e3e4c0e0914a83873dfca53407d8dde507403e803882d71caca3d40b1991623ba015c0d705ce4c6c058802b0b5214643238548816300ac2d4851901ae0b9c98d80b10c8e1422058c02b0b5e0e2a015c0d705ce4c6c01584950a9202c465e87db31a608a423e850902e61e0431a40b18e2617bc058850926820ebc14b40b1a636152426986cd0b9a05ac1d7924302e6073c45f931511362324a4d86090162073428f83c882d717bc090402b81ae0b9c98d81c317621d9c00f890f262a48dc0ed816b17e2320ca128c950fb60ebc65e92430b9a05ccb62802a82d7035c0e18bb1003e243c91b81db262a24549bd8bbf02d61f6c22d83af26de32f492195d7062605cc0c2803916ae073cb6286731946344ca518c12839f110cc50416b83862ec43b3816b167650945c0416b81ae1c4c17381c31762007c48b890f246e076c48c87ef262a226c3658bbf04e21e9417582ed039e17bc0ee822902e6039412b851b0bc205f4b3281971eda4fa49c18f19062e210c15395a5099e05ac7dc85052fa23f2419891ab23c9095e65182f525a63472114c1dd06c22e220e7ccbd064662d472b84d31a3a2ab4304860526b610bc0e741dbb1a64d0465e83af232233720e1c0d71caa0b9ca1c81c30b8e337437b81db0f8a12545fd892126365f643b287ed17e21104c5e41db85ce035ca1c81c319ba395400b930d12421fb40ed848d16e24c6cbec942309c62d920edc2e72872171c66e930d1242076c65e92f72e8605cc98d97d92a5215841b441c3ae8605f40cb81c31361076ea1c974302e6395417385c703b63374986892125ee1fb498d97d90ac21424a118d0e83b750e466e85c70bde0bb4175941f2e8605cc190832d07024c343c08923124e4dec4108bbf1332077411481db104e20a49b9886f10b60e9c1dc86190c2a26c4419819706f2474c5cd8f2484535afc2f08ca283b7074c09b815703960adc1b241c38642010a0b0c2b71edd) (q (ReplayFast.packedGroup 6 0x3a8482185010e2e23cc97b83690b1a024c2d68388836b241c0da406b80d60c4c0dac427183504261e3924315b903ee1d7845b28a200acaa183af056a0f1c3ed87cd00ba3d84461928b0312066443185c13029024e02c863f0bfe11ba02ec7a507321d3c35887f880570ebc01582b52bae012407d82e908b604241cb8399065209f401c805d0ce608da02ec04901f60ba40158109075e0ad40ec948b024e017456883c50a2218fc0de809282130ebc15a81d929160174aeb87db0312065404382370b7a18c2043c1812bae061401c845b0ce501761d787db056a490c26295cb0f9a218c0c982a91e8606549a085c10c6100ae1d7802b00ba116c3e986b90cca0f2202ec02b0f4a0f242a5874527d20e5a015c0870e9e012407d82e90fb60ad422d8381005606140c481812bae0f2402e80390bd619cc97d82371f62024c084832d0eda50e41d390c129b6079c56888710836556409d887b138e4822084c049203e639438a8679192213fc2568af4810f116ca2884b3056a1f6c22d87a50792522c0448a1f00321db4c798075255e524c084811f2182079c358808704b503ee1d780fa836306cc0da8faa81fb2e5492640fb81fa03ecc208c7327d20f2207dc0fd056a0a5482381890fb603f415a9665052a411c22d945101f606049f5808502660ab4b6281850f4a575c0f29247007218f486083ef03610ab625d84bd030206143d28759064e0e4c01c81af03ca130424883de852b5b1412cc143028a021494840fd856a03f4077948a81fb03f40c482c128e640fa07ec0fd024e40fa07ec0fb0fb606140c081950326575c01c825901fa0a541ec849b0b8246ea14ad5d7056a5c7c11b86310b8212b422785bd04320a1a07ec7db032a064c0c081852bae00e412c845b0f4a03f414a92f507a64f3422782ad072606c60d886bc852b03f414a86a90d5e495c3e94295914a46ec2198ea10b810966aeb82b50eb20c64ba583d7248e08dc35886310942170207dc7db056a116c00c876d064263cc15d83af29264abc1ee87d3030215d435890c106866104a4596650966022404391bb0b52170407d84a2839f0e040e740158e9a00520e3c037038d088e2d683f6843b096455341fb852a0f9a05ec6cd017901b61d9806c8317110c37f87c512424bdc2c587350e62062a0acc153116103760ac8694809307ec66c80dd06c61f6c02485ad03cd01260248cd5075e1f6c10e80dd06c6538448a88ab03ce2ffc23996c5194101260fd8cd9187603741b1822301ba05e410e83630092243c98a9275070d087618287db06c608741d183a101ba05e40f38baf15ee1734165831d258e3314acf8bff0d2e2d52165c0dd0b9a0d8c2d68579290233145aa97f5306108760fd8cd9043a0d8c06e82238b5a1f6c0f3421d85960c1461d80dd06c61f6c1d7821d302e4c7c5d78173074a2bdc2568cb7063a1ba49638cc4843b575c5aa8223199a213cb8f821d0f7240ac80d9212843b575cb8f865b082a0872111cbff0cba088c11b8530860b07ec66c42cb83f6336406e85d70b9a1f6c62d868719dd09fe2ec88bb325907ee5ff81fb175e09fc06e85d906c6233c5be892125c630ec3f6831d107a493c57b427f86c62ebc3b380dd03ce2df44ef88c518760c7436c84ad15ed07ee5ff878101ba17641b181fb03ce233c2d691892a1e248461d81730fda0c849f18af728e251a20fdc36317fe03742ec88cf124a248497188d3063a16fc1b181dd09ca542c57b838518760c84a42828303f60ee44d8835103e2089c5758cc52932394c0cb97ae844f1b9c104865e83f713942df9493255e575c0c281fa843b060411341fb920e2baa06ec0dd03f61f6c23240dd86c6079c10e901b0aae32841b48cd517fe04ec2e881fb08ca30ec06e8baf069a0a6c5e141fb83f60da211cc4130ce108761b48bff043a07ec232421db1a2079c1b1821d1876179c3c5944116aa08e40b989a12e1a2ebc30688ec84730d8c66a821d1876179c3c5944116aa63440f392cb26a2246ca32981f063908762f383af12cd080667a85a082d71e5c3f6816b11f5072e43883a682f712bc7b64175af7218ca09ec13b0f8226e4065821d039611e4a36404b97fa080481485f91fd90006000804b033205d42dd87e10fb20ef41e3813d0bda00d209ec17b0002012c0d187e103ce1c6c39281750dc20c1411c87f908621d1c3a8813d2a02413211cc17b0002012c0cc83bd078e1d3a0bdd543009705d400085bb0fc21c6c3ec86e1060a0c3c1de83c700961e94aeb85cf29161b1413e8239034a0e5c2498377121a4d840bd85ec8473012c3d2871b02ea1b841de95d70b9e1b1413e8001060a0c3ca45872503360604229803907a61112025c175000216ec3f081e70e361c943ec86e1060a0ef41e3804b1ec208e405586bf06ba04f211cc30502ea00042dd83c7077a0c343ec83c30e4a1c6c3f0804b1ec21b8418793610c76131c043902b02e23852025c5bb034a5994241981d06ba1d3a000c7250fc2079c1e38001077a012a000c305061e05d4370872531ae03543ec83c70fc21c6c1e183bd00021134a9f8239098e0d748158171032e0842000c1750dc21c94c6b87d9078e1f844bb81e70e360f0c1858305077a1e8cac9851908a25fdc00080a1032e09fc16580da82eb1c943f081e706160c1418783bd078e0cd49ed8f6102ea) (ReplayFast.packedGroup 6 0x276a0bec27d05fe029a09cc04d00123e02080c5c728963382044c6b90d860a642614027804e3d8c0dd905080db190c160404385fa3d8200fcce10bda203a00ec01d003e521413892af077a0a44ad2820b040a4c6c1908bbf13320244ba181852fb2395419683810502048402183bf0bde25cc09881971fba05f430a861906b620cc08080d5011212f41fd80ed20da3c740364101a02200e408080770816131a036d181068e4e940e59018803f0c84ba18271074e065c02189b0803b0244036801f04e20ebc25685c10272079c2e9801f066a08ecad287a504e20e9c1cd801d087e05cc0c98425260230849ce836888930ee42294139827213ba11dc27d122104e623086a3003e12b40368139278e243c98a823b03ce00741c1c1731f960da211dc271003e0eba09cc5a90a321122036c1b5003f12b4231806d027208ecc6981890a3223e42d485c7003e24643f7820703ce004c2698605309a50f211dc4ad00da1a8c2318013027208ec1c18c8504c2004c60b891526f619e468b8b4f26250e0e03686a3027208ec23080132e9a29da11dc01319b904e6231806d0d4612b409c823b2682490c0b9845b284a169c609423b80260eb4090800b077e634c22d801f284a2e244878c1302e60e0a09cc06d0d461184afa89210fda62f42d4851904c101b61c5846708ca01b4231813931a60da209cc6890d021dd43b185ef05021764936892310a64dec43c879507120c54bf19239015e2a742b38139116a4a2441a823b0679119e231836b0711119600984ee88c709e45d8806d31a61184351801304c2243c91b95f517691186256820688b7191c1c544598f5251d2209cc910e2a61020b4d2fb24b24bec2f592fb0fb6004c155816900264becb628413014a14d447e9664882706ac1d896648557550c0d4811930d905a67b6881b0b820aac0b4819708250aae3ed8f870f161e84c3682ab0a260064c39822f01b5104e77c857a81c3151c20980e082a71bdc78788f0816b550c05a414d82ae05340a9905d2a863fca229cfb506623d52222c48b00510fce2e683f3129110de09884f486df22dc38b842d108a0af4420825f13962384c918017043e037c0ed8dfb2202231c1b784612eed10c600b856e884f1bdc0028ab288371334c3084c2882b031c11440fd83ca1394090406d8e2601b2009c7130025012638980fc8003000402442ff85fe0122079c0f30091101e8388048814f029c024438f871e0122202c7130c1d0fde389854287df629c02443e7986a01221eecea700910f66990804887af1624024401d803a01221ddc9a700910ece1dd8048875f250402443a7b0ce01221cdc93700910e5627b80488727523c0244387a5d601221bbc71325e90d8e3898b5286bb1c4c945434d8c26012219ad73900910c9e49f8048863b1c4c2b443198e2665da18bd31d00910c4e4e08048861f26d4024430db0360122185d80b00910c163f5804885cb1eec02442cb8e265922160d5d500910aee4758048855b4d7402442a58e3e012214bc70500910a56381804884fb1b8c024425b8dba012211ac71309fd08962798048840713b402441e589ce01220dec7d9009106d63f0804882531c4c1cd411b8e4e0122084c36915fa081c13685af0b4d03ee461989d026502463ec8012810f10442aa407b8b5a3b6a036c013052d011e22684e5129e126cb3284c90e12242cbc1402b83ba00d2011c329064e364c2dc4015802e2ad2009c3af2bae00540c08091081a00e43ed801308b6514404396c525f66114386802b0f4a17d40f388d716da484c0cd84030dce56a41f786c50e860f7c2558022802b00541d796c528e64bec00987db0056079c46b8bf4802b0ebcb62947325f6004c3ed802b03b2522c00a81e711ae2f7200ac013075e116c1e283c72d8a51ccaeb92fb308a1f6c01580870322065411b905f0bea079c46b80a923ca42cc8ff83e32059004e1d787db00921c3c1ca948525e6600c194818900260f1cb6b83c503220654a218193097a011c25982af2bb252bc97d80ed03ce00549e28fe3062e307c8f291cb24523d042968b42802b079c2de86910bfa34c460f4013b0060ebc206807506521d649798277290a0e5438787db0f4a012403684bb097a52bc26083df25f6046c00a807b01f60e6c24084910966103419495d7055a079c22c8013036903ee4dc82fd1df60f2203dc329096606243a295d700f6079c201825a80db0ebc20698030e1e09dc1d782e500da44e405dc3290029024e03590e480eb0c9c112406b99022fd202ec4d717822e849638bc8805700ac1e183af08b6017400c876d064263cc03a92af06a2269486086b10ca604a202ec3af0056575c15a880707860f1c3ed80fb00d6024c02e81811ec2095c256928b2dfa04fcbdb849d00ce206411a83311b1d01761d7802b056a0f1c921839707324a2c19486b9027e0172049c06b01f600ac1d7840d2bae0f1c3ed82b50126490c1cb81a5021239ac3a283290405024e0c08257007212b437383ef2dfa195a035c0fb00560ebcaeb82b507860f1c3ed8519035e02ec03585c11b220c5c9b782a50e8a195440397b7093901ae01583af081a575c1e380fb0352060401c8173056a0f0c0d796650a321f6c0f3880705ce012437c845b095a173c9459265027e15ecbdb806b036a133c247870d28a217ac25b890d0b8e))) (q (ReplayFast.packedGroup 6 0x30e88a880523b5022687a8f0722e603a401d938a80f3077ca00832f00cd01d6aeb832900721d343a2829f2b52126ca03962480db575ca0b8329081a00e418082fd290a50143a28303078e06d40888aa3176256a4c7e40618046059c1b083c32bae505c194840d00720c0417e9485280a1d6418183c7036a00acaa185750ea60444551844f045a158a011c02b03ba018401393e92a8615d40da89b1003a575c0c281ef040a505c0888023176219e45d6406180560244052806d00ea0354aeb8a1f255e1ae4030808880eb01e4a42802b03ba01b400e81b5014a0c7407882cd07860c04aeb8205282e1d143a6832900ea08e415983d302e21964088856280db00ac3d2862b30c212bca0b80790e8a1d349568865005618ac2bf801d036a139428698610e22521405284af099e0774021817301220b9c18e83c32bae505c0e8874d065201d411c812902a6141c2b9845d02aa33740fe843a805701b406189af0055030e036812701864c7c0ee83da824f01b4aa18648818701b40fc861d0e9d01b6a498fd9248602443d2931f081a0e5c1cc807506521ae409f81d52e1e049c0fc806d03da17b44df841112f20084061406d827e0f1c1cc840d04224c7cb87812703f212ac0364211827e4c7c206970f07321b0c35c84c707321ae4361931f081a04fcb878127072e1d6403a83df04221d341ff92d91bea06840cf83c7207e21740ea81d906ee60b41e28bdd0aaa1ebc58d842f0f26093465e8f1111ad084624284c6827f0e6436186b90d620e5c1948759081a01d498f92430f4a00d4108821d034a59943a7813f0ea602141ef849311fd0876a4995430e9e287c60e4211835606a4b32821084132b145638419159a09fc558420599ce5bf41e441efa7d24b0c1ae83c883871b0c35881812ade126413d819707da0edc4d8412980020484021800b05fa0f1c013831d07861b2c18182e705662b24267869d025205b429380a9181d05b62208206825308c4a1a4079a90a00741b095d704ee07741e48129043a6394b74901f1222210c03c950d035d059ea0b83290eb2575ca4282770f4a26bc30e801d079204a4388833301a612f425d821d06fe00e41ef816702d905c625781c9108505b60d784811545055625885910b1e0eac1f5412987920874536409584860252070c9631e7606e41ba408183860dac0af404388ae5fac423857503ba04a4967874b0bbe16dcba797eb030e060c22b884712a6009c23b87110f2205540f780430c56190407094668087177cbf58457108e07740948027259e06d423b871102aa03444a9879103de01dc13a86c70e961f6cc69816d095e1c2c02181710786020416e41ef860208aa021c02702e601dc03c81310792010c06d823b040905560ee85b708ae177c633843481035fac09485df03ba009c19c89530b6e115c0c1974f036a061c3d183c9035e36dc0aa966502da561c272896101025892094c7db31a60ed41dc81dd259e1d2c3ac85df0b6e5d3cbf5818708ae211c4a998d3036a1e8c3888791069607bc0cb824b0cc20d441048c231a1204a2125d7eb0f46177c22b98d30b6e254c42381872e9e4b3c3ac81dd07721c443c8834b03de065c36383bd0e961d0c0c181b502e62144461816d086a022c2728b97049649dc0708524849705b4267883301b61c4415a87db05aa12bc83686711d364adc102823b050202041258ca319ba176c0a989cf0cf64f7a125c6791fd2160a11dc1c3039e0e32102c0db14aa0c2465186a30cf24ff461c41ef84ea06bc4b480db04aa0b540f79293054e210ca8d93a113f1072e84d81b92261070618284bb055906feb598199033e206a0ddc70d09924ea431d85c1038105962c38165080105f62eb81790a061de418d82670276135442a88a90a5504f63358013187a04f41c5817d11fa06ea0bec13d07161b2c47e801716ca533458797291a262ec418c97de827b0e2c3ed8cbd06d20a840be8ca3037e072c0bc813d1801072e1c5817d0fb632f41b481bf00260ac4a408206837f004c61e81bb85262d5a0bec38b00260da40dd8ae10cd605e42d6817d07e506ee1c583690376004c61e41bb87f219aa0bec3a315f1059637a863902f21b3422184d31f9622fc44d88b713c66404a4d886d04ca09ac33e95ac804f009c407414f8a760d9c7c340fb85a64faa07ac75f147903be35187ac81d70f141234009848e00241e381a101d60f140f3800b171e1072075c24701d607740f340eb81d617bc1238009078a0f1c0d0810d2d8a048432685cd01de3dcc1e3839281df14cc972836881d717bc004824701ea1544a7b81f9033e068407784af037604341e28353078e5b14090864d0ba605f42e140e383ce198c31340c381f606b204bc5b103cd002612380c303ba002434d92b103ce17341b44009848e07741e380c303f23a7404b9215078a0434004812101fa0f9c20e4009a37a091c1e291df0492439c0fc8009242205940759025085a283204bc1bf2142053c12383c7237a439c74e81dd018607e425484af2416108412580971e6a599409080fd0775025e0fc80090076025c0718289021906fe908824703ba14bc98440c38fb6091c1e29309078e5b140de8ff9018606fc840909d0f2617c465e41bf837e435c87187930a42328a061c1f9242a42848ef8e0d0f2612bc0618ca283770e7435886b904ee) (q (ReplayFast.packedGroup 6 0x1bbc20a40a1818e1bbc00c826f022a1d2204dc4ef012b1f6c0f387db0136025497d80a10052050c2f4830906b2174485a80af82760e22050c7db0136017404a92fb0bd20c241ac829c81370da404a8309040e1f6c04d838b0bc605f4253409b89b2178c24a40958fb60252048c5eb0f16024204ac0950bce5b143c5870d24aa628c22b817307620f5420d834507fa137c19580db0136235492886bb0cf214a204dc6790f0a125204ad6c501360ec404a94cd071619e4278409ba99a0e341c54095840e025423a94cd02c9025636682650df2079cc8a80b10e6e22fa048c3d506890226201856102e62e22043c68b0d120c543b180af0c8901e610c825b023501d629c954a80d305a40904037806e164a018c05d024210a42ab80690b7601d40c4819b033216640c1850f3102079c26780312bd20f5a018c05d00022c74a3584cf00620f24b1583d68063143c1dc803112d24eac03c4031899e3b3c2ad87a3010e3e1c06a80fb05aa0b64a2c839b0a3a096c06d8207043638640188ef4810f036c1da83050b860264a2e815e80f3133c0e382c7052e26a203ac429247a155a036c001023501a6c45855680cb0ee40134063875a007a030c49701410176267805d311217a4ae1874b0b76017e2f481e72daa270a02ec1bd0c96079a018c1b902924f0c0088d59212641a483385fb00a24e2a007d66501690036010801f077a0eb4048838107720174b32800d001e3fcc8068f55202a039c0ab81b31fc206240a582851ffe56940319002801f007c1dc805d001a0eb4b328021077a00c474991110362513486a819b2cee0d540074031803e0ee402e800d075a599401080910702017c0a6824900c2560447c81a90b520d8403280311f2a432402689c9020e026c506880b1026108c40e885f10ea0a2c0bf837907521d840728bcc80cb16a412480e700ca04e4104806f050a2bfc865946b0425019607382491392041c409880d0846217c43a882705160de41d481d30ec226dc5e380e51419018600f8021077201741d69665001a017c0a68091070205cc0c4819b00c23db403280e702960a142ce95a500d206dc7278f9e80d3058459785810b5a04aa032d05d1f2a393c0828b790846576433f406180ba066c0c48173003e00841dc83ad2cca003402f8249029a024409a96770aea018401881c522923e5440f88232d564d9c026937b12524d3ca6c82f50aca05045e682e90369018628d8249003e00840a683ad01220e04073814b050a01848be8fd12b4a4684031c2b716590186037804d00c6266c2da8fd30b5a056202fc065223e3d7c0cd967701ce47a48f385ff001d003600f83ad2cca00841de822f08920034198833700ca469c88f9167033659dc0a895a506da0d7c8c585ff047a0adc17983a509bd0036010801f075a599411783bd1fe6403480a80e702ae06cc124832f1fc23ffc0c48185033659dc96195a506da0d7c04290030bfe4f6c15b81d308be20a400685f5204e11ec421405d8042069400f81af06c206241c880910f4a0484172840280570cc40fd4021877e007e02c8091003e0484000401f80be007c95780f30581007e02e805f0056007c05295d70792287c9f582772ed6505c14b80bb2bb5007e02f805d003a016401580910f4a575c1e4820527d2077c0139841280200fc121828515a210340c48181003e0a5401c8411137e25e4010835b081219a417d8095026e212caa78fbe80bb017c00e8059005601cc1e295d7081a06240c0819503aa06441a1803900c2156c7fc805d00d20cfc13483d106220cc40fd830f0af501a629b829513de25e202ed5d7081a060401c81910312064c0e681730122572c13b976b06260c5c4c995d90b8e0a1c088805d05722b341b28ac480c3575c206802b030200e41a18195031200740c9807300b2024403095cb04ee5daca0b95d90e9a1d6414380870202079caac988c80c3575c206802b03020d0c0c8819503120f140c9807300be016404883b300c20a542f68b1f061a08dc2e0902323ba08fc8f880a907c6427a030c33f04d20f44188833107ba07ea02fc09102420166015817301220d840118061081a06240c081dd036a575c01c8059079218649f4801d082659949f58a1f255e63840e182870211016600e802b00c23d84aeb81b503ba008c0f78059040a0f0c30a806700f201a202cc05900c207740da802b03de3d8401187a500320c8439992710786035c3c9806680b306d4030835d00563d84aeb840d030200e4048845500b20c8495785390d7213ac02f84c680b3008c015806103ba06d40f78f612bae081402c819706c60444033861500d32ec43c9927080b300ac0308f6103ba06d40f795d7040a077c048802303120d740f9880702e60e04204828d15a20f0c30c8615106601e402c8ec902950186011816706020bf4a429417280a0f1c0da85c706c217bc015817301220e0420693430c3218541e18061106601b40cb80750112030c07880ed00d244548ed8f2701d20a340a540ed832e3c1c8bb917308d62e72034c24501da01a4950814b051a3ccc2158f3081e3266c4c585b5024626da076c03f01da44c4cb88f3081db00fc40291351dee11ac1468abe818720cc89091ed23de423479591d122d203a4215804f00766502044c83300f212f418e906d01da4ba4044803f01860cbc8f88f4508b5) (ReplayFast.packedGroup 6 0x34941e783c506a6067c0c883bf2612038c90a403b808e00a414d80070e1a1f6c0f392fb002601841de83b107721f2c01d85d1079e328c02e84570096016cbce86610d0219e401e405b86ce053cc309141037242b2025c029008e001c38687db03ce00ec2e88ca3079e115c030829b07721f2c1d883bd206a0b2435985a32cca0d44085867905121a04576803dab3a646c679403b80c2001c02392fb00520a6c1dc83b1077a0cb4151803d1a3e0b24b3289cf021600ec4fd859a807b0184003804725f600a43ed829b07721f2c4d283b1077a1c34009803d00960d9c0a7986130860174915404bb2365e7201ec007008e00a414d82a325f61f6c0f3806107720ec41de832d0026012cc30853b1d26016c46b82df05da00f416b404b800e1c34014806107620634023829b05464bec3ed81e707721f2c41989a5077a006400980ad12aa015c7e698430332078c02e804b1e5e01bc9154061808e00a414d80070e1a1f6c427803528a2009c3a6874b00ea018402e95c324de16641fb819906a60d5c702806b03964842035c3c305ee6182030c04700520a6c0038027006a029442787db25f6004c1e7818f20fe014c4d295db1372017e1b3921480b7053c0df853b1eda2a3c2d080e2808f001c014878b2882024401480070f16510400c80130f4204f438687db2daa5b141dc83bd134a016c02f86b51332550c0458595255a0d3cc368411080601f4030804722e1017e4d285510a9e610c257901280b7269400c8069023a2c74a3584030c76319c0e3965312ea0d3c05880bf042a011e3738228800f1f44b6280070f9200a43e887db03ce17a409e80130f424bec14d809d008e198c18480af2139011e04e81e70032011c46688cb119222ac3f68ed309be0c241b489d1197e167a023c5c7008e181c08f8486800f23f497d87c900521f443ed81e70bd204f4009805b134a0a6c003866306120da4129817d0711001e0f385c7000e0d641848369008e233446588ab25ee2744b0981790b3d001e0f385c71da6243c48c93150fde001c02383670b66520412840478b8e181c0e6804730862fd2003ced312321fbc0f385c718be19e43038c39039a0f24003804680b700a400c87a10f9226b41e287d10fb6079c2f48013008e12cc069807100d62fd487283670142100a014c09b00be030c014870d0bd226ecaf08433059500a6061805b0136017c04b85a90172004c04a80430e1a17a44dd95e107fa00a421980db09c20d241d0891705522d0446c95a52f6e30e433c878517cd030e02d809b00be025cb3280cb0b5202e410386cd00260254021805d0f42115c38684e101b6245c1d08845116e2d0437c871705ce0aa4ad297b718722b6c33c92c517ce0974997409787620bf415781a1033617a401a405f8026016c04d80b9012a081c021925908ae1c342f4933d24de5f941d887cb077e025ca92841b02f6017a05cc7a108a216ec38685e90401026e00980c30172016c129836906121ef4009809b290204f40be84b503c2112a061c13d0fb602e40f380c30742004c06d40c38d96004c06183690b5a03bc48c82cf002630c2061c5d10b9a310a05cc0b9299a04f433c832a817304f4a6680130cf22f5a02dc013018602e402d80130132533433c83ca8173016c00980c90c6e179c28795c30171032600980990b5a016c0098ed3121e4c5493a94cd0cf2057ca448c3881471e2c2f596d480b7028c009809301ae02642ae80c9026a1de405c96b30ba2448c31b932700b622a40b9811925ee61b42d4961281af004c06140c98026057c009809325f61f6c18f85d1027618ba051c01303ba0c7c04992fb077e02642ae94eb2906057a049c0a3073d016e00987db063e4bec05c87a100b600d406487cd01ae06a425996b30125035e064836717ea5acc0d296650e820b0cadc83c881930d9c1b8405ba5f602e400987a10fa20ec41dc87cf02be032440d81452d664a0c02d81a48193096468f836b01b5030e3ed831e8173004c059809481470f941d283a31725011e2f680130fa2003c938813d008e02760f3835918be16cc14988d6808f500493880130f820d9a011c0272d3210f2008c5bb040d003e2ab81b50aae18ac31086151ff24ed40088063003a4d140238aa3040e03e400780e08023155c31586210c2a3fe402193b501920044023820708820b440ba8f6c8023032436585570c56188430a87db1ff2010c0118711268a00441039459088203847b68ed9013a05cc9d1819712d2036c351849f27fa08c4620401181864d1438882b5077a155c31586210c2a3fe402185ef276a4e84011845f2a161134b4293cf18ce028c16a95e50392051c0d4907f12e6084c06d8d65103234c405c8f3d01d20bcc41583a51146386426d81b9002103262ab87db0081030e2ab93b52742008c7fc80c30192185401340c98086007c06b80a5031e4fac08986150c4218ac07380c92a16568c37391711dda0392073c043003e035c9d180a5031e044c83f97b52a160f244b996fd01cb044406d40c9840e0384c3a80c881af185412340c38aae3fe4b4c86150069008e01181b50aad008e01192fb001502ee0218c548047008c0b785772d9210e4af285570c2a513a011c16f25f6155cb64861500860f0c1dc82070046111c9078715237502d62a0860303663f7a050c7a10e1e60341e080a08163)))) (q (q (ReplayFast.packedGroup 6 0xfe0218260801f002c00d803b12421fb4a3a98bd00e2248c43c937b10a600d42f78ad1001e01d456082eb05da1dd45a78a9d06d60c54344804f026e28bc30d803f067901d6c6998bd0b52077414182610d02081c03f8af2801f002c00d803b12421fb4a3a98bd00e224945688679006a634c02c87750b52248c43c88b7108a1bdc36581dd0bde0af438b83b90d1601d44a18b0b03b644047bc94cd001d01d63ba86cb0d161a0457986f70e2e07742f785d5040e021c560893906d6076c8804071802e2be4035c01b001600740198093040e1754025cb0f18aa00dc503403b803600d498697932bea17640218c128037002c36580350036028c035806300b20074c6983bd00ba012401d80e106d21be412f83b906c226944e289b1026201d43408071009501d63cb820702da4f1c2218e5911cd01c610784f5044d01ae023808d00ba0c6c005801b0146570401a81dd009200dc769890f24ea01ac01d891f297a05cc1b485b7171101ae00d959f0d02012a00dc01b00c6011c01a81dd080a006c031809500161a8c36580710742565c9fe891502e605e442981a9024a01ac19d40718036018c06d406b808602ba00dc05d0036016a030c03505d20d843bd86f900161b2c3cb81dd0bde211445b88e10e2e087c1b781db221d006e01a809f31a601641de801d00161a8c3cb81dd016201c403a8085015a0184035836b28ea006c48a8405077224bc43c91a32226475c2818eff05de0bc406e40b1801602c41d2804881631be41de800b0d961e5c01a81dd0bde51d448b8915080a0ee443c808d009203843bd836f2365027e023838101b6002c365972900750116005803500860112005c00b00d1027601b8bb08127010c01a408f821e2b42045c68b03ba17bc17687150d5644c430c9136810f26940ee807f8dce00643db8655017e635c1078437035d002e020800b0a320da400e826d006a0e04031801d086201fc36785d92bea248c43c937b124a211442087750bde08cc26f838901160ba4c9188e11142227c0bb868101be033c345822110624dcc437808703fe02dc1d4828e81171b3c174992302ee037cbf0407f8bb20074031803500b2110c36684312bea248c43c89250eea0ef437b879903ba17bc26f826d07120ba40c5923b07721cac1b740778126157404c407381a6079a022c6a304c2243c91b80450baa00ea022cb652bea01aa019c037290212b403e80c700660b8c2d4808b011e00dc2568307020608341278045026606bc03f81ad034e171c98c8273031e05cc0e68fdd0dde404425095e30cda0f840f8948100e601dc92c809f011a3f3c04e87ab00b600ec0f58046813f1bdc3e289251242249c46987ed1042027c729845917560e8461b409f8712497418440778b520c2a022c6ef018e404491984a08067031c2d4809f0066011403b81af022606aa03bc6ef018e07641e3807720220fc4250404583aa02c2019c09f0066031c01b85a9008a085c1e38103016304b40d7409f813e0004a858034813f1bbc06380370b52404403f93ff008900de2d480e5006e075c0718103025e082c04f4037803a00dc058820681cb00dc2d485c1018e1bbc13780e3026204bc081896d041600d41ca40e38dde031c93381af03aa07641e380772f8e40440f440978a2e0e5201bc0430b52025c01b85a10bca16a404b80370142038c0c180e52aba0574274926703aa01da072c1e72fb20022071c5a9012e079cbec81ad018e002204bc1e70b5204bc92c84570aae028405c81cd033a0b14bf28515078e171c0fa8327040e025c30f84d32eb2497a004c207012e18942d88262800f001c00440e1800e30ba06bc00701f9002e003800a81a7001c5c740cb800e1092064c0070799030e00381ce8173001c1914041800e0102058c007088d02be003841e815b001c0a040ab800e0c92051c0070ca102860038976813b001c30b409b800e50f2001c0070005025e00385f6812b001c5834091800e53ea046c007180902160038b3e80fb001c1da4075800e2602038c00712f901be00385ec80d7001c5b44069800e13ba030c007157101760038cdc80b7001c5da404b800e332a024c00715f9011e0038c40807b001c653403b800e2d6a01ac007024100a600f83b913610096208841a8027080c11283b6800f06f43ed803b000e004c01285eb0fa217a409e91ef03ce0d642d9822318bd00960148007004a00d41d891f3224206e484640358052001c0128f8709961f6c01d986101fd009601287db00525acc0a185750696023401a81a503520ec4b328048804b1c343ed803b0052001c00987a10f1623f401e9543004a011c961808d010a012cc0f82352bc1012e08c986d01561114a9a4047805223f4009800700761e2c01e80252a861f6c0d281a924aa011cbfe840f00930b2c0dd4047a4aa1e2c0148545009206ea01ed5071f0e154c2658513308500ee014800725f61f6c0348b1d28d61c342f588fd0c76319c03b81631f0e4fac265402980521f4401480070bd64bec2f4813d002647bc0ee81e706b2038c2d98c5f02f20fca014c3bf000e00a40c8803b021900a6014803b83aa028c0a14029800e0f1401481dd00260434b62819525f64cf406d83cf06be038c9014029800e028cb6a83c505361d341a98191077e0432003c029000e011c97d87db053600ecb6a874d0e96) (q (ReplayFast.packedGroup 6 0x46ec8f892132046020c054863102b60cc417c40138012079a003c005001e000400f80170026008c1e494eb000e06540c88193034e00941e883a713560c4419f8269030600cc0154023800a004c00f801704fa003c1e295b900ca03ac7f898e527d600ec0014013800a0004011803100260f22018c0050046007c00b800f000207547fc80970071008e002801f002e09f400084fd0046011401c4023801e3fe493c80230062035201cc005003e005c007829b04fa000427e941d006e079c069803d0792269401c81a70c22100c984403d800a09f400783c500ca03ac00180530077066ca3f40358d464f1a018c00505fd009e007803c802f0014007800103ce005c1e494eb1ff200c4013810c8063001400080170792003ca758025067e003c7fc81e7004f034c02f4025800a069c0c98195001e3fe405c81e7014a0c344b480db01a6002424f4017800a003c00083c5004a005c93c921902de0b843118392802f001400b800f03ce004c069800f03ce47cc03b9214804b56e40134017802e003c0394017878a079c786805f001f001400081e7001e005c92a988b0bca00941e4901f27d24f94013857f00a900960028017001e613406d925924aa066428785e508ae1e8c00083b900fa21cc182825b054a0e4c012946b006214f41a08d30804b0014007984d00fa21cc15284570f460c141dc801701b61794c4581e71e1a020402b4021800a00743d183b900fa26940104017800a0094007800103ce0a54c26988924aa628c92c988b0bca3ae40c381830332174c01d8035177226fc00b8db712d225ac1dc90c4806b001400785e531466134c458eb9004a079c2e9803b04b600d4439803e804b009403480a3001e613400c4025800a003c3d1800124aa115c2f28eb90306009200cc01900d100fe002800100860f2420380d1076d00ee002800100fa063402991bd23e63cd48cd8ddf1f8d0096002829504fa0c1401284dc80432024182400f801e0174007803b007e01a40f385b108be00840319465121e4c542018383171100fe002803f040d011e002803f800200141c3403b800a000401d8387040d00ee1b4800f00d2079c01d99151182246405193c88077011c007c00f0076079c1b4918913be3afc5f08207118a1b641f480d7009100ee002800f03ce0004031801d007e248c490937b0fda0da4ba986632a1e05cc01d80f300970b04a4c403b8d4651a45598ad115f22b0497e94cd15e9003e1b483730712018c010801d299a00140f385d30076248497b892504da137c007832b03ca0e3a01fc1e72e4a00fa024c00500020116063834c80870014000954a807f079c03d8c131d762cda01dc069119e01a4a6c8494806b001412d8295040601b200dc1330221006602480472b82023200bc4f924a900562f7860b0c0a07342d48002801f15f42e0808880171e0406c4005806a002c00d800f00c60014a4082070baa005c05d8017000a0054005803b12421fb43ae809d3179005e00d800b001e001400a80630dee00d43ba801707ea00ec49087ed317a00dc06d4017a90200fc031890f246e010a002c00f00c6005c0028681186e006c01a800b001e018c00b8045000a010c00a89210fda62f42d4801903ba024c1308207010e1b9c1be837b09ea635c9f682ab07720f0c29a8f0b0825010e986804324d9001600b801b0dee002c002808e808b006c00b8015001657d449087ed28ea030c00a800b0036003c00b95f512421fb4a3a892326f61dd403186f702be19e461c8045157a0dac5a7990b0b0a0f92022c9d501b5010e2ec804317c5005e00a800f00c6006c37b800b15f20014022809928ea243c91b8016808b006c00586f715f20014c8f800e802f4c345f34015801e018c00d86f700161d7c07a86a31d7e567c0028af8801f002c007875f01ea1a8c00b959115f1003e0058015007624843f698bd0b52003c01a83bd00b2077402182ab006a010c0ee8015001e002c00d803b12421fb4a3a98bd0b5203dc1de80590786019c01386150bc249c43c980170096328c0358ad10d3e2b8201fc03f040d00560058035007624843f69475317a16a40228059003a634c00a8261040e0ee40268ab3249e2cb2026c0872e69011600d800b1682109c0058b41074200dc5d8801b0dee002c5a08005021e2b4401b8033008a081a007c01b0dee002c3658035007624944918921108a22dc43c87ed28ea62f4038877500c2003c00e8033040e1754028871700fe0134027804304610146005801b0076249449087ed28ea62f4038868b0dee01840078033040e175400e8845006a01fc03a804d80a2013415f82650086279a03fc01b001600cc10385d5006e007401a807f0742263a03fc04313c901d6005801b007624843f698bd00c2003c019820709a2249445b80bd003a51d40388775124621e401a85ef0d561c5401a81dd00fa4412030c01b001600ec49087ed28ea62f40388775124621e449288b7108a210437b86cb006a07742f7924f13960ba44709923057a1c5c12080cd0d12076c88283b900c24404b4081f71fca550c825404f8d1201f4045400f801e002c01d89210fda51d4c5e80710d022bcc027800b007624843f680b328e9013e005803b12421fb4c5e85a9006a077400c804f040e021c03f93ed06fa0dec01683b70182031429a404f807624843f6800b006a) (ReplayFast.packedGroup 4 0x117c020800503ce000c00783bf04f20d64034800b014216a42ab83b90002007412b80c92b021f0c4918927052a4dec3f780150c0e133c03c8007257a068c81986910c522b445a7856e800f133c0d28f372a3602d419b8b60800700240348003003e028c00380370031001e0f3800f0012026c03480a30aae000c00385c700de0a6c0238207278e24643f78607039a006c05040098026003cbac8003003e001c2e381e7008e081c00486d70f86521c4908ebf01ea0e14ac884168027007c0204003803e036c00983c5001e3fc4001800700de56e400b801b8b2e2fd2008c069015616a40f38095004e01743bc894b120a1fb40b593c90022024200bc00f002e079a009c005001e001c0378457003e00041e481d51ff2036c00980b9033e045a009c0070036004c08880050002576416d83d909660b0200dc00500020f2400f801b032a06440c9830d03ce036c00491dd23e20cc4811401b800a007c009800f00020f247fc94eb03aa001c14a933701b6008c4ed970f04b600bc01682190035008e00f800f10ba0d9c5ee4013800a003c00083c91ff253ac0ec801f000e4cdc0f3827d0382029c0098bdd01b6005e1ac809b179e317a009c00500020f240ec827d000e003c99b81c1014e007c03783ef1ff253ac0ca819103260aecad2801323ba))) (q (ReplayFast.packedGroup 3 0xc1df800f0142155c00081e700d2002c1ac87c3124e1fbc00a84cf0082002601481990095001e007800706b20024020400780060efc00780a1000e081c2dd83cf001a036c00183bf001e028400382070b76155c1dc801700de01f490091e729020202006c00f03ce018c00e80c90012026c60f95592e5a235a004c003077e003c0508007040e16ec03780c9003a155c900800d257a06642cd400780060efc00780a10b52001c01a8915121e21e491b800900c60324234805d00b6079c007809b1dfe0232004c003077e003c05085a9000e00d4487923701b60024008805d06d60232004c00f03ce5d642e987c2800f) (q (ReplayFast.packedGroup 2 0x1c00080030016028c00c4003800e002c00183bf001e028400485bb040e1b5c00085a92eb21d84a4387c31d7e24841c28af8800f000c0048021000d0026001800f077e032c00083b9000e26942ab829b00fa01bca40814f3086166c1b384ca800300140018007077e003c050800101e60022005c005000e) (ReplayFast.packedGroup 0 0xa06d400781e701a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40144 : (runProg 6 (evenMask 217) (s40144,get4 s40144 0) p40144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h31 h42 h52 h64 h78 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40144 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z7103,(R u1 Z4 1)⟩,⟨Z892,(R (R Z4474 u42 42) u106 106),(R Z7760 u94 94),Z892⟩,⟨(R Z1787 u39 39),(R (R (R (R Z5470 u42 42) u91 91) u106 106) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2469,(R Z6309 u94 94),Z2469,Z2469⟩⟩,⟨⟨(R u68 Z166 68),Z3633,(R Z7239 u31 31),(R u68 Z166 68)⟩,⟨Z1076,Z4668,Z1076,Z1076⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨(R u52 Z2677 52),(R Z6542 u94 94),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z384,Z3840,Z7423,Z384⟩,⟨(R u96 Z1213 96),Z5158,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨(R u117 Z2833 117),Z6790,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4251,Z7567,(R u78 Z631 78)⟩,⟨Z1447,(R Z5311 u124 124),Z1447,Z1447⟩,⟨Z2299,(R Z6062 u94 94),Z2299,Z2299⟩,⟨(R u57 Z3012 57),Z6929,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7140 u31 31),(R u65 Z22 65)⟩,⟨Z928,(R (R Z4559 u42 42) u106 106),Z7818,Z928⟩,⟨(R u4 Z1827 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2492 128),Z6354,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R Z7262 u31 31),(R u65 Z207 65)⟩,⟨Z1114,Z4704,Z1114,Z1114⟩,⟨Z1975,(R (R Z5757 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u53 Z2731 53),Z6606,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3882,(R (R Z7444 u31 31) u94 94),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5184 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z5838,Z2196,Z2196⟩,⟨(R u128 Z2900 128),Z6824,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4290,Z7624,(R u78 Z693 78)⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨Z2344,(R Z6134 u31 31),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6972 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3531,Z7182,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u53 Z1877 53),(R (R Z5550 u42 42) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6426,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z264,Z3739,Z7299,Z264⟩,⟨Z1156,(R (R Z5078 u42 42) u106 106),Z1156,Z1156⟩,⟨(R u103 Z2023 103),(R (R Z5773 u42 42) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2750 117),Z6678,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4153,Z7474,(R Z543 u91 91)⟩,⟨Z1316,(R (R Z5225 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2225,(R Z5869 u124 124),Z2225,Z2225⟩,⟨(R u121 Z2932 121),Z6874,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4338 u91 91),Z7668,(R u15 Z720 15)⟩,⟨(R u96 Z1649 96),Z5390,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u78 Z2390 78),(R Z6194 u94 94),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7003 u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3589,(R Z7205 u94 94),(R u4 Z146 4)⟩,⟨(R u53 Z1032 53),(R Z4612 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1926,(R Z5574 u124 124),Z1926,Z1926⟩,⟨(R u52 Z2623 52),(R Z6493 u94 94),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u4 Z345 4),Z3797,(R Z7364 u31 31),(R u4 Z345 4)⟩,⟨Z1179,(R Z5112 u124 124),Z1179,Z1179⟩,⟨Z2056,Z5789,Z2056,Z2056⟩,⟨(R u117 Z2782 117),(R Z6754 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4192,Z7516,(R u68 Z580 68)⟩,⟨(R Z1364 u31 31),Z5283,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2250,Z5998,Z2250,Z2250⟩,⟨(R u57 Z2948 57),(R Z6907 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4384 u42 42) u106 106),Z7718,(R u1 Z814 1)⟩,⟨Z1712,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1712,Z1712⟩,⟨(R u103 Z2432 103),Z6250,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7065,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7109 u31 31),(R u1 Z9 1)⟩,⟨Z899,Z4484,(R Z7777 u31 31),Z899⟩,⟨(R Z1791 u39 39),(R Z5477 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2478 u64 64),(R Z6316 u31 31),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z3641,Z7244,(R u68 Z170 68)⟩,⟨Z1090,Z4679,Z1090,Z1090⟩,⟨Z1963,Z5693,Z1963,Z1963⟩,⟨(R u52 Z2683 52),(R Z6550 u94 94),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u1 Z395 1),Z3861,Z7427,(R u1 Z395 1)⟩,⟨(R u96 Z1222 96),Z5165,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2100 57),Z5819,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6799,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4266,(R Z7579 u31 31),(R u78 Z635 78)⟩,⟨(R Z1471 u31 31),(R Z5321 u91 91),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2313,Z6082,Z2313,Z2313⟩,⟨(R u121 Z3036 121),(R Z6937 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,Z7158,(R u65 Z26 65)⟩,⟨Z941,(R (R Z4566 u42 42) u106 106),Z7833,Z941⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z5508 u91 91),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u128 Z2496 128),Z6370,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3718,Z7274,(R u65 Z214 65)⟩,⟨(R Z1123 u94 94),Z4720,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2007 103),(R (R Z5761 u42 42) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2737 117),Z6630,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3886,(R Z7449 u94 94),(R Z464 u42 42)⟩,⟨(R u121 Z1280 121),(R Z5191 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,(R Z5854 u124 124),Z2210,Z2210⟩,⟨(R u57 Z2914 57),Z6831,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4298,(R (R Z7643 u31 31) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5375 u42 42) u106 106),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨Z3177,Z6978,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3546,Z7189,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4585 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1891 53),(R Z5556 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u52 Z2573 52),Z6450,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z277,Z3758,Z7304,Z277⟩,⟨Z1162,Z5083,Z1162,Z1162⟩,⟨(R u103 Z2027 103),(R (R Z5777 u42 42) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2754 53),Z6716,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4167,Z7480,(R u4 Z548 4)⟩,⟨Z1329,Z5256,Z1329,Z1329⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4350 u91 91),Z7675,(R (R u15 Z730 15) u31 31)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5397,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2402,Z6206,Z2402,Z2402⟩,⟨(R u128 Z3243 128),Z7018,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3595,(R Z7217 u94 94),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z4636,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z5584 u124 124),Z1937,Z1937⟩,⟨(R Z2660 u116 116),Z6506,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u4 Z352 4),Z3803,Z7385,(R u4 Z352 4)⟩,⟨Z1186,Z5131,Z1186,Z1186⟩,⟨(R u103 Z2060 103),Z5795,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2786 117),Z6760,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4216 u42 42) u106 106),(R (R Z7522 u31 31) u94 94),(R u68 Z587 68)⟩,⟨Z1394,Z5291,Z1394,Z1394⟩,⟨(R Z2266 u42 42),Z6014,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2955 57),Z6911,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4392,Z7727,(R u65 Z849 65)⟩,⟨(R Z1736 u42 42),(R Z5429 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u103 Z2441 103),(R Z6260 u31 31),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3321,(R Z7072 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,Z7122,(R u1 Z13 1)⟩,⟨Z908,Z4499,(R Z7784 u31 31),Z908⟩,⟨(R u103 Z1802 103),(R Z5482 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2484,Z6328,Z2484,Z2484⟩⟩,⟨⟨(R u68 Z174 68),Z3647,(R Z7250 u94 94),(R u68 Z174 68)⟩,⟨Z1098,(R Z4684 u124 124),Z1098,Z1098⟩,⟨Z1967,(R Z5699 u124 124),Z1967,Z1967⟩,⟨(R u52 Z2692 52),(R Z6558 u94 94),(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u65 Z415 65),Z3874,Z7431,(R u65 Z415 65)⟩,⟨Z1231,Z5170,Z1231,Z1231⟩,⟨(R u121 Z2123 121),Z5827,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6809 u31 31),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4274 u42 42) u106 106),(R Z7593 u94 94),(R u78 Z679 78)⟩,⟨Z1487,(R (R Z5330 u42 42) u106 106),Z1487,Z1487⟩,⟨Z2320,Z6102,Z2320,Z2320⟩,⟨Z3068,Z6941,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7167,(R u65 Z30 65)⟩,⟨Z966,(R (R Z4572 u42 42) u106 106),Z966,Z966⟩,⟨(R u68 Z1848 68),(R (R Z5542 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2500 128),Z6386,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z228,Z3727,Z7280,Z228⟩,⟨(R Z1127 u94 94),Z5057,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2011 103),(R (R (R Z5765 u42 42) u106 106) u124 124),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2741 117),Z6654,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4126,(R Z7455 u31 31),(R u78 Z478 78)⟩,⟨Z1300,Z5204,Z1300,Z1300⟩,⟨Z2216,(R Z5860 u124 124),Z2216,Z2216⟩,⟨(R u57 Z2921 57),(R Z6850 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4306,(R Z7647 u94 94),(R u15 Z706 15)⟩,⟨(R u96 Z1588 96),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2362,Z6160,Z2362,Z2362⟩,⟨(R Z3181 u64 64),Z6986,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3551,(R Z7193 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4592,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z5560,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2606,Z6462,Z2606,Z2606⟩⟩,⟨⟨(R u103 Z317 103),Z3763,(R Z7333 u94 94),(R u103 Z317 103)⟩,⟨Z1167,(R (R (R Z5092 u42 42) u91 91) u106 106),Z1167,Z1167⟩,⟨Z2042,(R (R Z5781 u42 42) u106 106),Z2042,Z2042⟩,⟨(R u53 Z2758 53),Z6727,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4175,Z7501,(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),(R (R Z5271 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨(R u121 Z2940 121),Z6896,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4358 u91 91) u124 124),(R (R Z7688 u31 31) u94 94),(R u15 Z767 15)⟩,⟨Z1680,Z5404,Z1680,Z1680⟩,⟨(R u15 Z2408 15),Z6218,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3247 128),Z7028,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3601,Z7227,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z4643,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1945,(R (R Z5664 u42 42) u106 106),Z1945,Z1945⟩,⟨Z2665,Z6518,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z366 68),Z3826,Z7400,(R u68 Z366 68)⟩,⟨Z1198,(R (R Z5150 u42 42) u106 106),Z1198,Z1198⟩,⟨(R u103 Z2065 103),Z5801,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2805,Z6779,Z2805,Z2805⟩⟩,⟨⟨Z595,Z4238,(R Z7528 u94 94),Z595⟩,⟨Z1409,(R Z5300 u124 124),Z1409,Z1409⟩,⟨(R (R Z2289 u106 106) u124 124),Z6034,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6917,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z864,Z4406,(R (R Z7737 u31 31) u94 94),Z864⟩,⟨Z1750,(R (R Z5451 u91 91) u124 124),Z1750,Z1750⟩,⟨Z2455,Z6274,Z2455,Z2455⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R Z7131 u94 94),(R u1 Z17 1)⟩,⟨Z915,(R (R Z4554 u42 42) u106 106),Z7797,Z915⟩,⟨Z1815,(R Z5492 u91 91),Z1815,Z1815⟩,⟨(R u128 Z2488 128),Z6336,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u1 Z182 1),Z3671,(R Z7257 u31 31),(R u1 Z182 1)⟩,⟨Z1102,Z4692,Z1102,Z1102⟩,⟨Z1971,(R (R Z5753 u42 42) u106 106),Z1971,Z1971⟩,⟨(R u53 Z2725 53),(R Z6582 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,Z7438,(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5177,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u106 106),Z5834,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2893 128),(R Z6819 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4282,(R Z7601 u31 31),(R u78 Z685 78)⟩,⟨(R Z1497 u94 94),Z5336,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2330,Z6122,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6950 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7178 u94 94),(R u65 Z34 65)⟩,⟨Z970,(R (R Z4576 u42 42) u106 106),Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R Z5546 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6409 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z251,Z3733,Z7295,Z251⟩,⟨(R Z1151 u31 31),Z5072,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2016 103),(R (R Z5769 u42 42) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2745 117),Z6662,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4149 u42 42) u106 106),Z7462,(R u15 Z505 15)⟩,⟨Z1310,(R Z5216 u91 91),Z1310,Z1310⟩,⟨Z2221,Z5864,Z2221,Z2221⟩,⟨(R u57 Z2928 57),Z6858,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4314 u91 91),(R Z7655 u31 31),(R u15 Z712 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5383,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2382,Z6178,Z2382,Z2382⟩,⟨(R u128 Z3198 128),(R Z6997 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3577,Z7197,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4604,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5565,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2610 u116 116),Z6477,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3789,Z7348,(R u4 Z335 4)⟩,⟨Z1175,Z5106,Z1175,Z1175⟩,⟨(R Z2051 u39 39),(R (R Z5785 u42 42) u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2762 53),Z6749,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4182,Z7509,(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),(R (R Z5275 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4364 u91 91),(R Z7694 u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1698 65),Z5410,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2417 15),Z6236,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7043 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,Z7233,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),Z4656,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1950,(R (R Z5668 u42 42) u106 106),Z1950,Z1950⟩,⟨(R u52 Z2671 52),(R (R Z6534 u31 31) u94 94),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u68 Z373 68),Z3833,Z7408,(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5154 u42 42) u106 106) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2070,Z5806,Z2070,Z2070⟩,⟨(R u53 Z2810 53),Z6785,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4246,(R Z7536 u31 31),(R u15 Z615 15)⟩,⟨(R Z1420 u32 32),(R Z5304 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2293 u124 124),Z6050,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3002 57),Z6924,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,Z4414,(R Z7754 u94 94),Z882⟩,⟨(R Z1763 u106 106),(R (R (R Z5466 u42 42) u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2461,Z6298,Z2461,Z2461⟩,⟨Z3355,Z7087,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7104,(R u1 Z5 1)⟩,⟨Z894,(R (R Z4475 u42 42) u106 106),(R Z7763 u94 94),Z894⟩,⟨(R Z1788 u39 39),(R (R (R Z5471 u42 42) u91 91) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2472,(R Z6310 u94 94),Z2472,Z2472⟩⟩,⟨⟨(R u68 Z167 68),Z3635,Z7240,(R u68 Z167 68)⟩,⟨Z1079,Z4674,Z1079,Z1079⟩,⟨Z1959,(R Z5684 u124 124),Z1959,Z1959⟩,⟨(R u52 Z2678 52),(R Z6545 u94 94),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z387,Z3854,(R Z7424 u94 94),Z387⟩,⟨(R u96 Z1216 96),Z5161,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2095 57),Z5813,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6795,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4254 u91 91),(R Z7568 u94 94),(R u78 Z632 78)⟩,⟨Z1455,Z5312,Z1455,Z1455⟩,⟨Z2300,Z6070,Z2300,Z2300⟩,⟨(R u57 Z3013 57),Z6934,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7141 u31 31),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4560 u42 42) u106 106),Z7823,Z935⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5501 u91 91),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2493,Z6358,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z208 65),Z3692,Z7266,(R u65 Z208 65)⟩,⟨Z1115,Z4714,Z1115,Z1115⟩,⟨Z1976,(R (R (R Z5758 u42 42) u106 106) u124 124),Z1976,Z1976⟩,⟨(R u53 Z2732 53),Z6610,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z436,Z3883,(R Z7445 u94 94),Z436⟩,⟨(R u121 Z1270 121),Z5185,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z5839,Z2198,Z2198⟩,⟨Z2901,Z6826,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z696 78),Z4292,(R Z7633 u94 94),(R u78 Z696 78)⟩,⟨Z1509,Z5361,Z1509,Z1509⟩,⟨Z2345,Z6138,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6973 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,Z7184,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4581 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z5551,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6430,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3741,Z7300,(R u78 Z268 78)⟩,⟨Z1158,Z5079,Z1158,Z1158⟩,⟨(R u103 Z2024 103),(R (R Z5774 u42 42) u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2751 117),Z6680,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4157,Z7475,(R (R Z544 u79 79) u91 91)⟩,⟨Z1317,Z5229,Z1317,Z1317⟩,⟨Z2226,(R Z5870 u124 124),Z2226,Z2226⟩,⟨(R u121 Z2933 121),Z6875,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4340 u91 91),Z7669,(R u15 Z723 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5393,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u78 Z2394 78),(R Z6196 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7004 u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3591,(R Z7206 u31 31),(R u4 Z147 4)⟩,⟨(R u53 Z1036 53),Z4616,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1928,Z5575,Z1928,Z1928⟩,⟨Z2639,(R Z6494 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3799,(R Z7365 u31 31),(R u4 Z346 4)⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨(R u103 Z2057 103),Z5792,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2783 117),(R Z6755 u31 31),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4194 u91 91),Z7517,(R u68 Z581 68)⟩,⟨Z1365,Z5288,Z1365,Z1365⟩,⟨Z2252,Z6002,Z2252,Z2252⟩,⟨(R u57 Z2950 57),(R Z6908 u31 31),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4385,Z7720,(R u65 Z840 65)⟩,⟨Z1718,(R Z5423 u91 91),Z1718,Z1718⟩,⟨(R u103 Z2435 103),(R Z6253 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7068,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3412,Z7114,(R u1 Z10 1)⟩,⟨Z901,Z4488,(R Z7779 u31 31),Z901⟩,⟨(R u103 Z1792 103),(R (R Z5478 u91 91) u124 124),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2479 u64 64),Z6318,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3642,Z7245,(R u68 Z171 68)⟩,⟨Z1091,Z4680,Z1091,Z1091⟩,⟨Z1964,Z5694,Z1964,Z1964⟩,⟨(R u52 Z2684 52),(R Z6553 u94 94),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u1 Z396 1),Z3866,Z7428,(R u1 Z396 1)⟩,⟨(R u96 Z1223 96),Z5167,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2102 57),Z5821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),Z6800,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z644,Z4267,Z7585,Z644⟩,⟨Z1472,(R Z5325 u91 91),Z1472,Z1472⟩,⟨Z2316,Z6086,Z2316,Z2316⟩,⟨(R u121 Z3037 121),Z6938,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,Z7160,(R u65 Z27 65)⟩,⟨Z944,(R (R Z4568 u42 42) u106 106),Z7834,Z944⟩,⟨(R u4 Z1836 4),(R (R Z5522 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2497 128),Z6374,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3719,Z7275,(R u65 Z218 65)⟩,⟨(R Z1124 u94 94),(R Z4724 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2008 103),(R (R Z5762 u42 42) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2738 117),Z6634,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3926,(R Z7450 u94 94),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),Z5192,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨(R u57 Z2916 57),(R (R Z6839 u31 31) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4300,(R Z7644 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5376 u42 42) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2350,Z6150,Z2350,Z2350⟩,⟨Z3178,Z6979,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z7190,Z88⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z4586 u42 42) u106 106),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1893 u39 39),Z5557,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u52 Z2574 52),(R Z6453 u94 94),(R u52 Z2574 52),(R u52 Z2574 52)⟩⟩,⟨⟨Z281,Z3759,Z7317,Z281⟩,⟨Z1163,Z5086,Z1163,Z1163⟩,⟨(R u103 Z2028 103),(R (R Z5778 u42 42) u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2755 53),Z6719,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4171,Z7483,(R u4 Z551 4)⟩,⟨Z1330,(R (R Z5268 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2234,Z5958,Z2234,Z2234⟩,⟨(R u121 Z2937 121),(R Z6891 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4352 u91 91),Z7678,(R (R u15 Z731 15) u31 31)⟩,⟨Z1659,Z5401,Z1659,Z1659⟩,⟨Z2404,Z6210,Z2404,Z2404⟩,⟨(R u128 Z3244 128),Z7023,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3596,(R Z7218 u31 31),(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),(R Z4637 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,(R Z5585 u124 124),Z1939,Z1939⟩,⟨(R Z2661 u116 116),Z6510,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u4 Z353 4),Z3806,Z7389,(R u4 Z353 4)⟩,⟨Z1189,Z5136,Z1189,Z1189⟩,⟨(R u103 Z2061 103),Z5796,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2787 117),Z6761,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4218,(R Z7525 u94 94),(R u68 Z589 68)⟩,⟨Z1398,Z5296,Z1398,Z1398⟩,⟨Z2267,Z6018,Z2267,Z2267⟩,⟨(R u121 Z2977 121),Z6912,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4395,(R (R Z7733 u31 31) u94 94),(R u65 Z851 65)⟩,⟨(R Z1738 u42 42),(R Z5430 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u103 Z2444 103),Z6262,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3323,(R Z7073 u31 31),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,Z7124,(R u1 Z14 1)⟩,⟨Z911,Z4500,(R Z7787 u31 31),Z911⟩,⟨(R u103 Z1803 103),(R (R Z5485 u91 91) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2485,Z6330,Z2485,Z2485⟩⟩,⟨⟨Z175,Z3649,(R Z7251 u94 94),Z175⟩,⟨Z1099,Z4685,Z1099,Z1099⟩,⟨Z1968,(R Z5705 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2721 53),(R Z6560 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R Z7434 u94 94),(R u65 Z418 65)⟩,⟨Z1235,Z5171,Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z5829 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,Z6814,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4276 u42 42) u106 106),(R Z7594 u94 94),(R u78 Z680 78)⟩,⟨Z1490,Z5331,Z1490,Z1490⟩,⟨Z2321,Z6110,Z2321,Z2321⟩,⟨(R u52 Z3072 52),Z6942,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,Z7173,(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z4573 u42 42) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1851 68),(R (R Z5543 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2502,Z6390,Z2502,Z2502⟩⟩,⟨⟨Z244,Z3729,Z7283,Z244⟩,⟨(R Z1128 u94 94),(R (R Z5063 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2012 103),(R (R Z5766 u42 42) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2742 117),Z6656,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4130 u91 91),(R Z7456 u31 31),(R Z490 u106 106)⟩,⟨Z1301,Z5206,Z1301,Z1301⟩,⟨Z2217,(R Z5861 u124 124),Z2217,Z2217⟩,⟨(R u57 Z2922 57),(R Z6851 u31 31),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4307,(R Z7648 u94 94),(R u15 Z707 15)⟩,⟨Z1594,(R (R Z5380 u42 42) u106 106),Z1594,Z1594⟩,⟨(R (R Z2370 u14 14) u42 42),Z6170,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3182 u64 64),Z6988,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,Z7194,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4596,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5562,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2607 u116 116),Z6466,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u103 Z323 103),Z3780,(R Z7334 u31 31),(R u103 Z323 103)⟩,⟨Z1169,(R Z5100 u91 91),Z1169,Z1169⟩,⟨Z2044,(R (R Z5782 u42 42) u106 106),Z2044,Z2044⟩,⟨(R u53 Z2759 53),Z6728,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4176,(R Z7502 u94 94),(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),(R (R Z5272 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨(R u121 Z2941 121),Z6897,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4359 u91 91) u124 124),(R Z7691 u94 94),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1689 65),(R Z5405 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2411 15),Z6222,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3263,Z7031,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3602,(R Z7228 u94 94),(R u68 Z159 68)⟩,⟨(R u117 Z1059 117),Z4644,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1946,(R (R Z5665 u42 42) u106 106),Z1946,Z1946⟩,⟨(R u52 Z2667 52),Z6522,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u68 Z367 68),Z3827,(R Z7401 u94 94),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),(R (R Z5151 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2066 103),Z5802,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨Z599,Z4240,(R Z7533 u31 31),Z599⟩,⟨(R Z1415 u32 32),Z5301,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2290 u106 106),Z6038,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2999,Z6920,Z2999,Z2999⟩⟩,⟨⟨Z869,Z4408,(R (R Z7738 u31 31) u94 94),Z869⟩,⟨(R Z1760 u106 106),(R Z5452 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2456,Z6278,Z2456,Z2456⟩,⟨Z3351,Z7079,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R Z7132 u94 94),(R u1 Z18 1)⟩,⟨Z916,(R (R Z4556 u42 42) u106 106),Z7805,Z916⟩,⟨Z1818,(R Z5494 u91 91),Z1818,Z1818⟩,⟨Z2489,Z6338,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z186 1),Z3675,(R Z7259 u31 31),(R u1 Z186 1)⟩,⟨Z1103,Z4694,Z1103,Z1103⟩,⟨Z1972,(R (R Z5754 u42 42) u106 106),Z1972,Z1972⟩,⟨(R u53 Z2726 53),(R Z6590 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,Z7439,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5179,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z5835 u124 124),Z2189,Z2189⟩,⟨(R u128 Z2894 128),(R Z6820 u31 31),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4283,(R Z7602 u31 31),(R u78 Z687 78)⟩,⟨(R Z1498 u94 94),Z5339,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2334,Z6126,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6956,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3500,(R Z7179 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4577 u42 42) u106 106) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R (R Z5547 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6410 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3735,Z7296,(R Z254 u14 14)⟩,⟨(R Z1153 u31 31),(R Z5073 u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2018 103),(R (R Z5770 u42 42) u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2747 117),Z6664,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4150 u42 42) u106 106),Z7464,(R u15 Z512 15)⟩,⟨Z1311,(R (R Z5219 u91 91) u124 124),Z1311,Z1311⟩,⟨Z2222,(R Z5866 u124 124),Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z6860,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z4330 u42 42) u91 91) u106 106),(R Z7656 u31 31),(R u15 Z714 15)⟩,⟨(R u96 Z1640 96),(R Z5387 u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u78 Z2383 78),Z6186,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3209 u94 94),(R Z6998 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3583,Z7198,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1018 u116 116),Z4606,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 Z1914 117),Z5568,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2611,Z6478,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z339 4),Z3793,Z7350,(R u4 Z339 4)⟩,⟨Z1176,Z5107,Z1176,Z1176⟩,⟨(R Z2052 u39 39),(R (R (R Z5786 u42 42) u106 106) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2763 53),Z6750,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4184,(R Z7512 u94 94),(R u4 Z566 4)⟩,⟨Z1349,(R (R Z5276 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2242,(R Z5989 u94 94),Z2242,Z2242⟩,⟨(R u121 Z2945 121),Z6904,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4366 u91 91),(R Z7699 u31 31),(R u78 Z799 78)⟩,⟨(R u65 Z1700 65),(R Z5412 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2420 15),Z6238,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7044 u31 31),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,Z7234,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4659,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1951,Z1951⟩,⟨(R u52 Z2672 52),(R Z6537 u94 94),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u68 Z377 68),Z3835,Z7411,(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R (R Z5155 u42 42) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2071,(R Z5808 u124 124),Z2071,Z2071⟩,⟨(R u53 Z2817 53),Z6787,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z618,Z4248,Z7552,Z618⟩,⟨(R u96 Z1431 96),Z5305,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6054,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3003 57),Z6925,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z885,Z4417,(R Z7755 u94 94),Z885⟩,⟨(R Z1764 u106 106),(R (R (R Z5467 u42 42) u91 91) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2463,Z6301,Z2463,Z2463⟩,⟨Z3357,Z7089,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,Z7107,(R u1 Z7 1)⟩,⟨Z895,(R (R Z4476 u42 42) u106 106),(R Z7771 u31 31),Z895⟩,⟨Z1789,(R (R (R Z5472 u42 42) u91 91) u106 106),Z1789,Z1789⟩,⟨(R Z2475 u64 64),(R Z6312 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z168 68),Z3637,Z7242,(R u68 Z168 68)⟩,⟨Z1087,Z4676,Z1087,Z1087⟩,⟨Z1961,Z5686,Z1961,Z1961⟩,⟨(R u52 Z2680 52),(R Z6546 u94 94),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,(R Z7425 u31 31),(R u1 Z389 1)⟩,⟨(R u96 Z1217 96),Z5163,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2097 57),(R Z5814 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2836 117),(R Z6796 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4256 u91 91),Z7574,(R u78 Z633 78)⟩,⟨(R Z1469 u31 31),(R Z5313 u91 91),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2302,Z6074,Z2302,Z2302⟩,⟨(R u57 Z3014 57),Z6935,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3469,(R Z7142 u31 31),(R u65 Z24 65)⟩,⟨Z938,(R (R Z4562 u42 42) u106 106),Z7824,Z938⟩,⟨(R u4 Z1831 4),(R (R Z5506 u91 91) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2494 128),(R Z6361 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3696,Z7268,(R u65 Z212 65)⟩,⟨Z1118,Z4716,Z1118,Z1118⟩,⟨(R u103 Z2004 103),(R (R Z5759 u42 42) u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2735 53),Z6614,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z440,Z3884,(R Z7447 u94 94),Z440⟩,⟨(R u121 Z1271 121),(R Z5187 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2206,Z5843,Z2206,Z2206⟩,⟨(R u128 Z2905 128),(R Z6829 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4294,Z7635,(R (R u78 Z699 78) u94 94)⟩,⟨Z1518,(R (R Z5373 u42 42) u106 106),Z1518,Z1518⟩,⟨Z2346,Z6142,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6976,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3540,Z7185,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4582 u42 42) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1881 53),Z5552,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6434,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z269 78),Z3745,Z7301,(R u78 Z269 78)⟩,⟨Z1160,Z5080,Z1160,Z1160⟩,⟨(R u103 Z2025 103),(R (R Z5775 u42 42) u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2752 117),Z6690,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4159,Z7476,(R (R Z545 u79 79) u91 91)⟩,⟨Z1322,Z5231,Z1322,Z1322⟩,⟨Z2230,(R Z5872 u124 124),Z2230,Z2230⟩,⟨(R u121 Z2934 121),Z6878,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4342 u91 91),Z7673,(R (R u15 Z728 15) u31 31)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5395,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2395 u106 106),(R Z6197 u31 31),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7005 u31 31),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3593,Z7212,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4624,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,Z5582,Z1933,Z1933⟩,⟨Z2658,(R Z6498 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z347 4),Z3800,(R Z7366 u31 31),(R u4 Z347 4)⟩,⟨Z1181,(R (R Z5128 u42 42) u106 106),Z1181,Z1181⟩,⟨(R u103 Z2058 103),(R Z5793 u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2784 117),Z6756,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4198,Z7518,(R u68 Z583 68)⟩,⟨(R Z1366 u31 31),(R Z5289 u124 124),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2259,Z6006,Z2259,Z2259⟩,⟨(R u57 Z2951 57),Z6909,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4389,Z7723,(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R Z5425 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2438 103),(R Z6254 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,Z7115,(R u1 Z11 1)⟩,⟨Z903,Z4491,(R Z7782 u31 31),Z903⟩,⟨Z1793,(R Z5479 u91 91),Z1793,Z1793⟩,⟨Z2481,Z6322,Z2481,Z2481⟩⟩,⟨⟨(R u68 Z172 68),Z3644,(R (R Z7248 u31 31) u94 94),(R u68 Z172 68)⟩,⟨Z1093,(R Z4682 u124 124),Z1093,Z1093⟩,⟨Z1965,(R Z5695 u124 124),Z1965,Z1965⟩,⟨(R u52 Z2689 52),(R Z6554 u94 94),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,Z7429,(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),Z5168,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2105 u42 42),Z5822,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6801,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z645,Z4268,(R (R Z7588 u31 31) u94 94),Z645⟩,⟨(R Z1473 u31 31),(R Z5326 u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2318,Z6090,Z2318,Z2318⟩,⟨(R u121 Z3039 121),Z6939,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7163,(R u65 Z28 65)⟩,⟨Z956,(R (R Z4569 u42 42) u106 106),Z7837,Z956⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5528,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2498,Z6378,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z219 65),Z3722,Z7278,(R u65 Z219 65)⟩,⟨Z1125,(R Z4727 u124 124),Z1125,Z1125⟩,⟨(R u103 Z2009 103),(R (R Z5763 u42 42) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2739 117),Z6638,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3942,(R Z7453 u31 31),(R u78 Z467 78)⟩,⟨Z1288,(R (R Z5198 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2214,Z5856,Z2214,Z2214⟩,⟨(R u57 Z2917 57),(R Z6843 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4302 u124 124),(R Z7645 u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1581 96),(R (R Z5377 u42 42) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2351,Z6154,Z2351,Z2351⟩,⟨(R Z3179 u64 64),(R Z6982 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3548,Z7191,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z4587 u42 42) u106 106),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5558,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u52 Z2576 52),(R Z6454 u94 94),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u15 Z289 15),Z3760,(R Z7323 u31 31),(R u15 Z289 15)⟩,⟨Z1165,Z5087,Z1165,Z1165⟩,⟨(R u103 Z2029 103),(R (R Z5779 u42 42) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2756 53),(R Z6722 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4172,Z7490,(R u4 Z554 4)⟩,⟨Z1334,(R (R Z5269 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2235,Z5962,Z2235,Z2235⟩,⟨(R u121 Z2938 121),(R Z6892 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,(R Z4354 u91 91),Z7679,Z758⟩,⟨(R u1 Z1663 1),Z5402,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2405 15),Z6212,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3245 128),Z7024,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3598,Z7220,(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4638 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z5586,Z1942,Z1942⟩,⟨(R Z2662 u116 116),Z6512,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3808,Z7392,(R u68 Z361 68)⟩,⟨Z1192,(R (R Z5148 u42 42) u106 106),Z1192,Z1192⟩,⟨(R u103 Z2062 103),Z5797,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2788 117),Z6764,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4224,(R Z7526 u94 94),(R u68 Z590 68)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨(R Z2268 u42 42),Z6020,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2979 121),Z6913,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4398,(R (R Z7735 u31 31) u94 94),(R u65 Z854 65)⟩,⟨Z1739,(R (R (R Z5444 u42 42) u91 91) u106 106),Z1739,Z1739⟩,⟨(R Z2450 u79 79),Z6270,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3331,Z7076,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,Z7125,(R u1 Z15 1)⟩,⟨Z913,(R Z4504 u124 124),(R Z7788 u31 31),Z913⟩,⟨Z1805,(R Z5486 u91 91),Z1805,Z1805⟩,⟨(R u128 Z2486 128),Z6332,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3651,(R Z7252 u94 94),(R u1 Z176 1)⟩,⟨Z1100,Z4688,Z1100,Z1100⟩,⟨Z1969,(R Z5706 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2722 53),(R Z6570 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,(R Z7435 u31 31),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5174,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z2878 52),Z6815,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u78 Z682 78),Z4277,(R Z7599 u31 31),(R u78 Z682 78)⟩,⟨(R Z1495 u94 94),Z5332,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2322,Z6114,Z2322,Z2322⟩,⟨(R Z3075 u64 64),Z6943,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7176,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R Z4574 u42 42) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5544 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2507,Z6402,Z2507,Z2507⟩⟩,⟨⟨(R Z249 u14 14),Z3730,Z7284,(R Z249 u14 14)⟩,⟨Z1129,(R Z5070 u124 124),Z1129,Z1129⟩,⟨(R u103 Z2013 103),(R (R Z5767 u42 42) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2743 117),Z6658,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z4134,(R Z7457 u31 31),Z493⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨Z2219,Z5862,Z2219,Z2219⟩,⟨(R u57 Z2926 57),(R Z6853 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4310,(R Z7649 u94 94),(R u15 Z709 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5381 u42 42) u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2376,Z6174,Z2376,Z2376⟩,⟨Z3183,Z6989,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3574,Z7195,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4600,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5563 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R Z2608 u116 116),Z6470,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z328 u79 79),Z3786,Z7340,(R Z328 u79 79)⟩,⟨Z1172,Z5103,Z1172,Z1172⟩,⟨Z2045,(R (R (R Z5783 u42 42) u106 106) u124 124),Z2045,Z2045⟩,⟨(R u53 Z2760 53),(R Z6738 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4178 u124 124),(R Z7503 u31 31),(R u4 Z561 4)⟩,⟨Z1338,(R (R Z5273 u42 42) u106 106),Z1338,Z1338⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨(R u121 Z2942 121),Z6898,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4360 u91 91) u124 124),(R Z7692 u94 94),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1692 65),Z5408,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,Z6224,Z2413,Z2413⟩,⟨(R u128 Z3292 128),Z7038,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3603,(R Z7229 u31 31),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),Z4651,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,(R (R Z5666 u42 42) u106 106),Z1948,Z1948⟩,⟨(R u52 Z2668 52),Z6524,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u68 Z371 68),Z3829,(R Z7402 u31 31),(R u68 Z371 68)⟩,⟨(R Z1204 u32 32),(R (R Z5152 u42 42) u106 106),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2067,(R Z5804 u124 124),Z2067,Z2067⟩,⟨(R u53 Z2807 53),(R Z6783 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4242 u124 124),(R Z7534 u31 31),(R u15 Z612 15)⟩,⟨(R Z1417 u32 32),Z5302,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6042,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),Z6921,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z873,(R Z4410 u124 124),(R Z7749 u94 94),Z873⟩,⟨Z1761,(R (R (R Z5464 u42 42) u91 91) u106 106),Z1761,Z1761⟩,⟨Z2458,Z6284,Z2458,Z2458⟩,⟨Z3352,Z7083,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R Z7133 u94 94),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4557 u42 42) u106 106),Z7809,Z917⟩,⟨(R u4 Z1822 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2490 128),Z6340,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3677,(R Z7260 u31 31),(R u65 Z202 65)⟩,⟨Z1105,Z4696,Z1105,Z1105⟩,⟨Z1973,(R (R Z5755 u42 42) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2728 53),(R Z6592 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,Z7440,(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),Z5181,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2193,(R Z5836 u124 124),Z2193,Z2193⟩,⟨Z2895,Z6821,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z689 78),Z4286,Z7615,(R u78 Z689 78)⟩,⟨Z1499,(R (R Z5353 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2336,(R Z6129 u94 94),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6962 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,Z7180,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1865 u116 116),(R (R (R Z5548 u42 42) u106 106) u124 124),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6418,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3737,(R Z7297 u94 94),(R u78 Z262 78)⟩,⟨(R Z1154 u31 31),Z5074,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2021 103),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2748 117),Z6674,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z517,(R (R Z4151 u42 42) u106 106),Z7465,Z517⟩,⟨Z1312,(R Z5220 u91 91),Z1312,Z1312⟩,⟨Z2223,(R Z5867 u124 124),Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z6865,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4332 u42 42) u91 91) u106 106),(R Z7657 u31 31),(R u15 Z716 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5388,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u78 Z2384 78),Z6190,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3211,(R Z7001 u31 31),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3585,Z7199,(R u4 Z144 4)⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z5570,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2613,Z6482,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z340 4),Z3794,(R (R Z7353 u31 31) u94 94),(R u4 Z340 4)⟩,⟨Z1177,Z5108,Z1177,Z1177⟩,⟨(R Z2054 u39 39),(R (R (R Z5787 u42 42) u106 106) u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2780 117),Z6752,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4186,(R Z7513 u31 31),(R u68 Z574 68)⟩,⟨Z1355,Z5281,Z1355,Z1355⟩,⟨Z2248,(R Z5990 u94 94),Z2248,Z2248⟩,⟨Z2946,Z6905,Z2946,Z2946⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4376,(R Z7701 u31 31),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1703 65),(R Z5415 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,Z6242,Z2428,Z2428⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7050,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3621,Z7235,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4660,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,(R (R Z5670 u42 42) u106 106),Z1954,Z1954⟩,⟨(R u52 Z2673 52),(R Z6538 u94 94),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u68 Z378 68),Z3837,(R Z7414 u31 31),(R u68 Z378 68)⟩,⟨(R u96 Z1210 96),(R (R Z5156 u42 42) u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2072,Z5809,Z2072,Z2072⟩,⟨(R u53 Z2819 53),Z6788,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z619,Z4249,Z7558,Z619⟩,⟨(R u96 Z1432 96),Z5308,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z6058,Z2295,Z2295⟩,⟨(R u57 Z3010 57),Z6926,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z887,Z4419,(R Z7756 u94 94),Z887⟩,⟨Z1765,(R (R (R Z5468 u42 42) u91 91) u106 106),Z1765,Z1765⟩,⟨Z2465,Z6302,Z2465,Z2465⟩,⟨Z3359,Z7091,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7108 u94 94),(R u1 Z8 1)⟩,⟨Z897,Z4480,(R Z7773 u31 31),Z897⟩,⟨(R Z1790 u39 39),(R Z5476 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2477 u64 64),(R Z6314 u31 31),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),Z3639,Z7243,(R u68 Z169 68)⟩,⟨Z1088,Z4678,Z1088,Z1088⟩,⟨Z1962,Z5692,Z1962,Z1962⟩,⟨(R u52 Z2681 52),(R Z6549 u94 94),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,Z7426,(R u1 Z392 1)⟩,⟨(R u96 Z1219 96),Z5164,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2099 57),Z5816,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2843 117),(R Z6797 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4258,Z7575,(R u78 Z634 78)⟩,⟨(R Z1470 u31 31),(R (R (R Z5317 u42 42) u91 91) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2308,Z6078,Z2308,Z2308⟩,⟨(R u57 Z3015 57),(R Z6936 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,Z7149,(R u65 Z25 65)⟩,⟨Z940,(R (R Z4564 u42 42) u106 106),Z7827,Z940⟩,⟨(R u4 Z1833 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2495,(R Z6362 u94 94),Z2495,Z2495⟩⟩,⟨⟨(R u65 Z213 65),Z3706,Z7269,(R u65 Z213 65)⟩,⟨Z1121,Z4718,Z1121,Z1121⟩,⟨(R u103 Z2005 103),(R (R Z5760 u42 42) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2736 53),Z6618,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3885,(R Z7448 u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R Z5190 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5852,Z2207,Z2207⟩,⟨(R Z2908 u116 116),(R Z6830 u31 31),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z700 78),Z4296,Z7640,(R u78 Z700 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5374 u42 42) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2347,Z6146,Z2347,Z2347⟩,⟨Z3158,Z6977,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3545,Z7188,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4584 u42 42) u106 106),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u53 Z1888 53),Z5555,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2560,Z6440,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z274 78),Z3756,Z7303,(R u78 Z274 78)⟩,⟨Z1161,Z5081,Z1161,Z1161⟩,⟨(R u103 Z2026 103),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2753,Z6692,Z2753,Z2753⟩⟩,⟨⟨Z546,Z4166,Z7479,Z546⟩,⟨Z1328,(R (R Z5248 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2232,(R Z5914 u94 94),Z2232,Z2232⟩,⟨(R u121 Z2935 121),Z6884,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4346 u91 91),Z7674,(R (R u15 Z729 15) u31 31)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5396,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨(R Z3237 u31 31),(R Z7006 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3594,Z7216,(R u4 Z153 4)⟩,⟨(R u53 Z1039 53),Z4632,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1935,Z5583,Z1935,Z1935⟩,⟨Z2659,Z6502,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z351 4),Z3801,(R Z7367 u31 31),(R u4 Z351 4)⟩,⟨Z1182,Z5130,Z1182,Z1182⟩,⟨(R u103 Z2059 103),Z5794,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2785 117),Z6758,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4214 u42 42) u106 106),Z7519,(R u68 Z586 68)⟩,⟨(R Z1367 u31 31),Z5290,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2264 u42 42),Z6010,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2953 57),Z6910,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4391,Z7724,(R u65 Z845 65)⟩,⟨Z1735,(R (R Z5428 u91 91) u124 124),Z1735,Z1735⟩,⟨Z2439,(R Z6258 u31 31),Z2439,Z2439⟩,⟨Z3319,Z7071,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R Z7119 u31 31),(R u1 Z12 1)⟩,⟨Z905,Z4496,(R Z7783 u31 31),Z905⟩,⟨(R u103 Z1796 103),(R Z5480 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 Z2483 128),Z6326,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3645,(R Z7249 u94 94),(R u68 Z173 68)⟩,⟨Z1097,(R Z4683 u124 124),Z1097,Z1097⟩,⟨Z1966,Z5698,Z1966,Z1966⟩,⟨(R u52 Z2690 52),(R Z6557 u94 94),(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u1 Z405 1),Z3873,Z7430,(R u1 Z405 1)⟩,⟨(R u96 Z1228 96),(R Z5169 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2121 121),(R Z5825 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6803,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4273 u42 42) u106 106),(R Z7592 u94 94),(R Z651 u79 79)⟩,⟨Z1484,Z5328,Z1484,Z1484⟩,⟨Z2319,Z6092,Z2319,Z2319⟩,⟨(R (R Z3050 u91 91) u124 124),Z6940,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7164,(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R (R Z4570 u42 42) u106 106),Z7843,(R Z964 u91 91)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5530,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u128 Z2499 128),Z6382,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z225,Z3726,Z7279,Z225⟩,⟨(R Z1126 u94 94),Z4730,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2010 103),(R (R Z5764 u42 42) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2740 117),Z6642,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4122,(R Z7454 u31 31),(R u78 Z472 78)⟩,⟨Z1299,Z5200,Z1299,Z1299⟩,⟨Z2215,Z5858,Z2215,Z2215⟩,⟨(R u57 Z2918 57),(R Z6845 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4305,(R Z7646 u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1583 96),(R (R Z5378 u42 42) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2356,Z6158,Z2356,Z2356⟩,⟨(R Z3180 u64 64),(R Z6983 u31 31),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3550,(R Z7192 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4588 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5559,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2585,(R Z6456 u94 94),Z2585,Z2585⟩⟩,⟨⟨(R u15 Z295 15),Z3762,Z7329,(R u15 Z295 15)⟩,⟨Z1166,(R Z5088 u91 91),Z1166,Z1166⟩,⟨Z2030,(R (R (R Z5780 u42 42) u106 106) u124 124),Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6725,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4174,Z7498,(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),(R (R Z5270 u42 42) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨(R u121 Z2939 121),Z6895,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4356 u91 91),Z7682,(R u15 Z765 15)⟩,⟨(R u1 Z1666 1),Z5403,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2407,Z6214,Z2407,Z2407⟩,⟨(R u128 Z3246 128),Z7027,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3599,Z7224,(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4640 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1944,(R (R Z5663 u42 42) u106 106),Z1944,Z1944⟩,⟨(R Z2663 u116 116),Z6514,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3823,Z7399,(R u68 Z365 68)⟩,⟨Z1195,(R (R Z5149 u42 42) u106 106),Z1195,Z1195⟩,⟨(R u103 Z2064 103),Z5798,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2789 117),Z6776,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4234,(R Z7527 u94 94),(R u68 Z592 68)⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨Z2273,Z6030,Z2273,Z2273⟩,⟨(R u121 Z2981 121),Z6914,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z859,Z4404,(R (R Z7736 u31 31) u94 94),Z859⟩,⟨Z1744,(R Z5449 u91 91),Z1744,Z1744⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R (R Z7128 u31 31) u94 94),(R u1 Z16 1)⟩,⟨Z914,Z4508,(R Z7791 u31 31),Z914⟩,⟨(R u103 Z1808 103),(R Z5487 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2487,Z6334,Z2487,Z2487⟩⟩,⟨⟨(R u1 Z180 1),Z3661,(R Z7254 u94 94),(R u1 Z180 1)⟩,⟨Z1101,Z4690,Z1101,Z1101⟩,⟨Z1970,Z5707,Z1970,Z1970⟩,⟨(R u53 Z2724 53),(R Z6578 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,Z7437,(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5176,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z6818,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4278,(R Z7600 u31 31),(R u78 Z683 78)⟩,⟨(R Z1496 u94 94),Z5333,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2325,Z6118,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6949 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3496,Z7177,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R Z4575 u42 42) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z5545 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6406,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3732,Z7287,(R Z250 u14 14)⟩,⟨Z1135,Z5071,Z1135,Z1135⟩,⟨(R u103 Z2014 103),(R (R Z5768 u42 42) u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2744 117),Z6660,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4135,(R Z7458 u31 31),(R u15 Z499 15)⟩,⟨Z1305,(R Z5214 u91 91),Z1305,Z1305⟩,⟨Z2220,(R Z5863 u124 124),Z2220,Z2220⟩,⟨(R u57 Z2927 57),Z6857,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4311,(R Z7654 u31 31),(R u15 Z710 15)⟩,⟨(R u96 Z1638 96),Z5382,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u78 Z2378 78),Z6176,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 Z3196 128),(R (R Z6992 u31 31) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3575,Z7196,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z4602,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5564,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2609 u116 116),Z6474,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨Z334,Z3787,(R Z7344 u31 31),Z334⟩,⟨Z1174,(R (R Z5105 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2046,(R (R Z5784 u42 42) u106 106),Z2046,Z2046⟩,⟨(R u53 Z2761 53),Z6748,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4179 u124 124),Z7507,(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),(R (R (R Z5274 u42 42) u106 106) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2240,Z5982,Z2240,Z2240⟩,⟨(R u121 Z2943 121),Z6901,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4362 u91 91),(R Z7693 u94 94),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),(R Z5409 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2414 15),Z6234,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7042,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3604,Z7232,(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),Z4655,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,(R (R Z5667 u42 42) u106 106),Z1949,Z1949⟩,⟨(R u52 Z2669 52),(R (R Z6533 u31 31) u94 94),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,Z7406,(R u68 Z372 68)⟩,⟨Z1205,(R (R Z5153 u42 42) u106 106),Z1205,Z1205⟩,⟨Z2068,Z5805,Z2068,Z2068⟩,⟨(R u53 Z2808 53),(R Z6784 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4244 u124 124),(R Z7535 u31 31),(R u15 Z614 15)⟩,⟨(R Z1419 u32 32),Z5303,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6046,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),(R Z6923 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z875,(R Z4412 u124 124),(R Z7751 u94 94),Z875⟩,⟨(R Z1762 u106 106),(R (R (R Z5465 u42 42) u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2459,Z6294,Z2459,Z2459⟩,⟨Z3353,(R Z7086 u31 31),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R Z7134 u94 94),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4558 u42 42) u106 106),Z7812,Z922⟩,⟨(R u4 Z1825 4),(R Z5498 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2491,Z6350,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z206 65),Z3690,(R Z7261 u31 31),(R u65 Z206 65)⟩,⟨Z1108,(R Z4700 u124 124),Z1108,Z1108⟩,⟨Z1974,(R (R Z5756 u42 42) u106 106),Z1974,Z1974⟩,⟨(R u53 Z2729 53),Z6602,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3881,Z7441,(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),Z5183,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2194,Z5837,Z2194,Z2194⟩,⟨(R u128 Z2899 128),Z6823,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z691 78),Z4287,Z7620,(R u78 Z691 78)⟩,⟨Z1505,Z5355,Z1505,Z1505⟩,⟨Z2342,(R Z6130 u94 94),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6968,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3506,Z7181,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R (R Z5549 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6422,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3738,(R Z7298 u31 31),(R u78 Z263 78)⟩,⟨(R Z1155 u31 31),Z5076,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u103 Z2022 103),(R (R Z5772 u42 42) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2749 117),Z6676,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4152 u42 42) u106 106),Z7471,(R (R Z540 u79 79) u91 91)⟩,⟨Z1313,(R Z5221 u91 91),Z1313,Z1313⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z6871,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4334 u91 91),Z7667,(R u15 Z718 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5389,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u78 Z2389 78),(R Z6193 u94 94),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3232 u64 64),(R Z7002 u31 31),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3586,Z7204,(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),(R Z4609 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,Z5573,Z1924,Z1924⟩,⟨(R u52 Z2621 52),Z6484,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u4 Z341 4),Z3795,(R Z7359 u94 94),(R u4 Z341 4)⟩,⟨Z1178,Z5111,Z1178,Z1178⟩,⟨(R Z2055 u39 39),(R (R Z5788 u42 42) u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2781 117),Z6753,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4190,Z7514,(R u68 Z577 68)⟩,⟨(R Z1363 u31 31),(R Z5282 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2249,(R Z5994 u31 31),Z2249,Z2249⟩,⟨(R u57 Z2947 57),Z6906,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,(R (R Z4382 u42 42) u106 106),(R Z7702 u31 31),Z811⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨(R u103 Z2429 103),Z6246,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7063,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3632,(R Z7238 u94 94),(R u68 Z165 68)⟩,⟨Z1070,(R Z4662 u124 124),Z1070,Z1070⟩,⟨Z1955,(R (R Z5671 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u52 Z2674 52),(R Z6541 u94 94),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u68 Z379 68),Z3839,Z7420,(R u68 Z379 68)⟩,⟨Z1212,Z5157,Z1212,Z1212⟩,⟨Z2082,(R Z5811 u124 124),Z2082,Z2082⟩,⟨(R u53 Z2821 53),Z6789,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z624 u14 14),Z4250,Z7561,(R Z624 u14 14)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5310 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2296,(R Z6061 u94 94),Z2296,Z2296⟩,⟨(R u57 Z3011 57),Z6928,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z888,(R (R Z4473 u42 42) u106 106),(R Z7759 u94 94),Z888⟩,⟨Z1779,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1779,Z1779⟩,⟨Z2467,Z6306,Z2467,Z2467⟩,⟨Z3372,Z7092,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40144 ok40144)
