import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s39294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 8191291198819703324692) (lf 90117)) (node (lf 3020202019) (lf 1135009369605242938) (lf 3020202019) (lf 3020202019)) (node (lf 97926681115941660810297348) (lf 1144040757645852718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 138001326563388) (lf 1859683) (lf 1859683))) (node (node (lf 1646737) (lf 3359031) (lf 1153011675298037792) (lf 1646737)) (node (lf 1417261) (lf 1135024762902249558) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 7896125300132025040954) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 1022420480512458788) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1812127763) (lf 3375473) (lf 7010555472807673069606) (lf 1812127763)) (node (lf 450611) (lf 7896026213243641315372) (lf 450611) (lf 450611)) (node (lf 132505178579089) (lf 8412679180088710447180) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 1022431477910601798) (lf 1974385) (lf 1974385))) (node (node (lf 14698373275) (lf 1135001673023848492) (lf 7674728341350577111096) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 918834384642424878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901717) (lf 119854821228628) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 1153009475066789902) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1138823) (lf 3162383) (lf 1153012774138593302) (lf 1138823)) (node (lf 56628003282983) (lf 1135019265209892940) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768226848774) (lf 918834385179476022) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644005) (lf 1022425976594284558) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476885643) (lf 3522881) (lf 7969822190140798730272) (lf 11476885643)) (node (lf 97318390243469) (lf 1080989263955099748) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 981886979388637242) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056429) (lf 140752723427366) (lf 2056429) (lf 2056429))) (node (node (lf 10256777027746147745798) (lf 3473785) (lf 1153030367398641702) (lf 10256777027746147745798)) (node (lf 11363716799950563344404) (lf 9371783753541599313964) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 981902380672499858) (lf 9371972922318135263308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419314353) (lf 140751984877656) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 846764701211852940) (lf 117656804573230) (lf 1153049060304551992) (lf 846764701211852940)) (node (lf 12685107373) (lf 1035930175722176558) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 139646433427540) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496543863466164280) (lf 7674674275065304383502) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1155205) (lf 3293463) (lf 1153030366324899862) (lf 1155205)) (node (lf 3288670247) (lf 1144027564110495822) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1080963973643927606) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1022405086409916438) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593089371192508422) (lf 3490127) (lf 1153030366995988512) (lf 9961593089371192508422)) (node (lf 34637904994343) (lf 1144040757645852677) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 8855419042361449857082) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 1022431476971077688) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 3506559) (lf 8191201142220318539824) (lf 5972893719)) (node (lf 100617327796375) (lf 1035922479140995116) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 1135020364117213262) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 1153009474932572172) (lf 811059) (lf 811059))) (node (node (lf 10403111055) (lf 837769595309211702) (lf 8191291221909447508030) (lf 10403111055)) (node (lf 12819325111) (lf 1026933971449659438) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 1144031961552978006) (lf 6376087639) (lf 6376087639)) (node (lf 1153060609606975724) (lf 8560289127390813863950) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 335889) (lf 3375405) (lf 7674674281662374150170) (lf 335889)) (node (lf 12416589993) (lf 138546787287045) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 8855464076158700388406) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 1022407286104293408) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436088337) (lf 3457381) (lf 7674638258362913259556) (lf 5436088337)) (node (lf 3288719377) (lf 1144052852877934716) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 927853679062138956) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 1022435875286089788) (lf 7584211047) (lf 7584211047))) (node (node (lf 14564139161) (lf 94567060373548) (lf 1153035865627951152) (lf 14564139161)) (node (lf 8120639513) (lf 9371927868729675431980) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 1035941172046774350) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1153029266142167052) (lf 2007157) (lf 2007157))) (node (node (lf 1318945) (lf 1144014369836744758) (lf 8560226107782356140102) (lf 1318945)) (node (lf 1441185969646010400) (lf 1035945568885194798) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 140202699579599) (lf 9372081016405773746266) (lf 140202699579599) (lf 140202699579599)) (node (lf 140204310257855) (lf 6936768486617095995412) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 1153043560330412052) (lf 155655)) (node (lf 6778363941) (lf 927853682350473292) (lf 6778363941) (lf 6778363941)) (node (lf 918844288368394372) (lf 139646433427502) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 846753702403866636) (lf 811043) (lf 811043))) (node (node (lf 7379454317793767374980) (lf 3522871) (lf 6936768493214165762080) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 1035947770123173978) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436448837) (lf 918836586618650682) (lf 5436448837) (lf 5436448837)) (node (lf 893003) (lf 936838890701586468) (lf 893003) (lf 893003))) (node (node (lf 12013707411) (lf 3482023) (lf 7010591501604692099110) (lf 12013707411)) (node (lf 12282388643) (lf 819749698234925100) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823360118928) (lf 9298122895628379537484) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13577312605488510795824) (lf 140750776721478) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111115) (lf 100064484048942) (lf 7969885253729721565240) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 1026920777309929518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311374549144) (lf 1080989262411497556) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800631) (lf 7305658328797149446158) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204363) (lf 3293455) (lf 6936804516513626652694) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 113258623828046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151171) (lf 8855355989767643299894) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 140754333843470) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887797105876965343236) (lf 3227973) (lf 7010609512704666730528) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 1135032459483644004) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 102262635135034) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958091) (lf 1022431476434206768) (lf 1958091) (lf 1958091))) (node (node (lf 12282175639) (lf 3219847) (lf 1153040263003439142) (lf 12282175639)) (node (lf 31339772698647) (lf 8855355984270085161004) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933397) (lf 1080976068808933452) (lf 5704933397) (lf 5704933397)) (node (lf 9445818464107210014896) (lf 140753059471464) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 103364428988556) (lf 126452763508782) (lf 1153029269363392572) (lf 103364428988556)) (node (lf 138551150198956) (lf 1144016568389681198) (lf 138551150198956) (lf 138551150198956)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 1153025967741452302) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3244315) (lf 8560262110191096102934) (lf 1105927)) (node (lf 3825541157) (lf 125353251864660) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 8043744286519220420662) (lf 7047028805) (lf 7047028805)) (node (lf 8781695141208057757862) (lf 1022424877619511318) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13892722831) (lf 3359063) (lf 1153035864554209312) (lf 13892722831)) (node (lf 25841409253391) (lf 131950321795184) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606508239) (lf 8855464078357723643962) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315497005) (lf 1044959920468590648) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 117656670355463) (lf 8191210149419573297200) (lf 3825475609)) (node (lf 9076653869361651925158) (lf 1144008871808499756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 8855401038958056620110) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 7231916387398939181068) (lf 2007267) (lf 2007267))) (node (node (lf 14966546575) (lf 963870384875814966) (lf 8560289153779092930622) (lf 14966546575)) (node (lf 139650796044470) (lf 1135020364117164078) (lf 139650796044470) (lf 139650796044470)) (node (lf 8523604055) (lf 1026940569861783642) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054703804) (lf 1153003977911222292) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598057) (lf 3522861) (lf 7305766421785276301338) (lf 598057)) (node (lf 1400875) (lf 981902375437156438) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 8855473083357955145782) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404901) (lf 846764697520144416) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456911) (lf 3457383) (lf 1153024869706203172) (lf 11879456911)) (node (lf 7583703081) (lf 927836086473179180) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 927853681478058060) (lf 7583965263) (lf 7583965263)) (node (lf 8523735143) (lf 140750105632828) (lf 8523735143) (lf 8523735143))) (node (node (lf 1270046982567772170) (lf 981879282806915079) (lf 8560289146082511536176) (lf 1270046982567772170)) (node (lf 101717040758936) (lf 9298185928430976794668) (lf 101717040758936) (lf 101717040758936)) (node (lf 8191327264458147414166) (lf 1135020364117508174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991349) (lf 1153035863212032012) (lf 991349) (lf 991349))) (node (node (lf 1319057) (lf 102263507550266) (lf 1153040265150922822) (lf 1319057)) (node (lf 1597507) (lf 1144031961552699438) (lf 1597507) (lf 1597507)) (node (lf 1144036915530088654) (lf 9372026978707803340900) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099197104318) (lf 1153018271562596372) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 6493974572352735019030) (lf 548875)) (node (lf 125905692598437) (lf 963882479503720524) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878649892996) (lf 8043618185729653817398) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 1044959917515800588) (lf 1859747) (lf 1859747))) (node (node (lf 2885804043) (lf 3473723) (lf 7674638256163890004000) (lf 2885804043)) (node (lf 90673421238057828838834188) (lf 119855828107354) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 7896134307331279798330) (lf 59928820162573) (lf 59928820162573)) (node (lf 909387) (lf 1022418281623388198) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3424627) (lf 8191183122324250886182) (lf 14161207443)) (node (lf 837769598262853778) (lf 7600896322462261133356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839167571) (lf 8855419052257054507084) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 999913473130086480) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684894363) (lf 112159112134702) (lf 8191291218610912624696) (lf 12684894363)) (node (lf 8389107771) (lf 1135007169977434158) (lf 8389107771) (lf 8389107771)) (node (lf 14564262040) (lf 1080990361923141716) (lf 14564262040) (lf 14564262040)) (node (lf 17114783975) (lf 6936768483318561112078) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3227925) (lf 8191183113528157863958) (lf 1597587)) (node (lf 127005875298467) (lf 1026933973664432206) (lf 127005875298467) (lf 127005875298467)) (node (lf 7896134315035445444742) (lf 7896134305132256542774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1022418280415428628) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 3211591) (lf 1153024869437767712) (lf 11610988683)) (node (lf 130304812884109) (lf 1080990361923141637) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 8412679170193105797178) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 140752723509296) (lf 1663147) (lf 1663147))) (node (node (lf 14429642899) (lf 3441021) (lf 7010591507102250238000) (lf 14429642899)) (node (lf 93696104730988573316399126) (lf 8043708252224643252268) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704818709) (lf 1144026463994839116) (lf 5704818709) (lf 5704818709)) (node (lf 9445818463007429755056) (lf 1153002877862707212) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12819112091) (lf 8926461998) (lf 1153035866433257532) (lf 12819112091)) (node (lf 8523341883) (lf 981896874993221678) (lf 8523341883) (lf 8523341883)) (node (lf 6107603021) (lf 9371972927815693402198) (lf 6107603021) (lf 6107603021)) (node (lf 2072827) (lf 1153029266276384782) (lf 2072827) (lf 2072827)))) (node (node (node (lf 581639) (lf 3227941) (lf 6493974574551758274586) (lf 581639)) (node (lf 7046897705) (lf 126452897726548) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 963870383869182006) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 1022405086678351898) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3490135) (lf 1153043561135718432) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 1144046255673950320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 9298194943326812946490) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177901) (lf 855787289937690684) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805780631) (lf 94566925844524) (lf 8191237171017337569328) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 963864886311043116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653084887) (lf 8412697195586731589710) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 1153018271025725452) (lf 2023635) (lf 2023635))) (node (node (lf 14966841495) (lf 1035927978779656246) (lf 8191246189211708604484) (lf 14966841495)) (node (lf 4228325425) (lf 125351037141038) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 1035947769116541018) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 8191075026037589147668) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1384583) (lf 3522863) (lf 8191291202118238208026) (lf 1384583)) (node (lf 3959775243) (lf 1035945571099918422) (lf 3959775243) (lf 3959775243)) (node (lf 14698520779) (lf 1080963974181027894) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404841) (lf 1022431475360464928) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940557) (lf 3228009) (lf 1153030367264423972) (lf 14026940557)) (node (lf 132503030833297) (lf 1026915279751725100) (lf 132503030833297) (lf 132503030833297)) (node (lf 7583965257) (lf 981896874993287244) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 936853182742134846) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269907) (lf 1035922479140667397) (lf 7674692312553558081592) (lf 1269907)) (node (lf 34638710399003) (lf 9298194935630231552044) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 1035945568885194836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 1153002877996924942) (lf 7852564565) (lf 7852564565))) (node (node (lf 11208532131) (lf 981886982274367546) (lf 8191327260602071187536) (lf 11208532131)) (node (lf 14161584323) (lf 119854821228590) (lf 14161584323) (lf 14161584323)) (node (lf 6376071249) (lf 9372026979807314968678) (lf 6376071249) (lf 6376071249)) (node (lf 17249059068) (lf 1153022669609173012) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1153009475603660822) (lf 1138821)) (node (lf 1026915284114751620) (lf 1035940073541779532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 837769594302578742) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 846754801915494414) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3375425) (lf 1153018272367902752) (lf 13624254603)) (node (lf 103915460059301) (lf 1035953265466703877) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 927843785873408058) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 1022421580158320678) (lf 614443) (lf 614443))) (node (node (lf 10182981044251920580612) (lf 3375481) (lf 8560136018197622521894) (lf 10182981044251920580612)) (node (lf 4093943829) (lf 8412553061706957799468) (lf 4093943829) (lf 4093943829)) (node (lf 14430134467) (lf 8486529206778466173004) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 999917871176597592) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805747853) (lf 8926167086) (lf 8560262128882793775160) (lf 10805747853)) (node (lf 499757) (lf 102260219002926) (lf 499757) (lf 499757)) (node (lf 52232909840411) (lf 131949449314388) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781943) (lf 8560081961807954444302) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 106501) (lf 3162391) (lf 7674701301061115166742) (lf 106501)) (node (lf 1035927981128999046) (lf 113258624122958) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489704943750) (lf 9298086854736732602422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1022431474555158548) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758734477) (lf 3342663) (lf 7674728328156437577760) (lf 13758734477)) (node (lf 8707709976289488486540) (lf 126452897874022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 9298122885732774887482) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 1022420481854636088) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253401) (lf 3383707) (lf 8560118009296671146032) (lf 1253401)) (node (lf 105015777091735) (lf 927836089292013612) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 1026933971449708622) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 1153006176397639692) (lf 958515) (lf 958515))) (node (node (lf 14966595735) (lf 138547525812270) (lf 1153049060572987452) (lf 14966595735)) (node (lf 34638576148527) (lf 1144026463994478638) (lf 34638576148527) (lf 34638576148527)) (node (lf 1024085) (lf 1080981566367072342) (lf 1024085) (lf 1024085)) (node (lf 2072701) (lf 1153035863346249742) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1630343) (lf 3227943) (lf 1153009475872096282) (lf 1630343)) (node (lf 15637749927) (lf 131950455947348) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 8855419040162426601526) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 1022424877887946778) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3514795) (lf 6789194542823244169252) (lf 2214731789)) (node (lf 1450033) (lf 139646903238776) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 9372026955618059157562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 891816086956720188) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393365) (lf 837764097616855084) (lf 1153030368069730352) (lf 12416393365)) (node (lf 8120639543) (lf 8486484153190006341676) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 9371927887421373104206) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 1153022669072302092) (lf 1859795) (lf 1859795))) (node (node (lf 999903581619568790) (lf 100064484589622) (lf 1153040265016705092) (lf 999903581619568790)) (node (lf 4094107681) (lf 138546787287086) (lf 4094107681) (lf 4094107681)) (node (lf 14967070935) (lf 9298239996915272777818) (lf 14967070935) (lf 14967070935)) (node (lf 141304358953151) (lf 7231862348601457147924) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1384581) (lf 3391797) (lf 1153043560733065242) (lf 1384581)) (node (lf 11611234443) (lf 117656670634070) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 1144014369366933558) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 140752723378208) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 3391851) (lf 1153040262869221412) (lf 1204243)) (node (lf 131953275011216) (lf 1135001672419229740) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178595533) (lf 112158239785036) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 1022435875822960708) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550627475) (lf 1080958476085460999) (lf 7305766438277950718008) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 1135001672419835948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401673) (lf 1144031961552699476) (lf 5973401673) (lf 5973401673)) (node (lf 16913440996) (lf 6493974567954688507918) (lf 16913440996) (lf 16913440996))) (node (node (lf 12013854883) (lf 1080966174076698682) (lf 1153049061915164752) (lf 12013854883)) (node (lf 1613893) (lf 1144039658134208558) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1135039055815180400) (lf 729121) (lf 729121)) (node (lf 3162371) (lf 1153025968144105492) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 8560226080294565445652) (lf 155653)) (node (lf 55528357404707) (lf 1135009369739460666) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926681115943860034904068) (lf 1135039055815114798) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 124807724097604) (lf 827491) (lf 827491))) (node (node (lf 1384601) (lf 3408183) (lf 7674593220167616217120) (lf 1384601)) (node (lf 33538124898341) (lf 1144031962022789206) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 8043699252721969889338) (lf 44535388921925) (lf 44535388921925)) (node (lf 909421) (lf 1022424878559035428) (lf 909421) (lf 909421))) (node (node (lf 5570256915) (lf 3408241) (lf 8560081975002093977638) (lf 5570256915)) (node (lf 483379) (lf 8043600165833586163756) (lf 483379) (lf 483379)) (node (lf 1080978823360118984) (lf 8486466156383682871372) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129454063665) (lf 1022435875957178438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627475) (lf 1135001673158066220) (lf 7969876246530466807864) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 100061195714606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 1135026961187029076) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 7674584203072756809742) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204359) (lf 3211535) (lf 7010555464011580047382) (lf 1204359)) (node (lf 56628540203047) (lf 1135019265344110668) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 7896125297933001785398) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 1022431474152505358) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 8191183119025716002848) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 125353252028516) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1026922976333430842) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 1022418282294476848) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546404981246148614) (lf 3506553) (lf 8191291208715307974694) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 918828887621337132) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 1035940072535146572) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 1044959923018727518) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87971266199692) (lf 119855693643822) (lf 7969849227131725791292) (lf 87971266199692)) (node (lf 139100906021037) (lf 1080966172666970158) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126021967331868826) (lf 1144052852273938516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466033208) (lf 8191183109130111352846) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1220741) (lf 3326231) (lf 8191291199919214952470) (lf 1220741)) (node (lf 3825541159) (lf 117656670355540) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 100063611879478) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 1022407285433204758) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723237347941498886) (lf 3178833) (lf 7969930276531855818784) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 1144040758115811430) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 981886981401952314) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693613) (lf 972878681226281016) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 3539327) (lf 1153024870511509552) (lf 2214797333)) (node (lf 105015642742935) (lf 1080958476085788716) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1144027563506171982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 7674584201973245181964) (lf 679987) (lf 679987))) (node (node (lf 12819062935) (lf 927841587856785462) (lf 1153035866567475262) (lf 12819062935)) (node (lf 140200551866551) (lf 1035941170838618158) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376087631) (lf 9372081014206750490710) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345131196) (lf 1153043559927758862) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 598033) (lf 3391789) (lf 7969822186842263846938) (lf 598033)) (node (lf 15637815465) (lf 138547525812308) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1026920778652483638) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 1022408385615937568) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436219409) (lf 3359079) (lf 1153018272636338212) (lf 5436219409)) (node (lf 7583703087) (lf 819749693805674540) (lf 7583703087) (lf 7583703087)) (node (lf 44535523156041) (lf 7896134317226884448332) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523751535) (lf 999902478013808700) (lf 8523751535) (lf 8523751535))) (node (node (lf 7969822190145161576596) (lf 963864887183458348) (lf 8191327243009885143088) (lf 7969822190145161576596)) (node (lf 101717040758936) (lf 8486529189186280128556) (lf 101717040758936) (lf 101717040758936)) (node (lf 122609976533143) (lf 9298194954321929224270) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 7674737324360576057356) (lf 8389599349) (lf 8389599349))) (node (node (lf 270361) (lf 1144014369970962486) (lf 1153035867104346182) (lf 270361)) (node (lf 1441185969645944864) (lf 1080981565829988398) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 14967038159) (lf 8855473108646722584676) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099734106334) (lf 7010555462912068419604) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 1153049057888632852) (lf 548871)) (node (lf 88255274378863047984037892) (lf 927853682484691020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1144052852273938478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1022424876948422668) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3359035) (lf 7010555469509138186272) (lf 1006739467)) (node (lf 33538124849165) (lf 1080983766262743130) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162629) (lf 9298077849736501100602) (lf 59928820162629) (lf 59928820162629)) (node (lf 892971) (lf 1022435873675477028) (lf 892971) (lf 892971))) (node (node (lf 14161191059) (lf 3539313) (lf 7305739406784581795878) (lf 14161191059)) (node (lf 12282388627) (lf 9297978762848117375020) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360086160) (lf 9371909871923351961676) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488242360368) (lf 140752723689542) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14698373275) (lf 100064618266670) (lf 8191246182614638837816) (lf 14698373275)) (node (lf 1548349) (lf 1035927976698888238) (lf 1548349) (lf 1548349)) (node (lf 14564376728) (lf 125352379449428) (lf 14564376728) (lf 14564376728)) (node (lf 7986798679) (lf 8191102044336818536462) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335435) (lf 3326223) (lf 7305739397988488773654) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 113258758045774) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486173379) (lf 918834387595395126) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1022401787740766228) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 7674692299359418548256) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 1144039658604183652) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1135009369000935482) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 1022439173015715888) (lf 1958059) (lf 1958059))) (node (node (lf 14429659287) (lf 3375485) (lf 1153043561538371622) (lf 14429659287)) (node (lf 34638307581975) (lf 918828890037256236) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385285) (lf 9298239989218691383372) (lf 5973385285) (lf 5973385285)) (node (lf 8892402629997261095088) (lf 7674485122781442850828) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 103364831641740) (lf 126452897726510) (lf 1153030368875036732) (lf 103364831641740)) (node (lf 1564735) (lf 927853678659469358) (lf 1564735) (lf 1564735)) (node (lf 745557) (lf 9371927891819419615318) (lf 745557) (lf 745557)) (node (lf 1040507) (lf 7305793436785970806798) (lf 1040507) (lf 1040507)))) (node (node (node (lf 122887) (lf 3277083) (lf 1153040261929697302) (lf 122887)) (node (lf 7046766629) (lf 125353386082388) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 8412679167994082541622) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 1022425977131155478) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13892706443) (lf 3408215) (lf 8191327234213792120864) (lf 13892706443)) (node (lf 34637770743823) (lf 131950456012912) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609573945487) (lf 9371972912422530613306) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177957) (lf 140749837197368) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959257) (lf 125353386082309) (lf 8560145030894435418160) (lf 5972959257)) (node (lf 9076653869361651925142) (lf 8043744281021662281772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 963883578008715342) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 7674638245168773726220) (lf 2007251) (lf 2007251))) (node (node (lf 14966841499) (lf 981884783385329718) (lf 1153043563148984382) (lf 14966841499)) (node (lf 4228358201) (lf 1144027563506122798) (lf 4228358201) (lf 4228358201)) (node (lf 8523604047) (lf 9298185953719744233562) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 1153006176934510612) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869320014184452) (lf 3359023) (lf 1153025968546758682) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 981902375571374166) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1035927977907241014) (lf 6107553867) (lf 6107553867)) (node (lf 128108608659657) (lf 1022420480244023328) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940559) (lf 3539303) (lf 7674701308757696561188) (lf 14026940559)) (node (lf 7583703057) (lf 94563637510188) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 9298086866831360507980) (lf 5436465169) (lf 5436465169)) (node (lf 7449927759) (lf 140752723607612) (lf 7449927759) (lf 7449927759))) (node (node (lf 1270064574753816586) (lf 981879285827190828) (lf 1153043562209460272) (lf 1270064574753816586)) (node (lf 101717040758936) (lf 9371972904725949218860) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798002144061571222) (lf 1144027563506466894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 1153040261258608652) (lf 8389566565) (lf 8389566565))) (node (node (lf 1335331) (lf 102263641767994) (lf 8560289158177139441734) (lf 1335331)) (node (lf 4765294659) (lf 1026940568519524398) (lf 4765294659) (lf 4765294659)) (node (lf 778329) (lf 1144039658134372452) (lf 778329) (lf 778329)) (node (lf 9408965512754617893054) (lf 7010591491709087449108) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 7674566193072293806102) (lf 548883)) (node (lf 774711505958748292) (lf 981896878013235276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 8412553067204515938358) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 140752723214348) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3506491) (lf 7969786161343779700768) (lf 9597722763)) (node (lf 97318390292645) (lf 1135026961925505114) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167947789) (lf 8043708259921224646714) (lf 5167947789) (lf 5167947789)) (node (lf 909355) (lf 828753599156125734) (lf 909355) (lf 909355))) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 8560118003799113007142) (lf 7748434236364146507923)) (node (lf 4094107685) (lf 837764094328520748) (lf 4094107685) (lf 4094107685)) (node (lf 6107603027) (lf 981896877006602316) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363505) (lf 1022439175163199568) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403094669) (lf 112159246352430) (lf 8560226100085774745656) (lf 10403094669)) (node (lf 4094124077) (lf 1144014369366392878) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 126451891093588) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 7674638246268285353998) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597603) (lf 3277077) (lf 1153022669743390742) (lf 1597603)) (node (lf 819747502366670982) (lf 1035941173053407310) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486430125394151096454) (lf 8043708257722201391158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 846758100450377748) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758472331) (lf 3227975) (lf 7674701306558673305632) (lf 13758472331)) (node (lf 6936768500368374268044) (lf 1080990363466727526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 8486466146488078221370) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224444023323630321834) (lf 140749300523056) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118209782145171) (lf 3473789) (lf 7674674293757002055728) (lf 118209782145171)) (node (lf 105015777091763) (lf 8412643133699505373228) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 9372081008709192351820) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 1153003977374351372) (lf 974965) (lf 974965))) (node (node (lf 14966595739) (lf 8053440519) (lf 8191327249606954909756) (lf 14966595739)) (node (lf 4228309039) (lf 1080976068271767598) (lf 4228309039) (lf 4228309039)) (node (lf 8389353557) (lf 8855473100950141190230) (lf 8389353557) (lf 8389353557)) (node (lf 2089211) (lf 1153030365788028942) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1171591) (lf 3309861) (lf 7674566195271317061658) (lf 1171591)) (node (lf 11342766245) (lf 131948912214021) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 9298122883533751631926) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 1022407285701640218) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 3391835) (lf 1153049058693939232) (lf 2214731791)) (node (lf 91277957880799342247591950) (lf 1144046255808168048) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405532684431) (lf 9371981919621785370682) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 1022421581634715708) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416393367) (lf 94567060062252) (lf 1153029268558086192) (lf 12416393367)) (node (lf 1515577) (lf 9298122878036193493036) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 8855419053356566134862) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 6936804511016068513804) (lf 2023603) (lf 2023603))) (node (node (lf 14966841487) (lf 1035927978913873974) (lf 1153030369411907652) (lf 14966841487)) (node (lf 4228325409) (lf 126450682986542) (lf 4228325409) (lf 4228325409)) (node (lf 69825364418639) (lf 9298194960918998990938) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544365527102) (lf 8560009907512451268628) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1646727) (lf 3260721) (lf 1153035864151556122) (lf 1646727)) (node (lf 90067113590792198824411146) (lf 1080981567239487574) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980235) (lf 9298239977124063477814) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1022435873407041568) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879587985) (lf 3309929) (lf 8191291207615796346916) (lf 11879587985)) (node (lf 97318323159184) (lf 1035922479140683820) (lf 97318323159184) (lf 97318323159184)) (node (lf 7583965201) (lf 1026932871938080844) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 1022431477373730878) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269899) (lf 1035922481221517356) (lf 7969840217733447778360) (lf 1269899)) (node (lf 94905178124558541550665770) (lf 9371981911925203976236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1080981565829988436) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 8191029986742780477454) (lf 958565) (lf 958565))) (node (node (lf 11476967587) (lf 981886982408585274) (lf 1153040265822011472) (lf 11476967587)) (node (lf 13624729795) (lf 1135026961187029038) (lf 13624729795) (lf 13624729795)) (node (lf 6376071201) (lf 1135033558257041510) (lf 6376071201) (lf 6376071201)) (node (lf 141304291885296) (lf 7231970434992514236436) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 6789149499130388987926) (lf 1204357)) (node (lf 1026915284316102788) (lf 1080976069681348684) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 98530627489893313900199942) (lf 9297996782744185028662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1022420479036063758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403045515) (lf 3408193) (lf 6936804522011184791584) (lf 10403045515)) (node (lf 95119232770189) (lf 1035953267547095140) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83572884127876) (lf 3408249) (lf 1153024869840420902) (lf 83572884127876)) (node (lf 11363464596172407341076) (lf 8855274919476792344620) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 14430134419) (lf 8855464088253328293964) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 1044959922616074328) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12684894357) (lf 9060384814) (lf 1153040264211398712) (lf 12684894357)) (node (lf 1024061) (lf 963872580610506798) (lf 1024061) (lf 1024061)) (node (lf 50033349713947) (lf 1135039055815114836) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 1153018271159943182) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 172037) (lf 3211543) (lf 1153025968278323222) (lf 172037)) (node (lf 1035927981061849222) (lf 113258758340686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 963870381587464246) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1022435872601735188) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3408207) (lf 8560172043696106668064) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 1135033558256893957) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 9371909862027747311674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 846777893270290488) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 3408255) (lf 1153022671488221232) (lf 1677910037)) (node (lf 135802505339063) (lf 963864884029325356) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775720983) (lf 1035941170838667342) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 6493974566855176880140) (lf 974947) (lf 974947))) (node (node (lf 12819112079) (lf 139646903238702) (lf 1153029269497610302) (lf 12819112079)) (node (lf 69823216705591) (lf 113255335444526) (lf 69823216705591) (lf 69823216705591)) (node (lf 1024077) (lf 9298239994716249522262) (lf 1024077) (lf 1024077)) (node (lf 14020088513050675347516) (lf 8191327224318187470862) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204807) (lf 3309863) (lf 8191147086930162090010) (lf 204807)) (node (lf 11879653541) (lf 8926462036) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 981884782378696758) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 1022425977399590938) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3375461) (lf 6936768495413189017636) (lf 3288473613)) (node (lf 3288719405) (lf 139646433427463) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 1135009369001230394) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 1022425979681292348) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877013) (lf 918828890909671468) (lf 7969930285327948841008) (lf 14563877013)) (node (lf 466985) (lf 8855419034664868462636) (lf 466985) (lf 466985)) (node (lf 122609976631495) (lf 8855464089352839921742) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 1153024868095590412) (lf 1859763) (lf 1859763))) (node (node (lf 999903581619568782) (lf 100064618807350) (lf 1153043563551637572) (lf 999903581619568782)) (node (lf 4094042145) (lf 139646433132590) (lf 4094042145) (lf 4094042145)) (node (lf 140202699612367) (lf 9372026973210245202010) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358887647) (lf 1153011674492731412) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1646725) (lf 3424565) (lf 1153049058291286042) (lf 1646725)) (node (lf 12550758563) (lf 117655797940231) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 9372080996614564446262) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 1022413883442593828) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3457387) (lf 1153049058962374692) (lf 1543675923)) (node (lf 131953274978448) (lf 1144008871808188460) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858316945) (lf 1135019264605585484) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 1022439174357893188) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698111123) (lf 1080958477629521964) (lf 7674701319752812838968) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 1144008871808794668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901719) (lf 1026940568519524436) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 7674566188674247294990) (lf 2023543) (lf 2023543))) (node (node (lf 12013887651) (lf 1080966174210916410) (lf 1153043564893814872) (lf 12013887651)) (node (lf 55531042086981) (lf 1080990361923141678) (lf 55531042086981) (lf 55531042086981)) (node (lf 663585) (lf 1144046255204139120) (lf 663585) (lf 663585)) (node (lf 3187075) (lf 7674728321559367811092) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 1153035863748902932) (lf 548869)) (node (lf 3020234789) (lf 1144016568860000314) (lf 3020234789) (lf 3020234789)) (node (lf 125907840311491) (lf 1144046255204073518) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 1022399588180606988) (lf 843875) (lf 843875))) (node (node (lf 1646745) (lf 3424567) (lf 1153012774809681952) (lf 1646745)) (node (lf 33538393350181) (lf 1144031962157006934) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 8486421110491804434490) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 936838889090973732) (lf 893027) (lf 893027))) (node (node (lf 10134659219) (lf 3441009) (lf 1153018272770555942) (lf 10134659219)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 8855401037858544992332) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510992464) (lf 1022439174492110918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111123) (lf 1144008872278605868) (lf 1153029269094957112) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 963870381587218478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 1144034160575987796) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 1153011674090078222) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335431) (lf 3244303) (lf 7674638250666331865110) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1144026464464650316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486189767) (lf 8043699250522946633782) (lf 127007486189767) (lf 127007486189767)) (node (lf 134705543946405) (lf 1022439170734014478) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3178821) (lf 8560118000500578123808) (lf 1155085)) (node (lf 103915728511117) (lf 125353386246244) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027697804) (lf 1035930175722389562) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941675) (lf 846773493613166640) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238889312262) (lf 3539321) (lf 1153035864956862502) (lf 10256777044238889312262)) (node (lf 34638441930791) (lf 7896125292435443646508) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369429) (lf 9298194953222417596492) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419117745) (lf 140752723886174) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 103364831690900) (lf 119855827861550) (lf 1153025970828460092) (lf 103364831690900)) (node (lf 16980091067) (lf 102262634922030) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331803290) (lf 8412697199984778100822) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543862660726840) (lf 1153022669206519822) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1351813) (lf 3162395) (lf 1153035863883120662) (lf 1351813)) (node (lf 7046766631) (lf 117656804573268) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 1135007169977679926) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 1022413882503069718) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961593105863934074886) (lf 3211601) (lf 8191291205416773091360) (lf 9961593105863934074886)) (node (lf 61026184060967) (lf 1144040757645852679) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967751) (lf 9298140900131284402234) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 972878682836893752) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 100064618266629) (lf 7674701315354766327856) (lf 3825410069)) (node (lf 135801968320663) (lf 94566053740588) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 8043744299713359953998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 1153011673955860492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966546583) (lf 100064484294710) (lf 8191327250706466537534) (lf 14966546583)) (node (lf 17114325179) (lf 1080977167783411758) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 8486529214475047567450) (lf 8523604059) (lf 8523604059)) (node (lf 1153060609606975676) (lf 1153049057485979662) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 335897) (lf 3440941) (lf 1153022670011826202) (lf 335897)) (node (lf 15637881001) (lf 139646903238740) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 9298185933928534933558) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1022413883174158368) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956877) (lf 3408231) (lf 6936804524210208047140) (lf 9731956877)) (node (lf 7583703085) (lf 837764092583591980) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 8412643151291691417676) (lf 5436465229) (lf 5436465229)) (node (lf 7584211023) (lf 1044938474623098940) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269787) (lf 963864887317676076) (lf 8560262124484747264048) (lf 1269787)) (node (lf 12416630952) (lf 8855464070661142249516) (lf 12416630952) (lf 12416630952)) (node (lf 135804116066455) (lf 1080977168320561230) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 1153030365653811212) (lf 8121131109) (lf 8121131109))) (node (node (lf 270353) (lf 918836587625283642) (lf 8191327255104513048646) (lf 270353)) (node (lf 1441185969377509408) (lf 117655797940270) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 17114587351) (lf 9371981942711529554020) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 7674638249566820237332) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 7010456384819777716246) (lf 155659)) (node (lf 95119098552483) (lf 112159112200268) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026930679425286276) (lf 837769591886659638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1022431474018287628) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3391803) (lf 7231916398394055458848) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 1080983766396960858) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 1044959919126413348) (lf 909411) (lf 909411))) (node (node (lf 10403111059) (lf 3359091) (lf 7674674288259443916838) (lf 10403111059)) (node (lf 12550824099) (lf 9371765739143089799212) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823225868432) (lf 8412697194487219961932) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312604388730732592) (lf 972891875365814352) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805797013) (lf 102263507337262) (lf 1153030368606601272) (lf 10805797013)) (node (lf 499771) (lf 1080963973643681838) (lf 499771) (lf 499771)) (node (lf 119311374549144) (lf 1135032458745249876) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597579) (lf 3178773) (lf 7674674279463350894614) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 963883579015348302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 9298077847537477845046) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1022405086275698708) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797121270128132100) (lf 3342661) (lf 7969840204539308245024) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 1144039658134208519) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523139599) (lf 1144016568389894202) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859787) (lf 1044959919931719728) (lf 1859787) (lf 1859787))) (node (node (lf 118209782161559) (lf 3391869) (lf 1153049059096592422) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 9298077842039919706156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385237) (lf 9372026965513663807564) (lf 5973385237) (lf 5973385237)) (node (lf 9445818464107209818288) (lf 1152999579327774732) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797015) (lf 131950321729582) (lf 7969930291925018607676) (lf 10805797015)) (node (lf 4228341815) (lf 112155823800366) (lf 4228341815) (lf 4228341815)) (node (lf 745549) (lf 8855464093750886432854) (lf 745549) (lf 745549)) (node (lf 1007707) (lf 7674728318260832927758) (lf 1007707) (lf 1007707)))) (node (node (node (lf 188423) (lf 3178789) (lf 1153043560464629782) (lf 188423)) (node (lf 3825606697) (lf 126450682986501) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 8486466144289054965814) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 1022431474689376278) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927820697673220230) (lf 3424599) (lf 1153040262600785952) (lf 927820697673220230)) (node (lf 34637770711055) (lf 1135039056419192944) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 8855473085556978401338) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517101) (lf 140752723574840) (lf 16980517101) (lf 16980517101))) (node (node (lf 5973155865) (lf 126452897726469) (lf 1153025970023153712) (lf 5973155865)) (node (lf 9076626847213796245654) (lf 8486466138791496826924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 9298122896727891165262) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 7969786150348663422988) (lf 2007219) (lf 2007219))) (node (node (lf 12819030159) (lf 1026920779524898870) (lf 1153049060707205182) (lf 12819030159)) (node (lf 4228358193) (lf 117653516222510) (lf 4228358193) (lf 4228358193)) (node (lf 52232909938767) (lf 9371972930014716657754) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 6493974571253223391252) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1187975) (lf 3408175) (lf 1153029267081691162) (lf 1187975)) (node (lf 3959791659) (lf 1026938371710943318) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 9298194941127789690934) (lf 13893214411) (lf 13893214411)) (node (lf 128108608659625) (lf 1022424878290599968) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715085) (lf 3178857) (lf 1153025969217847332) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 963864884029014060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7583965261) (lf 9371873843126332932172) (lf 7583965261) (lf 7583965261)) (node (lf 7449927727) (lf 140754334220348) (lf 7449927727) (lf 7449927727))) (node (node (lf 1270064576834265106) (lf 1026915281966759980) (lf 1153049059767681072) (lf 1270064576834265106)) (node (lf 12416516248) (lf 8855473077860397006892) (lf 12416516248) (lf 12416516248)) (node (lf 9076770979996205891734) (lf 981902372551442516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 1153043559793541132) (lf 8389566549) (lf 8389566549))) (node (node (lf 2617548835) (lf 963872583764852794) (lf 1153043563685855302) (lf 2617548835)) (node (lf 13356277955) (lf 1035947767908483118) (lf 13356277955) (lf 13356277955)) (node (lf 778321) (lf 9372081021903331885156) (lf 778321) (lf 778321)) (node (lf 141304359002353) (lf 7231952420594004721684) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 548899) (lf 3326217) (lf 8191075027137100775446) (lf 548899)) (node (lf 8412490009117514285188) (lf 1026932874152804428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 8486340043499488362550) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 1022401787338113038) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3522875) (lf 8191147090228696973344) (lf 10403029131)) (node (lf 103915728511147) (lf 1144034161046044762) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 8412643141396086767674) (lf 114912724082885) (lf 114912724082885)) (node (lf 811083) (lf 846767996055027750) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 3539315) (lf 1153022670817132582) (lf 1220629)) (node (lf 4094107669) (lf 7896044227642150830124) (lf 4094107669) (lf 4094107669)) (node (lf 6107619411) (lf 9298140910026889052236) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 1044959922079203408) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684845205) (lf 113258623778862) (lf 1153035866164822072) (lf 12684845205)) (node (lf 8389107771) (lf 918836583665713198) (lf 8389107771) (lf 8389107771)) (node (lf 6376087627) (lf 1135033558256894036) (lf 6376087627) (lf 6376087627)) (node (lf 17114783927) (lf 7969786151448175050766) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 7010609507207108591638) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1080977169192976462) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 8412643139197063512118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1022420479438716948) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3260743) (lf 7969849211738563002400) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 126451891093509) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 8855401027962940342330) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 140754334122032) (lf 1941613) (lf 1941613))) (node (node (lf 14429905047) (lf 3539325) (lf 7969822198936891752496) (lf 14429905047)) (node (lf 101717107957911) (lf 8486430109994477797420) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721043) (lf 963883575726997582) (lf 52232775721043) (lf 52232775721043)) (node (lf 958563) (lf 6493947545257412608012) (lf 958563) (lf 958563))) (node (node (lf 10805764239) (lf 9060679726) (lf 1153040264479834172) (lf 10805764239)) (node (lf 8523341879) (lf 112158239719470) (lf 8523341879) (lf 8523341879)) (node (lf 8389353549) (lf 1035945570093285462) (lf 8389353549) (lf 8389353549)) (node (lf 2056411) (lf 8191291195521168441358) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1237127) (lf 3162407) (lf 7969714100451206758426) (lf 1237127)) (node (lf 11879653543) (lf 131950321729620) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 8412697182392592056374) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 1022418280818081818) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473615) (lf 3318163) (lf 7674593222366639472676) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 138547391594616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 1080966173204283450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 882808887701962812) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877015) (lf 819749699107340332) (lf 7674737344151785357360) (lf 14563877015)) (node (lf 466999) (lf 9371909854331165917228) (lf 466999) (lf 466999)) (node (lf 135804250415303) (lf 981897976518230094) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 7674674273965792755724) (lf 2056419) (lf 2056419))) (node (node (lf 855771900466610318) (lf 1080963975053443126) (lf 8191291225207982391364) (lf 855771900466610318)) (node (lf 4228259873) (lf 131948912214062) (lf 4228259873) (lf 4228259873)) (node (lf 122610245099727) (lf 9371981937213971415130) (lf 122610245099727) (lf 122610245099727)) (node (lf 115457101795695841518534718) (lf 1153009475469443092) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1187973) (lf 3309873) (lf 8191327230915257237530) (lf 1187973)) (node (lf 11611234467) (lf 1080981567373705302) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 9372026953419035902006) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388457) (lf 1022439171941974048) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027071633) (lf 3342697) (lf 8560226089090658467876) (lf 14027071633)) (node (lf 131953275011240) (lf 1080958476085477420) (lf 131953275011240) (lf 131953275011240)) (node (lf 101553901283135817486237712) (lf 1035940071327039564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 1022425980218163268) (lf 16175194343) (lf 16175194343))) (node (node (lf 1532059) (lf 1035922481355735084) (lf 8191201146618365050936) (lf 1532059)) (node (lf 94905178124558541550665754) (lf 9298239971626505338924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 117655797940308) (lf 5973401685) (lf 5973401685)) (node (lf 958549) (lf 1153003977508569102) (lf 958549) (lf 958549))) (node (node (lf 12013838499) (lf 1026922978548154426) (lf 8560289163674697580624) (lf 12013838499)) (node (lf 14161600707) (lf 1144034160575987758) (lf 14161600707) (lf 14161600707)) (node (lf 6376005665) (lf 1144040757646000230) (lf 6376005665) (lf 6376005665)) (node (lf 17249059056) (lf 7969840197942238478356) (lf 17249059056) (lf 17249059056))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 6936723451720333836310) (lf 1335429)) (node (lf 1368103) (lf 1080976069815566412) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9371783759039157452854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 1022421578547707918) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476787339) (lf 3440961) (lf 7010591498306157215776) (lf 11476787339)) (node (lf 103915460059277) (lf 1035953267681312868) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 9371873833230728282170) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 1022431475763118118) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3424633) (lf 7674701309857208188966) (lf 1237015)) (node (lf 11363716799950966112292) (lf 837764096744439852) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 14698569923) (lf 1026932873280389196) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 140751984681048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684894349) (lf 117656670355502) (lf 8560289150480558047288) (lf 12684894349)) (node (lf 8389107757) (lf 981886979388424238) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825607806998102042) (lf 1144046255204073556) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66527500640313) (lf 7010591488410552565774) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3227927) (lf 1153029266813255702) (lf 303109)) (node (lf 1384489) (lf 1135020364721520718) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 981884780365381686) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 1044959918052671508) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1171471) (lf 3440975) (lf 1153029267484344352) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1135033558861054054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300615) (lf 8412697184591615311930) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 1022421581366280248) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 3441023) (lf 7674692308155511570480) (lf 2214797335)) (node (lf 101717107859607) (lf 981879282807242796) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1080977167783460942) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931))) (node (node (lf 14966595727) (lf 139647037456430) (lf 1153030369009254462) (lf 14966595727)) (node (lf 69823216705583) (lf 963883575726948398) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389304397) (lf 9372026971011221946454) (lf 8389304397) (lf 8389304397)) (node (lf 141304224719037) (lf 8560262105793049591822) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 204805) (lf 3326247) (lf 1153018271965249562) (lf 204805)) (node (lf 12416524453) (lf 8053751815) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 9298140897932261146678) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 1022435873004388378) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957261) (lf 3391845) (lf 7010555471708161441828) (lf 5435957261)) (node (lf 62125695688749) (lf 139647037456504) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 1144016568390189114) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906480301) (lf 936852083230507068) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416458905) (lf 927836090298646572) (lf 8191291214212866113584) (lf 12416458905)) (node (lf 466969) (lf 981879284820557868) (lf 466969) (lf 466969)) (node (lf 122609976631447) (lf 9298185947122674466894) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1153025967607234572) (lf 1728691) (lf 1728691))) (node (node (lf 999903581619536014) (lf 1135007170581987382) (lf 1153049061109858372) (lf 999903581619536014)) (node (lf 3825606689) (lf 981902372551442478) (lf 3825606689) (lf 3825606689)) (node (lf 14967070927) (lf 1135026961187274842) (lf 14967070927) (lf 14967070927)) (node (lf 141304358887615) (lf 6789149498030877360148) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1253521) (lf 3473717) (lf 6493992592248802672672) (lf 1253521)) (node (lf 12550758539) (lf 117656804851798) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 7600977394952135344186) (lf 14698504331) (lf 14698504331)) (node (lf 1049465172316979368) (lf 1022418281489170468) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812111379) (lf 3506539) (lf 6789194543922755797030) (lf 1812111379)) (node (lf 1080961228892078224) (lf 7527091331768779194412) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 1144026463994544204) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 1044959921273897028) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627467) (lf 94566926450732) (lf 7969849224932702535736) (lf 12550627467)) (node (lf 105016045559979) (lf 9372080991117006307372) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973401625) (lf 1035947767908483156) (lf 5973401625) (lf 5973401625)) (node (lf 8523817079) (lf 8191075022739054264334) (lf 8523817079) (lf 8523817079))) (node (node (lf 8338730055520019054755) (lf 102263507845178) (lf 1153049062452035672) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 126451891093550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 5973352481) (lf 9372081028500401651824) (lf 5973352481) (lf 5973352481)) (node (lf 3195139) (lf 1153029266679037972) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 1153040261795479572) (lf 90119)) (node (lf 6778331173) (lf 1144016568994218042) (lf 6778331173) (lf 6778331173)) (node (lf 125907840344261) (lf 138546787581998) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 1022405085738827788) (lf 811075) (lf 811075))) (node (node (lf 1646761) (lf 3473719) (lf 6789194540624220913696) (lf 1646761)) (node (lf 26941055082509) (lf 1035947767908483077) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 8855355991966666555450) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007725) (lf 1022431475628900388) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 3457393) (lf 6936804525309719674918) (lf 10403094675)) (node (lf 12550856883) (lf 8855256905078282829868) (lf 12550856883) (lf 12550856883)) (node (lf 8855378520966094717072) (lf 963882478497087564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992432) (lf 1044959921408114758) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627467) (lf 1144008872412823596) (lf 7674737348549831868472) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 981884780365135918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564376776) (lf 1035953265466703956) (lf 14564376776) (lf 14564376776)) (node (lf 8523800663) (lf 6936723447322287325198) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597575) (lf 3260687) (lf 1153018271696814102) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1144026464598868044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 8412634131997808754742) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 140752723230734) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887652990688889487364) (lf 3195205) (lf 1153022670414479392) (lf 9887652990688889487364)) (node (lf 130304812916909) (lf 1135032459349426276) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062962225558880396) (lf 1080966172667183162) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958115) (lf 1022424879364341808) (lf 1958115) (lf 1958115))) (node (node (lf 10256777044238822162438) (lf 3187075) (lf 8191327237512327004198) (lf 10256777044238822162438)) (node (lf 34638441930775) (lf 8043699245025388494892) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933445) (lf 9371981929517390020684) (lf 5704933445) (lf 5704933445)) (node (lf 9445818464107210014928) (lf 140754334498910) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 103364831690892) (lf 125353251864622) (lf 7969876248729490063420) (lf 103364831690892)) (node (lf 16980091053) (lf 1135009369000722478) (lf 16980091053) (lf 16980091053)) (node (lf 1126020317460381850) (lf 981902374564741206) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496542763149099064) (lf 1153024868229808142) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1613957) (lf 3195163) (lf 8191327228716233981974) (lf 1613957)) (node (lf 3288670245) (lf 119855827861588) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1144014369366638646) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 846759199962005526) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593105863866925062) (lf 3244369) (lf 8560226086891635212320) (lf 9961593105863866925062)) (node (lf 34637904994319) (lf 1144040758250029158) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 9371927876426256826426) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 1022439173552586808) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 8926167047) (lf 7969849220534656024624) (lf 5972893717)) (node (lf 7010591510958326464662) (lf 1135001672419541036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 8486466157483194499150) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 6789194529629104635916) (lf 2023669) (lf 2023669))) (node (node (lf 12819062927) (lf 100064618512438) (lf 1153040264614051902) (lf 12819062927)) (node (lf 17114325175) (lf 113257751363630) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 8855464095949909688410) (lf 6376054863) (lf 6376054863)) (node (lf 1153060609606910140) (lf 6789077440436839301140) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598041) (lf 3457325) (lf 1153024869035114522) (lf 598041)) (node (lf 8560118009301034123428) (lf 139647037456468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 9371972910223507357750) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 1022418281220735008) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10805715087) (lf 3424615) (lf 1153022670682914852) (lf 10805715087)) (node (lf 62125695672337) (lf 918828887084220460) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 8486430127586663841868) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 1044959920737026108) (lf 7584210991) (lf 7584210991))) (node (node (lf 50031738707979) (lf 981879282806915077) (lf 1153040263674527792) (lf 50031738707979)) (node (lf 12416630936) (lf 1026915281094344748) (lf 12416630936) (lf 12416630936)) (node (lf 9076798002144061571270) (lf 9298239990318203011150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131093) (lf 8191291194421656813580) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319065) (lf 927843786880041018) (lf 8560262136579375169606) (lf 1319065)) (node (lf 1441184869865881632) (lf 1135024762163740718) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 17114587343) (lf 1080989262948466788) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099733975230) (lf 8191147083631627206676) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 1153006177068728342) (lf 286731)) (node (lf 125905692565667) (lf 112159246417996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 7896044233139708969014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 1022435872064864268) (lf 1859779) (lf 1859779))) (node (node (lf 1812062219) (lf 3440955) (lf 7305703374689027883040) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 119855693889626) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448781) (lf 927843783457488954) (lf 5436448781) (lf 5436448781)) (node (lf 1007727) (lf 140752723410980) (lf 1007727) (lf 1007727))) (node (node (lf 12013723795) (lf 3391859) (lf 7969822193439333613606) (lf 12013723795)) (node (lf 12550824083) (lf 7527109346167288709164) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 8486484170782192386124) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1022435876628267088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805797005) (lf 102263641554990) (lf 7969930289725995352120) (lf 10805797005)) (node (lf 4094124077) (lf 100063611633710) (lf 4094124077) (lf 4094124077)) (node (lf 119311374549144) (lf 1144039658134208596) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986667575) (lf 6789194530728616263694) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3195157) (lf 7969822184643240591382) (lf 1335443)) (node (lf 127005875314855) (lf 981897977524863054) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 9371864823832450269238) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1022407285298987028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797121270329483268) (lf 3162439) (lf 8191201133424225517600) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 1144039658738401380) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784583) (lf 8043744288718243676218) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859755) (lf 140749300326448) (lf 1859755) (lf 1859755))) (node (node (lf 12282159251) (lf 3416479) (lf 6936804530807277813808) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 9371864818334892130348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1135019264605880396) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464106941382832) (lf 7674512144379207122956) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805797007) (lf 131950455947310) (lf 8191291220809935880252) (lf 10805797007)) (node (lf 4228341807) (lf 963882476215304238) (lf 4228341807) (lf 4228341807)) (node (lf 1024091) (lf 1026938370838528086) (lf 1024091) (lf 1024091)) (node (lf 1007675) (lf 8191237152325639897102) (lf 1007675) (lf 1007675)))) (node (node (node (lf 319495) (lf 3195173) (lf 1153049058022850582) (lf 319495)) (node (lf 7046832169) (lf 126452763508820) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 8855401025763917086774) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1044959918186889238) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3473751) (lf 8560289137286418513952) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 1135039056553410672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122609439695047) (lf 1035930176930496570) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177933) (lf 140749837393976) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893333) (lf 8926461959) (lf 7674728336952530599984) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 8855401020266358947884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 9371909873022863589454) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 8191147079233580695564) (lf 2023651) (lf 2023651))) (node (node (lf 14966513807) (lf 1026920779659116598) (lf 7674737355146901635140) (lf 14966513807)) (node (lf 4228358177) (lf 119852807913518) (lf 4228358177) (lf 4228358177)) (node (lf 69825364451415) (lf 8855473103149164445786) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529086) (lf 7674566191972782178324) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253511) (lf 3457327) (lf 7969930273233320935450) (lf 1253511)) (node (lf 3959808043) (lf 1026938371845161046) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 9371981917422762115126) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 1022425977802244128) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 3211625) (lf 7674728330355460833316) (lf 11879456909)) (node (lf 132503030833321) (lf 981879282806931500) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436448785) (lf 963882476215369804) (lf 5436448785) (lf 5436448785)) (node (lf 8523735119) (lf 1022424880303865918) (lf 8523735119) (lf 8523735119))) (node (node (lf 1270064576834265098) (lf 1026915282100977708) (lf 7010609525898806263864) (lf 1270064576834265098)) (node (lf 1531963) (lf 1035922480349102124) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 1026938369496236116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024117) (lf 1153049057351761932) (lf 1024117) (lf 1024117))) (node (node (lf 2886000675) (lf 963872583899070522) (lf 1153049061244076102) (lf 2886000675)) (node (lf 13624713411) (lf 1080983764853276718) (lf 13624713411) (lf 13624713411)) (node (lf 778273) (lf 9298240003512342544486) (lf 778273) (lf 778273)) (node (lf 141304291885296) (lf 7969822183543728963604) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 8560009908611962896406) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 1026932874287022156) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630151028807) (lf 8855274924974350483510) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280644) (lf 1022418280012775438) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3350935) (lf 8560081971703559094304) (lf 11476770955)) (node (lf 97318390292621) (lf 1144034161180262490) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 8855364999165921312826) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 1022420480646676518) (lf 811051) (lf 811051))) (node (node (lf 5704458261) (lf 3252619) (lf 7010609516003201613862) (lf 5704458261)) (node (lf 3825508373) (lf 8043618180232095678508) (lf 3825508373) (lf 3825508373)) (node (lf 14698602707) (lf 9371927886321861476428) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347177) (lf 140751447810128) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12684845197) (lf 113258757996590) (lf 8191327247407931654200) (lf 12684845197)) (node (lf 68723570860077) (lf 927843783054671918) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087579) (lf 1144040757645852756) (lf 6376087579) (lf 6376087579)) (node (lf 16577781975) (lf 8191147080333092323342) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3326229) (lf 1153024868766679062) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1080977169327194190) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 927841586850152502) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 1022424877485293588) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758505101) (lf 3293511) (lf 1153025968949411872) (lf 13758505101)) (node (lf 8707655931444491223180) (lf 126452763656294) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 963872582892437562) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194661) (lf 846777891659677752) (lf 7584194661) (lf 7584194661))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 8191183127821809025072) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 8855364991469339918380) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106587159) (lf 981897974504915022) (lf 48934106587159) (lf 48934106587159)) (node (lf 958547) (lf 6789095450437302304780) (lf 958547) (lf 958547))) (node (node (lf 12819112087) (lf 138547391594542) (lf 1153043563014766652) (lf 12819112087)) (node (lf 8523341871) (lf 1135019264605519918) (lf 8523341871) (lf 8523341871)) (node (lf 696397) (lf 9298194958719975735382) (lf 696397) (lf 696397)) (node (lf 2056379) (lf 8560226076996030562318) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1368199) (lf 3211559) (lf 8560009910810986151962) (lf 1368199)) (node (lf 12416524455) (lf 131948912214023) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 8486484158687564480566) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 846761398985261082) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957263) (lf 3490145) (lf 1153012775078117412) (lf 5435957263)) (node (lf 91277957943850287122137102) (lf 138547525812344) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 9298239979323086733370) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 1022424880169648188) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780629) (lf 819749699241558060) (lf 8191246178216592326704) (lf 10805780629)) (node (lf 8120639543) (lf 8412697176895033917484) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 9298140911126400680014) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 7969822179145682452492) (lf 2056371) (lf 2056371))) (node (node (lf 999887088542466190) (lf 1080963975187660854) (lf 1153035866970128452) (lf 999887088542466190)) (node (lf 4094107697) (lf 8053751854) (lf 4094107697) (lf 4094107697)) (node (lf 140202699612375) (lf 1080983765390327898) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358953183) (lf 6493992585651732906004) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1253509) (lf 3375413) (lf 1153040262198132762) (lf 1253509)) (node (lf 12550774955) (lf 117655797940229) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1135007169977974838) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461640) (lf 1044959918857977888) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14027202705) (lf 3359083) (lf 1153035864822644772) (lf 14027202705)) (node (lf 1080961228892078224) (lf 94566053429292) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858317001) (lf 1080976068271833164) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114734831) (lf 1022431477776384068) (lf 17114734831) (lf 17114734831))) (node (node (lf 1794203) (lf 1080958477495304236) (lf 1153024871048380472) (lf 1794203)) (node (lf 94905178124558541550600218) (lf 9372026947921477763116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1135024762163740756) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 1153006176531857422) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476983971) (lf 1026922978682372154) (lf 1153043564356943952) (lf 11476983971)) (node (lf 14161633475) (lf 1035953265466703918) (lf 14161633475) (lf 14161633475)) (node (lf 729169) (lf 9372081023002843512934) (lf 729169) (lf 729169)) (node (lf 17249042672) (lf 1153024868632461332) (lf 17249042672) (lf 17249042672))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 7674593214670058078230) (lf 1597573)) (node (lf 30239724216359) (lf 112159246712908) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 7600977392753112088630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644037) (lf 1022424877082640398) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624270987) (lf 3473729) (lf 7674674284960909033504) (lf 13624270987)) (node (lf 103915728511141) (lf 1080989263820882020) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697860) (lf 963872580610719802) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941731) (lf 1022435873809694758) (lf 1941731) (lf 1941731))) (node (node (lf 10256632912558071889926) (lf 3449251) (lf 1153025969352065062) (lf 10256632912558071889926)) (node (lf 11363716799950966112276) (lf 9297996777246626889772) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 14698569875) (lf 9298185946023162839116) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314385) (lf 140752723837016) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12684796045) (lf 117653515911175) (lf 1153043562746331192) (lf 12684796045)) (node (lf 8389107757) (lf 1026922976333217838) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 138546787582036) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164312) (lf 7305739393590442262542) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 565253) (lf 3277079) (lf 8191246163922941165590) (lf 565253)) (node (lf 2751782949) (lf 1135020364855738446) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1026920777310175286) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 140752723279892) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9961448974183116652550) (lf 3457359) (lf 7674737335355692335136) (lf 9961448974183116652550)) (node (lf 26941189349415) (lf 1135033558995271782) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609573945547) (lf 8486484160886587736122) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389501029) (lf 1022424879901212728) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 3473791) (lf 7969840213335401267248) (lf 3825410071)) (node (lf 105015642841255) (lf 1026915279752036396) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 113257751412814) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 8560009903114404757516) (lf 974899) (lf 974899))) (node (node (lf 14966841505) (lf 837769595174993974) (lf 7969930293024530235454) (lf 14966841505)) (node (lf 69823216672815) (lf 981897974504865838) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 1135024762164019286) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 1153040261392826382) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 204817) (lf 3244331) (lf 6936804518712649908250) (lf 204817)) (node (lf 15637749925) (lf 9060679764) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 9371927874227233570870) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 1044959918455324698) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 3424613) (lf 7231916400593078714404) (lf 3288604689)) (node (lf 3288719401) (lf 1144052852743716988) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 9372080998813587701818) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 972880880249536572) (lf 1957999) (lf 1957999))) (node (node (lf 14563942553) (lf 94566926155820) (lf 8560226095687728234544) (lf 14563942553)) (node (lf 991289) (lf 9298140892434703007788) (lf 991289) (lf 991289)) (node (lf 118211661586583) (lf 9371972923417646891086) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 8191237151226128269324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581216882830) (lf 1135007170716205110) (lf 8191291226307494019142) (lf 999903581216882830)) (node (lf 1441185969646010416) (lf 1026938369496236078) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17114587355) (lf 1144034160576233562) (lf 17114587355) (lf 17114587355)) (node (lf 141304358756543) (lf 6789194534027151147028) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1384593) (lf 3522869) (lf 7674584212968361459744) (lf 1384593)) (node (lf 837764100167843978) (lf 1135024762768031830) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8043708269824413548682) (lf 918836584202731578) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992019110232232) (lf 846766896543399972) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5570207763) (lf 3285391) (lf 6936768496512700645414) (lf 5570207763)) (node (lf 1466419) (lf 819749695819005996) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 8043744298613848326220) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 140752723673156) (lf 17114718415) (lf 17114718415))) (node (node (lf 14698111115) (lf 94567060668460) (lf 1153025970560024632) (lf 14698111115)) (node (lf 105016045559963) (lf 837769590141796398) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385289) (lf 1080983764853276756) (lf 5973385289) (lf 5973385289)) (node (lf 8121147495) (lf 8560009904213916385294) (lf 8121147495) (lf 8121147495))) (node (node (lf 1351717) (lf 102263642062906) (lf 1153049062854688862) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1135033558256893998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585318751787155488) (lf 1144052852273938552) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3260675) (lf 1153030366190682132) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p39294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2064406536b81f604826a7c5c10b8617146a74d59a6d636ac2e38d58a6d717242e58d44a6d34da42d585ad19f54da668a85b71b054d9e21a84dea6bf0ec49af5365927a221648f8884a6c71dcc9b0c91f122324443a24879925e21e2410c92710414d7e1d78c0a903324a440c535d826a0d329adc15f26b303cc044535781ea02229aac819125220ea9a9c04d107604829a8c5c51b494d3e2d78d7a9023204408c88ff1065231e4078917118d4d3613082f290a3245c428534b95562abc044534981d602229a3d21107bd4d160b08088a687145c1fa8430a6831ed437f84770fd61d442d053298f6a16942d186a926514cfe98f85a70d66147c28e8279267b09d401a533b82ea48961d09224a6730c3c18692cea66f1ecc3c886fb0fc94c263d783bb11ad4ae698487e4919b247c46648f78d361c1495c88f691832364460533581ee0222999c8a311294cc622f8568a65f221c474c90911d14a7634d929d11214a663d783bb25314cb616d82d4926f24dc44587cf8f561f3c39f8372a657493449553298ea21faa993c7af075a4a62992c3a50f6e1f1a991c7b70f861d341c0529f8c0a4a7a990c7850dd21f3298fc6ad0eb2169a98ec4190c694c6e3288706a403480498cc26106d94c5e27c84d8a62b0e7416d83e2a627117404452d38f6e482c1c3920d061a0c3c96953118d9a1fd2422c92710894a26944806aa4171edc358827b04fa482a987c46301114c3628a854490132024430530b8d9e1c9a984c75307014c1e37187cc91f723ec34d53058dee1f8a981c7930fc54c063d487870fa14b463db875d061a0c3c96885a8925b1edc2d1875d0711200e401892ca5ff139c38452fd860e4ab297dc1750b154bde36e92f6a5f309dc1d092f781720ae23e9c7ab0fa54bd637787d2a4831edc92052f38dee1fa2978c92d125e226a46bc7890fa1201640288d68b171edc18383c10705161e2c380850b154bbe3db83c50fd50be613182f285eb0be403f82f4a5db02f426d52eb8f6e062c962456f8f3604d41a845698ade1d442b452e98de21eac3c483bf0f9d4b9e37c86b2a5cb11e423a8034a5c74aa4970c7ab0f0a1ba43e746398c0a18e296fc60d0dfa10bc3cb864ca56f11b495b52dd8fda1f9296dc25904a618a296cc80911ee1a6a47cc69b05a223e4497886ca5af1a6c495893911ed4b56306861104694b4e23e92d188f600d2967c47308de00d2966c3a30db60ad2965c2e50e0d4b263288636a54b4a9449e52c78c1e184401a52c58a2e17642d452c38f0e174c3e652c18306061c01a52bf925a24bc48147fb8ff6208406052bda41e240295dc86b257324e448052b78dba49aa95ac6e325671eac3e752b18c161ddc3698628a55f182c36b926aa55b1e6c09a834aa55702e415b52a9a51a24da438c75d0ae1201e4038870a54f0f5c19652a5923e239a951c26f05a14a8613582dd05a10d9e1b3869aa53f106431c529d921223ea94dc0b905754a661828372a52f14442a1529588b61642949c5170f36176409a85708f9b1eac3e6529182c20db2947c4e90e114a3649c892a90df2424437528b820a046a119c05704654a2647f8810a50f0c2c3af811106954a161f684328c7b015c31e8234a507011412981f1042d4a0602b8255046549fe19d836a82df145c2d1416d82de00340b64109821604243af50a5a14a421c1289096a14b093412790a4a4fb010c0ac80888ac3190422b8560a4f707c4109527983e2085293bc05907e611b4218527580ae09d411a527384aa094c15a526fa4de42ec22290c6899f133c1f98430a4e307dc13f526f889a112485c526d88a2114c24f526b8f6e09dc35952698dfa499e23686b28ac3015c2b0526580ae095c044526388e21aca2b0c237006610d22adc5610ab61d7a930c4530986142a92fc05908ae022292ed0d30e06432292dc60d0f661e443af505f88c21c7c33f484f9252213a7a9c25300ae07c411b4f379e6e417c0c78f529e6f06740c88f36a4b3015c12a8238915f249c45752578f621b4c3bb87c2a4ab1184044525392562024445890d06e61a5c3a252518d0a1a2c3a28373249f244448f888e831301f42c44185830a062401a524d9272222a284c7ab060a1e241bd92330f9d140e28180810a11482690485a8a49710a401a522b8c061dcc361922aa4930d541f052478f621b6c1d387f50f8d491636d92438f620e9c3e446278c16189a920c383070a1d3435287c8a47f20f448b8824a47b1e6c3af523b85b20a3291cc7b508e2169a910c7b502ee488291bc7b10db211c43e4874b0b4d228640388a08bab1ed428b85d508ee168291ac7b50a2e175423b85a8a45f1dbc363839f0f7548a63d59234911b1eac9178809125648a44468803127648d63e887d30e661a0c3dd522986ea1ce49145233927648c6497888ca45f1eac445893706ea1cfc3e8522d86060dca915c2090c3548a61bb868b0f75489e22e867ea44b09dc1c252238b021e8a910c4770a2e16a290fc7ab0de209ac3e7921d8d3624ec1b3c92f11f10d961b3808306c9486e3b186c50f7548662bd8781242f1da490ac35f0f45484e16d86f1076e0f7c3e792119132483e49c8936a41b169c3ae8386a417169c904c51d0a3e00d2903c3f3087148163ca87eaa407171c23384190971480603e808305f919e6137826d15ed19de33b80870cf1) (ReplayFast.packedGroup 6 0x4a6e13588f489af1aa426b528da25218cc8f4527ba33e1e748fd510fa21e18cc8c4525187da10d2916c5770f3d484e01c938ca41b1ed499f520980424d9a901c7b5241124e6022927a8d0f1a1c928492f8f56484a494c78b2639249e3d992b8923f1edc90645098776142248ec6eb2405245e30293de922b1ecc94649138f5e48b2486c04d26d52426302937c920f1ecc9c248ff84c24dd247ec6e7254123ee36e929a91e31ecc96e48d78f56235a471c25d06c50dde3d783768c2f180c30b46358c0a18d2105c03d04150ffe01f83fe87fb00fc1fe4401807e1002055c039015502b601c80ac814f00e405340a9807202a2057c039015d048e0268122824301340904127809a049a092c04d0249047e026811e817f012c05f40c38096030a060c04b0181031e02580c6818b012c0624227809e089a114c04f045108960278224845b013c1164403807e100a115c04f0455046601d8118883b014420e441f80a2107a20dc0510835108602884208fa31eac3e846378c0a18da431c92f10c5237649788dc902724e440948d99272238a464c9391191220649c88808fff23fc3ff481d91fe2072439c8ff10e5209e47f8826916b23fc45a48b3922e23c2454c9171151216648b8858907b245c41e4831922e20c2451c91711652226451888890ff228c43f4869914621a2468c8d911a123d648488fa91e7242448348df923e247243dc91f10f522b648f88de912f225c45648d5912e23d245cc8971171229e46a88f290eb235443a485b91aa216a429c8d510a51ff649487fc90bf24a445348479252211a3fcc9270ff1215649388548e8b24543a2481592261d12409c90d0e891a6e47e869a84e7217c139406b902a01aa406c81300d5202e406806a9003202c03540179002005a3ffc7ff002d1ff63fe8016a593250c3ea48d38dc21814964459d927624bc469859ca5eb1eac97a43738f5e0dca1bdc7af06f50dd63d7837486f31ebc1bc521b8f52486a3eac7ab0fa916763d6859c8c33180c30c461b8c06186a25ec05909794e263d99388a70f18349c353c789f24f1a9cec6cf27394be636e92f8a68701649a152258f6e489299dc7b726754bce3d992f2a60b1ecc98253418bb64d02981c7b3260518f612a863ca7e7094c11952db8c164b6a945c04325154a1602c9284a59b09dc96652c38dde4b0a962c7b5258905be3da816e899f0164267527984a649e22b0c2590ac1417e132905e846b015c11a423780ae08da11dc057047510d602c84348873016421c443380b210ca218c059086110de02c8436a40f016490347e78f661f9a3f2c7b30fc91fa63d987e88fc71ecc3f147eb8f661faa902c7b3240908e602b8238842b011410a45a58f6a16922d1c7b50b450e263db83888b531ed42d445a18f6a16822d3c7b50b4d1f163d887c483fb18440fe40cd80a60332326c60d0c9904de02a81368177010405d411b8086046a314c60b0c5118b6305862c8c97183432546498c1a1922323c60d0c8d1916306864484270114109421b808a086a10bc045042d086602282188817011c2054409808e1022207c047081d1036023840c8823011c20843818f6e0e021c1c7b707050e163db8384870f1edc1c3522f8f5248ba315c60b0c5518be305862e8f931ec43e447c78f621f1a3e1c7b10f851f063d887c0a7bb1ea49ee53c3808a4f0a98fc7b5263d4b5602b92d49e8b0a241428f448ff31fe400b53f18caa0d648d053efa2da459c3ce913a96eb2dd417182e515f12dd660182db16e94fb621a860f07ea1d7a9f5c75f0226028a9f4c6af04fa09ec3af93e78a32146c01a40a38d5e1ab405192c6a7cb0d240e8834ca7c742c48bb83dd22854f860d581a5012a02ea9efc6e90c6d12f625e83f308654f763d687af19894f6e361820905194f6618383c10add4f5e02c8568a7ab467c1ee90d0a7a73ea4161911ea7a3172c2e48d4ca79f1bc43748bfea6cf00b423c9366a79b172c2e28d56a79711e406580a2a79305841b153c78df24f1623684daa78701c40128216a783015402b8350a73b1be427c872c912b2254451939ca77b1814376878d27794efe1378937877a24da9dec2230c6d24de378888b8f5224da404c80911154eee3b586bf0f771ea43dd53b9863a0a349dbc87d10cf242443353b5a1d23fdc18b9176a76722144985211a4220f829d8c84502d14ebe1379326a45b09bc91653ad852a1aca9d5c6f50e514a361e19388926f1eec9468936917f242445f53a9876e0ec44c653a78b9e1f329d2c93511420f7a971c7a925c61eea9d1c54b0ebd4a76376929ca73308249cc53a186060c729cfc3110ebd4e764a192e0a7374cbc9c85381808201149c053998d86180c3b9839906020d5430c9397863a2386470890910f94e56136838f264d4e4e46f891f10c94e46180835506594e3e43788909223247c2878910a49f493c3a2486b927221aa9b6d36d00d54e36035936d015d4e0613b9380a71701d403c82f2a7131bdc3f253878dea191a9c2c5e526094e0e926889891cf239c48f88bca7030e8415d537f921223823fdc04b0ff54df63748634901f245c407806a918f231c035537b91be247c498537982a602229bbc54f0aae077241cc92710714dd60ae9358921f24bc4878744a6e714f45164811902201aa9b8c2c30a7a2682417c929105d4dbe03580a726db)) (q (ReplayFast.packedGroup 6 0x52f434794bf06a61acc134809d2996540c19d84a5093e0394928925f24fa537c910815d038e09d40d2838b2a021fb4a838dd10b56364aa83d50b0b56365c5e995071681542e5f68b592a0e3752a80c38b06a61fc41e395092a0237caa84c5b90b5e35f219dc33b0fb20f22a83c77d125d54066688c6d1b2a4c9c3c187672a01541646f87a0aa070f041b254cb8df213e423694c70d9e13542ad872b08ae532a491c8d112455406a2587a0a9ff14542888d82a9fb1e042bd85c10a855306a7e8391298153f665c839d162953ee34192b2a9f3493c48954d98b82458aa6ac813123152d6a5a83dea6f74dec30b527f8e7e0dca2adc6f909f211b4a6384db09aa52f4367872104c203a4a6194f70d6649fc13a84a30ab6535494087d90c8e53622adc6f909f211b426d80e909aa1b3c19d94fb0ab64942a7bc7b10f661fc2a63c1d309f21be423684d909f21be436794f70e5609843ef94bd08da531ca7d94f906d553ee19d8337270d531e13087df08da1fc43d886b3298e020422882f3052e128aa7cc07d29a953de23686cf09f21be40e984d908ae531c27c846d0df2074c26c84570d9e532e2158669299553d6080811ea9e703540699090a9e305641b654e9811e0302a62c0e101ae3de27ecc03b007e00f47ec54bd88da1b3c27c860d0c1653a43a7860d0c2213e4367846d297e1be43958261297a014ca6181d30196073426a94df24a25312a77c6f104de222aa5ec6f909f21b3c306874f08da136493694bc8d1f13e423686f90d1e1364a76c1d309a953ae7818e9f0c663c6aa74c2650cfa117424f54e78a5a0462a68c5150a22361293fc26129a11a3e93f868ea9930ce40a9836aa7d34fa45bc839116394fa61ce838f19b549fe1e383648d1f0eac20984f90df21b3c93f872b0c9e533c236863108ae099433e860b00b252fc1a9836506760ccc3f887b10eee5324359875f27d2143c28b94e129ca18143bf87a11242246c47486350d1e1bb44878303175153966ef94e38b563682a70c7690eea3682a6fd3e70ad5537603e836ca99f1e1497092a51211531e23685e3299149fe31884f90d9e11b4a5f86f90e420984a63808100fa03a4077836b24fe136c25183330fbe49441f687f1299a1ec4a67840ca98f1c8431886cf09f21be4a6c94c6a9b709bc16a54d984c211b43d987df0fb2136ca61855b24a2128c14b86b3297a0f1c9c6c08506d5494622892508ab7098402c846d297e10a4211808902a615ac3a5875d0eb2533c2ad938ca9af237c49e54c7a98e0d92a6ac3c924d60bcaa69c2a10429531e19987f10c62098427c86cf08da1be41b68085299210a4a6694c68ab7156c35984db29a30a5ca6154cf80b2182c314855b0d661d7c0f984db013a4f9aa63c4290f6211b4252849f0f920a94a6184db298e156aa66c7772997103424f54c9a4a2127aa63c60b0819531605c84a2a6a34d446d854c381d20bcaa60c38f16a552fe0238041094552f63078759086a178c26d81cd0ad552ee8e3919b07a2459aa4fc277293e52e63a68386a96f1bf435954b590c6226aa59c4e51a0952c61259288a95f0c1c1e19495292d52b618383c3070552ae40e8832a9530c0c1c68374a94f01f417d54a58efa1f42a51d4a11ae616046dc54a18af615d46cc549f8db60e8c3e1549d86020cbaa4dc27707420e02a4ccc9709ca321aa4bc79507861f92a4ac6ab0711524e36d87c2a92307fc30c548f8dfa1e5c2178644a91b08243b98618a9171cfc3ea545d872a244a493d45d124e1f0aa44c77f26c1521e1848234a90b0364057548384120c72924c39b249152061ac87a2a8ff4b9435954458dfa5112a3ec7970c9951ee2bb8544a8f3088c16854778f2e191aa3ac78d04464ef4997d32f06594a6e379929aa8e709f41c254718c9e191aa37c8df0f4551b6043946b81061642a34c223223d519e28a85131ae551961828374a8c721fc3a2546184ae08e2a2fc64f0c51249e34e86a5124d51763a3874d0fca1aac1c0545b85b60f7aa2cc15d06d5515e03e850ca81b0e84a0642ad855a1acaa10c511284151560c092d2a8a711c4a1f5451830248e2a27c38f04da0ddaa26c1812481512e46f888ea89309dc1c048c7918e13d2a23c35f063d49061d29240a88b10bc26a544387e21022a20c7910df61f8aa1fc6dd01721292a1ec6c7073a1eeaa1dc64f286f104c32252db8c8a192c34e92db286e08ca954d2a90f7550e60fa8212a86f07c4314543586ca0d7c8cd543387da10c2a18c7bb26560dd2a17c6fb0f2211542318644a85b1bec3c8864d0c8a0964340542ba19243042588f80a85322c442f83fea84f0964119542582b20d8aa11c3fd112e01aaa10c5770a85507e36987770f8124a6494941d8f3e506e46c8918a8334334860853d20314ff636993fca82f200c48d541582c2163aa09c1610b215046132867aa81f1d9432987a0a81b09dc1c3540b84c20d8aa04c80d10b60892a03d0d3219a1e748535405a7aa45aa9b5c6530d824daaa01c58723f5245e1288243122d50063fe8822a7ff20e440053fd8eee189a9fdc6a30f812476272891ca7f31bfc98153f78db21f1a9fac54f0b1d4f7e36c87c0a71b1034251538584b6086a9bec7670b021e7a9bac5170b414dae1fd8616a6cf15ec3cf533f84de0dea98ec2630cfd4b7637f87e2a57322f4950c8cd0a85) (q (ReplayFast.packedGroup 6 0xe407494410e024b743ca925905ea0bec1408087010608f4131825b015e163c87c881b225247f40f68851009e082c32e880ea78b0ba41f290990be6161c8b3499f8a721e743198db485d30ba4aad899f2789556e1f28586a98305dc2d153c585d20f9438093c51a8e020404384632aae52ee17d916aa78b0ba4998499f8bda267a998d1f70bee47ea7b7c6ff27892ba62bd865523f9267e2f591f28b071a7435484a485d30f94a208ae90dfe4b743f487470ea21e54174457d8afa16042bd8b3a8afb2d142ba8b5085d303d438094bb05c60ba417582e50afa160c230899e8b0703d43808583133f14346a391fb090212ac0d881bb29be41dc7df9331011e53a405c88231ed620640564583810a021c229845f06d647a48fd81b727e21504825457d81ea1c042be850d010a021c230836b298115f638084f708da15f433f867704be1b5431781bb24a2137a2bec4810362537c2be8be117ca267c57685830b0a195405c92131edd15f6240857b0afa15e44d98af717e2484c05c85c11ed953069f8857b0aea2f5a9f8cb8517c24fc45f254bb81ea5304a5d850ca9830214043846108a6117c1b5823905f645b48ac916727de44148b586330a7236d2a5dc4f708da52ec17a86dd017206ec26f9251094d52ee6a3955b22d549ee44b88369a8f057c2c74ae981ea0f9438085032a92142c042845f08b2351c3f387e90f2a339c1b5954d15d249ec8a69143079644ea93dc2e305ca2bdc576857b2975351e07a87010a16021422f845308c2552428183e528820f140d881bb036e0f1caa682391a8e0b8ca6087e30ea248e41b5955d23fe47ec82691ed24f614f45f2555daaba17042e38bbeaabb2f742e18bbc9a8f45b48ac91671f3645ac88286330a7212dc6a354c18e02140c07a850b08b2339caa68ae90d521a7422f84530f8e1694a60933105ca556e2f59166aa9f1aa434e84a6a98346dc8fd904d23da14f4a60533195da17045774ce78d521a740ce84a695d31aa434e80b9094d0f9638093f90f261f9c67383e501ea06dc285845326610f9667383e505ca0bac17182d926061aa4355869d0f261f9c9fc954f23ee556c57485c315de06c4962555ba3ee556c2e1955d05723da40c8819b20e6401407e9518aabb067405c818f0f8e16945f985bb1761556eaad82b901722eac3e385bb1791556e1d38bc9287e16ec5d5554f87ca0b9417193030d524fe427484ed15d250fc5d554c9a49a4aae44c83e099cf0f9498186ab0d3a4fe4673954f2556532413285ef2aaf47dcaa9c70323fd4aae17282e305b2432492e84e909da097c57492ab1755553e67383e528821c04aa790c921a249742f890cd08c619faaa7cce70bde17ec8fb54c987ba46542fa93d499cf0f9417282eb05c61e4c3f393f90e02140c240954919ce532428580eb01e23e047a0808b0156205c41080bea9934344230845308be434c2b390cd0ad2145ca6490a70f3a2fc42e18bc6aa93021c03f850a99cf0f941ee93f90e02140c17282eb05c61e4c3f3890b0a16114c22f856929924f5460fc5f32335242e0788c1f1216022c2784c1f81d617bc7e1490b81e2120405f8823103202bc278c5ef1ed90f963c987e727f21c041f285032a9a12048b5954f22ce117c28580cf01d603c47cd8f51011602a440b88212aa602fa1f2c5330f261f9c278955719ce1c041d593030dbe307c27686bb21921c24079890b05f6228412d83e507c60c4c87b47fb811e1fea673c70109d247dc86485c301e60bec1309195036206ec0db90731f724114047813f2a39307e380955705ea13c498186a919ce50fc60f4ce7a1a217b48644c1fa7f251046738bab0f261f9c07982fb04aa0f1c60f82232a9217b48925559841619441aa8228aaaf45aca9ac5ed22c113c6278916b0bea4582278c1e50e020bd4140953505f608f413082550bde13c2aaac443101d13c614081e503c647dc8cf912b09da13c41ec804f242646dc1528f6caa6b03bc07485ef23ee3db47e184e909da022ca9a80c0aaa70b8c380954d2a9e459c22f850b01ea55462f79098aa9f15cc2f9909901ea06dc28584530ad1553607b850b2a97021c17d5549a2d6496489548718d721dbc1cd87ba8adf1e6c09a88710add551e35186b10569551624b849d0d650d3e124803d009a04fc9444347869e1d4c1a35543887616322adc0e50ab5550626380ccaa7f03ec08c553d8c42085aa9dd4ab023154e6311840caa6f03f408c5535aa4a02aaa99c09d019954c62618563086154be41d952d905e0462a95c0fb2a53046441688391219549e19481ed0451546e045951aaa4b2064411552380fa1412a90c3ed0811547e21784f90cfd546e060951b10455476080816b024220f4424551b903202a2a8cc08d014e545e0b59515908a205a3e7d20f249a1f3aa89c89b113248c490787ceaa231d6c3a7834caa1f1ebca8688f5112224fc3e7550d8e761d04a85d2b32a0f48cc1b954df88ee17742d4524ba7ce537c2b381312495540e13b940d07420c3415c82bb296f096c10b52e5a5ca52daa80c25d0429532e18083550639531e09e94e90202209441e8120a627011c9894013a51201ac41f88b90246004c20d54bd8c461042910c39b0f6e1ec4347c399071a2c7a2adc09301750ceea7b84f90df21b3c2ad872b04ca532423694c709aa115c327805909b6) (ReplayFast.packedGroup 6 0x13c7c680511f6601547148e271366043c32086431f8a556c09b8427036e3ea456d94591f4a0f443ce8f9b129e4d62087c04f1f1a01447d98e291c4e4a1c018802f021e08dc2af808708694a1e0a8804f1f1a01447d98e291c4e04dc2af81b703f23ea411b8adb84aa095c7cd83d11f4926ce2b28f811f7e013c7c680511f6601547148e2706860d141a0833d1f524a1c3af855f1f4a0fd429083d103723e6c3f3825501e626cc9f6843908a611dc26d86f905f526ce0278f8d00a23ecc3208fc50f3a2b6c1db89b28acb577c7df455f8abe15943af55e39f360f747d255e184ae08daaefc04f1f1a01447d98e291c4e17f42f98fb91f86114c26195310ac610dc018803307ea190c3af8341026e020c119528b829e4a2a87fc2cd21fd577612a82630c9553f628a94fc87030c3413d8380a84f1934a138644abb718bc12f8626abb313b42748baaabaf1b7415d55758eca55d2aeac0ef01ee128aae9c71d0e2a1acaae8c05500a6077a41ac18b25a25742333c667114e20d2ae8c18b2b9e0e22968c75d25a1573e358827b04fa480aa37c3b511ae0d64a37893cab9b0f0c90255cb84ca05741b655c98f124acaa22c46d09f25112ab6d56d1231564e3f69592ab8f097410d55c582aa1642ae1c82710951cc695487cc8e5f1cc434e872eab830d5c8cd459f8eba167c9058388ab7f1bfc2f392eeab7b566c38255bba12242cc1e8909e92531b943028655125156e6a0b87a2a5a316a423e92d0ab6f10bc3cb8566a74f1e1c9d355b590061eeaad9c467097156c6975818b0d620e22ad7c65b0f3d49a63069268ab5b24f446f879eab574ccc4a192b2a58b11c496255a98fda1f0aabbc6c306be0824abb55a7876a4acaad2c6510dc24b2aad1c25b05e55686a0d8634ab3f4acc34983728a4b21ec46f9361063e14943d1559d8f42566e46f8904ab330b9414653a186be4e82acbc30707014b2e35e92caab2b19a437a8726ab271bdc98154d7a9ae4acaac8c35f0606243c48d87a0a8c7532c1809462ab1f10448a9558d84be086aac5c45d082156261808812ab0f1b8c1d8950eab0b0d641d693952b074e0c1ef558185ca0f7aabfc6e30d7613b4382557d84da0dcaabdc26506d55596371877d0cb65594959556faade24fa46ec8dd12055416a82893caaf3196cabbc6192ae61e82abac65b0c2d55ce46e891aa9234dfca485571a41e4acaab7c8f30e0d55b690787ccaad71dbc1ca87baaad34af43e6556782ea5032ab2d2bd0e09558e1e38136aac3558459e85af168d55862d585b916bd557e1668224aabb04dcaadc111021e1d7aaabc41b105722e4415554180565502254c69d0d52128a250c4a90d461282a5dc30d04f60e1aa3ec43d07d6046493d83fc90eb099443a53f18dae18a298ec00701514c3e0a9825724cf0cf41b450c18c66089c21088b910b9421620684090daa499a792c5870b22020ca3e867e9c2700e406e88008c3b187424c840a983f036401c804d01f62042485c6a50d62129243ac025003a0584987470f88c2143438c870f0d651976365867c89bb22e442144d789ae13721f2c6fb0fd50ba6406887505d90a561db83af076630720c4c2e903120a54042808707ca45ac1b693d489e717f48fd43e5852a021c040870105f50a56174818921a20f94a20870109e647dc2fe91fb052a163caab808300fa52ea279c2e9031243440f281e307ca5104380890b22d6267c07b931d0902142c8ff92dd0f2a496489582fb0106163c8fd844f0cba09140278f250e02484c2798f6c92170ba40c490d103ca0b8c17293d512161e541b24bc787fa225c40f42959c2619fa0c4c3e503120b8c57485ef052a0ba4a208701178e163c041816102aa08e433f90a7203242148698329171e19545c54bc78bd64332574c795078e1f9a485c70125ba142c4858502852b062417483e5052a2ba42fa85f30b0e47ca574d0c924ba17c423190cc852b0a54229846108be021c042818905c60ba41f293f115d21e541b58bc707ba307a5e3d0cd0a724302574c46108be510496e8bc315d22f1a9c6c08727194fc6a208bbd27e24b7214ac461010e02140c482e307ca51042e393f10fce0f1c14a53f1810e02143ca829586d64fc20c4c2e90e020624274955b031212ac1f294410e0210dc14a850b01ee03ac8ac84b71f350a560c484e905d217bc864418985d20f943808295090213b4aad8189219245842f991f3225216220c4c99f0311556e040808705f642648b085f308be459aaacd1670be642624cfc0f70a19062684c91610be614340c49166852b0ba41f28701052a17bc4cf528da51a47f2a53c0f10a15267e84c80ef133e43242f890cd05f64f160438e13810616224cfce7909e703bc3d982f505f6553414b80870dfe5514286429585d20f94a208701052a033c0f284f321323d0486480d11f020becaa680870106098c12a8261098e163c8699085214e43044cf90cc852b0ba438093c5052a17bc7a08e131f0144a604194a69c27022c0608823103202ac32ec28105e90a5617487b30e0203a417a82fb04c219747ac8f411c260f642fa8f5b1ed20a9c14a954d09821bfc359465d81d21c0417d826104aa096c131823d05ea0a0417480af103619748699081210a429c428885903da556232ec0e90e020bec041808707ca078c2fa85f30cba55342c491f28cbb)))) (q (q (ReplayFast.packedGroup 6 0x5c66a06926b2e2f05f4b8ac179258d5c4e172943d257f4afc384571185c61c1ab87c45308655b3ea7481012d9d0b5637382d4929f1b4c4a7570da9361b6c3a687c8ae17250c3e957098f1615dc49457078d9e098c3919313093d5c1635c956aae0709bc28457019f7647c425891e4adff1bd432256fd8b4e06cc2d056fba41e4b0ab7cc20921b54dd62ec9374aa5f03eca9756f7836206fc2d256ab888a0fac25796aaaa7f04eca9f56f590325aeab79c6cb0c515bc624d80baaddf2094b2a569188625a4421a56ed891e5bae04580d101515ba636a862885370a6c35956b9895e5ae2b6ed51d10762064b6e56e78a66596aa63c08f01a604f4a6385c32a395b9622f8088adc7115404456e1811e5a12b6fc08d0072038409e804d1002202c422881902d65b762d680a8adb7123ca8d55298a5a54a2b6cc8b900d55b5e3808502adab154c2c342bd82be1642159c2b30d4a0af2b69c4630b215b462998586ad9f48fc08f567d82be59f2b66c6230cf95b2e3208236ad4f0584b5356c988ba1032b63c1612d8b118c2c656c387da114420456c189361412b5fc45b0b115af606e848d01515aee04680a88bc31e4c2f09674ad7310fc20d564184ca0222a97c13b2a5e5902b5bc25706c55ad635184dead67034424684b32a355ac604580d101815abe3658728ad5b115421856ab8a82106a92fc25f24bd5aa637f87e8ad4f09941b656a588be163aaaac0512aa95a8e0fa8310ad4300640108088ad3f124c054569d80fa02042c8569b88be03d4282569987de102a31cc90f11ca18e2b4bc45f0986153c218569580a20faca11569384ca19f2b48c6fd0c8d5a3e24d94bcad1b050ca9b4099812e0264359568b8aa61622b44c62308155a1e25980c0aa731174a9c4939859a02fa129c25312715a1625880c0ad0701fc04380bb005a1022408c03b10215a061f58633083959fe045848d015559f602080ed011159ee26084cd0d6559e622f850cacef212c40e80a8aceb1bfc3f55673871a0ebc4895671878e08cab37c7630f751f3e1d8826d0f9d4fe62f093f8acd71e241da8355268e4aca9b4d66b26d216e4b36c5bb19e159ae2d7936889a717742d044d189a2134c359566981fa51f6298947caccf14f4090566581e2125c04c80baacc718849415661810201fc2068033042d52c601e8141009a113ca58565f886e10e4040802d01995976132825d0c5154ae09d952aacb701f4040858c800b22d494480050835596628585052caf1b3c253525581ee4952b2ac08f017d594e3bb82169c9f14f47275273a4e608d2b28c09b258d593e06994c69c63015402b95109c5f38bc73e8eb9063238c2b26c7031ce1592e71681471ce5490e36d87492485592632a8d86ac8f01cc0378590ac8b182c3068a5f1496194c52856438276590607d811eac7f2a749708aaeac7b0584b1dc45f0b21348e3288d22ac5358a477e84451e2958e63908676ac6f052c0a18e3aac6b011402082baac670364b18c08d014d58be3058611296d58b60ad85909c6b038c06a8e229c5f58b471a83131c5d58b618a83171d0158ae01f803d1d0558a622684491ded589e78a85fd1e35589604980ccac47566c38355f58e0657d2afbc4552bed588622a8590ac3f20fc09054118e465042a6ec07f29b95876042808706d9559635b9564ac37362c3288d92ac3333e467a865319e5585e0689288ac2b182c30682650cfa02141b656138c1618449ac5611a49a21dab07c4c70865583630a8e6cac1704f40904e4b80a20134725560982a61d3c3ac860d0c1e15b42b584c30865581e79496059e3e1e7476656038192136ab00c7df0fe957feafe95efabde39caafec5fb0bf23c3aafdc60b0c22097c10b55f98c16183c20655f78c1a183c2a78434abeb0b0c17453bd8f1a0ecc9de8223273557ce22c840aabe30bbc1328728abdf17dc738528780864a1aaf6c6151b1557ae7468e3d062e3b22af4c4590819100e03588970805579e22c80f1093614321bac93b24620dd2af2cec907ba3ab2aefce7d0c2a3afaaadc0f10a09516642a8800a6b3097410b4e679cce398418b8e2c9d6339e476683dd1d6148260659208a60b095411a5287820e02549634e298c16183404280830cf5389e3f6930495b711843918a7b81ee142a52ec3a7129f1ddc3e449478dfe179c90246258dc61df4959461f8b9232ba087c04d021e3dd22b0c1550aae04da087c0511f66043c3218fbe821f4a2c7b8804f1f1a158419e8fa5021e01447d986250a5e3ec4228861e8c4b013c7c683171f0a4a0c3108fc50f3a297230fd28b1ee2043c028861f1f65158608780511f6615842ab8fbf129e4a2c7b889471f62187e1f689b30c3e18947e24947a5163dc44a780511f6615842ab8fbf0ac63f0c0278f8d0a5e251c02a85f30be23e047dc815101ea022493282531f4a0c5c7c249b387da10324a7c0511f6615842ab8fbf0ac63f0c22985f11f7115860278f8d00a23ecc2b08fc5129e3efc4d98085010e114409b8fb1020a3dc42978a5d0f3a0dac7d249b3929e3efc0288fb3009e3e342b08fc5136604dc0a98fa50f3a29742ba8a7a936700c40828f710c4b043c0278f8d261e3e943ce8a5d0a5e0c5c7d88f850c4a10324a7c0511f6605542b2410f80a23ecc087864382aa155c2b2c4550b19157e23b84da821f15947c081511f7e) (q (ReplayFast.packedGroup 6 0x5ffeb61862aaffb1e5c9c357fb810601f4179518381de02ea7f7c52d0a62460a7f6cfed0a563fbabfcd1630a56454297fc6e525fd506e1ac822328355fde03f807d06d55fd61af835518ed573eae792d1070d5fce2d185a50eba1ac41c357f187320d7c89757ef87121aac35887eb0ea216a2bf6c6050f1a088cba557eb822a07840d555798d6e55e284ed16f22620f6c84e57858f065354bc2575191022462b30c8fb04b65d4417d966101ee128246ec6b70cb655d446e8706afd3116c20657e791422492bf2c6e70e0d5f8e43c831eafc35eccbdf8408afbf0fbc20457dd8c5218b422883ed0daa1022bedc7810aee1e8abecc64f03fe18a2be3c87911355f16be397c516ed5f5e1af835518f15f560ad811a885b01642168034adf30e64b7c57d3860e4ab49ec825704695f46043858caf9f1aa42d457cd88324792ad0d5a10f41569635b86512b4a2374a4657cb89c2128246cc8d912015f1e17282db18094626be383d107a6424a817d197205e15048c457c98caa3792be3d13507aa4282aedc4572bb50fde1fb8520925b24b435885a4af8b0b8c57d57c384a618fc31457c18cfe18a2aedd5db0cfe189abdfd7b3010e11741098628af7b05d41c257bb82ea0e0aa0dc77f0dc2195431b941b0f415ee635e828eaf6f4b2cacd977caf6b1eb4289890ea44f18a4913862eae13566c3cf48d18ece5c2240ad5cd0d5618e60ba97b08a931e3c30284190c72205419588d10a915ece31795db04255ec618383c1071157263be87871ae955be1da95c8a9234b6448042b58cb61d9435b956f0c4a0b6449f949105695ebe13783050446221e19682d110de221abd6c64f0e0d5eae171956ea863196cb885343a686133c2d34377a77624ac926920f0ed61afca1883770e7e1a4c95957a98efa1e2462157a78d7e1dac30c54fb8efa1d8c44d88991006483ca7d87baae231b9cb8857a588e202e4bd1c6dd094d0fd601983f52edd5e863ae85a0af3f55bc3be83d72f355e7613b82b4af37196ca82d5050c491f0e36688f10e8e1f0abccc2650d0155be37186b70c4a196cab75797871a0824abe961102fd5e56371839905ca59aabc9c39905b609ac9ed5791a92e1aac9d0578f86aa0eb48b7578d872209bc9dd932b264d5e2e1c887bb125649341d88789264e1a4c954575f92561a4cbaf559784ee565abc4c45708614c6e171931aaf0f1dccbc2c65b2ef952de36e95d7296e0ae2aced59d0e0d5e0e36187730cb65df4ab9948ca6471b6c13b9322af030e7c13582dd245e4f6c434c86912694aa695492b2aeff55ac995945caafb0c0c1c9957cac93196cb24577d86ae1e0c3d046398c0a18e2792c4631e494b9630692e4a497178c925576d8f565db299ec6b92679000e2208002ad1f117cb475695887a5a52a37c77d28dd430622190c092531e2c49455778ee655daa66c6d92999547e22b951ea7db01649f652998f124a62bb3c38d2ecd5cce0689732ae271ae4b8957118d725c423e7c38f0f9d5b7e08096deadb7035cb6d461f8b8a187a60fc13d183d548622c9520aa1b1a34a865771860a5dc2bb7c6fb2edd572637195c8aecb1b34bb240138282004a002c44100094d5e02a9356ae1b0e9cb8656e181ae5b82b42c0d72d095a1e06b9686ad031124b4056678282599ab3fc0d72cfd57c636895f0aef7050c08c551b81a2546aaa0c0e72a81503e3bf940e94bb1b5452e57558f225d52ba8c0ef2ea15b3612f96ccae7b115cb9e573984be5ce230ec4610c39131622b84c4aa7b097ca9e577982be5a92bbbc26527915a2622e9688ad970964b6544d388ee134aabac6b72ae95dd63698a5caee7056408d55958d965652a98c4532a61527e1d1949ea9a7096ca6954f381ae53caa62c0e32989245e3c28916921b04ec48649098f0a2422483c793120d23c637b88f0922b1e5448a553381d254ca087c04b021d26ce22889b2ac4b0394b124947878e251aad5c45b2bf10f963c883e4a8671144a1944bd88a612f29f9c1f127e54a162289284a4f3011493c5299877656ac94c577184da0eec1b9576f8f22509abb6c605243a4b82bb5c38d05c65d9abb4c39b05c64e9443853a18786565a99cd2cf267205e41c3533da55257220bfc769274105ee05c860b08e2483425386b302f605fc202933caecf0ebcac19672aecb0e9c3f687c6aec70e9c3e3576183d2079c044575fa49a0dcabaec4710b495d6eb618644aeb31a0c345950aaeaf1e6432657558bca0f929a2c26126895d4e205802d01755d4612d82a105f95d3e12d8212ae9b118439182630d015d2e487888306595ba620496e908195d2622580e310015c7e1c6971eae8f217c477574588a6130c21b56cd88ba5b32009c53d0202048a002c539095e106a001c0510a7a004c0028003107e048aba1c2450c2a5d060f6820aae7f178c2b440c38022030ab9ec64108655cee35184daa97b1174a5e57398c46085aa73c0fd028e539ab9bc6d10e55002e01f88a9101e002c1fe57358d561ac426f57338926546ab98c2c32ca95cbe34e86ab05695cb60fd827eae57152c2c3572981d60332b78c0f12de1495613192548c7703d428644c58c761314219572789365b0ab92c0f705ed5c8e0758504ae431be423686cf0d655c7e18196732c220c7a9abc15126ad5c763c99388ae370e6c1af93bb282e503aac2c38f2b09) (ReplayFast.packedGroup 6 0x4bbac52c5df314705dcbae54bf80f6011c02080752cb252fac50c6cf09f2600ac46c39d28b5621e3ff884ab10713e423684a2b0ef13e4236943eb0430f1c9025815878e1794902580b8bf6456abf1c359075a5f8ca4057eb83aa1f7c0eb57e3924a22841f05785a7fe0482a32c5e72ce9371e6e39464a85f0f1c9565399874651226e3d44b290130a6bf383e68a4f1fdc61485271b8e29744a783a506be16ac6608b5b2cc22fba6e3d42f27325e142d58dc6acc30b6cbb34dc79982371c5ad9797075e2fba9ccd42f0ece0e9c05c93992cc255e4bdac5ab17dd59862d58cc0aaf30d7cb8f97eb312d50be1b2835f0b0255e4a1787af071a0c0cb3083a70b56371c62c8b5b075a5e5ab30c5810ece3adc2d58c59290255d448d85292fc555e62c0835f06ca0e94c41891b2cc20bd4abc8399225e16acc2355798ece2c1c5ad8b650f060c0430197b4a85f1d9c6648c17310e3302293c7f70db21d9c293877714ba253c1c583a50b0250bcabc86bd05ca09b41af830302fe07fc314864f0f4e248448d892510ce48c443c88a12f720de418f83e7014a059408a81e1034555e61af976b0b562bbaa17c5812af21d9c1af980b05ca4b2c17a9815226a161c2d58cbf285e16440af90870bde179489b5815acba5374b0e987b06da057484985fb22b6251c285580b8b562c5abdbc3df3042227aabcc35f2af25dac2d597b730222e1abdbc35f2ed62bbaabcc35f0b021d9c2d58c11162e0c04a4082e52596246c4928cbf10f2228418e83df03fe0eac31483e50c9e179cbdb86e5192555d6c5094808a4f1fdc29395792aea16ac1af976b17d555d63fb85272aea55e6abc85ab197a5e161d2988caf07604c25355798b021d9c32d86b706be18643d389210b5623ccbf28b9d27322bba30cc35f0c314e661d282772741149e3fb93990b0216ac2938c552aeb196c1c6830306be602a293c7673022520448d88790a4e2d5c1c6981529960e9c05c82d903fe0aca293c767290224849bf97850a4e55d29ccc7f70db21d9c2c085ab27321f241d283a7182232f4bc18b16a7331ef49cc8c55170e196c35b835f0f4e566cbf2539986b2520449288a1273232f45f582e307660f7c1cc987f16ad4e661ac87830cb661dc9cc9579173a2bbc0ff827711f560aeb6984633055598697c82772cc1628648c95898f065622614c5b7185216ac688589f8f5e0c143c194d5290130a661485ab06be5dac5d8589d8df61912bf2c2e32fc9626e1e38348b133116c2085897875e0e341af94c92ce560e6c1c8120a6a71ff409d9352a5971b8432a877f259562563bb98938da618bac48c5e50fd5623e2f383e4b10b0b8cc42587991be5202b86c35f2ed530a6b8698790fee0e94614988d82ea52b2c45c3a5129d62260af96d2b10b1b9c3844d1b808e01143174c298fee0e942db894f0b021d9cc428c291a22346cc43c78306b2180c3d1891b06025ed2c42c7670b562c9c6128d0d0cb65edc3738bb08c330e6430c58838ece5f6c3d187830efe313c63483c52ea962060aa8570b0ff0f1499d570dae1a61e2a40c783290161f61e381350bca0772c3dd61d282561e62db85ab19055c363fb83c52e1961de17198758dce588aa3dc51128f50a3e363943d05b609ac1478932826704cc28d8112b0e759cc5fa5871843a4e1aa44c60529114d763cd935cb0df194c693545b8766516ab8ac74f060e0f04bd8818727825c52c36c153263161aeb618626a4a716f42d98d168d0f0e443d483ad060a1e3c34392530f7561a69268740b0cf1ab43af58658dfa1912c31c51130491d0634b874106e5618623b85a4a3931c0c8e4585f98be0ecc5fa585d889a203ac2dc74b0b4d61660c597b0ab030d54ac048c383fe532a3fdc7fb1185615e2709712b0ab0d541ef5853a65650f2c28c6f311e9613e02b80590c99613635882b6b097610c4d3584986b25f6ac23cb5b05b62fba47ecb5d1ba2088c47e58458dc219543bf8636ab0350f49789580b0871b5c31558418caa1dfc3d055cd8daa18aaa4ac30707865254ae6583f87561782ac0c39d2b0160963029824a73f00c4019939ea49f1ebc18293950f1e493ac1ec9b3094160ee9ca944b2ef951961d69464b0731ffc41f5815871a0d7c1d6981507bd60de30286eb11e960d637592d8af6700cc20297b2ae130c2c01a522d8ece48b20bfc26d071a0a349db817ea5975c24965464b8f32192abedc7672fb5606e3b3981ab0171d9cc1a831f0a5a14c4c0587a6b06b1d9cc1a58298dca60a2c1ac87d10fe4dfc49295750a561e9ac19c38d02fd60c620684a0b05f05942d2522d8f0248b2c16c0853057020c340428f90ce0a3a30cc6bd0412196cabc86190e7e4e5ac14c4e70e09560e1c795832af9609e327977caf1f0e34bc758218dce21bc47988fd30424b2ac12c78b26c15e1e292888eac471adc32d96232f0d608e43788f305a21c1cc10c21d28e1607e10e83530691607613782e32b060dcac0dc6050efe5ed2c0cc6fb0f22191ac0bc107023560563c1838d06060d7c3d7889d113614949188697264d14963b385249fdf116c2044fed9fde3fb2c09c6a30d620aeac08c2e52b09603e17283e2b01b011402082b2b01755ccaba57858c061ebc1829784b013226c1ef5807843a191ac02c4850e1151ee3c0947ab00711b42525801871e2d7a931c6cf24c5))) (q (ReplayFast.packedGroup 6 0x65da1bdc103066216ac10583bb0f0664fa198c33104160eec3c1810325661bbc36f92e126121894182835906f61e0c2e285c91afa35b4c708797085e35ec3268765043a609cba8832c86f717146bf43318416040c98483bb0f064acc37785c51a6d082e105876702064c242df83bb0f064acc3468693060a65ec2c0891b313e48c4287837b02ca168a105c50908ee5dc408193090b7e0eec3c192b30d26082c3e593110ec20cc2284c10326120eec3c192b30dde1724c8e8d34866360bc2844103927a237ccbd97710416040c3e59310820724f444283bb060a1e0c1ac832d065e24ec91883311286228446f887b0ec25df4a40844f048a050408159858af635b2081c38d29520f7c1f08745063e040c06f8810b3070e3418e577186461f2c1b783c907761f2c3f89770b30315ec6bb597fa32a17ec853597d8ece488acbdc5810ece5202bb8c3232ee165e637c84d8b2c713b435d8708ab671394ad94b278b5e16ec593547f8df251fa198c04f009a0cc2c9fd2b332a61bbc5df5917b2c6223aadbc5e32b6d60e63b4977c92230504c1c450987760c143d7837b0a1264fc447868d122156be3b295aeb1af237cc0d4ce589d213b467258798b964bd2c35c6f530d55dc61b2835922fd4a66227880e8a6b0d64197420b841661e41c58783060a542c5ec87830ec6635a105c76907160eec18287833036237c442887b2a160d5cbbe831f063a1e8c197832d048a07b42bd92990a6a2434420885b10a6089ca07820aa5330e2c1dd83050f06606c4428357065a087446f977d0f4615ec43d831d03fe193cc3c86cd322e4a641d38b3f0afa503cbfe8b40a53309b410492991ade1ba4bfe8d868a6b0e2c3c183bb060a1d14287981b11be61e4136977125324ccc37186e90dde250c6c88d3d261252042df85350ae656dc6b958278b9217146b68d7d1a6e609ca4758798ece0e2c1dd8783060a1604c3c981ab2ef10bc2b859758dde17443ea53fb8b4616943a593fab2e71bbc2e987d4b2df1bc4cb758d7860a0eecc6b59718d461aa439442a385260a8c359596f8dde2f22cb6c1072fa9192637a8648884f19bc3cb86f5084e1912b81c6f12e0565ae20984b8b2d302cc23984a4b22b053c09b549d86ae5272c57d915315d659ebac92a8b29f4f7c238874b329e072c2d3594fb29e1f02cadc02332b565963688728b2631bd4c985925b24a05ea99ec6e32679601e37d8791300d658e43d831ca97f1b3c0238041310652facb0c12b0b21657e1c286ab314d657634e8583094e1164285595b80de046acacc05500a60752be1c7472f85655e0238041094d61ae365866930d565562c8856cb2a70efcc6859518c4e5b0c96d594f8e961682c9fc3bb060a16842d385bf02ca64fc3e8594d8e8e23c2ca5c223111e2214196586bb0d61922ca4c46728771c14a1d84b8b28f1b343bb975a8a931bac2a4594582565b4aca1c177321564c63659930b2830c3c1c14927874a249abdec3a52f794dd62389374a6d71d9c9b5593fa4660deac22c223308956c60c585d925a256c2c9ec60d0cee3ca29c9d39327b561963cc9864b2774f9c2b659398db21f22a85c3bd0de209bca8559378b7e1f42c9ad24d11b564ce3a3834cb26319a4394592f8de6119c96c585188d66142950d2a1127964b635582b8b2571b2c31359298da20adac93c11d03a9567e907924d2b3d649635592f6b247194ca464937872e09b43638936b2431e042bb8511119a237c2a1943b2459647e3ca87e6af83084cbdf97c0b1ab0604a065731875e6352b84c0d52e610c261849708b23b05dcc84591ba36a46e43ce9176b2331ac423d847d2c6a00d2c8bc7770c51645635498feb227062cc8459118f261d7ac87c7cf10c1642e23b990ab21b1b343f687c0b21717742d259098bb205bac83c35f0efa24bac7bc6c931ed64168c4917cb207011c0218fecb2031fb4a0f47e78fce63ac3f5547984d60b6ca3c47c58f8a1d2c3a698fcb1ff145c2eb85a8b1fb06041c386b10b4d63ee292893cb1f344fc1ee9172b1ef1bbc233950eb1eb115415e578b8d8e5e2ac79c35f2b056236978988cb1e30b6cac258ef8bb659d2c76d24d2af963ae37b87f6b1d361ec8bb58e7885e1e5c37e9426b1cb0edcc68576d8dd25db2c71c3890ea61faabadc6f52eb523e630286ed044623e2988c7c526221f22c70c669291d5d6e334975b0c4d637e1af9660b1bb1b643e4874d2acd636e2c3919ab1b31be427c872a8e8b1eac3a258d7aeb25e2ac5bc511316d63563a0891ab1a70e9497d58b7b16e1d063d792310e81634637892b2b19f1e649c358cd83025d72c65c6e30d724aa2497c399125d52d61cc979305b652d2c64c74d05fe1f241c583728d2f0ec43be87ab06be0c0c1c686970a4a606e447981a8e8b1a5c3a293612666606e49e959eaa1b4b84c0d893a8d2f1a5ca865489a912223ac63c1dd03b2026c06658c5a36a46a42978ff6b1871b1c1ce92a8b1831174afc40ab8116034405558bf8e9615c2939c56b0ad2146421942bb857607c493958bd834658940eb58bb8172069ac5cc25505e560d6302846b306962de48d97dab16b177cc10554b8102552ac59c5e50fcd4c9636c93249eaf06747ab58b18302482ac57c5d7260562b61e398ab8f2a1f92c54c795078e4e22bf7c5df078a062cbf747418e82243ac53c7930bca) (q (ReplayFast.packedGroup 6 0x4b5e30186bf25ae4eeabf2d673333e5f92d00c38d2a15541e306860b0cf9222e4459a010e72541ad00d2b30e66222acffd337046967f635c87bab3f7193432383f32f1167b61dc93af04464e3c1685917860651741ca876f322d55c612f821484f70c3413d8388a62b1bc498a99ed11321cccab859f9880a129a47cc26b05b623e294fc6eb253d517e3df945f0e0d1d0e04a80348e7b1c043fa47378e861cf439b839132cf0ec4bafd75932ce5d7c3dd56f788e25bdabeec5810aea370227dc4fb2c054b6e33492db2fba191a8d3d32b06613fd67fa8531234d37be99b93891bdd30ce2e085c7186567de2e085c71aad67d63fb9440b2ef11b4cbb59f38efe1e0c63659efb3de314acf8cc730416335acf7c20b19714c2e37b930aaf9f5f3c3f5599187226642bb8d771126567b6a1e92f126294d9e3c09366b3d71bd4a1359a98d9e66a2cf4c7270e5203dc28259e78b56365acf2d1530c2a438acf1c25505f550863c09420b3c3193c209989c9213194c48459df927a237c9be579f87220ec495448dd8d7e1df4371865b33be4eec46e83cd2f3d677e371877d126624c449588f311be483c38387a107a21892ceec2492f4d4ab61c88c92a4471d843a692ad06a6488acedcc8b0b6e32aacecc3b71739675e37786f1172d675637186f117a90be6cd198a1273a61dc07782f8a8b3516411559d3876a235aadbc5e32b6d674637883b70fa5673e2dc8da0b39b1e1cc72527f8fa61f44349927eb39709bcc28548b8f561bbc23388f5112224fca458372b39334bc2db8d9e86ef0ec41bb59c78aea36face2c5b91bf1670e37187d2b38316ac6cc52dd8bce4b72cdfc4e9310966f62159426b28b65143f5588db11a50f2a77c39129dd66e6c5a85df2f9d66aec5a85df328b05dcbe7581f9262237c49988e90efe1d843a687470c6e607c3d055b7a91e56dcca28508b34f10a42b853b1a76220b2b7dd19f28c244aab24d4fb07c159061a9834c91bb1adc32d88dcac3726cc26c55afadf6246246ec70711ba241429588df2b5d48566c48d990ca63642790d6492c3534e669e8d3f0cb634e278ec93311e65c42669c6ff09a9334622a8434999f0b8c1974ccd8962411265fc4612c8132ce1af87690f4132963a3990c990b15ec90b4ba1974216dc6524ba1990a32fc5d08ccd335632cc9078ccf19a6669ccdc4ccf8b9230563c393069743329465f920f335632cc66785870f0230545d08cd2982b333c3b399ab196615d42888cd10fda62a478e8f212aea305265fcc85123266ac6598ca50aea16ac65f98a519a61dd43c39215199d66ee0bb9238b23f0f1cc8f59b9b14a32facdbc77d0f9966aec8e99aab36b0c043ba890eb367057c04484553363117c26b59afa41e6392ad3c7892b4d2e86c728ba099a366bc668576986aa5da2cd7c5b9194966ae65f99a78b563292becc1f70465532e04580be9d9f459c7f4852f22a53b2e3b4887b11be532cbec98389d770f548bf45558aaa135a5bec7f10e5114a65be852933323aec327838b0ece0e941d38b211d96532c43f892532f53b2e0ff82092562332a75dc38b0ece0d64ccc977d124a22841d283a71642516c5d44b7d8b721fc4294838b06460d94ccc8cdf07422df418083590f063b3c7658525113a516c60545298ece0c8c1b28359333214a43f88ecf22ee3b2c2c095750736144c66f8adf15c251546f045298b6e0c8c1b299990a5232345128a27123e16ac68b4529b2f60d64ccc86d90f921d342d58529073266b4cd54529923621e448c83010ece3aec18f8529334d66b60bb9236b357331cab38b60b35311b427c849eb34f3adcac458b18be245c248fd8b1123d66963ff884b02d1668e27c86f9261566860ff864f25614db69b69632b33f23cc448599d81f62042ccdc36522fd6666ccc810329c166661ac83ad02060c14105878317b60e34c0e93af329636744478d97110a237c19694812efa087432797fd0af635e2ccbc64f307165ce1c89972b0a7614c9ca59958a2a1a1acc9d2b104a6191acc8c7632902246ccb9d23110064c9c34587baa82f505c9dd594f8db2653ac91c6c3324564f6305993cb1fb0e94c7e58358f5a60d2c6ec3a731b95ece36a97b2a4c71ed493157ab876e5eaac59c78732e5620e3c998b2b04f1b3cc4157158d5e5c52a46c6c329191f0e3f687c2a6470e8c991535983ea4d6248fc3a503020e1c3a69827123d4e5e361948d04124e5acc7c6cf0e5155ce3618653291a55cca07598d97ce2ffc20c8bc8b2970c14ca593aeb3171e5cca359898e8e389acc3c45f0a095d8e36d9762b13b1e44c4e597789f21352ca9c4e10949575e13a95d6afbb4fccbee593f83ee08ea2a3c051009a151a68dc6d31a356496695865b1a3d62eec0687b5324962de334862a9ffb14ac7fe582f90120dca9b5c65326d655cc9be58278d461f22bf1c5b71a655dc647995bcaea3196cad7959b2b7922063708655110156f637284e90e094bfe047951c9b8f29741094881ab7a4df21bdc7f5283d0cc61378372865f1aec97f427182ee62ea105c38d0b560c143c183ad06b265ec48c8881065e246c91885810ece082cbf18dc706e604f4138951c84171d9cc5b410386621d9c1058103261216fc1dd878325661a34ca992e1060a16ac2c085c906f60d64cbd989f1232143c440832f023a2fb45ee85098f2e) (ReplayFast.packedGroup 6 0x10646b55a2db45a2ddad17cac30ca62b62c37d86f1a6168b63278b7d8d3e1a9c5be5a2b96f6194c5b94ea18c9e1a7c5bb86a716fa37b43f88ea116ee193c34f86a70e4e68ac1cd8eeab457376c74786151dfe68a622c95f8ac135f746bc4ea196ee193c34f86a70fe21c9c130860b0c1a18446f296091e1618cc11a8ea0ac13182c5578aab01ee09843a7875b0eaa18343a4845326964d14b0493ecb44b182c55582d916ee0bc45fc8b6b287a0e7449a88a107be0ebcd125a27958e194c56e53a5a74a4eead12d7151995688eb8b83869bdb182c3068ded1bee194c6ff5a1f8c1a18449829510ac1b58347305a138b5a37826f4c74f0d5e1d6c34f82b7338a0bbc1a68de9339704bc0e680a2b38b1abc34f82b705de4b52ce0ce8d050e3842cdcc5af0b76345acdbc6ad0d3e672abe4c6110c1e5f22cabc303072a0c725bbc7f516ed3a0634f8749033a1f225bbc60b0c1a19dc5bb8e811e5160be3a787590eb61d543a481b703624faa740c60d1d015f260c2931eac9b579473b4e819d02196c3288df49d03182c30697c91bd538fe7478ecd062e38fa6f4c74f0eb618343088235342d376e3058611053e34b612d821499b339dcb268e6496ef34b466c8ddb0fe6182c6f4861124862ddc10c839904120e947404ddb8c1618346ed4d2d8c1618346968ddb8cee376a696cd2d0fe6182c6f4861124862ddc10c82091cfa0d7c1bd4df184da0c0c1ee83d3305e4f6a6edc60b1bd21834cab8df09a5b376c69653b786061dcc136820927b64edc18e593d8d5a182c34f860f08b25946252840ea6db39b47058e5901b2050c9b6400d8286036440792892426206c41985bd014e0034bbd4ddb8c1637a43068df106f6194cc9e9243240134b63058de90c1a37c4b28867706f6194c3058de90d5a1d64357869f2c263a341048b7724860adc6fe80b9032e169c69685b51bb564f63f7993caca359443058de90c1a37c41bd86530cee3b9ab28c38f07222ddc9218dfc821b0434b28595786f6194c794541d8efe1d94329941d0c6d64ee37e842f2ead63feb4e93d988be142a97ec4612a0d142635286ab0e5110b6c898508830f63fcc89879b060e0f049e092fd27b204d40b0993b030e060c216534988be4d22c9dc3c125fa05640b0991327b2095c3cd8307278204d41c49957026609f4216c79b046210b4c9d59af8d8e59bacabc27b04695cee34e973a902b179440a59458bf617e48f9591380ee63fe9ec83c125fa095c1b658ef85b60b944d657efb35e2462284d3d907824bf412b879b060e4f0409a81752c3a53741c485092ec209f406681d4a47b0c2491e56b58d3a5ad27dccfb9096e478abe9d1f723da12c47e157cf8446263abd8d1df224618cc33f91f4adc716dc4f555cf8f26145c82a54df88ee684a9b5c6ff08da137a98bc6f900b2014c2369316a6c316e44f553418dde66da996c6fb0f22613a968c06f00e61632953c6f90d4612fc393525f88aa117c26a5061808a497a6fcc4550ac2155c01884308a1304d42f183c12f6209ec13e97d327ce14226f3c26b265930163c483b5272129ce6f38df9180a644c8308a730b9236ea539c3a5030216fc2e48a7314ea573a924c2db2cd541868308dfca0e31dfc9b5506195a62b4448f505580aa01642b84db9946e28d401a4c059bf2379c2df90551b720f0463a85bf15a6062c5688c0525a21dbc1aa988d31aa2dda82acdf9031617242e585b91ae648d469e4dfba80203026f3cde7078a37e6ca18c970b8e647465a4de78b7e379cca285bf1bae1e4c65a85c72682325a6f3c5bf1bae1d4428b9675196a171c64b4dd783165fbc3a9875d2f9d36e666c8ad315a220d26ccc5390a7a41326b2c48f0966546a66ac1412a392b2e1ed83d5234923ae194822891130164b7148078de60c141d6878f04464a7c47288eb2462201c44493af254e4a8a564c6b10d4a655a1bdcac9159667046eb837b19aa247c6fc85b91b3134a636d87c898e32284924437b86f66704c8e8dd686f73664ce28db91b3214446388dfb0f0e1ebc1bd8de70c061dc41819361127a34a46388dfb1b7267046eb92c30bba3592694cc711bf636e42e4858729421fd48fd4c719a5231c40b299c11bae11c42ef85a49a5367046eb85df1a5241846dc8c7102ca67046eb858729424154837c4ab0b8e139428191f0a0c331c40b299c11bae175c0b74c71b43e67046eb9a2318e24156c308d6498e331c4ce08dd7095668942814c71b382375c82a907120de35942e38db90a2e66e4638836506aa4182837d9c11bae48d46dc8587294241ba82ad9c11bae689c6b284770dfe48d426d94df31fe1d442f885f531de161c0dd9054b44f67046eb84e51a52689623892c531fe171c6dc5a23b382177c6eb58ffb382375cc7f8db90b0e528483a5a21875a4712d0fd9c102ee375ad0ec3b12af92026b3988092f25609628a982485af1bfc3fb87e8818701ac40788b9104a030c20e42cf85ae1a4c167574b86021dd41aa974ab3db1bb4cf65a1b872e09b41de9a198de2222aa5cc6db074609dca5c87c8b42f0d240e1834cb42b14542a45a138dfe137ad08c87b3035683e2298434b41b1ce43dd529f8f164a7ac33c7b530ce16a2d05c5110f0e1d12d04c7850fa9681e1189756b40b1e34ca55a0388f2032c26f59cb8166129ac34c7af0f7624cc49598693395))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc5904b7387362b7c1c68b2f19bd1c1e37087068b33080c2cc8ac3879237341aa8ebc8b331abc3ad859915860e1c6ed8e67044618343058de50eb63734a068b7306aa082473e4ac38c1a1844101823b1b9a2b0c7488e9906fe06c474b83d91cc52b0e101860d16ee088c56197168b33080c3068e6716ee088c56197171b9a16641aa8ea28b331d6c357838707160e24306860b044637946e6874f0eb21d2416282c3057e0b6c5b992431bee1ea41aa8e551c2e074c76398670b323752733c60d0c22080c11d8dcd06aa3a422ccc59925ad39863c686ed07725eba722ce451e01390e7218e6e9c8b3c543198e9c9c87398c3198e769c7701ccafc4e0f8a5614c471d4e058892113c77c4de98c1a1844af04dcd84060d926afd31f26d1349e6568c47333236825bbc9e3158e088c4de4b2f8d5e1d6cd114aad8c16183423094108cb3080c357875b0c22183c4dd8b93137a0eb45d492c107111806a4699352af9080e101869f0e921f0459786591a4e180423196d30106541a300c659165e349c5bb871f0406490c305860f2d921964356869f0e921f2424f95fd074a585455681911d024c7c3008e0d1dee3c3c249852b19f91806a7085f71c1e3be4247860119f92ab65568e709a4f3ab4353869f16ee1cac1018d2705b6357c78d8c090b022f6a6afc45f0b2205840af964c9a4f490c4c2898716925f242d58b60965f1964101924316ee1ab434f8a831a4e1c843928dcd16f62d242db85811abe2cba6e6ce8d0c1637341048dea9b9b182c1048d8f0b020d7c78d987b1d91357e78d95ab093d349e69082028c03183430083fb1a622cbc6938d2d8efe55da300c6010c1618346f28deb1b9a332c3bf87ad0a260c0ca6a937c955b1d3c3ad85f70bda39cc73a84632a0e020c12c858f0aa60d3246dc26525f91966101924311b62a0c5bb869f0e9219647408d210e4a1f240cb819f155a687c73395fd026a161a556c0410eb21d6c308860f263258740a9806f02c2044c01a95f9016657f45568e71091239b2690c69f0e921f02556c60b0c1a61bc69046598406490c46d865905e6236c3a7875b00e201e41308255343e0d24d0b99ca9507182c3088d2c91b7193c5bb86a70d3e1cac5418aad1abe18346fa8203248668ac3619a27345e2ddc356869f0e921f24be483a51bbe33743b9820904da16b4c3784f9094e35ac1fc983511b6186a6afca830ca61834101869f248668ac3a487c9074a2e844048c00955b1a7c101874915061f2430692433456182c308819d0432082473d8e6107ba17e473e987b1d152a0e30582030d3e37ac9218b6b0e921f241d28ccb06be2476b308bf88cb3080c9218b7706461a9c300860b0d3e1834308860f010201fc03a80cf042a19f45418eb10e5603c428080f509fa102cb158e8f155a37945b58deb1a42357c6f486570cb2078c36486eb08ce4a24b8a883f19961ebc1368367117624746d88125026a381472282871c853a3e305860f0102102c308924300fe0854b068e8f07ba5374aef4eb181021834305807f0c22080c92182150d5a1a7c07780f71d6257e4aea986f1dd618542448e869dd7382c2478ef69d63182c5fc8deb05b201d4b8a8ccb1d3f0d7cbb34a8381021834305807f0cfa2a0c07980f71cee0204306860b00fe19f4b4e962695070204306860b00fe19f4101924316ee1a9c34f872b1d5a14045418e65965e16dc5a44a838c16184403f80f1042a6702101c7f11506080c7944a83ac2a2a0a718c38d19bd381e07782a5269937a67038e65050e3982541ce9f15061fc47584b7d8efe5c6a541ce9f04062ddc5418b7d1cee1c8473c4b7d9dd60f6476487211d992a0e71883a115052a56231950695071d6c3a78b771c622df415299c506920eacd0f86ad0eb218346f48adf158626ec50293e5026a1ea43b7945d06061684541888f304a2a52718c3a92716687c5be8e310406182c3068f0b2c0a0bcca61808101de028c082867d2bd55816131928b2bd53c2e718874f0eb60dfcb8b834900ea62e274fc60d0c223a7c9828f0a9dd73b9c3908eea9e173a7cd0f874f0eb606dc1a44ea184b208d274fc7f116ee1d3c3ad8ea11d3e06dc1a64ea18e9e1d6c1a48e9f8d4e182c34f860d0e5a1ca423082590cf92df65bb962f2bf62df2747ce7b0c2a3a9a71fc49b081537b6306860f0aae10d2562c5b90b7633f2101c64f16ee2df475082030c1637ac3278ac50fe2581a562c60b040637ac5bb864f1d42687c6f6857302aa2b14747934b05e238fa747c6a70d3e117c3f887269c7f1d8c179835f34492b16306860b1bca1dfc3b18b7705de2daca1e866192620d8646f921684073a846f68b7706461d3c3ad860d0d7e1dacd1682d91d1e2b045628df50cbe1984b8c838b2cde24cc49a8867114238fc1778255345630041a4828f04d60eac14693a507c61854101879d06c20364406885b04523a6cad58e9e9c7f18347478df516ee193c7509a2f345a37b47189a1f1e161a9c34f87f10e4e38fcb0280f7029e5b92b8cc35f07363ae2785c60d345e1a9c356875b0c161a7c3088ddb04b6085478583912e322e82785c7f11dd537a6718874f0eb60bbc15292d51bd20d22747cea1345a687c6f687f116ee193c34f86a70e4e194c3069a2f0c16183cb8a813519ba37041c88eeb1bb63a3c30a8eff08b2102c92884f91e16) (q (ReplayFast.packedGroup 6 0x4b5a086c0af1d7e043460e47438c22183c0208742821b19ec77b8bf9177a043470f80af2c5e3a9c0258ebf028a00ec3058611250657ec10c8e9b1dfa0a04afa410d8cf63bdc5fc8bbd00aa02bc75f81450076182c3088c2f1d4e31d47418045021a396418a92832bf6086476b8e9b1dfa0a041558d2d1c1620645b94c75815e0c5c75f4c2f815e3afcb178c1c97f3035c0708e1f036a39b25dec43b089610fc6178ef896e7023406d80a68cf72dcc72c80af1d7e19ec0a2811500761d3c3ac875b0eaa182c30686110c1e1d2418b83151d063b5c022962f042e57ec9e1821925060aac75380871dfa0a0474d8e0b01b6013cb18881b101e555463a8ef52c1e4faa5b9c0af1d7e2dcc736831503223b5a5bbc1971c5d2dce0578ebf07b20f7476b8ea71bb6307233dc60b0c1a08f4128824d1dfa3a9c39184610cf50cde48d879e815f0cdc73680af0acf17e477c40af815e159c72481532c75159e0578567105e54fc296963d1df12c3612795549507022c053433795063a9c19b856710321ab43ac869f0e9206440c78ed71c16129c3e4828901b6029c0458e1f03922ab62d0936895070cdc30586111506382ca6981971c2d2a0e19b96131d060c6476b8a8301b206447364a83866e159c40c8a83014e022c70f81c91df64c640b0815d1df217cc7364a83815e0a0454143378ace206472c83371c162c345568ea6961b036c5869630955b2ab4736815d26312ab672c83371c1602bc2b388192c660a045868ea71507098407b82fd0e4a3bfa19bce5916e602bc54196131d062ddc19b824704963a9c5568efc96ef02bc306860f0876018c46d8efd18ea110c6fb8ef5107e10cc41384ab098e53a470f4b73809e31e46f48e9a95072ddc18c8e04866f584c74183191dae0cdc7038ea6866f39b40a18e590076037c40788251506387cb2a82c3058e3a6c77783371bd12a0e7368041015e04543ac875b0c22183c0298093006a044c0a981cf1df617ccb1d8ef8815f045401d87590eb618443078ded1d36013c7318a831d4e09040578e6d02860f547778b730586387c0298bbd17f201040498dd500692fe65de80af1bda3a6c5418ea70482013c5fc803b1c162c349b64bbd95063a9c6f68e9b0076013c7318241015e39b40a183d51dde2dcc16181c71c3d2dce77b8bbd17f2203c41282e907b60a045868ed71c161ab434f849f032e156c72c96551c3d02be5418ea70ace398c40c86ad0d3e02bc705818f1d02127c6af40af814a2c3477580ae961b182c3088281050e54047414a838ace398c40c8b731c3e3954705808b161a39b40538281150639f47414b0d96e6387c72a8e0b0116159c6f68e9b1cc6013c5fc8ef7103200ec0a18b0d1d065bac11f880f104a13940604e5584c203bc72a82a505e53956308860b1ca92dceb098e831cf6399c356869f054a2dca73dc5672c2639ec73688191c163a3c1408eeb29093a3e074934c9cf73a0c73d8e7d9cce382c2b38e631032064472c8eeb2d7539ee0ce8e6786323b5a731cef70c16184407180dd01c23a9c7058e6d033a3956a698e179dae0c647414ded84ae4b525fcc43b17f1159e41d85671bda37a26fbce490c1a183c21d8bf911b63bf42218ef5086a14cc4864bf98c1618345fc4dcd81a2532a5fcd6932c512ef6305860d0e021c0c33b8efc8acf0d9474d88570e9e1a9c30586110646373419c8bf90fd63bfc2b38efd048a2ef411281ed1d06097410a92430fe12ef6777874f0d4e1fac1db82028acf3bec777874f0d4e3bfc74d86ad0eb2182c306905f2d2658e477b845708c63a9c77a84d50ace3be41608539095e2ef25fcc3391dde0c8c42b8bf91bee07b4702d6131d0537deaaf81cf1c3d2fe612082451d4e2fe477e4dcd864620ec6e64ded867a0c8c6e6d6431c9134b60278245101531e6027804d1d360cf47244c75887638142218c2f9bda3bd260ec3171d052fe6305860d2c723bfa5bbc19d1dad2dce24f855a961b2a0c14080a693c337a411b8ebf07ba3a9a383c173258d19661da8b7e8b33183430882cd04763a6a101c2030b320ecc2cc83ab0cb1080e1018b93040627844f1859907561abc3ad82952e2e0e222cccdcd04061664beb8ecc8b33080c306859918de182c6338b730c9e2ddc1c58bf918f61afc9dd893311e62c3416c87210e0e31d2586c6af0d3e080c305859918ce2fe463d8b730c9e2ddc1c593bb12664dfcbd381ff161a0adc35687590172065c2d39253188d2c36101860b0b32319c5fc8c7b16e6193c5bb838b277624cc9bf948d16192fe65b992430b32080c586864f0c1a31bc3058c671a5a31e25bbc2030b3227844f1869f0e921f2463d8b2f16ed2dce101860d0b3231bc3058c6716e6194c63c4b77983a0e441e48ed296e7080c2cc860b18ce2dcc63d9243161a2ddc1048e8c96ef490c305861104312dce10185990c16319c35f876b16e60e2c9dd893326fe5e9c30b81ff16ee3734af54b7787f2080c356869f033e38442538493185d2dce101859913c2278c7738391165e307211bc60d0c22095411b4ac380861844307809b020e00d22ccc59916ee2b0c1d08b729587080c5614b779b9a182c308821916ee2fe473e4dd5839a044a5fccbf904122bea5bbc2032fad2dce5b98dcd06aa3ae25b9cdcd0c162dcc011806f2786046c7174b7396e6490c1cc838d130a) (ReplayFast.packedGroup 6 0x4e02725c3bd28b939260228047316d39161118c049c830e6c954495b8d9e1b444ad49f18b6627c271fc3011c3938ee4c08c9312d938e602280470daa18ba71bd3470fa5376e0268dda9c6b4af4ab74e2b88e2595a712c6cb0c55388e24691949c43172c9a04e1f8b961bbc3984e0b9c16129a70ec60326c5386e2bd87810f45385e24696ea9c2b0d7c1aa89d89c1711b42854e0786be3fb2702c5c72f99380e27491f29bef15d46f6c419252d37a64fa8c93140137564e68c9313b9358e3bf865526f9357e35f86c712d9357604580d10ace532a430c60325b221849ed4d458b92261268dd48d07264e4a649c7771a35225644a957c986700e40259616985f30bc8ea84b123a130be25b84b3239d2f0e0f6806300c2216c453822906ae19925e0c3eb08352b0e305860d15852cd638f850a966310fc944423788864a22057c0af2b5608da556d23f2c851fee78d824b1d151d56b7a880a8e8709949894237815e68a4afe823687773c6c7278f06846f02bc3a182372bf20eec0cc993c881f1c943fb43bb808e57e4207993c846f1d0c11b83bb015d1c1e193952e87771fec556860b136638ec023874f0d4e1ab43ac86af0eb61d543a487071c2a2cc40ce982f27d6028c70e8389026206e40978e250fd6137c2cb82030c3e172c1dd8c331a892cc670a8e211baa011c35386ad0eb21abc3ad8e1b070e06a461780b31c4613649638113036e06e470e8e2506e2165c2578c92955b1ab43ac96fc8ff768a45e04743815e68a4ad595ee8b33099493e440f8c22183c0298093006a102e3ac875b036a06bc0894237815e08dc20580af2bf2116430684ab250a1664556860f0c1601cc20780bd015e2f04023874f0eb21d6c3aa87490e0e06e49f5811301664b1a205c60d09564a1473784b1166108de057860b046e102c4d98e6e881702bcd14840a8e0f05c4383440b815e182c30796c9081602f435386ad0d5e1d6c305860d1abe136478387431baa12040c780b9033a3a0472d8edb070e2f0c3fd8d6317420e5c59a4bc39aba2ccc1cb8c948ff7113406b86510ff613d2205c60b13663c0211bc0af08162cc4d148237178306643a14237b18268a478a84430d5a104c35380bd09b2183471c8de91de637b40ae8bc101e608dc7228e9d059a2f0a11bc04724ca08dc22d8323067a3c3c726852d2a5d2f067798f150d4e182c34f860d0e563aa41638bc1178619445e24ded9de63b046f683d11d5137b67608df71c7137a671c86ad0d4e02f426c860d0c2237a49828e451bda3b046fbd62f062e3a1a6f6c60d146638e402388ff08b63c3c2968d3a9bd33c5402580bd1d5238d412795ab1e1e14b46ed81b71c99376e09d999c9053216c4144d518b2e1504a8e4b31b45239c2205c6ad0826138421f80d7009602bc34f8b3108161d0c0c781991c563754cb4943f2bf2011c30586110c1e01cc043845d08b600d410a8e5f1cba03e472981470a5a092c40847438d5a182c34f860f2ca1102e728874309c21ab4305869f0c1e1294205845b0bee39ca3a1c6ad0d4e02f427084d9008e1a7c3a481970f92354451f81710e85354635686a7017a138426c86110c1e376c0c285af1aa1376e35686a7017a1364305860d00e601c402b8a330cfa390a6a8c1971cd628bcb8b92ac96631ab420986a7017a138426c875902ca169c59885af0b7234da598c5f70eb21ab40b285a708261a9c05e84e109b2182c3088ddb1aa2355c9218b3104320824ad58e8a9bb717dc2f686ad08261a9c05e84e109b21a7c2d58dd5094a3504047869f0e921f24740819f1ce639d4716845b2d0a03f441288312a7e046472081392d153756305860f081d357e30589b298f30ca44e44c2f8c16183c22c8e3e955b3c4c2588f048b3312cc25b8f008acf549405340af815e159a162c74f0eb2041e02a80590ad902be2cc8533155a1834afb85531dea392c72482c500a6015c70f8e9b015e39b409e80d3185e3bf42218633048a253440081071072396463ac101024130be1628c1d80e201cca8340af815e38dc3568759031a169c33d49e1964e2cb2162c0af1c6e166455685531c920b1433d8e6d183a31d4c3d89e08cf71ab434f87490cf530762cc8aad0aa6392416280af1c6e056c356869f0e9230743e48c2e98eb1a7c2cc8aad0aa639243a48323183a1f2416280af1c6e056c3568c2fa6d258ec24f4c1d8b3214cc0578e37033606540cf8e6d1cb2382c09e80d902020234b6e811e97f354246ca85ab1ba516662c38567815e38dc77c8567263e06342fc8e6c8acf02bc71b86ad0d3e1d242b3867b1cd90b160578e3700865f22083caad015e38dc021874f0eb6041c162817303964b1c70f8eef00ae4f0474d85990656262a33dc1990336129c33d49e19d7e0ca44f08e9a933f1c944cf4bbd82b65a92561c71f0ced2ab677d80af1c6e1a7c3a48aad0f92066c5614aad8d5a1a7c5de84a70eb22ab25decefb015e38dc0cc8ac38bde39b233dc7c926d10b160298ac2857f18343079a0e821b056cb1d40af821a02bc75f824d04923a9cb178e82821b043470580af1d7e182c3088317062a3a0c76b82ab043104360868e49009a19ec77b80af1d7e051401d8e030d4e182c34f861101ba0c5c18a8e832c5e4a0cafd82191d4e3a6ca888efd2c521cac140924306521c0c9098c6105d231cc24282c5057e))) (q (ReplayFast.packedGroup 6 0x8cc4df86fb0f22509cc0c86810fda389c96e85e5086126fe1d2807900ee0db43898c930f7201ec33e89f10d9a1fb437b872905b238545218a551bd227f44df8ba10ca64ef252ace152ecd290e03d8c9300f219f44d389b11352194c8d04a3984de67b24f8c079074a01dc1b6807b0b22255470a99031332296c4f6d70d14a927a6183835093a31dcca41498d841243e2389c28f19262aac389898513a208244c649d1851e1c4c4c28c93155626ec1d288091409263614789bb0e26261416d938b008a0e6486d4713851e26344dd820300ea010402280790db60e9cc06981305b20bec389926b140a3a7c56c498d851e324c5558077008a01e456c836d06be222c873917704120e9c4c2496384464a7a4afcc2f1f5a3ebc2578faa89531b3437b872886fb1b0c430428f931a0a3c4b1828f131a01d403c837d05f6257c2548045259a641c4bb428f931a01d403c837d05f6257c64984a9051e0114bd589d11bd24b34c83896c93a312a4b86898d80f20df403d895f19261a04254837b15460edc4c68ab713a26394ce1878714f2523c2e58a3893a3257c6498aa300ea01e41be82fb0952011449f886713a227f4966979312f92746254893b133b48c4b39498d8d6e0edc378931b257a4b824b1c77d06fa12a4021804113f20ef4181895931a20e2c49d9231267e05940d4495f851e0df456684a905c6257c4b1828f15aa01dc03c836d06be44ea4b1c37d00ea01e417d495f86fa1f2c3f7495b891e453a49bc043008a0c4c18a8fda9117010c02290e706323fc21bec88b05024e2c25482db076e09ac378828f0f5601141cc9907126e1e1456a87b119261b345518ab70d862024104860d0dea21844fe90db21ba11941be86b2926f12a44459907051e639449f88672f262b546498aa2911712a4378828f1116256c366896312be6034b1a82d904d209dc4fe8de9126e1df43278653076e0d7cc728ba1127e24f443788df05a20874bfe89ed2fb627a24afc4a912fa1df4c72893d11be485c2c0895e92c712a44b1897d06061df4d0049639116603416c84a9077a222c147895b19261bc41819767071a59cc70a835f2a162244999877b0f0e1e14437894314f22adca6d92a30fa608749c3993b0e425d3451c84b32361256e4c08ad5301a1b4416c963504ee3a7c500488b851e222c4c08ad50da20e2c254828f008201143be895b140209dc15b83b731ca0b641af934692b71df41c584a912b30c0ca85488b874e222a4aac07900ee0db4021804713fa381c4f4493789520a3c4fe8de90efa1d941af97ef0f41222e4be84a9076e0e2c3be98e5127648c448983a512b112a614789b7095226b4366888b126e0e644a84937871658d413b838d1319222e445899900ee01e403d89b106da16441af858122e5222e14789b7074a266472789b089532664380828f136e324c4d3807500860114023807905f612a44a8820905ca437c2988fd6895301d403c870105f60a3c4db83a730190a3e4ad89d1051e1b8c44584a891bb011402395cc911701040239857094112a614784a9148624ea254c28f0e02256c4458e490f9612a44b18d45182912a644599130951222e4ad89d1051e1ae444588dd126e39444ac493791ba256c14786b9145227a449b847113e124de147895b13a224dc1c599fd126623cc35c88dd0dba010402384a309c2621249bc6dd00820114023978291bb222c254895b13a20a3c35c86e3008a011c4cc898d12a21b7446e89a71c7218ac4d8864f0efa5c141ca92a912620eac46f895491bb26644ad89d1051e23744d8488b851e1ae43718937131a0e5c13693a911152556911922d133924de4ad89d1051e1ae43718045008e24dc16e922f2f0224cc4fa88f30daa5eb431544a992b6274414784a912aa395449b82dd1cb226fa72ac9550952256c4e8898d2f1626224aac95b008e25544cc89510b665e944d1495589520a3c35c8955145226fa4aace5b051d12a64ad89d1051e1c047248e550952255472dc2e31cb127463b0876d0ed638e452444a9851e395416e826b12b61ae43718041008e39641db943d073a5c4cc6192e3126613843bd89d10952608a72cc95b051e1ae43718041008e4ba449f88f32f961c2272ac28f0e02256c72486e3133226244a8876d0f120ed4c614e4980ea010402280790dba09dc17d82b69487200c4384a29872228361de8e5892b716e42dd8a0c890f1e1c72a428f9486256c36285b9008a011c514876f051e1b2c3158e4914b626644af862f0c9e293c1cf922f0efa1bc495483ab077e607c4e2428f8b72266451485b912be16e43b78a49073a09ac378895b0f564eec96b893326fe0a3c243922a9ca30e549df4a2992b61b145148e510ede53bc1cd876f1ca21bc4514895b0d8a4aa43be8e4d13f939462dc899894530ec436883b727022632398c7870b921cc24adc5b91452290c506895f12b60edc4cc495b92b601140238e510d7e1dbc524862b1c92296c3278a4f0efa4b8449e88df06be1e82728c041008a1dbc72d8e511276200c3dd838b302652fa72dc77d14b539661379a18945316e452189990de20e7c16d966b1451290e2dc8a5494531dbc0208047245e24ac9078999141a271449b982713d228a4c8992c3148539562e487cc9ca71b2c7244e518082011cc6892b313221bbcc1389949c9f1a5c4c64e4d8da2) (q (ReplayFast.packedGroup 6 0x193c46e8007051e0064004801b003a007c6dc8a9f0de663bc430846b314a2a2a006c07500f2001c17d80430e2601dc0068a1b008225dcc77836d006d0036316807500f2001c17d871300ee0b8c35a836d001a2b52020c07500f2001c17d800900820114023807b0dba0adc358850b09451ad678e88708c5b001c0048713136e26b44ca86b92ee221c22dec4b123dd141e7cc914b059a440a197cfc5239a0b3489640438012010c4ca8007146a1b9c3898a3d0d8a21c4171893311e613b43844043865e001c4d686e50e2626dc3b784e700865c4c4a84043800e0cbc4d684e70dca1c4c4db86c508ce01d403d80090902141c147801d008a01e42de85bf008618b449988bf11e612e438284130c9e1c5cc4e8235135218cc86a4043808e011487780431ff60c5c35a91808b7b001c19789ad09ce01d403d80090902141c03b8043008a011c03c85bd21de3fec18b836d230116f614785bd07ca001c19789ad09ce1b9438989b70d8a01d403d80090902141c00e80790c5a24cc47987050c9e59c4c0c462d8d8a1dbc3dd84930c591c5e02280470c9e1854c2545bd800e0cbc4d684e700ea01ec00484810a0e00640668041003e011c219895f0e2e16f425b84931ecd16f6003832f135a139c03a85bc8e2f01042498f628b7b01ec00484810a0e006406685bc865f0cbc00387130b762b32197c07500f6001c00484810a0e0a3c00c80cd003a011403c84e70e2e3a147448f83059643acb3890d505f60b0c87042cb8d760b1c165832f325e240238bc0070e2e01d4021807905f60b8c7f24717800e01d403c83170d6a0bec17191328d6b01dc03c836c8c5b010c02080451e5e0c647a145bd8082011c7d684931e550026004828f851e18b4512871315be16f4532462d851e26ec3898adf000e2b44438892b249a59cc502893311e65c44327886700ee01d403c807b11ba39249a597931309002635a80090e2618b417189b68c5b251c2f387170d6a1bfc35c862d1362276444589fc8c5b1dbc3d48007008a011c03c807b25de0f14c538dd70e8e1dec3c88a79151e19fc55b89b113b2145431686050602088c4878aa311ca234a445c3b92efd1c5e3b486b500121c4c00e807905c60d7c4db88711262237cc2089a9128e08cc4c4999730311ad600482d9000e0104022871731de25dc159888b000e1c4c56689ad00820114bbf86b50d8a0adc5648a1a92933e7416191088e2f001c4d683b30e2d222e1d089f88013001c389807700ea01e417d8009136e2b344a3836313ba0d541d99131078a5dac5004717928e275230bc31720f9002603a8079000e0bec389807706da002401bc00d06f5002603c807706da01d400382fb0e2600244d8800d86be0032004c8711256493403c807706da01d400382fb0e2659cc004800d8fee44ea004c6ff000e1c4c1af8e1513fa1fdca4b400780ee01e41b68007051e2b641af828f0e26010c0238a650fe246142988ff0800f01e403b836d137e001c2dc8a5a800f0e6c3b7807900f60d7c38b86130d7e4eec4998931126a4dfc43d88df1142222c327867d0f425234bd386170f4e1cfc3c08207088e0c7c29789490e3e001c1f083ab07ca17942ef85af14d1001e01b8007008217f47aa400781b200340038009014e52acbbd4949a77624d44508041006e3d64a20933707560f8460f800d206601444a485632319222e1af871707364eec49888df281e24ac926835f13da26a4445967312e661fc5d04717808a011c38b8e250e2e0d7c1cd86f700ee007400f807900f627b411a8a9b0efe266421a858f14da15ec88791989333269cc53981513ea27341d7994a8e2f0d7c38b85b9138a266238bc041008e1b3c36587170e3228548c28e231eb127162dc8a491ca6193c00e8045008e01e403d82350cfa18bc52787470e9a4ef4c4d89c4937f01e403b836d0e2600740228047136e26fc55386cb1ca618ac3178235157a193c3a3874d277a626c6ea49f185b25d9a4dfc71315aa0d7c3b4807900ee0db44db89bf140259cc44788df0dee1c4ca078abd13da193cbbe936713ba605453f49ed8f221bdc00e801f00f201ec9c386450466605452a49bf8e2626dc4458e4d130124de18196732c22660a445c04505020b6c104938b21b11f962bd919a8e2701e43f2807706da1c4c0218045276a24dc44549a3a2863d4414590e292ab1b343e347138fca1c4c64987b900ee01d4020804500f201ec3f6868105f60db4159895512fa38ec4a8897706be0b8c32d913892ab324c38987ed0fca011403a807905f663bc4aa96f9154525563f280790e261fb403a82fb31de01dc1b697f08fcb255400e807913e208d44df87130fca268c3e0869d3029268e389807900ee0db43a6942e8fcb1c4c3ca807900ee0db400d87e50f821d341a6956306911f9638987950d3a0f1c3f2495593e226fc4aa871300f201dc1b6801d046a1e541e398b50bbe0d2435497a092ab01dc03d8591074a25543d787bf0e261fb400e807913e208d44df879506da324c03a8041008e290c28584a1078e0d241a382ff026a268c13783af13da63245518ab714f22a3c44787733049290e3898947137d27c64df87131926007c03d89f10fda50b45218a55928e10c2521c7130df660524f6c52713d927c638989bf078e4cda4d1c9a30b5a26424dfc7131926007400f807900f6) (ReplayFast.packedGroup 6 0x4a46de85930b2a4d446de86bd05020b8c3cc88610c8e0d1c32783c12fca32ea430c6413326161c3fb93ef1b8116561cc86bd04d60b8c37387ad0b2a2182117cdbd05c61e64041822f0c8e098c2c787f52c12459a097c94d025e27c227ec4fd2c0529fe092923f2d61026604c80ba94ab08bc33898ce949b09e4058817327951c661f1938312251c3e4a686fd0e1e65dc68585b71af11c3ec3286fd2eae0874327894d1b7a27c423684fb09be135405e84e10e321c3c13787b719751c3e270864f0e1e09a438c49f1929a16b4685497188c2143238cc2e30dce0b4c95d870a8e1f138410186b30e1e1b6436a87190dba370c6d88dbd16aa1dac3739712929b1e6437e984f129921b62e285c10b7e30043cc886d0dfa613c5f4894db27610bc09a823134062b642b8486d8b8617145e5463f8c7e3d4a167c773041229545278a0507aa63b443b412f88da13e45f493c7019602f437c84d509f61b3c5428203085610943cc8309129a2d549358cbb059e370c3d8972104ea00d4097886d0c8219c41a8834d01120d4c0b0833b13e21cb2436c7b12e4213e423686cf0df21caca6682a3052e5bcc2069826859f0ebc1c88971043a190439582d9059e26a443649718f721e6454293870fe219a4338872d1b62022416c93a5025259024a6c94d1b8616bcc518daa929b0a049e380cb0f322fa410187b12e42634c65d827f075e08c49c38dc10cd25e5c6d8487da1f643c431990d68c370ebcc0e432182125f5218dc3bf14fd0a461488ac1129a38545438df11576247c5d08a4d0d2e2ad2148c3211be22aec70a8a870522253c54c894d123e2e8401e803f00760c0c1c6831b10fa4dfc915861b12e21adcbb28ab08523253470a8a871be22aec48f8ba1007a00fc01d838b074e25c4181826d05222b04190831b10fa4dfc433922b13da2a64c808ab086430d7c55a429184da0c0c01c803d007668741d88891111e219c43d829106421cccbac4e158b56293230dc03d007e1dcc30d4df18b7229326f4c10102d117363c584190dd617342358515257212e2003c00726912cbe0038b2e9baf001cbe44dd5800e5d82444c0071111357e003923c9a8b001ccd9491f800e247a68dc00728fd20d600388348613001c1844185800e061265fc0072b61324e0039356985f001c99c4c1f800e4d120bdc00702f5305600394549783001c92a459f800e167a598c00725c92b7e003924a95b3001c9f34ad5800e4f82051c00701452b46003935a91ff001c47f4acd800e482a564c00724192af600392d2956f001c9674aab800e4b1a553c00724052a8e0039264806b001c01a4089800e02224adcaa30926256a551cf4b09123d2254fcbaf05b62c9253fc22314fd2a6e7ad828721d12776c1c89dd12312a3e3d99910861b001c3ab830f061a09dca3f4a8b82ea0f14caf4a7fa53e4a94c594a79800e117c99a4a6d827e047a534c08709365a0c108841094cb12048374a5b8dea4b6a4dbc051136d29561c78df08a6b1e0c29a4a4f87264eda524c76f32ad290e35499fa89f711b427d4a3d877268124eac76513a928d621e8bc094630e74cd7401b88aa006a254c7ed0951289606996548bb70f146eb430b8bb6537a099c30b0265175e2eb95ce94431da4aba48818efe220250dc6d531752856354995c941357e48424a058606660a500c581330927f6351991893f31eb4c2849f58d965d6a30cc7690c3127b635e959893bb1da4ac449d98efa54124eac77d2f35000e0a08002939b00fcb4a49c5848a43024dfc00708c6098c9ad43f187e25b224ddc64127d926de0708b30936303c48c1966505fa025cae949ad827603ec2a0895f2c3d26a64019231060655ac3458372934f1e1ccb3499f8f2e613a4ccc9990b5e16ac5314999948e16e4549499580de016402a80730e8e1d2ccaa49918d3a1a8c26c4989a07e12c482149858bee43124c0ca970b56299a4bed9a3273a098c27c86cf0df211b4c50849f01de0fe405792b705e525de33893aa92e70a245b9496d800e32fa3aac0390ea9257e41388b50182004420d495187d610f4200462184ba1d7ca9e86210d025a4c37a9a0691cf00e406e880c91cb00e4068880091bb056cb5f48d382b64a52445c79b026a15b2438c41929f918d631a88e7097120561a3948706951c5e37284e90caa358cacd870a8e27242c2c184a1056e188cb9b46b58ec61db46c0462d88be267a251c0d92d750ae635b87810af65d42147c6e511e622fc2739948842f237c442878306ae60e4196864f300d01ee6c7880917b501e63b9839304da346c9cb83d10c0101de1c7957d06be532203ac30106ae2742023c047216e0f44853404787ba3aea022c5810aea32da021c1410241010636d803785660ae40f98216803f066c0ca81d4801f0b34aaf800f018d0076003805526f1006e2ab8561006210d200cc02d08e665a4af484a6801b4ebc995921a80131fdcc5640078e26007400f807900f6001c004828f008600343278019136e2b3451088dd00822a9c4c0865110122af4500989d303210c440a82328033001c02180090032264450d8a0910e21ae449988f3337d0066006864f000e2374020801912ee25b432d897c8033003432788dd000e00644d689a70cb626c200cc7a90082003432788dd1abe0e7c00c86e70ede0024b89978109d228c200cc26b001a)))) (q (q (ReplayFast.packedGroup 6 0xc46c0c925b03f20cfc188503988be382a573cf2f05c60b942d68ae69c930b941718af315ee2b943bf8e48a05b11549fa44d988da136280fd01f22f640e4194911ca03f43548168325203d4356193832b221943062f39624a14b1e5440a411382262aaa842c60f273d41f64a396249bb7376c77e4ec9a0fa45c41ed91329bb749bc8528ec91bb53f4e33f867704be624a76bd0911dae427a23ac6ff09b6135c23a84349f5f12dc8c34f9981be3e6277ecfaf1f9d00467cc80e31df9002e0058fd3007e203c40d84932d3e0044a114fd390364c727d7cfcd0e063f4a764c4e11d921c0c7d7507d87b20f7489e4403807a18542248402a02705f401a4ddba4de376c809506f80ae09540444f35ad6253a479a4b198a76531a279cb1909e510ae215976e9f071c047c1505f81165a1a81fc44508012dae0298b6aa02f5a8405d501180ae0222800d09922860f6489d4fff9ffe47e422191e29fff113421f91ee9ff73e6ca8d8f509fb744cc1e991449f5f424484b9011089a376a7d6cea910493eae2fd85ef22b9039602980e501113e66a7994c51f253e0e74d865b19c93d8e2fc980a9dcf1164773470d9372277cb818ae08e171c34341870a9eab0ecc1d78c189e9344ec84c83d322993d1684c8f438bf64582797c2e505c62bba773c0f11dcd382e705850c9e574eec3b5937a9e3b06dc2b84f0f85ca0b8c57b4f0585ca3c12785c9f11e0b0b8c5734b399656139c59c4f0185b24f8c1ed83d7214d3bfe8ca83dd21913bf606a8f7a9df719fc99680889df30b9438b4ef789365a2277ac05908a20222779c65b0ca22dba091c0fb02453bbe2fc90069d770b1c75d4eeb85ca0b8c4a94ee7ad425bc211bc051046d3b6e07583969daf0f5c8554ed38bde4002766c0f10a193b267e98ddb202d3b1e0aa858e9d8300fca11448d811a0fac2464ebf8fbe1fc275ec4b12dc220ac51a4ebb8512357275cceb91d76093c12091129d773ae487e824522713ae61218251049a440a758d5450175254693d89509d530944c2e4ea7a8e600d2751c7770da6576c9fe4e9da26e4644381919c91fb316c1bd88fd17e13a6e1bd84ed09d233a274cc7970ad92c161ab8223160926b621f84af13593a5e1668d5c9ce712dc7394e919d22123c2448f609d23475c2498f689d1f3e6c25891589d135f4c25984af1f652a6e7b884b11ffd268e4d18f4515352ba62f28ae89d0f1ebc13786e7292262121cbc4590a190dce1cb826d0d8e68341b94e8585ca2baa510c57b14413a0e0ae80f512d939f62d696ea9cf71b1cd0d400780a6001a739c0d1135939c60f982129cdb12c4b70882b0839399e07884592d812cd62308b3487e3188c9ac83f10ebd207e45c881e9cc707c431e805708ba188c93c82a3156e5a624d3c303071a1dbc4d34719875e0e3438c4e5d805e00a413f4b6796ce1aca72dc6050f1615d42888e598832243c46592969ca33dec84182c32121393e8798317232135666ac85c50b922d2a6accb610b822d526a7ccbb0b82331a5b5c0e901112da602a8057068d2d9e0fd827f00520c424b7d2df03ee639a12cc05704b202220fac96f2fc210240fa4b658d461a74029805909bd13ce27991f691c32744470922a96c70a2c30a871696af526427684e918f92cfe82e90730e0641ea03dcb4900f632b2599d0bd1e825acc7c04b198bea17cc8f94b058f120cb20fac1f50c5d2bc66a78d5892df00c4019831090c326944e58a3d15111f5637787d5316621843c48c4c8e2f3964578896f0e2e2dac5b38697167d25be58c896f123d1c5e38b8af19c9e2da238bc717163225bc728891f16ad1c5e72c8b67167e082c58298b5128e2bc437d86f716662d8c5b282e30e2d39667288b569cab144cba54e5386060e341b94e518b562cfa41ac5dd1069393e2dc8b3e9c9b087496f4e49a42e512ca544079860601e20c1c30f03060e0a71dc6bb09da1c3271cc6e304da0b941d8838f0f9e1c3ca878901300938963ba8e238606682a70ac08528ad37c64c8872c9b7b076c0ef81e7026d36c6c278ab89ac30c0c70e4d3b8b9217146d44bfd8ee61dd46c54bc78b4e042c08d4bb3811a05a2159c26104ba0aca560c6cd0dee1fb43934abb81a258c255ac03901b64a22009c04d002611049ff4ab1876a4844ce947cd8efa17143e64a99870e52ec3ad830f1a3526a61ca89a8891b5af42468bc6950f04040b549f185ca0b6c5d9494184a2677246bc03b0286037c40040c589660312449c453098e5c8a436c54f0bd1061e2e28941294a224c3e986f110da1f4c37887d10f0e235c4f88ba50de22e3c0c38be493e30e3493f486d8b8a52945fe88618dd26822387c26d0dc60b94c8797b88acf0ebc2b345958e7267f22b3c39130d104be2df812f0ace1becc1045678b7e04bc2e189470b26608457486f71ac2149c69d412f825e1714cf3412f825e1714117c5c30b56350a0b3c7b10dea1b34359412f8b8a17042df812f13e104e6b58808b0acd04be43685bf0b8a080c4a685c1025e36f4373870f085610943cc86fd309e0c8c93b84fb05c608bc04482fb027204a4430859516aa1b749358cbb075e059c3f987b124d209e4184834d043a4a8c9c7967282cf2d5436e84810dfa613c75a902724d2049413a8279107600d440c817120ba059c05680b91ea121860b0815d0fea55622cac5c10b8a) (q (ReplayFast.packedGroup 6 0x10be21485e3015610bc2558701283e60acb4e90cf0d023c8c7c78e911f591a06a0f845f0a1a4f7c36c87470e96382c4d98570885310bc0c8870131fe02ac7918e910852433c77f8b32885f064421780ab0d0110be0c880ab0e0263fc9b484810942116c2c8806f085210bc74483ed02e626ca214c54f039610a2340c5e3095610be217848126d110be8678fad1ebd10a602383efa2c23a3c7fd437f83960aa219fd14d204e0c9c89d431183860aa60238f48815702ac04d81c70e7a1e4ca3281f5ad3a0332055c1910155077626b81f5274502ae0ca87010156030e3c987f481571c040ee8e9b1412070c1bf81cb075605942b980ab09ae1154214842f032e1a847f787f71fa60e9c06141f58d5a1a9c26d40ab83ba1c043fb87bf0fea1f74c3e8a0929ee070c1bf81cb075605942998171032e0e9c05582a908c65b4c71480830d0219fc0fa8efd151e18bcb9582531e490aa61d582a908aa152c842831108650aa62b98571313a14647f780c3867e376a055c7010fee5a742b984811f12129422d83ef2fd2030c31180ab05523f3a055c5fb0bda02ac78942a99da617bc72740c3add2664c7a992851d720aa438180c2855339242fd82a88e07414c3818f1283bb28249bb81dd1ca23f362f184d683bb15442ac81dc9d371ef43fb4e5194121c040cb81750fea17943f585831d363942504c45f0e023f342f185912d3a1fd43fb80831c2a1ef43df936b0852152ca8f8a091fa3065c7054a098dfe1ecc50495f92dd22a3c14c94389f9b1c04c7f4f7d85ca0b8c79785ab15d53cf636e90e1094d02ae79e8f7d1fa24054486883b107e206441380ab05ba37327bcd1dd22de454a543c08f150d00468288f791f9a421c848908f009600ec0a284b1002144062d585b917e51a86c0185830d424402867d55122d51c1e89d8fe9229a1c1c81350978bf639427d6d5e307ba546c7ac4f7fa0ba3fa48ac966922a53d9ebb180b926d13d7e7c0951b1e8100460088f792122425c7d694e89dff17ec77f4f3f9a76378279dd1f72aa645aa74ece9d1ece3d7c1e88fe69e47507c22d914f3131256e154895b0bda3f9a789cf1321291c0e3818f7f1aca3cfa789d0911e7635947bc4b3985ca2ce2755c3b707622e5268ccf131d561c0c7914ab79a322ada7b3d1c1239245227afd0cf1ebe12247b350cf891e124c8ea505784a650e41a45053a19e425438190c4a0a3414482b870320a545568d7919107b2431282dc2e305ca2bb27f3d157226e416c7f39151028a59a2691d5690e11347635b86bd0e2d2ade6918d1c83fb129c35881fd156d44267c785fb22113ee607a93d89d133a247dc97d29f33035c0718f9a841f1b540b9846f33f105ce0ba83a902e205cc1078f9900693bce77987168553457c154844322a946068c09120a3a31ae495f99fc9667432459990d0a39f050c09e8fc8a39b050c0a48ff0a00b3a448ca900523c6475c0a2947ca3274e3ca6d4fe188be12827ebcfd71fc139c673886b2a30f034c06c8f2ca3030ca4820517b8b7616b45f943f587ea14822dec5bd23f145be38191d6a29f128436c941f094a11bc2065145816a044c881c6dd053a1aca812d14522d93f7e38091031e893f5e8128fdf06263f5a89cd1390349452e09e814920654516882863322b102de05b81e9034d44e60d180b907513e6636e8275056d00467cc8010a25b0cac194917ea23b0a84c21511984864462889c3552ecd40062d68b5e9e033c04800500b9fd2402c3819004a21f3fa42989152a21b67948b64f0b9e5e16b478551099dfe45827c7d25d21313d1e7a3951b1f1d441e38087f6a2072dd42d78f2ea2031284485846d08b628241f684d4a1eb075c02980cb02261d7cb9686b2812b025405d50d9ab5642226edc0111bb542ee06681d6a1730b94ab05023a262408c1949100a1131a7c356849e9d4f0f4484447598d3e1ab425341838702060c75341138eb61d64089508d84ea2a9a81cc105322940967f08319062a436277ec3e50df61e44b6184090c9a00ccb384ddb9dfa376c29890bb211a1c0c85c4fe58fba1bfcc634f9382c25f449e44f89a0721282153c2a727593d2e1318b6a9daf05847c44ec988da5e8a739cec91dad0aa68ae8fe51f263d2c8aa8e7320490a5e14b82a90d65436e34e992c866f1da448783369a33196c32a8d18a18f115421b42ad85320ab261bd0c70bda433a3d3c355186d1e9636e84a48e671e9439987a69bcb180c3028de4a05325248984fe1a1b644bc18b8fe0855f40a48b7832b220d0a6e157829aa1c31a8cc2650bf871a0b8c5724e9b8e023a6c5ab970d2bb1400e8709002a14b0f1c85250838e022d5caec8fdb85c61c627c4d61d0b1d3e0e0aa961d06ca04d42c74f7b8b5e16ec68945079f06576486a85069ca356ec7ed83dd07aa45ea061cf891dfa431c728909f217e3dec8818011210600ec0a284430c66030a0fcc34103f208ea801d19321ea0c5c80142a583460a940d250e19f06438483fcef905ca0b8c32d8af69f9f41fc7e746179f9a185c8435103a18a3dec25b90bea1c33f94899831721c141fe84f831720fd43ee3b799fc9f130144027804b1f1143ce12e836ca1df4ff42318fd2841f05d40b883a9041e00d2875d4dd0a15437eaa497249d7308f411c8eb88017124c00550d78bf617bc8fa50d585c6576219fce491f55) (ReplayFast.packedGroup 6 0x3cfc2f4897d26d13cfe86885f923f534ee69d8f3f1b853d7e1b98f5f198a16ac6554f678bd617bc8564f5f871a3cea7a9d0ad0bee42aa7a4d0af0bf246ca79fc5c11e7d3d162f585ef21993cee3f88f2a86e716bc2dc8ca10b7216bc6c285b90b5e35b41c885c906e53cae8da888d8bf242c21b9c3b12602223449d81652462200c0d3837326d202e4ab04f2381d6661a74bc7111d2d3c7636892e69e27040c1058d9c8fd7179478e87ea9dff605409a86fb21493bf61db921131c915563cb99ea83bb15540ee44a5894a1c443594e0d815e124c2448e0c9df33be46c085ad19f13be62d585b71a253b4e05783f901721d6275cd45b2fce5202758c77d07620c0cc6b92169d3b55f491994a49d37058498c4e978e361aca736c0f11d613946820904f0c664082727d1ed23fe18cc8954e49a2f62ec42d78bb68ce3118c22f872a8c8b1bd433886449c73116c7f04e298efe485a705d3332e15376e029805909ad371637b98a685e301c403682f285df0bbc17880889a330f14c414d0f817a0784c3e4ce5ace62f6a66ccd0f07f6371261bd8e5173930be36798d896530ebc1984ab186aa2ac24f8c9f116511cee35f87168d931bbc364826d2afa522c999873b25912d9e2d58b5a96732ce42524b3fadd654946e6401180221c04894954b0b212ce6237983096672ccc86485ef23ed2cce2f685fb21a12a3e9e982c1058e3e32504c43f1cd9257e2f2944092b70fac21e841e91f324344af883e91cb206425147dd8202582a3adc46d19a51d5e3ab8b66861b3484186475582aa58ea184c30906950c366eb936881671d6c186401981660062389c6bf1e5513f637c84fc818b035c06247078d7638e2381c6b92b791a8602588e48d0308fca934635876e4c521bbc39106ed18be04e9270824704ec09141678c1a059a313c23f2e81185e37c99768bb7177c2ed45518c625ec22a5c6e73045141e3bb945e82f71b5c0bd44cd8dae1c4a24bc6eb0c6910be06c875487df0ecc47c43218d6230ba107c5b915d5026e74b914c802361ec0084047a2022f642d78bce8023026c0cf809b033a00441908047041e10bc04d420f841e0044190809b008e6424380845f2bce3b34a5384c70b22057c1f7420f81360674023809b00220c84380820f085f64247b3842e841f117ca53859102be083a217d9091fbd0fbe24080b9217242648e68f7e8643026c0ce8011283e026c380832107de1b643e087470e9610bc380982b221110be22f94a7098e16442f1988086430044a0f8047041e1c04c1598ff2211083e2f1870303ad0046883809b033e083c19087bd0f7e1ec404d819d008e1cf43c9801107de589486c846d19a656fc37f91030aae152c87a40118e7a083c023809b033a0c843de87012fd604ac2ab96d30b22627422d90ef085e0e9c83f8fab002110be86b8c36841f1c0410743ef874e156a190c09b033a117ccb0809b033e1c0422f94a70bc6011cc8481d701261c0422f94a7098e13340298ecd0902125caf387bd0f7e1ec42b99145022659ec1d2827f03e607ec31787f520fa2a3c28783211e5e3be478782e30b56180c3b98b99313e2e0a190cfe70bde185a04dc627008e642404d93688187056cb69409b8136066c21780c31e46507c313809b02b60c843cb85512da63cec7488ab70a0d0c8604d83ef2faa042c014928b02b65a742c884550ae2178c06640c38136066c3de809b02b65b4c1f7842f0e02030c1908cd90d0217bc68c468183a6425a190c7b106410fbe04d819b0d0210bc04d80472516075c2a7815b2da63e3c77f83ee8d03026c0cd809b2516011c38097eb0fe9189e217809b02b64a5425045078bde434a217c10d013510a60fb81f304cd0fbe1f79161091e3d420b9c5e5260502ae3c998908137011cc84809b02e602ac2f186a10852068c0af81bb036a164422d93692ec62b9c8878706885305cc05585e3008e135cc7a81a2815705cc0239909085202ac0b9809b008e1c04a0f8f2330562cfc80580fd0346079c0dd81bd0b22115474e85ed200902ae0b98047321202ac214d3690942068c0fcc45b057902ae0b9809b008e1c04a0f8f230346057cc158591167e402c22a80fd20161284a0f97631d223de41f790050a622ce467286191645026e380809b015617843fa40ab815605cc04d85e302be06ecb1084d682e702ac051c15f2c75026e055815f2da61c0474d81e1008e3ee404d81bd0376039c39e87930fd6033434e8583005a00ac7f786270fee5b4c92083a70432420c801409b81561c047dc94f702be3a6c023990902e610a402a81b9026a15642a6813101461d7c3fa83e50fd607e42c193692da649041d3809b0a0e5a8c801442982e61c0402381df041f17943fa41738e021fdc02380ab02be5b4c3808fb9037e06dcc84859108aa116c1d384a115ce256a064c0f50a1502ae02381a281374ff4958845b28d650e2023c19702ee10a40d780ab0382072404d80c902e6011a0fac747317d05ce380868103e9011e9b48429013605d41d480530e023b24023982b080a05ca023c429035e02ac0e3809b00a6072435084c702ea0ea4764845f0b22020c107948f2fd200cc11a8bf9008e40920facf232ec612845738f44813710a404d81f4885305dc0cb969d0852178c217815f0b2201cc0438d44885f10a421787038bc604ac2ab99b10b21))) (q (ReplayFast.packedGroup 6 0x4a7a382c8d90e0942d61aa892ea167062c49650afa36a40dc29d91b6851f1aec14750978a22425a24bc419092d42b69dd87bb0d8e1c5a855c42530c942a61ac8a3ca13b1a8c24f502d82b640b284bc7750e811aa63b7933c86eb0ec41ba87d28d4f222426b42bf8d4e0afc26f46a38d461aa43935095a54e65e2848cd350b02352a184cb69061138562f58e14a11f0344b67508da19a42168e383d32335420e8c380d11f01420604780d71dc22a1c27296768b4f0a9c179459f8b3e169a83fd07f0b02671a83fd9811b3d41f669f857b1a693fd604380831fe9414e58e857b1629414680a85b70b7635dc2bd99c8a02b3a9c80a407d810a01f4285504f995215ec64f501599de16046834f1f98fe16ec65544f3a02a13cc78f501589e64332339c6750ce60222802c4592885400e22c97dea00302340478f2c9feb2a8cb484ff3a86649dcb2b4fef9f56298c7d585b714453f9e27c86f92d5e57ca7efc5f723853ef622e82589f5716e42dd8a0e9ef364148c490b507ba451a7b1cfdf0fe53d4e0108025017209fcaa24f1fa1a217c48644ea78af615d467c43cd879a42a4753909a95972b2c8a183cf22993b860688e79950e570ca744e758f6a11dc8468f1c9ce70c9c5364e6b9fea14ac2968ff29c4714c48034d4f929e010230fc61f1a9d38568b185f921292c9e593900113c134ee7b18d3b2121358623884770a0534ee2fb9092936326c42fb85f9216530de1618fbc958b2b14bf18da2979b314c2ba8c44965f2cbc2c0857517c92cbe5eb857b17990c6e6a0831b17b11cee363873a936346fc2fd90b48e3715ec6b8431b9aee311418d8d94868f49c41a346c98efa55b43d0469d8eca1e821b9ced326d109c61388b2f04e21d2434f87c90e361b2461b83870d3a02bc1fc837313623d9c69d908933521c942f497f907b639d261bc2711da626c613887490d3e1f2436493688e371fcc1c346c99bae09c234ecee10bf239aa1c3cf1f0bf239e2138c9b104e21b247ef86d90db61a9434e87b102ea06941c382f5186e0c3cbb98e148d9326c413886c90d9a1f1c988874d129e1ec40ba98d3248252e40d281a7070e0d9494586ab0d6209f46b0898503ae1c6c07884f9019935866b08f792306385673985f71ce63d4c2fd9003214135862f481d309f2586ccd44c379c2a30dc0d381ab02f2046a61bce6d1d9a00a47d546c9982a09c64d882710d9230dc642ccc70b5632b261bc6c9186e32142d58c9e990b1b2461b85ab0f0e32a46428919241e63945cc4c37995e1e1c6618c851232483c61b46c98d9235842d58d61129e01ec1c686db1e763f7c2f498770b5a33f26b0cd85071a3cec2f48f530b6e345c36c84f91fbd1b2636486d90f921d846b08e230b563fba364d0050d911dc659d87071ae51b264a790150d9216b46778d010ee23f9a364c3b10b8a1e1c28a87d1127a24ec9188c7d0d91405682790151b49413e1d887870b921f4449d92310d9240563b98d60a00b34a43b08d610b5a3f9a7f7c38d20293f9e7118e6599de1a5c6834e238b8a0ec43c385150fa224ec3a0c303071a1d026b0cd611ada1a5c6d34d6187621e1c2e487d1127a237c181838d190a682c6c04c7d8f5e3582364da1d0e2d09c63648271335a32b42db8c8c84e366b436482710f6231f479d90050d9a3d7c3e390ad1fce3d4c0e5871b034d31f61c78e6484e331f465685b704e2323263ecd290db63f7c3e3874b04e23d7c1c68f3b09a642b47f38f5303961c947fd85a71fde43ccaa346c9b35a388c36493110e96134c63e46c9b35a0ec4988874b0ec2134c827838d1e7616fc82886971a0e2d443648d4aa0a333bc59d86c91a69413e1c685c907621e1c3e8893b246224f446f9a1d06063214d058b449c4734a43a584d31c4609c463ecc7d190216dc64f4c7da0a216dc3c38c89209e31f2828c7871952323c827d5af1909388e1388e23071a405434b85b71a0d4056ae489591799388e6948761071a0ec471185c907621e1c3e8893b246224f446f8c85201759cc5eb50059e7617742818f52a0070f5c8494fdf8fea1f1a7d5c081010a046c56a4f5fafba35e42bd85751b413d26a6a8c84936326c43f98fad1e7e3d7c7a485dd02ee140c86f81a524723c0428f97729ecf2d1c1c78caa9e9326c43f98fad1e7e3d7c2ee82710a053d160bb9860930b3eac4c249b193623d1279dcf671e9126c63f88fad1e763d7c3da85dd02ee069c0d28e672cca03c42d3874b0a3e26c427f8fdf0e4616647804fdfb2565dcc7958f012b463f7a4d8cfad1cce3cacaad808708c226c4c958f011f12571c1ed9081219a0a142be4ffb810a548a38dc7110e353fbe2fc98f89ea73d4c2fc85fb23593e3e13a80349e773e3c79d4fe78bf217ec8d191ad07aa1c9489f4fe1a38e17e485b4f8f9f1e3d143f88f5f02ee06947d685dd034e556c0428fe708c2399c7f04fe78d522f1a7f0c1a70da21ca4150911d26323f7e7e99407219a434c85e90810a5657b27e9c5f91f9f0f648cd43cd9f9e0f341e590869f9f42741eb908a9f5b651486685f721913e3e1388f5e9e8b1fc479f49859f1e26148654f3f9e8a3cfa7d5c5eb0bde17b48614f8f8bf217ec8f8471b8e363de607880988b3b11ac2ce99749ebf3cec1cd8f791ebe4da43f98175034e02e45ba82f51f1342647bfc5f922cd3de63f88d3b1ebe) (q (ReplayFast.packedGroup 6 0x57c10182190f923a040cd8191094e5a74a36859108662224b1d843b1c7a3c547088f071cbe14c424642198226002c0af963b1bae02bc1fc908926d1080e08998890017044c05783f90d5a182c34f86111bae0c347078203057e0dcc1dd92431a423a043928219094e10cc78d8e8d1d5a384477c84470b0a036c123800a87770afc18682031c1e375c08980af07f21ab4305869f0c1a183c9b48bf909021d64cd4818f1f220eec9428d0c877702bc78d8e3d1cbe3c1c0a3966886e702bc1fc908908660eea15fc30d1c1e044c05783f90d5a1a7c3a486af07760dcc3e48e810322129c15f850286e71fdc1b943bb861a080c78d85f71e290dce18682031c1e3ca2186cdd7022602bc1fc867a8407183430586771bae044c0f080af07f21ab434f87491c1e0c343e48d21074a3a04c86838b1586129c70682031df241f463f430d9bae044c05783f90c1618449b4837321121d64ab888db033a38ba089c0af07f2182c3068611022601c402b8059183a0c347218e77153a583410a9243157e16ec7698a18861b044c037807100e6184418685f907763b4c1098591183a016402b80af0c16183474594eb0c2b185454e43bb82260c341dd85b72c890e1e29992d0861b044c60e806f00e6164494f4113815e0fe418683872112117cb168387015e0fe4cdb8ed3061a422422f87590c2251b42c8821302c205545bb8112870f0e1c219c60b0c1a285a1c3c30d0b0e5a74a368a951cee17ec78a845f330e16442ea816126d2348431695e4861b02bc1fc869f0e920e1c66c8759061a16e42d58e0f250e4c7c219819f0f9110ce305860d1bba2fe43298dca861b02bc1fc8cd90eb21204306860b070e57fc186869f0c22183c3a486af09fe66a421992a524861f24cdb819f04322aac94180f91c5a07942fc8f030ff62732716ce2d015d4a96306860b070e34346eb8bf9250b194c9a78d8c9a1b367c2d78dd71b013366306860b070e285e66c85b70b5a285c6eb8d7b0ca635f266cc0af0c16183495285ab142e375c66c4a179bae3be21c3c30d253e39da186c0af07f20c348448ac3070d0c36aff8ac306190eee305860d143e28643298a16858b016402a8c1d058a4a141dd80570c1a287c50c92a50aee53aa66cccd90ca63432952c60b0c1a5862794c6af1e5148562f287f09cdf03dc22f8c1e8e9f0994a7846af8c161834790860b0c1a4852205c26129e10afe3a786ad0d5e18449e58aab02262b7c20581b9057d383e70780ae9c5b38b4a3e8e6ea53f17e478d5285815e182c5088a4507f629ba347c39b0d1d4a0eb1b964aa4f701cc036850ca4f316045cc52778b0e09c2938c6cd2b5142462c0904e9d5713a47054bb99d562ee41d78c8c918f12c44634e0b9c164242937cb8f0af62e12936d94d3219346e07a9260805700ac010802904f2346a92ed1b50bee46c28c3c57518a14466c2d87c08cbb1cbc32e872c9fbf3f7c8e351178f360d327c8d26d08650ac61588f908f471df4a6b87a2a1ff1424c945035848a08da160c78305811e9e0e882a8864f5f5c2e285cb22de48d43d342af864e0abc81a8329222d437692e90ff03e9420e8c390831e8140762e585c51aa93af675e9160951f2a3c8a69105059a3e6a75ed1591f36454c75e905c847708ec1194fe39fc644c418b90dc847725dc11d4feb84a244627eec5f70bf64282193c2af064e0c9480e4fc78c823a82201c24b08053e1e93583c898df3f1c7ee832b1fd515b63ae856c85831dfc63742b185823e1a14ec29d05621aca934cf0f06f5499601a8ad9334d49763a3874b0ad549561af8b8e8f4f0d7c3d344d1819a09fc2684f87858e3e1a32cc3b10cb1494e5ec8b9104162e9a925d9f11b3548fe5d18bd504162e3291ec4530a1543fea3688889f2343fc7c8523388b2032201bc6dd006d39c6ac6825f0daa39c2916c35506be310a911d175316245ca31dc4530c750b5e2f382d6a4270d541af8c50a3471e3437691a2a0fb1df41af83030762567c9554ded80e201bc1b68b689a931e2c6f64ce3a0fa338c2768d48a0fb13a4a594d6391be358a705c57520f92a9ecf0936688570ef47058330830b4cb44a386ff0bce1ecc23b86b304f209d4553842b030948461e295bf0ea64e62463c43f118d483699181cb293d47560dc91d4a4171dcc1af86c886970d441a5961d1545480e16d8b4ea3ff2bbc5f78bf10c322faa8eecf2f17dd47560da84daa39b19541ac83b328361ce4a3a51af86b246ba8e4c0330869435e3c390d6a35f0ecc1ef51ad876e0ed45c351a384460ecc1808355110d430e6df8d69180e37cc63b97f52185460e1d986ed28f145be1af916ea1af1e2486b517b9b02040c61e516f86aa316a8a3d3fd1995364e6c998111681425e3c383b1212e62ca8a2d0090a62476a84bd09712754476ac38709014a1194ca9510f9c4a352a884d99f3109440ecf18263303143d66df99ef1aed43be8948bc0a15733bc1058c228a6b0eb429a466f8cde42aa870c7630f3d436643397b88cb30edc32c50d78efa3142869c77d0f0e32da29ac7630a6943463d783030eea53e2865c77d31a1432616c99648d0f22445944537a4da10da29ac3050a6a664219bc303066d14d634399730a6e220c29a50c38602236285ec7692b21186e18283590c3542e6c1392510c2d085e180821691b31e3c11183b3265e) (ReplayFast.packedGroup 6 0x438c14e91431d1a3a5e18c8fe89d1b3ad414e81591e013a1604c86cb2ea539c602193551cf939967328fa3232212c48c54e659cca3e7c2578fa09ccb12cc7d74e439c8640ba4c4c9891ee538be2fe91969a2317d42f9918e91f70e842028175297505e61878179281910161d08321017209dca5b92af11f64be412d86dd2ace0c3c2028715287d1016190912905f6046c07995d50342101480947058dce195438298449a1766249384ce999d20f6c69785b919f133a66748d0b127648c4b398bb499d317142e58d130baa33a2685c3b10fa61bc45da4d0984460b6c13588869a0f289c53385b1152d34162a085392091340e1b88de89a030404195811e955b0cac556893899ff0b947794ce3a0864644194912299a73e341948f74984b48fc1bd4c2388a6627232bc4170cae533a5dcc77d343a27e6a258cb290d303ec2988118851b1b1c73a88690519249e02a93d68e73137c76d84d48e6b0ebc8c98b288d0f0f144934567872209bc2b387350e7227e43434b2bab7e0f143a983a52f75219e35e82e50a0f219c479850695fb19a49c382532de52a7e5968b2b15fa14d45874a11990e287448f8d108f8b0e943fa925687b714943c38b8114224ad449e88df119a1b8c3808a9f074a1f2c3fa8ea70b0e471c1ed87c519e24bec61243db8b9247ec1d291b50f0e4c34738811d082606fc906941905ea0f6c8b34b81953e28442928b81074a1b343c387c90e961d34c7e85c90fa224f446f8baf0b5648646894bafa43233e25c0ca1d123e34442d58cf6953f2a7c5088525071a38943c38b2592b22eb254fc5250f0e2e5464498e5127a237c669921694231f2c1da83b717720e9497d8b8091871d8c3be98ca91070d541cd876f2cd60f7c34195b5113514965088d090736230c685852530fe2c94917893511422ebc54f8ce30dee341c4418e8c918728442928a111a1233fc1d0876f07364cec97d8baf0756308cbb486f125d23414b35893d0da20b6443d88c32f3933fe5088d09164a48bc495920f175e0edc8658d0699031b8c17286bd076209b43e795131202603c2fd8708942328446858d01175d28465088e651902247c67f85ab19dd34067178ce39a0a1b9c1718d071d0a338c74b88831a0e495c6818d012c46308a74bcce31d0a341468487f72f22308c1d9976899c73a146838d050dce0b8c1c583a51a121fdc35c876323a259bc67189350dfe2284746d497235e308a742cd071a0a5c346404e2f8fda62a46838c23076638bc6838c2306b21fb41b283c522fd340e1d297908a4b32045d78d091d1a14946808d070d7e0e44b378a0d1266342c47994311a0a1bdc7424525975e32046838e9f1a1232046838baf05c62a7c68285250c9e19a4681877f06be1d8c1d787a11352246a292c391075e1ebc181835f2ce65dfcc8b888f0d0a07fc9f898430e8e33bcb6185252dfe1dfc6814595a462200c2ca8b289d1b32045d78c231a0e3a2e1c8826f264e493444c83af33220d64740c5f907c1220e74088831902176c67f85af1a113a063f68d051d023204b868bae9d031fb42ed8e8091072ebc68483910ec60ebc7458c2306b21e0c18299730c365e3451e88831a0a3404681832d0cd2601a745cd0931d63a16c5a85af19fd3a062938cee9cef1df4cef94a4978b1bd4334999293e31b0c10488910c9e219c91d84a891ef180c32d88f68cb343544f884e5166e0b6c5e24295852a196273ac6c70f7539c63c393a70b9e14549504e6d8dca4b62731c76913db0d7c3d1450793da07fc28346abb11e178421a46598cb21aaa13cc2791f1d126624c84950d65397e0a080fb2a51390e29e853b231538f662e8ddd04163312717d0ab19011d6636887589c5b0ed41db8b829c2b0e7458b46ab97260eb45d443ef87de2f6a059c0b32acd0fbe6238d9707de2d2216ac2690d561ac497682d49c232f3cce68d6c984b33fc61298491a25383e3c1949c9c1b45ec6504dd79e5e611a6afc3b11a430e347124d0d98fe33e4ccc8c2099b30b8c742469f8d3e0dea669cc7f191215dc6404c1d97e60b8c6ec402b8eda1dac6c5400b801600aa5fcc00b1f0d2dde0058e7089a3002c268429d80160a720c2c00b03092c160058f529587002c73a45a78016169a14bc00b052d2aae0058e969533002c78e4a95801639b2252c00b09491d5e0058756854f002c1534a178016557214dc00b05350ab600582ac925b002c73143f180160fc204cc00b01310a8e00582a28c43002c31048db8016357a3fdc00b24c51fae00597208ebf002cae94109801604223acc00b24d51ace00586b28e93002c3af472387d6107a387c6cb1d951abe37f83e531c649443588cd28d5b492c1bd469f98823c4c653467b86b20dea11dd281047518461c6907c8c1f01fc881442b8de210aa306d09509ad182e2b98e148a6f481c29b459f84ca3fd22c2d8a11fe512362cf892c88673f9c39743bb8f261faa101c301040505ee3da817a86e71c8c877413981a204e2186c38d1d610b161c7870e81671b4405942c18efa0b0215fc495200508661cc90be84070efc58241138f6e2a62009c141002502be3ed8fe48017002c039806f0b22002c08980af07f21ab434f874904061f24740819b0322129c707931f058a16b452342038016044c05783f91fde26643ac818f263d002e08980af07f21ab434f87490016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10be18880c7010e642caad8f4286ff0474028823d00fe021ca0f97632ea612442ad91531f3600fc21e842f251216b44258a868623006c1a991590622409c09f853706fd190eb1d91608a6f409c0c781af036206cc7a88f9b067e45ac25b854114fd12be00d835305510c4600d8353001e0c42063c0c7001e426400d84a386a617bc24ec7a722d510ce0e682a8818f45640639099044a006c1a98481204e04fc84c837f20ba10bc7cd81d3055110be813823d01a610bc3ee964f25fe20ec2558f430b5620644e684a322a6399c7a8442fa04e14cc29e93c522cd0dfe00d83532aa20dfc8b540c78036409c09f915906a6031c7cd842f20ba06c40d9833f22d6150425b8125107e209cb58884c885f031c7cd90270902456400d8101011e060c0df914d1ce620ec40c88472dd6340c7508f5083073e6c047801b204e04fc76740c78036409c09f848122b20d4c0de81bb035e45ac19f905d0a820404092883b108e17b48b0809b1ea203948a9966903323fa204dd05d011a031a04ad1591d1e12bc0de916a803744ec04d90991e8644ec132801b0306026c84c825d21c600f403f808701062a8c882804f047a03948a9910d012a556ca538481093a1c044bb96251f36034c217970f0a6e0fa41ff85f910be459c4058557027a409a217d16d22b240941f586632e8e0ffa04ad13b04ba099400d80e5221a454c0c1809b213245b403f808701062a8c88284ab012a1434240842f22b20faca149680885f44ec00d80e500fe026c84c809524c208962f7916a812b12ac12e826522a6060c871803d00fe021c0418aa3220a013c8b6823d273a1be4af880950922156c82e8f9b29d22094451880f2d0204f40a59159204e190c8b340e59cce579c37c80e4830745b42268449088645848a991591cce579c1f68432803744ec04d909904ba438c01e807f010e020c5519105009e09948b68f510036060c112916b03a2072c0e9902720ba3e6c217844d089e1124221916122ce454c8ac854f053910be06c823d00fe021c40096df085e20848b084812d6210862558504844b44ec04d90990be651b48b34183a132019c09e814b0286409c8b38fe903a2070c19c81cd020a234c8b5905d207215847cd91530a6645648128aad096e207c210401b813642647a8825d21c600f403f808701062a8c88281ed04ca45b411e914d03063e6c00d8225204e073c0e0916b20ba17cc8b38b631126050c5d9d28b1fd12d8e2268449088645848a99159098e0fb42ab96ac9127060c7cd80d9220a013c400842f10aa12042fa83b3045245844499024844b08f403f808701062a8c132825d21c644140f6803d013642647a8914d03063e6c06c916d027a0caca369167296220fc0928d010a7641740e4916a8037453404d90991ea2036412e90e3007a01fc0438083154644140f6804f04ca45b411e801b204e04f4195822510aa216c4008841089e1124b21916722a62aee4698fe8803708f403f808701062a8c132825d21c644140f6803d013642647a8914d03063e6c0e0905d0036052c0a191671fd2234c0829153155a206c42c8225044e0c8c2b09024955b3d4404680d92d3d006e11e807f010e020c551826504ba438c88281ed007a026c84c914d03063e6c0e0905d039e45ac06c916d0036206c25185f30bea12048b39161330e59e444984ab2d5219248ac9025138a1724600401b809e21644079555044a089c2279159064618c400d916683070364882804f22da022c1668939104a2164aaf822706460cac3189025204e006c8b3814b2531026e03f808701062a8c882825d030606bc0c781b103223e6c7a889a30135060e2c5800f204e01fc04380831546441482e8183033606747f48f5102760234556916b1db6165c7cd816b037621248a6883d1a012ab60079027037a06fc7cd914d01a22ab20c1c25d21c6450c74b914320ba162c12e90e3007a01fc0438083154644140f6804f04ca45b403881991ea20acc4d1808d16c61a3c1b78bb3334a212c1f4881d03062aec0dd8f9a96c7450ca0f93f716c6563a767cd5122d5162e0079027020203ec74f905c88373fa421d845f08b2114c8b391531d9e45640a383eb096e14e420d952d1161031e82e916b0b2e05aa007c1b7036a3e6c9458fe902a201548a6800f035a06e482e916b01fa023c0f48edb22860dc40b4884b104e0c5489d80c7095612cc25b916122b23a0c91e92f30a120e1414a40c7811e031c16696b72209003e191914d25163fa40d681b9026a41748b580fd011e3b6c8a1837107963b4c0b4913b00c22124425833d10b2209c882800f059a162c2e38b9a9db7417404780fd03d206747a880d11aca165c8b0816b1092212c4188827103a539c79a96eb22ce12ac24099869da70dc41e581692276212c19e88271272441275ad1ad30bd3ac62308258892303640698f510ab63e6a242d6eb1b9a5ac4045848509224a6c0534ead810e08f421883e91d813a860ce91429d3f06347f44e8daa765bb2426c18f1ea102a62479517015110462cb808d19a90a76261943285370414bb940e589361164bef849b08b2104475a80f1093611647428a9904ea0a6c871829d228612accb282810c2664c433a8ea1220a189c42688211d1a03947cd83191fd206640c9909920ba034ca744e8d9d6a03c424d84591d0a01bc6ea8eb50536) (q (ReplayFast.packedGroup 6 0x8c489d800f2132289403f9027104a20f41aa801a8463003c84c8a25104a20f403f90270462006a03fc09b001e01fc98782a883d70ca400d409b801e426404d910503d644ec1928329229a409c115c1d1044907ae0079099011e289404d910503d6438c4128859047e07b4113878d045608c61918013284908ae4118847104a20c400790991d663abc7f480fd2d1a0c5c0b4816b0a260e34cda83ad301107ae0079099144a208c42388251062023c0ff81eb1fd203f4b468169071a0c0c3ba8355075a0f7cbe3831c83d70c8c9459027065244ec0ac88e28137003c84c8a25104a20f400d9027013603f45d9409b801e42645128823108e023c412816b107a006c813883125163fa404ac5ab2d1901fe0e8916b001e554200dc13d29e9003e007902700fe45ac0d981bd037e41747cd914d011e0254882832b00362094411883d108e590c7f48d030336450a00dc00f204e01fc8b581bd036641740df914d00360254882809b22ce057c7cd82cd0a6659547cc96a522c1026e1958f9b059a14cc0a0853d1a024564420883f10b6209cb2a80611f3208ac8b086312e89025602b807f22d606f47cd81b320ba004c04a9167013608d4318833f08be116c22a8310813702548b38057003614cc007902700fe45ac0d9905d020206f47cd81bf009a004c01981eb04f607c4871803d013608c466891591baa023c22f845b22c2454cb7083eb2801026e03f916b037e4534009809b04710c468ac916122a60fac504409580fe45ac0d9905d001e409c08081bf229a004c0a08095107e39cc08f913b064608cca30827b01374cdc14a4095803614cc00790270a7a456404a916d028201fc8b581b320ba04040df914d037a3e6c00988270622026c22991611f3252c487181f108424fca04dc101037e06cc04d823308430c8ccff811f10760dfe42385e90b262a1a188cf9b0956130ca748f9922c1026e019827b086a4cdc1188294812b115c7e386412391006e03f916b036641740079027020202548b380431076006c8b081bd1f3620fc413808f1f320304272837e803701fc8b581bf229a06f47cd809b0622015c00d431186220cfe0098dd48623003c813807f22d606cc82e8101012a459c021883f116a06f47cd808f009a004c188409b801e409c03f916b03664174080809522ce010c41f88b5037a3e6c047804d0026026c188c43b08c21164229915322b200fc1f587230ffe18c481280e583d608d204dc07f22d6178c07a800f204e06cc82e8101012a459c021883b0a0a12041bf409580fe45ac0d981bd0026057c0c1809501ea591c044409580fe45ac0d981bd0306004c04a80591ba9025603f916b037a45847cc800f204e06cc7cd91591d7a025421f88f9157501fe009807f22ce057c04d8f9b000e54d204dc07f22ce003c8138013013615048ac805908aa375204dc0bd013601fc8b380e50307117c22d84551d7903960098dd50136003c813905d020201fc8b3805922b212dc072883f086644ec0c1941481cb209c45a96b12dc228d47a8916101ca454a0c1c00f00b216fc0fa809b20ba64242cb8a2f16ca1f044cc409b9d3e06bc7cd809b22c212cc7cc807f22ce057c0079027002604ec07d89ad22b2016422a88892cfa3d44b588825107a5b9c090409b836245340d78f9b00fe459c0af85bf001e409c00980f508be2224808808922b244142a082cd065626842b7898a80ff026c82e818d03ce01fa04dc00f204e14ec2df8101008620ec4178847067e026c7a8407f836245340d78f9b001e409c29d85730b7e004c7f480fb0be2458407a841b01124044493801ba20a0b344d04013803612bc009916700fe41740d881cb213217cc8b540138026006e03f905d003606340c881828027004c9e2854f22d6020c84c85f50c8501fea36801b06a6459c03f9027001e42642f9849c80ff01fc240801b22ce0c442fc9098862304040a6837f10760484739853b06210dfe40c882f108e0cfc7a896eb1f3606f404d433f8332539c7f44311885e453203fc311219e0c4484c801300fe021c19f85051e850cfe84c84c31e850c4600d800f0b16409c19f8f9b037a06ec8a68e731076211c04d83111ea1026e2c5816501350cfe00d800f204e04fc2c58353047a01fc04383111ea20dfc8b581bf229a0cfc739908f107620fc255881918661414b7584e322c10dfe007902700fe021c6b2859722c210847704311833a06640c1d143062a3fa2009c01b22b20c4482e837f2132003c8138101086620ec42380131ea2060c0de81bf1f364534047819d1a06450a0c1d159062241741bf90990036003c81381010866004c7a8883b108e45ac2cb8183037645340ce816d06e2450a009c01b22b20dfc84c831120ba003c813813f002645ac063c08d1aa1004e01c801b22b20dfc84c831120ba003c8138101086620fc41380c706a608f40de81bf1f360cfc06894e92dc2004c25591612d36459a219c00f204e04fc7398121229a1504217c1bf22d50dfe1bf8f5101b200e4188801b029241740639159047a020c03f8071010e10bc7cd85fb22c2141428684ab29d25ccc41291532aaa45b4339958a885f0dfc7a8831120ba023400d814922b210bc8138d5107a645ac0e9914c885f006c0f0835308650dfe1bf902700360784251437f80360524188905d018e4564217837f26d1) (ReplayFast.packedGroup 6 0x179c3218537311e0f140fa8587005e0eac37f86d90f6611b43598269090212ac17a827f0196028404b8f6f2eba13840fd8b8d18b2313c58394a305b653620fdc58703f62b8c2be8b0116060b8ca6c41fb8b0e0b940fd926f170a53645c341fb8d7a0b942c386e7310a240c480886310d6379ca8d97b91e9a0e3c339904e805f190c29b85e72882623c1e2879103ea1bfc36c87b308da1acc4a38033005e07dc13a81f3054e07ec323864d08ae08643bb8749314a0fd210cc5872d925e64c16821902360dec7038c408433161cc5285210236496c3de8fd719b2086473541f58dfe190c29b86d90f6611b4359894712de190c29b85e107561bfcc5389470f6607d405286d908da1acc13484f706f630645c7838d1ca60b8c05c889121b22c2227bd37509ee30442d58c0c89ef07f42c081fd09ee48fc62c8c69071a144c302877f21a113de3b3970d01722e2c9658ae283fb2e0cb868c4083eb190c29b93f90dfe629c36c87b308da1acc13485e7128e12ac0fa8f6f09be138436c848106ca129c4d98a5d129e0bd40fe8b8d171e2e2c5718b830d7a22020fec1fd182e0decc6f8b0683fb0e2c17186e71e8e0d7c60c8b092ce6219c44841f5928e1bfc32185370db21ecc23686b3327e179c2b787930bc2032c0e686af09ee131c2b881f52e7e1d7456c851b0a323c940f996e903f91abe32185370db2600a321c6430bce251c357878f052e1fb40ed8b9118da181463b99f318361e9c6224297a78e11b437f87b333464e749fc826329860a5c85c478f8f1e32943c7875109a64da23c7c5e70c86251c713878e8f9f27e4b3947a78f5e31dcbfa83032ce60e34bc346af928e179ca2087ed0c861abc3c7cc2d0b6e3112357c5e728821fb44a3864318ee623c9e38617288a071c2098c530d5e2334a7e975d18b91abe2f394410fda190c4a3988f078a306c5c8888f2ce5190e3dc8643128e16e45c146438a6e16e44a385e703b616bc60683af138e30f43218aff0d8e5dfa339c581230d190e0bb800a8a6f179c37f85370c1f179ccfa842103b6251c356842103b6179c4a3860f0b720e446208d9117aa0d5451e460f996a329c1c185750fee500a271c46d09c510862f384208b4f183c17d458b81723b22153c2f505460a9c14b95d68adf014c02c8ddb26d649ea29bc7f72605138e36e86b2895f49a405a44a5974232d460b8ba319921bb4111857b28390e0e53985c119810b5e2d78bf083b71bfcc5383c50bce251cc3f8175070607640ed90390346156c16b84f90d5e66a21c1d5bf0ea60f140ba83830bb6067416b98a126d1128e2e09212893b1aec2768491a21259ca239d2190ed21e0448d890f14420c0c60d44618eea618a01bc38d006d002e36887b500162b0a0c1c183079100de0bb990b073605dc501868f071600dcced44218fee062201bc4710dba02e4a29803708422b2221ac5dd314510ce372846709ce12ea217c39b1c61108638a90da8837598c3a44037a8a65e9422c80b92a9229ec50d803688070e943fb4387912224fc93f42c58dc61af4172826d0f9e0e3c1628901223909e617280b585ea001a014c473005209e405a84a4820f1e6c08388da86ff1da41cc9446869f0d7cab9433f88064612198d1a70f750c4632790c8851b0b6c135828c8247048c7d282ab80de01c41b642a996ea001a14fc9510231048e012807106223e14109812305560a847d3823787ae001a091c071004a0c447c282130552015c02a8cd31f1a090c7ba813f00b23ecc0878f2d0072656c7b88123062a20fc7d3829f000e036c55a8237087a3f14b9c8fb086230aa402a8f75027e0c5c1898f711f4e066c0cf81951f023cb47bb90010fba547441d85ad11c90aa602a8f7500b23ecc29e83871f7d08ce17d800684631c542d3422babce1be4aad42258a7a2722085d337218d025671c859080ff5b44486401382aa4a52007d55729d1001e04a800f21323d0c007807f1f36004c0038161055201fc7cd800f2132074c112409b89ba1f7203fc00f213201fc82e809b0396089204dc095001e426415481612c763d0a04ac00f1f1101fe03f82310de6003c84c809b0456409c0b280bd03ae042c0c181010756025404780d30026509489d8233150e05a47808311107620640cf8e7d1ea108ce007909900262124425883d0fba07ac882823327e600bc87197d5069e15e48b3431180360c140f583d925464e3c1984231801e42641159027020204f403f808f01a653a4b678823108e444c0b44183827a034c19183c700365b3c41d84ab06fd042e0b280bd001e08ac0eb85bf204e040484c813d0136025403f808f0a6617943ee964f25fe20ec423816906de0f24188810b08d61bcc299800f21320cac118815b03061642195c99d11750c460079099012a5f547bf4231a2ce222c2fe996a8457003c84c822b013702540b280bd001e4a2c0ea4095812a409c7f480fd001e426403f809b03a245ac2fa85f322c2459c20d95c48137003c009914d05520b340a99267220902567f480fd001e4264047809b109205a40b58231107620bc04a423180fe003c84c91130035026e00790991fd220c441e968d0fba006c2ba83550a660c8c8b38f93227501fe0b2800f213202f47598eaf144a20944118831107a211c04d821d00fe409c0ea87dd00360eac3c782311fd25a3472a8a868463))) (q (ReplayFast.packedGroup 6 0x161c153840f130907d60ed802f128e07d411c81fd03ea08e43b1802f06b208640ed800d0bc20eac16a8b95311a2c3a16ac35905a20e742da8b1685a30f7c978921a847307d40ed8238843307d40ed8219047316ec64442198baa07d40ed802f128e07f60fe8763005e0d640ed8b15311a2e6a0fec76305aa15eca40891b100628c490d81f283eb076cced41f3953e1492006c1fd03b6251c1cb83d705a20f5c1cb823903fa076c017800d163a2c3c90d893111be65ec589400d87ae0e5c11c802f03e614945a8800d15d907ce1eb8397047207f40ed81f5005e07ccbc6871731c2175410c85b513c107ce0f98af687af0e5c11c81fd03b600bc36382db07ae4e5499989352cde16ec5da43d7805e2e943c18359146224c446f997d17310e5e0fe81db128e0e5c16d9253180d0e5e0fe81db005e2c7c5bc820b168d0b561ce82d18b762a7a11cc1fd03b64fa40fe81db04720e741c885bb161d08e60fe802f03b608e458f820b1ecd08e61c782db174d086658b8b5921522d720fec1f503f71fb42f38e270e8e1b343e041f58a6e025c01789471656071e1bd923f05b62c6c0c8c20b168502669018be2812f00bc37f809727f21754c5380991e1e0b8c0c840998e02025c17a80830bce1bfc3d981c70ab607d404c9a032e6a2a547e640998ab61c042118ecd2e760264b4e82a683eb156c0f480992e7618ecb5a41dda2be45942f89168838f179c38080970ade0bd43c985e1010607743ae81c703d206ec0db856b28da35120eec701012e0bd42f085d50106179c4a387b3038e079c0f481bb036e43740ee96790c765cfa0eec4ab09ae0774b61821903f5071e38082a728da5a74008967915aa069c0ad81c70d4d0116022904e814307f48ae40978bce1bfc05080970abe1c0417a85870106251c78582390bee17ac8ae40978142025cc4785e70b0e06ec4c240a18e02025c04180a101d607d2153c60b22c617bc84941f58bce1c044a38083012e028407880f50b0e1c0417a84ab1e8a2b9c30581fa814314344b88c22812f161c04187010a6e179c01789470dfe0bd47a28b2b03ea025c05084db09aa3a8c33b898503760a9cb5440a18bce3d140418ae70e02179c7a282f50b0e020c4a382390dfe179c38080830a6e07d45958f4505ea00bc4a3860b0c76137c0dd96a90142405211cc36522c644d48b785ad0b8214920fac5870bce3d1404189470dfe12ac3d986b108f207d454a84c104710a9e0508ab7202a3c148b242398e020bd457381fb0c1607a41cb82198bd63d3c7cb973322a107ee1b291351f2a3d348b785ad2a3507d62f387010a6e251c1b285871e8a0bd4041802f03ea26140dd81b708ea135c043845708a23a8c11c81fb19c62b9c0fec5eb22b507ee2768ab71e0a17dc8b241f58e0214dc59585e71e8a020c01789472d521c0417a85870142405478291630bda456a050c4ed0d761c0405081910e0a2e842938d9283231c042938aeb30222e62050c70105ea161c93480a117e22f9459794d881431c0493484ed0d761b9c384890110d60ecc2d688fc812f494439c40838e020bd42f387010a6e1b642368083005e025c3c987470142161c3a885a10f821f6459787c9128e0d641b28f79226a465c0c891dd0b2e418a050c947005e1c04041809705ea0d6417183b3000e1f641b29130812f00bc04186ff0e0214dc36c87b308da1acc2f392ef2cea0eac05081f50732025a0fac39930220d6417283df113a237ccbd8b988143179cb3a83ab0e0214dc37f92ef01061ecc01786d908da1acc0508ae503e7082c57540a18dce0b8c04b838b129e588c38b4097a39a0b8c373835904d2186c1ef8ba1113e21bc47982d505a2138410e94710e15020e38085e7005e1bfc0f992ef24d2020c58e911315ed020e35e85e70e0214dc0f992692cea0eac37f92ef01061b643d9846d0d6609a4017839906aa028404b83df0a96227a0f9c0830e0214dc3c88b6f05ca0286017835516562e841d6958281071c0429b802f1656020c58e8355071a28f457b40838dfe179c38085370106251c1b28b2b0db21ecc23686b304d200bc17283552346025c3ec82f5174a0eb48984097805e0d542f396750756560c5d240838fc61d1c9ef402f8bce251c3218537005e2e341bd8f451656305cb39888f11be486462793f90a4e3102017c02f0c86179c4a38f450312020c2d68c2b0a4e3082041cc5b0a4e30f2017c6430a6e07d401781fb05ea02842c398a50bce251c1b286ff0db21ecc23686b3031207f43de84030eae025cbd98e5d0a421d243ec821903e66254913862924a2020c327875b026e046c27082a705c63f8c38583af1eaa24145d08d6318190a9e5c7926f170a0d7c817421984fe5efc90441fd8b0e1f244a7874725de025a0fdc5e70b1649141d380b924a21d1c9b59675030b06ec0e381a68143190c4a38c41314a16ac62c4097812e31ac58495a518c5025e04b926f0af60b8c6078b011896484c527409785ea0d941af8677226a33fc8cc402f8c8614dc37f85e709f6623c2d38791128e00bccde976f078a4cb40fa86d90f66025c0c280a10ce6413c0fe8c4281430d94050858703f608641719135094645ba10ccb850b822e1a0fdc58709f6458c0fd859f232e0f5c1d391b283f7109436c846d0d6613ecbec80890c8e2974c1640a198b216ac6204097928e) (q (ReplayFast.packedGroup 6 0x1fb456e87ab07ae2ae411c86490dea19a44ed899f154a1e24ce98a7d127a297c2888e3e87af1fb456e81f30b7e1e14990893d119a0f5c51d8a5f0b562a44c8e8df714f90f5e02c8053262e65e450f8477152216c452f4107a22e1d7408342d5804a01c43bb82d486231db4a1e42d5aeea5f02157c05900a645e42588f9c844b1d8c3b38a6283e7014c02c84d7044a07cc51f82d500de01540398311145a0abc2d78a2f314a05dc5158589141615d48f88fbb20ea411c2778e78872f008c02983c502ea52546de42af8b820e0c517422585aa07cc02c8055055e08942e396470ad229ac1c1d8a51fdd0896029805900aa262416a81f300de015c0389647323e15a4b80836b0bee477c6718224855f170c02c8053055e591cb8042af8706016402a85730ad20abc522438380b2014cb2397010aea15ec52f42d583e60e5c2d7838305aa2b821cbc1f3072e2a4cc518fee877727ac08189c6872f16e452398a31f550e0e029805909ae0cee51f85b914550c4603780730b22249a0f9c05300b2135c02b831106761fb456e8a4107060e5c39081f307760f5c8918fb5058626f21ebc38315ba01bc029807109620db41af8fa28777014c02c84d714820e0c56e806f00e20db41af918a872f014c02c84d714820e0c3668057004a01c43248ac7072e194c55787770c520eec8ef84e51b8e289a1ddc05700a618cc7c584b122450e5e02c805323d63f0425891f48677014c02c84d700de01b402a807100e60cec5208a37265a3bec5198a3b0caa0e5cb238569145a15ec68291e6872f014c02c84d7147628dc9968a330caa01bc036807100e63bec1b6835f23390e0e2e385c3150a647454b433b8fea0e0c996806f00e201541b6833b214a275a1c1c38300de01c4039932d00b2015c029805509d215442c88a510ad20abcb80438380de01b403880731df6171c2e1839707760e0c53e85d715210eee53a85d715190e0e274865507050e5e9968a710bae2a221c1c05900a6478425b8fb6867701bc02c805300e20c8c1aa83631cc90c463e5805300b2135c16a87f5145601bc02c805700aa01cc2c88a3b0ad21df42c08767145a172489391e528de270c11c8a33264218ccad642d580b2015403780730b2215a402985cb2e020abc168ca5f0af62912157c5810aea29f2153ca750aea29620f9c05900a607cc8ab429780de015c02a80711a520db4c99423980b2015c37a975684671c04036807105c608ca10cc6e5251d07ee0d3996d035507ce7cb84b122b9071e17a97c5000d06460fd81db0196179c006802f128e1bfc3f187e927f21d441d584d30322071c1cd838d19b5071e1cd8359038e2f9c5f9857b0b8247ec7c9919e838f0d6414b820b1b2a0c14730831128e906460c881c706b208e414b821903e50a5e5d08cb9198a088c2e096fa84734f745f38bff17e6181428a8472843328f42d68dd283e7349451e8c8a838f06442dd85250b5e14d464141919ef634bc2d68ddc819761dc00640978cd26062006c02f0bce1bfc3d9800d08da025c9e384f90fd6071c3f681db0c5e032c1d4868f06aa06440dd91d5055d06468ba91710bea426a065c00d012e179c9e380cb0f661bfc27d86170d9e071c3f681db09a200cc4a3934d271a064461741c7812e00342f39441052d064635588750675025e29b8b2b012e0dec017894706b206441c5878303e617841d5923f038e0f7c44e889b11be48c4cbe93af194d07ce04b802f128e161ca5181f306f506460c880970bce14dc1bd802f001a251c37f98a706b2071c17a856f08da1ecc36c86b309f664e41b2894f0e9644dc00c95b70bde17ac2f6827f0cee421c89a913308520eecaa08d448323025c1bd802f128e528c2c38191311e0f140f9c2f5038e0d641b29134832314dc2f38587012e528c1bd802f128e2cac1b2867b129e465c2f7923f038e1c64252400d805e179c0f9809704720e2c685837b06b20bd410c800d128e0a9cc4783c505a20e3c0c842d186f632d42bd8383226e3e4c8b142a78bce07cc11c838b1a160bd40068007005e179c0f9809704720e2c685837b06b2003415383c505a256147a28527194d0b4657a8b1b1cc22db2153c1f30bce08e41c58d0b05ea025c1bd8219001a00bc7a28b2b0a4e329c1d6838f22922d3c2e08b5a8473179c04b82a704720b44c4783c5190e3d142d68cc085a30a9c11c81f3001a025c0178b2b17422e8c1688b1a854f08e42f381f3001a00bc4a386ff0fda389ca2087e90ef60f145d082a7163a2e94168c26b23450a9e1ac8ba10756001c1ef92592ff62274a0588df222a65f41118b988473003401782390cf24c9c9268899075a615211cc02f075a00341ac820b2b0a0f7c44d9231275e2baa10cc1f3001a025c01793f90fda0dec2ea8527043207cc9fc87ed0baa025c1bd85270dfe629c6534219ab0a2d0a0f9c1f303fb17549b441f383ea179c0ed800d005e07cca2081fd27d208646038a391be507f62f381f3288200bc0fa83ad001a0d640fe82390a6a0b442924239805e00340fa85e703e651041ac81fd2b0a2be451c8b7083fb0e441c78af91cc22dc20f9c02f03ea0eb418281db001a251c0fe8359041656140f9823907222d1a11cc2d107be2be444d9231165107f601781f5075a179c0ed800d27d219e4993924d11320f8c0f081fc843316e42dd8cf883fb) (ReplayFast.packedGroup 6 0x16402b912109624492155c05900ee014c08382250556290474481bf059217642d78a96859301dc0378073055f163c7d642ab844a01dc02c80550556175c1578a2d0bbe47b46cc92d123f50abe02c80530bbe3a22155c077120e01dc11282ab055e28ec517876331520f144e1999513cd0abe03b807100a6048c037805931520dac214835507ad0a0e029812300de0164038832306d60a0a155c05900a628b453e812300de01c4c54836b07ae0a0e1ac8428844b041c03b805900a6376ccbc8477044a179c98b8a270b6a2a5a112c05300b265e423b860d1bb64c5c0388073044a507c683932d0cf908962f38ae0820f01dc08383ab262e014c02c860d0c9e65e423b8283044a2b5c2dd8a1e844b52943be8225127a237c3cf82ab0b02283c2da8a468557288c54985b114c50a0e02980590c1a1be44c8805700e201cca0f867d0c9a1d1c3e0410780ee041c10a8a3b145625541d2869713cd085603b941f278601cc013840d004601bc08d80530246016402b804900aa085406b84b11536410489091d321e204ec07d8445047e2044297859123d10856141802700e610349e191d7042a43da141c053024601bc02c807100e608e437a899f06d2163421482d523e5085602c91e300a6048c02b807100e619f48fc83330c29041e03b805302460eac02b805500e201cc19d92f5127e24f449d88e911be0aac08382af042a2aa414184b1208a449419489df047219f41898abe8507016402b8055230224244ef8239157d08563be880326fe1bbc3d5807700a6048c1d5805900ae01540388073042a0b24327867d21c208e437a899f05aa12c42258f092242460412189cf128a1afc14142d580b2015c02a91e3208a449429e8c7885931bbc3d580530246016402b8fff0c920a4454e86030d7e250414191e3224a12d41b382c913550a0e029812300b2015c024805501ae12c42569041224246041b3813f0592516210ac76311d21eac03b80530246016402b804900aa01c403986310cae245c33e8e51027e0c4c4a582d50666478c06b84ad1d52203440d882510a60a0c10a90ac850701dc029812300b2478c06b805722421cbc30280250502189c43e94d3090a3d9210ac05900ae0094038873b042a1c5cc1b828310f90cce258863322490b5616a94ce8627194c48482d5896247e2157c0770556041c1d592f51276200c49f937f15ae2a949dd82d5055e2ae216ac05900ae192432783132f4d041e1d592f51276200c49e88df0dde014c091806f00b201c4214810715ae0b5455c823906d50b56552876b0d7e01bc03880730c621e1433e872f28165e7c1e089fe820f0eac037805900ae1df416a87630d92193c39786a30c920b64a058e37066628c41c88107281e0f044fb410792ea2e84c6a943f020d0b5602c805715521a74a07864f0c922afa155c07705562b5c1af822505a90aae03b959505562ae43b1835f05ab1bbc029812300de016436484290c9e4c6439742ab80ee014c091805905aa0abc1558428855f01dc02980591d1206fca1587850dde0eac036807107b20f7400382f3055e1dbc95442af8d8a287ca2982ae85ab0eac97a893d11be01dc029812300de016403882d506da0fd4214d195096246321fac05900ae193c3ce964725190b563c28cb2820f2a242da8a1880ef01dc3dc81070fe107ce18393c0820f07cc2ef8077020e0abe2d78a90820f07cc03b81070bca1f7c1558b69265a16fc02b80550ec60f5c80f835905aa4cec1578997311a2572157c2af07660c044d289a10f5214542a489aa85ab2da41eb82d5060a16bc4f943d78b5e272a16ac7630f52015c02a8359203e0b544f38a2f332a28b216ac2af075a2e844f99a1513dd041e2f381f280ef07cc1eb80770fe2177c4cc407783e60b540838ded00ed0ef654b89f3077a269203bc7ed00de01cc2c88479052a1fb403780730b2211e42df8429074e01bc039859113620fd40f089eb00ee258223cc3a508e65eec23ac05900aa1d4c2b64473a89a016402985e92f7a1ac4cbc410783e60b543f685bf0756041c1d298d3085301cc02c8057004e0fd453389c7245a1df43e8876928de24f42bd88df148a32cc4ca864f327219242048a5127fa503c52543f587ea10963be87d1127a237c211c35f32f90fd629489e2820f0b540f98107004601bc08d81bf03960692083c3ab0fda1b343d885bf00de01b402b8023004a009c02a807100e61ef41d3811b04260db40df81cb0346405c98b81070bd211c4cdd849f0eba1d44b74834d0c9e108c53389eb17722582083c07100de0db4039859100ae00840138055020e0f2216ac1f305aa1fd42ef83f50a4e16b450743bb8776299a211ce77140e082c4f143f5948e16dc50942d58fea1b641fa932d2c8e0b549e1807100de0db4036802300e6046c59c80b905fa3bac69d819d1fad0fd6037806d0046009c03880730fea4cb477d8ab30b2229641fa86d905aa0db408d840d1c0d0fd650e802700e62964204907127fa2a821ebc3d707ea07cc3fa805900a61f6c1bd842309d213b451d84d9143d108e1bd932d157216fc2ef85e50bce2a4453e8a3b0b5a1e2c2358a1f092e1b6432882d515490fd61eb81f3159e1fcc99687db157e177c54983f50a6e179451f8a810b9a15d453143f580b2014c27484ed147e136451143d795ae07cc2df805900ae)))) (q (q (ReplayFast.packedGroup 6 0x41e0248107265a000c037805900ae014c02a8071042a1c943f6836303ea2afc4ef81f313722b5cbfa830121fa406c88583b30ed23a4cbf689490a1e14fc3ef87d920aa2a020fad87f042a1fb41b7800300da01cc11281f50a09089602c8055044a16fcb238569072d0896001821509f2041c038806f06c61fb499698a507ae015c3b78301073608cc4ba8953044a0d541119215222108ce73a893310de16bc5449183134908964b2897512a625741aa88d8842b01b40018073042a142a110c39b071a280a0f7d11b065245da048d16f10c101de02c805700ed0126024809103de08562f3856e83df0244996819081230244001806d00e6142c0f78a3f265a2afc02c80573152241c540841903e644820f7c00300da01cc28586f70a0a4cb40389763283e19f4179998e81231ee41c1899880ef19a432440499302000c024807709f2289c2db8a6680ef01dc1128ad280ef16e45334049800601b4039850b0a0a1b3c23881772232299c2dc8ae0800701dc0018049044208cc4de809100ee000c0248221046601b403882fb134a001c77582f700e602e42d7914f1371024603b800300920884119806d00e2024417d8993000e514c775409180ee000c0248221046602444cb85dd1bb5024610a828100ee000c02482210d7608cc029812300de016402b80711d120cec164846709ce16fc78b91e3012260a432786331356192c4c5832906d610a2048c6e30f56240c4808367241e02440f7956f33864c8411683b110b209ca10ac07700060124110806d00e20bf410a4225844a5d8c570422580da01c417e898705ca001a110c2211bb6177454685ab14b108861108acf00b2008c0108025004e014c6dc8e89044a2a342f4899527be28742d88a58844b0094038991d2ec6507c96882a712f6084c4c68aa084432b4c02c8023004200940138053044236e474485af151a176453a92c31276200c1128a1d28a625ec1888a58844b16dc52c42219bb6177454685b314b107ce11089b88093000c03b81f3009208941558a36844b06242f282250bca161c02c8055037e179c81d91bd26e6471a112c58709e6179c1124221957e088c4ef41f380ee000c0f9804900b2014c091828300b2014c744932d055e2acc4fd85e5078e088453a42af80a60164744833b059213a402c91e300a6048c03680710bca161c17d800726e247ca112c233132d08864d7880713ad07ce1e281f3020e0124110806f00ae0154038933b055e0d8c775902284430f140f98049265a015c5599469135d07ce08389d70466262a083c795078607ca024c05700aa0eac083804904420ecc4eb879513d1088602483ab265a01c4039867f1bda0ecc996805700a6276c11289d2842b3bac0034049936a26bc1558997265a01244d54107a65a0164029807100e6041c3dc82150cfe08844d789ab0caa048c8f791f9096214dc4cb422180e24cb403982150cfe014c11082f102460b341644221875e27ea10ac9b5075e27fa083c107042a0882083c107265a008c0108025004e01c4039867f06260bc41558db885e34cb41788655055628ca189c2ab132d0bde4cd85b113250bc61d5805700a60cba155c5e71bb5089632a832e820f041c110c98f046627ea083c107042b0ebc4da4107842a041c9968221009301c4039867f00910886bb18abe842b01c499680730cfe01b417b8107009226ac4ba82dd000d041e1d789ae8093016402986550b7a048a001c077020e08540018049044208949c492f30f2a0aac2f389c3132e0ee44f342aba7121d4c038932d00e61bdc32e949b05e1089602c805305561be46f88225055f01b4038933b05e508960298059055665e423b85b507790886024821504420894155ca41076e265a112d317144e0edc4c94221842a041c03b806f00e61bdc9c4971d25e61d442f38a0b04421fec91c890b031e0aba110c10700ee4e243ca971d265a000c3d48215141628cc5168a2f1476270c98586050a2a193c4ee4049820e01dc8e18059237a10fc029812301ae015c88f80552076000c10a870100920094038995b1ff200ec09d85bb09ea231c4628241047e206400390ed2dd6084c1508f5c80070854083870100ee01bc02c80570092008c013805300aa01cc0918003044a507c08d93c3081a3f64110903b2386447c8de8ff921da46ec06b843f01f604ec0f6823f07d62044035880b118e1ff445c848307f6122c048841d2eda2aba110c003044a0ccc1db805900a6265c1898ddb1f9a11ca001c2ab147e014c02c860d0246470c06b8059237a015c88f8055207626e41fa89df04722da455f822100065a9c8e343f580ae447c02a903b00de01c4191836b22590da66f689da866726f41d983af13c6634c50342ab93720ecc1db833315c1085602c8077020e014c091828305920b34155821513710cee029812300b2015419d42ab820e01dc155433b999a4102155c2c900a6048c02c8283059a0aaa189c9bd0762263a155c5b913350a0e8e184b123790896a0f807100e64cb433e8ac0820f01dc083805900a616fc74484d7147616fc037805900aa01cc51585910b0215a482591e90a8228b2083c07700e201cc083822505560c4c9968283147e2b04a0f867c8507041c11282ab062601dc10a8ad731520a0c4ef4333b152277a189cae1042a290216acba12f9e2702164c0530246) (q (ReplayFast.packedGroup 6 0xe845e792fb25d230f2185cd8326d20b4487d8ca11afe0c0cc3b8d370b9610ac5e742fd82aa08ca17bc303071a10aa178c2e3000d0bbe27485c723e255348b142798e0209e2005c3a10111000e001800a8053000c01442d580061012168c00311f502ce00180b28593000c73742af80063a0a155c00324ed0a9e0019264852f000c1b9428380061232138c00304e109fe00182ee84e7000c41a41138006044a11cc0030e8508ce0018a78844b000c4df4221800625b210ac0030b3107d60018dd483e7000c48f4181800627f20bdc003197d04be00183208247000c60f4103800605ea048c0032e0d02260018c1480ef000c5e0407380064c4a038c003166101be0018ade80db000c5684059800623fa02bc003159901560018abc8093000c93e4035800600d2020c0030111009ea958e0e804b3444717919080471bdc35940218dc6348a001c02100ee01040378023004e01cc08d8003138e00944e094b9074a622c4ab840d07321644735402580921a5c4ed4003804a012401087cb00060dbc1e4400380921e2403b8041000627aca5c835512c224bc4cd4003804201c4037807706c6008c08d802700e60d54001988b081a16447f6400386aa0094020802100e201bc1b180230236000c01380732c8e16ac7f689f30812126cb7b81a2804b010403b8021004a01c403783630046046c02b80552482016403689eb2c8e0d548be852d18dd01b602c807700820084038806f06c601b41d3978e80db0124081897f00924e549998943261216fcae8405980ee010492080210092271c4e0869706d1014e36c82c4804b01241d583b5076249044e0402180ee000c0488021004a0124c698ba106060e3421589aa804b012409785c915126474538402180ee634c020805300aa01640eb812300ee634c020995900a601540eb806f00e20db4010806d2c8e0602010c07700a6010402a81d70d9a1ec4001806f0046008401284bf09921acc13f83a702360692036c7b100921f2c001806d0042009403985050bd248dc238994f074e09fc555418180ae11d49ae41238f62000c0368021004a01cc286850b0db211b426486b3160a09fc1d381a680b301dcc69800301220124036807303c237b40df81810a1a5bdc3e5805900ae01c403987f50cfe048c2e28e4e830306fc1d581e10092000c270806d00b2015403981810a0a5bdc09185c5030e20142ff85ab0ae615a4168418180ee01240018f4509f2048c0248187100a171400184e100b201542ff85ad0ae615a41ed4123952218444f94077800601dc0918091157e01243c289b931ca24ec918967314060f046f6409180da016402b80732eae08e4048412380ee012402087cb00de0164029805500e20d8c4ef8355076a1fc456b812320ca40cc8c68769020604040478169109226e441e86f12cce1e8a083d3651c89024637e850a80ef012402087cb00de01c43f8836d012237b41d581070722014c091804900b201544d389a91136246c49d807714fa16bc9498a90820f02446f683ab00920f044c789ff0de21dbc3be835f13da08842fc8efc8123012404883b5076e262a048c04100921f2c3f8800300da01cc2d785b9020e642c0488504820f014c091807100de0db402b89cb22de220c88a82c313490246038806f06da01cc9ba859114be48b43f28a4480ef1df41af94a5242e41948198b1907c101060208077012205d408396e313c9041e02487cb262e07ca048c04102ea01244f389ff0efa38841af893d11be65f44f5407780ee06044cc407780824d84501404182ca0124001806d00b2015c029807307620104a54933312864b8404880770a1a142c23686fd0c9a137c3bd993680ef1f2c02c8025047201dc386855506ee269c5374091957e16bc1124041812201243e5800300de00940388073248a5d8c1d386db2eea1d34b2985911ec60db414b87250e220104aa38bf9031e3de42fc83cc812301243e5810703ea02440f9c7f50db2000c036802700e6507c9fb840d1fa1024608381f50db2059402483b129524ccc4a1836f0f9601bc02c8057004e01540388073262e0db40f9941f0f824fdc20687470e9a26540cb8e2b2a9e0244326834d15e21f520fac16500920ec4a5493331286041c1b787cb000601bc036805700aa01c4039850524f61be4366836d25c207cc3e087470e9a26541ed8db1069a16dc1dd41f380920ec4970802500e2084c3e5800303e61c7c55c897525625e5cb1f41078092059408385af03ea0852112c177151107d602481650b7207d210ac17712d507d61c883b10d8e513c99989352cde297a083c3b113060e3ca278c8126662b3c4a192e1157e08e456b810313bd02464f38a2b0d2e28ea024c0910092000c0838ac70fea07ce02c80570e3e1922083c09115ba0124001806f00a61fc43fa87250e3e58ec5338581020e26f437681f3155e194ca0e8c3722c907ce013807327fa29742044107804a01c44c3834f155e084c95840918092041c10a932d0fda07ccb2381f50466647c139822106aa08940488a03147a2afa048c07100de0db402b809105aa27bc4f985c1222102462d780908467000cb2381f503e601c4037836d0fda1c943ef8ded046609ce1eb89de8467014c02b8355044a0ecc81442259372263c4da8535134107d62f2892683e7000c036805900a601cc18598a50a09) (ReplayFast.packedGroup 6 0x31fc8aa83af28160f1c8e04191812e2eb42f28cfb00e231fc1e290b326d105ce04b870119f205e467084e90a0605ca0bcc097175a0b8c3738793005e56fc1d983590f06473463f8cf504de0c141a74173812e179467c8bad05c61c040b9991d0012170c8ae91292a960164079859123220bec8f8879d04c647d20b9c5e5218a170cc8e8008812f33dc0bc86f7012e62d4c5687ed26d1025e67b81790dee2eb404b8cf5184205cc3f68cf919f63a2c63f81db19c20bbcc53852482e7025c67a8c21175a33dc0bc86f70322338417781730a490bbe3c683b304464e6c4b14191812e05e40c88cf682f3025c67a8bad0dda33f43c283b705de33ec0bc92b318fe24f449d8885100639149178c21065e2c8a177cbad19fa0edc04b8cf505d231fc970893d110a3914c698c20840f14cc1ed409799ee2eb41038cfd05d231fc67c877d012e1bd4c8398e5076e2c8c49e888511be32cc3279477043a4e441978c20840f025c16a8cfb040e4da204bccf919de0bbc67e8791012e1b441858cf313ea651c334874d19f66274b61862b03fe0d7c90c891b10f229249b498d518fd0c2e1778cfd061633e4610835719de0c841b28587202a466a185c2ef19fa33e46778bad0642245463f9673111e237c5d7409785de33f46778cf90dea0c2c04b8cf3315a0c863f6834d19f5025e33486cb012e627412997fe86170bbc67e8cf918420d5c5918cef0ed200342c38ce106ca40542e38399232e466c75c85df0fda011a177ccf905de2c8cc838bac85df0f6c67d8cef134e31fc19783db19f633bc4d38c7f0dea1d643688c21076a220c16c83a12f3a559c05993f30ea6290a16ac7ed12bd081e67c86f50bb662d463f8c211d162eb20bcc20719ee05e416a8cf2840f1ae410342e999f20e343be8b2485ab1afc103ca291759052e3b2877d07620e34181835f0c220c34bcb89592b3e0ccc0a588991232081c1ef8cb301be197c174417987620dbc3e582ef127605e416a8cfa82f30ec41b787cb07221cdc9708cf502f227d43b08cf906061df43a242ef876248c417789a919f50bbe3bb9a1d248a2c8a16ac2d525c233d216ad94702f31e64686400985de0e2c18880091b0a0c2c1908d8280130c446c1800919420b546bf86f71b0205e46b685e530422f3c7458c3c85ab0c440048d8305aa3282188cd8106ce36140048ca107620c4459e877d06be5e5c3b48bb9066666846bd4311874e0bbe0048ca11b020e3418182ef1b0a1df4a858bce85df0bbc6c18329167a1b6c3e38d81001232843f683111afd0ca61778d830652361419d8d7f0fda255219dc2ef1b06253c6bd86191b010ca60048ca107620bbc6c1894f1af6002465097971b010c86004833b19410bbe1778bcf12564934004967319410bbe35a8d81001232843dc8a3126d22cf405c9579179d0b565e780718d720e441d782e300e2226c48183e30bf66212038c3910b29002603882d50012255403882d51b022f3c3f68d85320e0c8459e42d580e20b541778d8485ab36045e783b70f9601c41af82d480e30ca4038800925f50ca66c18b3d1b022f3c00482db073a28c449a88a1235e4bec61e4009979e00246c286f107160e941d08d83167a0b6cb358329187900261d280091b8a35fc1b184e9084234da1b1cd83179e0b8c373838b0ede4742004c0091b010b566c28d811afe1f144ea8d7a82f305e46c282d5134e328219dca29179d0b5616a81791b0a0f04194933b16790b560bc8d851c1a01c459e9907179d05e62998009940205e437d879100120cec6c182d530424bbc61e999119410b560bc80090676360c6b682d51af60d361cd941724310b560bc80090676360c2f385bb19e21b3c6b68669012e6274a19862b03fe094c0f8921905aa246c6508879306505e65008d6d1afa0d9c6c183630b7e179c1a68d370b7633c46c1876302f2328490c891b30fe200ca1e8b3c82f310643758d830ec60e441b488bd126250f4b378b3d0d1202e425c84e102f10da646f921886cf0cec1774363940235b46c18763069a1bdcc108c3d0a6a5204650891b100650f4b3682d116790d366c187631ada35fc30789291a6d0026004944105de1fda004c6fb1afe35b42f38d37057235ec1a6864f313a6064a1993fd1b0616ec67886d50c5600249f9434d9a6e35fc5008d6d0f020bbc6c190e12b361c0a177cd7f179e36041778363194210b41e28c3d2eaa0d321b1cd7f179e5c346c0434f9c9a221a177c34f1afe2f3c6c08d6d0b0e2804177800d24220d8a177cd7f179e0b8c1778d36869f35fc5e7834f1b02179c2f28d371ada0ae46bd894f08060d8eb868ca0869f36046bf81890bce179469b8d6d0572507c6bd434da39a35f219dcd810dee1fb4c568c3d120e28042c3835906ca466a199c30307620e34d088a0486431df4c72893b10060c846c198d300e10c46b868bce82f305e41af838d277635ec26682d92ece2f3a0bcc92b249a59cc5e7407184ee1edc61e987f02ea4cec168817907423614a0683ab179e33c4a5d87890ea61bc41998d830db60c4449f893d117e23cc4428e451afa01c469b85cb199e56cc6bf841333d50cce3b786c51c810cbe1e0933a865348bc495920f249a6874650842d1c210c863dc876f07361eec185cd830d8e0c2c59e43138ede1cc2185c30b1256483c9268d83062232847258bce8623))) (q (ReplayFast.packedGroup 6 0x2e5c2ea81dd83ba2e7213acb99174a388449e88df0efa108a0fdc5b9173107762d58b98830b1444302878b1cb104ceb0e90ea819312745f8406f826601bcbb1818501920bec38085271df103260648132830b04cc0c282fb001104ce099806e830b01bc3809247019216ac15540c980de1c0406485e700de1c041d387b101722974c9c80c90e8e1bfc2c5967509c626cc0c2973482671c04923411394a6295c6c4814b194d02c693a82ba804b0094850909f0be2428a037c1dd061604ccbba806f2eca0e9c36d81fb0dea09d469398dd02ea52ec08995672a061d643a980b108fe0fcccf5427580de5d9413a41fbaeca5dd403781fb04eb16ac0c341fb988e36846c78d970ca64ef45ed418798be14a46ef406f83f661dc3d8976531a6061c13a97750f5a1be415385e3129a01bc54c84650b56379465681731b1e2f6c6cb86c12ce609bc94e42a78ed216ac6bc8cad17b60a9c3c094d124320c0cb98427583f661dcbb28275001107eec699765074e07ec2c38f5f15e217a48d982a70b560e3466342a7871a32b20fdc18731a65d941538009195a07ec155c5ad02e507ee0048d4308d6170c1d380b932721d2c5ed86f30656625c18481e103f6222a153c18731a65d941d387670b56331c15380b92af22fd2153c5ab2eca09d62db8d16830f5d94a72413383ba0c2c15582e9030e04cc34b85ab17e104ce15581dd06160ba417b818702661a5c80e4133830e1a5c194406f826a1e6c52686b104ea0a9c03781710266497cb164329b0ee3be2174c2ab061607741d386db05d217142e583291986044c6aa4329868e061c1d386db0b021d9c19d834b02260ca45df434b98220d643d186f117390cee0c387670b020d1cc698b9d06531bc44f642e983ba0c2c155818705d20ca466199d908490ca60ba94b885d3077418582ab0b56061e1d380090b8a0ba419485ad02e62974c9c98dd30ee328c3a38b99191e675c90583b708d6193c32981871742230418496fe86530ba465498dd1df10ba600483290b5a0ba2194c0090b8a5d941d3993930ee1d2c3b08321076200242e294a5127648c4ccc877d030e230418682f70e82394ca54857317762e0c2cd86930612222a190c2f717ad0aae0ee830b2eca0e9c19080092b92171419483b10fa224ec91882ab03c21844805432986160c8400481dd065216b45c04329874e64e4c6e98770ec22e6402299d7069632a2190c1dd06160c8419d85ab06521d9c2db83db31ba61dc5ce99d706970edc4f6434787560edc99d8b9c86530c2c19085ab19866374194432186160c8419dc5810aea16ac6d3432186160774bb2833b15e20c842c383a7071a46ca19dc1dd30ee0ca62db8b808643077418597650bd261dc5c085b70641044e0ba827702250c862d6800886170774bb283a703e649140bb991d0e8e1d2c3a692370b0e0aac2d181e903ce16fc0dc81bf06960a541858b8121ae1f4449d923106422cbcb39804486430d948be85b724590c2e1b285872fae3d7c8be4309882656cc25c817309c202e452e983c85df43347e791b483bb0e9c923987f06f607742c082ef0b0e0c24a4993f7236a1d1c96e850323e60e345ab43098a4e0bee92281770bbe1d2c2d142ef83ba491c1bd987f323a0bbc660820b18b2149c57442ef8b560772162c5df26510776923987f194e0e9c3d7837b0ed20e3418181dd0bca177c6b98587294600243c092191dbe519ca6a41dd86f62f541af8769075e59ccbb3971f126e223c16c81ff110a237cb979219304254ac7078c4081930324aa68a5d01721b6caa58b38819302e41d392f71a9e5524485408382e60b1466c83c701061e5438086d905ea0324c3d94dd2c3a142c69d81dd03ce07d4ae581b904ba4ac41a58b390e9a0674c9c40c9878e020c3ca80c91dfe5d542f28135010e51b493940c98e020bd41e3808331a61e542c382ef2a92415c18480c905f61164c1083e5214a339c9458fd686133de42fc8b2f209e0ebc84542fbaa920f1c3ca81e90372346c59a989d10290bbe1e386d932d234ec0ee81b9068e0bba0eecd3b078e1c04c1083e50b0606744a78f210cee0772177c3c70f2a1b643d887db03721acc23783088213042408d42c58e02336405a42b9913a1ddc76542b582e60ae438087cb0fea1b64992941f056a0b1430c8ca2856b1c043e587f502e65d8c99282b916260ec415a42b98e021f2c3fa82b92ec62d1215cc6d9264a0b1465442b586be27540b986d9056a0b14b868aeb14ba2f4215acca317322974c838b1283230ec41db8b9882e7025c3808173175a0b8c0bc82f50fea001a0bcc19118fe05e467d83a304ee1b6c0b98cfd175a0edc04b82b919e60ad467c42b9832231fc0b9809702f233ec38087c4832305cc1748cfc82f32eb404b839b02e633f41db88c319f105ce0bc809719f205cc67785870e0240540c882b918420d641779601232e17042e380091e8a3382177ccf9057230841ac819102e640542c3917d07662eb215cc19102e6405404b870119f2161c4a38ce10a0613a41af918e83230d940b9901502f2025c38087f719f233bc2c3894719c2140c27482b919e65dd4782920122b505e604b81730b0e1c0480a81890bce33842818e0282e705cc670817919f105ce0b981e1012e2eb417185e50e0212ac27485030322647400485c322ba0bd4894987f074e) (q (ReplayFast.packedGroup 6 0x213c3018e7f0c4e0cec945885d11aa216c719803b00ce3b540a9804f00b6203406782391dca198c173986d1d49019e19d8067053638ca033c23f1dbe111c19d83391da2044474a832300b61824302852f025a22ac44b885b106e08b41668e190382019a19dc1111d2a08fc76f83230c12181475b82430452215c42f928b1c660cec76a833d888e04b219dceb702223a5412183230c121814114928b1c660c5c73f823f1dbe217446a82a11dca1174311973900661032151c4470a561002150c6050c061e74128844f0cc904461a18ed1067a3adc11f8edf00b6181430181111dca1e74128844f0cca23bc453885f07a60f447348ea52516054407982551c66010418b8e7f04a60a84704812d1daa114422c8ed91dba0144473412d8c0e180c297840082230d0c768833d1d6e0d3409a811082530c5c73f4111867a3adc1a283411c0204443a49663054504461a283411c021d2c0888129025a3b6422b89ba825304a476e814981c2035c1ab8e688253033c0948eb0825b04b419e8eb71c02052476a892d054739fc9458181862e38ca0a4c23f1dbe1104028805b0c0e180c01f806b112e1004297928b1c6504b619e8eb71c020524124824d022239fc75281f10c7a04b40c08252825b08fc76f855d025a3b8c03b85f11db90606151818107ed0cd676e80f30bfa39a211fc155067608fc74a833d1d6e0524128854d2d8a3b9211fc33b1c02090c11f824506c63adc73f8ee50f3615342ab833508c618821b1c243048a0d7675b96c71dc90cee9458e3300760554191805b0c12181419d8e95009e08a442a835d1cd204d41b18e1901a6550c400436386ba4a2c0e081a486bb0c8c304860506763a541148857009e4a2c719803b0c0e06b472b80fd0ffa023c1abc1b51c310cee19e83431d6e3b4419d8e69035a395c0aa86070c0a0f4475280f304aa222411981b51db23b745048e18869f165c004434d87a23a921a5c25500d90d1e2ab8ed900a2016c03284432db10cee1a18ed1067a0f4c75b414d81c2037c76e8ea504aa08ca0a4ce01048609441248e951dca39fc1a083450835019ea9b8e5680cb181c30285330aae3b64221841e80bb09041228ea5044a3b9202dc05b1cd204f472381431c66052402e405b80b606b4723813b031a38ca02dc05b00be019c3038e5700ca3adc0a68145027e3b7c7198e47037240e477181b50a66155c70c8ed9001f12dc007406586ca016e02d8edf028e05040a68e331c8e017614d8eb680b70194723813b1c660c8c02f805d00b61824303818d0332395c7048101011a1fe43ff8817107e5a7c0938ed50a662372195c1991c110196191805f00ca182430281ad036e06d472b8ed11c32023c1958e95045220a449c432b836a38640dc8ee3026a0cf475b81451c6606647048d471aca117c76e428d851a363a0f1c35d03c60f82194c6e12b390376296953e8153023406e80a886231da41d8835f13b10c2e1d8826d071e63da17dc21905f62402184c813123265f217dc7ad08d639b215cd67315f50ad62d5828d8c26164c15c828d195a1dcc35f839506062f6c1d78330851b0ad42c980271b462d241cf82090ee60a345ed42b585a20ad215cc07b1b450ad62d58173056a16d46d142b58b56184c2c9807b804e01bc03d420383be076407380cc820f20ecb0540838f1242d2013c083056a009c6ce806f31a62d0c5ea99d518820e649244027b1a60e9415a831100de041c5ed8aeb17062f5c2e28e2d33a60c043b4893d28de21ec442857b004e0dfa083d22d00de041c6d08b452f5224ba083c06f020e311cc838afe820f1da4916806f0d9a080c2e2990728de041c2be420387662d241cc94b528b60ae46c741078f060c0403787ad04061d1c3cb993902e611a417d8309320e67440838b4086130ecc5a48d091b2d0bee34186f107dd080e1d982030d061a4437883ef16922f14a5a8d8e84071e0c1d9830104062d24a5a8d091b1e2f146cb42038ed2641cce886c9127a193c4428203180a61c45a042b581060e9415a83c50f850ad61bd835f00de2d0c1cc83a517aa0bd416d912f31a60d92041c06f074a0bec15a83113116336438082f50e2e362c1cc835f225e0d942d6808285f70ad438087c51b161c5c6c7990717a10ad615a870105f6071e3fa81c685f70c4417d8b450612020c57f8cd930ea2baa184c31105f62d1432d87650d6e1eb4276846919b22bac71d86e7120a23dc46f82692efa2bfc1d293a085f70b9438082f505f61b9c135830901060e941b2922d073244ba184c6b70c061eb4234949132c50bee30c8bd6856b0c4437187cb0e020ad43fa87cd0cb624fc479957f264a05ca15ac6b70c062d1415a846905f6173c6ba842d17ae38b4bd4921e85f711a437186b70c061eb45eb826b243a6742174c06f16b905f613e817d07090aee848873285571fb429342a79742194c32a8cc883f707ec5cd8ba50af61e040ee82a7175217243b4921928de24645bf920f260e4b0c3e8932117462e5c1d58ba108ee17743378a5509fa07d4020817702520762153c1dd0bbe628c5ca85b7173109d63b195b9287907ee5d2927903f62e9c13a8ba900de2b941538ba3174a18645cf839906be1da417286bd0f264b2c5d086fb3326193c3998921124a23cc45095bd07be60fc5cb42a784ea2ea43c981fb174e1794713427584ea) (ReplayFast.packedGroup 6 0x6c07580f11c3238246e696b1058612ac74a973d00663f1a00bc839002d006e0008e470c1218140ad821504b23adc4758e94802f0004723964306460d54bbb8eb6802700142248ee5088a3b742238edf112e20dc0008e4700b601dc0ad88691c6500160028e69114a20e40008e4700263b7c0328e3302b6006c06f80e1029a005c7528edd1d2a395c16481eb1d6d006e01f889700263b7c0008e47009a016c035823d00363a9412692911d6d006e0008e47009a016c44b803f00d608f40098edf00ca38cc0ad80051cd2229441c88af10be08cc76e804b1c3203a45b5888908c63b6477296ab1a5a092c7718e951cfe07249f98e570646006a025c0131dbe0194719815b1152206c45288af007e019c76c804b01de385c70440678c0e1814258841c80cb225c41b80011c8e016c434405d849a093c1ae401d8a7a256a00bc0d903263822009c0050bf239a2002c8a5007e005c0028edf0a5e004c71940059156216c00e88a91036225c01f80011c8e013402d80a31dba001406780f301ce03b40358ea51c32382402e82472cfe3a5473f828104a500160518edd02be22ac42d801d114a22bc01f80011c8e012c76c96ab000a3b8a025c89711560004723804d00b618143018455111208f403580d701c638647528f4b20de048c12d8ee51d2a3adc5e18e7e803b00047238605088e1114224843d1dbe3b747728ed902be03d475882af20c23a5475b86811cfd005e44b88370002391c00b953f1c65005e452803f00270004723804d0c12181c0cc818d1c12395c04681010ff100160008e47009a182430381b3037a395c70c810100c9000603380131dc6005c719810500023b642b085eb1dbd00060028067002e38cc0da8e19207214cc0098ee3035a395c0008ed50c0e10f400780d10655005e00281ad1cae05440008ed5007e182430380fd036a3864025808f0ff21ff44528823067a3b7c00b8d472d4a115476e96e11db1005e0008ed50c0e00fc00281ad1cae03f40da8e190096182404787f9114a0cf476f801711721814299855712b63b62009c1b9000b000476a803f0c12181c734928b1c66001477181cf03a2071470c8ed11cae012c069808f01fa66943fe8823075e5952002c0051cd217d42f98edd1dbe117c7634005a51638cc73480011daa019c30386050c0614cc098812b000a3b8c2fa85f31dba3b7c77485611db2014421e8723116222bc42f83ff090218b4b698ea51dca093c46b4005a51638cc0008ed500b6180c2a981c50ac63b7c72b8ed90a5e03f414f4001800a3a940008ee30372074405f8e688003000476e80130be23b7a009c0131cd2000476e80051d4a17d40a9401380023b740028ea500ce18243038605035a06dc0dc81b51cae3b447718e1914120b1c025808f1db203142b0882301f204143fe803b1c65000600080131dbd000622c8111000200ec01c8e331c12053c078804080030004772844f000a3a94127801d1cd206040964001803a39a40028ea500ce380409b80011d2a04a476c8149030209341238eb71cfe07c4a9e863f07e1052601e81491cfe00ccb9c418180a2037c02d86070c0a2004457841f0a72054e77181d1017d052601e80391cfe3bdc704412987da131430e8128800309040004137803a39a4220812d9db20fb4a9885f31dc504a6b65864103ee12f43594111800a3a9400e8e6902523b941328110825308f422780011d2a095c088c3dd1d6d000606f805b000238640e680bf87aa3b42000c04f0c121814161822710aa21644008825000202fa032c08f0ff1007622c8c9301ea06b472b823d02a2001475286090c0a06dc0da8ed11c3203541639655104a216445982271d2a095c7de8eb705423b92002c6090c0a001422c80f7003a3adc0888e6902a2324c03b906f047a3b9474a80651dbe0a84476885504520c940db8ed080cb0194bbc4111800a007475b8067022240e471985f91dbe0bf412d81288223001400e8eb708b201942fc8ede80cb03dc0aa82fd00ee41bc11e825b1dca3a540328e7e803b098400e4005800a39a476e81110bfa3b7a088c0051cd2044475b8edd02aa116c0968ee504c63d2c0398e1901de38242c686070a66154c2ab8ee31db2417c41596b8825b0554070806700b618243038251089a04b473f825b00822dac0778e191c12012c01c8e1301160d1c3fc80f9026d04b61288067007a0d1c096400582223adc03380051dbe116c112806d06963b947f5825b1d2a39fc032812da0720602032c03d0c0a180c0328347178622da002c0f302a2044475b8edd00b6112c002906f00823a5411e826304b6013c7728e7f054200f446a806b01ae0d5a002c60708ba11447728ed9054223b4457800503723b8a088c06702a6502a033c23f1dbe044474a833b02a6019c76a812d047a09141208ee51d4a01cc03b8334825b4a2c719803b00ce3b5419d81111d2a013c11f8edf0646016c30486050452216c096825d03823a9400e8edd08960524406401d88b203dc00e41c1867604b412e83230c1218140888e95045221549458e330076019c76a83391da2013c11f8edf00b65d2476e845919260f54734412d8646182430281111d2a08a442b884f00ce3b5419d8153047e3b7c3018e7f0c4e0a04096844b089e3b74772807704ca3a9477382871c1104b619186090c0a044474a822910ae))))) (q (q (q (ReplayFast.packedGroup 6 0x12e04596b11b9a029c25582db330e03dc8a14017a7ee5a744aa9678802b012c032800f206e040400a805b002e46a202dc05d236201b4007903711ba46d40219667215e0a748d54017809606647ad808d002a003c81b810100ba46c40368067102e21140b58597236e005c02e91b1009606647ad849301ea01b40ab800f206e01340a09667088e14ac8d584530986010402d8eac80cf124c025800f206e5a7cb75805f01b63e9c08f81212286019c0de90ae80cf01748d8804b001e40dc22f82c9069607ba00ac05d236201b40258015002f5de48da40159076211c00a8fa7001e40dc080804b03323d6c046816b0b2e06f48db40158096005c0688014802f023c0079037028220fc41d8101009601748d880f502ae0134033914300ee46e4a5890e904b6010422c8453235246ac01f83eb002e40d43fe863101ca446a033c00f206e0504413804b00ba46c407a81572e12446c75891b9089e093c619801480bb026c7d380d700ce419c007903700ba46dc2cb84b31cf1017604d8fa701ae019c833808f00fe01b4007903711ba46a4054805d1eb65a7ca8a8a868153012c04d8fa70b2602a4b6d80148153012c03f809b1f4e01b425584b10bd246ac0df810a8137012c0de800f206e019c8338101009646dc2cb819901523d6a03fc4e124b901b6025818d00fe46d403680938bd646da036c00f206e419c080807f00da46a4299804b03323d6c04691b5001e40dc021883b1032016cb4f407f80fe117c8d880930bda46da049c06d00fe117c8d8804b031a419c007903703323d6c71c8e9102e616ac840804e80ff0af4025406d91a6012c00a800f00da46dc8da8533009640dc0c6841120cd01b602e8f5b236a14cc0258065001e40dc080808d008620fc413804b02ae06f40df8fa7234a03446e68939058e446c8a180f304aa404477a845923565a148d84067831a012a032c18d20cd01760cc804b9e56056c85885fb0095003e03691b7001e42c40328155001e42c403691b70bea012eb1d91b08037036402e8f5a801f01b48db800f0bd646d200ac1991eb5003e05f845f192603d404d81ad20ce01fc2ac85570a66054403691b7036a06dc7d391a50126003c7fb816f0b2e012c8d291ab22ee019c112906f2bba46e488d83250c66315a007cfa708be46ac08a8015000e0354007844323720abc12f9177062e43a200ac26100364ed2007c03b1f4e023c11e80510182003c4128015101e05148bb826504c2095c8dc82b1138a446a05fc06d236e17b48d8409b826a01fa049c06d236e12ac25b8df9235501fe03691b70bda5de48d8406d83724a2c0e281a480d70a0413c4031a2ee092401890e880d3206c454801c80cf0f44003404b84ba012a032c5f3236901760698fa7012603848d880cf019a17bc26591b6806345dc7768243049a094488d9143006246e202dc0d1009f06f47d3404ba1d2095c88d81ed009e09948dc808700b2001c01e818d0332419c7ad89a3011a2dcc40d881710a25d0c31391a90c264a2c81b81010ff20fa4206401d87d610f41fe401b84b601b2009c04d0c12181c543808f310d001624d845901e208ac74295e68003000472380131c6603ec0028edf00ca010c41d80011c8e004c719882f000a037476f40058026001403381aa800b006c70c80051db2019c70480011c8e016c0d78e57037a031c771401b8c0e18240008e47002638cc07d804b009a019c704808b0ffa20ec41187f9000a3b6400e805b00362434b218dcd0a66105419186a1043e3a549f98e7f00ba092475282c91d6d006e0008e47002638cc07d804b009a019c00d8e08800b019c70480011c8e004c71980fb0096001476a804d0c12181c1f680692d5a14cc0358e1901164d4a035c07f000a3b541f680671c120074b4b8ee300d25ab42999521090201aa03fc0671c1200740028ed500d2380406c80db01a254847348ea51c3212547dc95330ebd01ae0098e330002391c486883b0bde206473496bb035e395a034c0011c8e004c71980fb0096007402684ab098e386400dc0d10116006a033c0131c66000472380671172210c03f4067800a3b5400e97271db2019c77284430c0e181420e84ab1ccd019e00e80051daa03c40098e332d1e39fc18b8eb702c20882009c01302b658ec00e40139dbe004c0338e088027019400e80051daa000472397270332064c76c8e691cae110404d8012806354e4018892c80cf17e4734818d1cae019402580011c8e013430486070202023448840658a6600740028ed50002391c29d853d1dc60a7476c404b800a3b5400e803b1c6600f473f80391c12012c76f80f10936181414884590002391cb938a69200a52f476c80491d323b9429e8eb70f3a29da025c0f108b2056c5348040803b007473485fb1db900760028ed5003a07e476f401d8bee3b7200dc6090c0e37ea009c6070c0a14f420f400580263b7c3018607000a0a8a00bd66709ba0072009c0131dba117c00b82bd1cd1005e0098edd08be005ca098eb6802f004c76e80050c0e180c00b848107fe112477283dd052e3a9200bc0131dba0f7400b8ea4802700143038603207e004c2988e3280270014303860302b6030c772844907fe58ec00940178c5a3ba2009c4891db9001645588a510b62084002843b00d2111c2228449087a3b7c76e8ee51db2004c75280171c66) (q (ReplayFast.packedGroup 6 0x14cc69891d1995006600c8034802707cc1af806f323a650c0a88f5f002632b464e8b2119760364bed85c710ca24642db88c9191a3524cdd8ba10ea22ea403d97931995004ec8e806f3286054400985bf314600f40a98b54807b171c6a185b70299004ec8e806f02a20d7c0098b4916aa5f6c48d92310571004ec8e806f328605441af9661179601bcc8e81511ebe054c90c891b10f260cc102803d06be0c0c3b4838d063e09b491883792cc266643d7859317b603f490c89191192248445f878106be1da4288947b252e045c2a38309023e004c20a86950d1a20fc25d84eb2511054e1af9661323a2fa20a8c1510c220c341d885f31d3a15f20a8c77d2122485c48c920f31ca07ea0a6c3db19d9052e1ed8c8c824716ac589410b8e020bd4573800681ef622c2d5804a81e71dfc08540d996420e641af887b11be036490b873307f21cfc32789d1228d036659088ad11be48ac90b8ccb0ef61dfc5d0807b8eee507c57e87f4809703cc0258cc3197a01ec663835f024601bc36687ed0dee2c5c06c82090012439c2c0987b21f101ee03780f7162d012e037807b00ea012c6e4990717d501d60138b5d06be1df4cbe8919241e6394577404b80f60e94013807525f608241cc860300961eac1b2916f18b643943c4830128c6086c470852328da45ca03ac39906be1df4c83997d123621e403a92fb170d01eec69807b02ea0f14920407b830e01ea079c0f3029620245f880f3029601e432782cf10120824361828102fe184416c8bf5095247fa0a5c0f31b920d7cb308bea81e703cc174814d00de2d844b489670296196c188414d829a01bc5ad970d23fd053603787ed315200241058b028293352c69a8c91041630c20a2d19f0b2e419209bc30b1a7d04c61d887070e2e55945a2406d80da388c8ec412d8ee2327a094c3b1076e0772091c1231985044e089837a824732f4660861900de2c5a090c2f51bae001a088c2f505e1042e32a832880431e1c2e98020820b01bc58d40fb83e6009a07cc3b1112903dec8381dc81eb1af41c5850681e701bc38b40ef8e020bd2076c5df02ee4fea075c20d00810186030800681d33d9c1c8839d1625017602e902f206214e481540e597aa0b6c5a140e386f62d0c58d820b160d03860808e7281bb086458695bc81b356349c2872881af1c5c15a8b60819f09ac5d2405380a6312cc8e80ce80a7014c06b8c6480a7318c0298c6101ba319c3f6857b0a66161c06c40dd987e03742d58c5481bb30fc0f999431826425c61a40d9a86a318a029c05318ca2e2463180d92e1a304a06cc1f3019f31542d58c3e80a7033c0298c670bb62e240388c1280a70364037871701ba304c3838053184d036606e8c1318ca0364b8240dd8f961c0406b8c65074a01bc38b83990fea003a06cc92b241e03641db8b8881b3189463140d78b7230fa067c5af18a9031e3fb9336818b0d7c614921881833fe418c90ec817f0eacc55407d8e0201f2054d2ff0b5654aa051c5b30b6a05e204dc15d11c502660ba81a681270e6c3f7800e80ff1b3c22d8463213901decdc9a131a65008e3d9802280db14b47fe406785ea0aa2032c3a90d1e003a031c64d2f12191a030d05b0131017608e8e4280b71c04210404fa422076a025c76917f900c63d7833680371ebc85e4017873e2c0a00ad0bb019614da007c031001e006c858400f802e003c02590af009e005c8da800f206e012c29e91ab215e14cc018806300c200547fb813b01ae03548d89143053a114c2618d1b2e8a46a402c8adb0e0218c443491b93236199a018c01724ba005c8da8093002e46d4446803100b601748d58453002e46d40079037002a3fdc09d804d1dda03d468d85050d9e120402585330af250cc2189745099e46a41f486f51d5a3b04359804102ba45dc1268251276a450c8dc829316ed017600b91b5001e40dc29e804b8096016e00b91b5002a14b47fb403180623e9c00b91b5001e40dc00a8ff70956016c02e91ab0a7a23e202ec017236a130c049405b802e46d400a8ff7001e017481b4031802e46d402d91b70be246c407585f32162003c8579037002a3fdc07d813b00760134021883b107e20bc03292890062631408c403188b200c2032c017236a003c81b80151fee03ec09d857f023101762bc857f2a5500c611e803102ba010202dc1bd002e3caa025c00f206e0054a958ff6802f003c81b804b236e016c00b91b1002a3fdc2fa90b102be54ac29985410aca46aa025c05b002e46c40079037002a3fdc07d813b00ba012c0d7818f1f4e3a347ad405d802e46c402e85fb2161017602d80172362419c0079037002a3fdc07d813b023254bc4168821108a06f40df8fa7234a023c02e83b91bd1017606b965480b700547fb805b08b6017202dc2bd009742c400a8ff7002e46c4007903701f604ec01d85870a66048441f85f5236e153c8d589b706b663a200bc017002a028c0d240178096063c7ad80170b0e14cc0079037002a3fdc07d813b00b61204090883b10325bac0d78fa680b707f4b4d404b8b0e14cc00a8ff7001e40dc858952b0096016c7ad849b00bb14c48d4405b8902003c81b80151fee03ec09d812110762064b75805c8097161c299800f206e00547fb80fb0276048441f882710762064858801708be016c7ad80d9009601767d381c90bde46da02dc1fd2ab5) (ReplayFast.packedGroup 6 0x434c238804533761d2c28787510a3e147400c40638026326200cc0530a86104c366801908322e8437a816700c61914bec4053802632da00cc543082610645d086f5340e2bf400c401b814201bc0f9991d003666ec3a5875101e603dc07694e10026368466e8b7b18121ebc181880900a637ac57e8df481ef05dc00d86d908e2446405087f481e70284ca180131ad503b60098dc0803764740f980a101da16dc0a5801b1a61013e3bb86d3009d03b60f9806f0142650c0b9801301e502860509943314a03b43f685028143177c037991d01da161c3f682f501fe03dc05040ff802649a207bc5f70bda458a07ac2f50cb2001a079cda1168a04dc65440e3991233a469840df8026362c5a28ca90c0209b44f8957c81b3004c1bd40d787623d7a057cb5116f62c746908b4480f71fc43c987e680eb16ec2dc809680a7171c72d405184da0b94b3986e701ea2242027cbc52f8661aa01dc7971789004e00980510076176c1558026807b013c006403b80a20d7c01e801b002601bc006803b020a325c1cc80530bca64740fd82f5198209ac16d86f30f5a170c235837d226e4504664961d29ba0d943de87bf302a04d4b2e81f5015d014e009806f001a00f400d803b192e32d42bd80531982177cc52858714ca2842029c5ab194d00ee009806f001a0d7c01e801b0ed200ec588805320a62c5449492190b8e2e8449086fb0f220a3c58798a501ad014e037800d162213a42f2991d03f60bd458b82e30b86457409991368077004c037800d06be006c3b4839905ca1af430c80f31742014c01d8cb1192a4864acd82188077004c00d835f07321da417286bd01e62e8402987910df601bccc9803b0cd619b40fa40538f221bec172975503f60eacbdb403b8026006c3b482e506be1af40798ba10df61e44cc9864f001a00f42c38053192215ec01d405385ca0d7c35e8219120a237c15d4051802603b4009801b007a0d7c343806f001a01442f28ae9031204841b28c970b86467a028c013003600f4343806f00a22c540358cb480a3004c00d803d06be1a1c90c857b12322324a0f804b29fa104cc6d961d1dae5e64a1682a723f900f600987ed0d0e0d7c00987ed31520d9400d87ed120e4244c6d403b80765874a6e92010a1634ea01dd1351fba437c8c7401b80260dbc01e835f2cc2006c37d828100760144006839305ea014c17298f3075602ac2c38b2f226a44fcb0e94dd0f7a1efc2858d3b22b606740fa95d92cba2ce2029c36f17aa48fcc5a97b480a362b40358c2480770b54597807a8037036403a858706be00f4b308013050200341c983030f5e1da400d82d900760c744e881ff050e014c3bf80df2946485c48d92312afa4e541d580510da61ddc913965d22e63d5c8c440df8fda01ec25498a90b0215ec327983b1875014e5fd807b0b021c6a01dc0d900ea00f4009887710fe4934492957d24320eac01d877b0efe23c46d9403b86be004c659997d0c9e12a46b9401b81b201d41af8013007a0a0400683030f5e1da4c799585149e0eac0288777003607fc01d405180a61e544788dad2946356c6c48de30b8e061201dc0d900ea004cc19887f124a4864c8694a31c5236ca00dc01325626254327845d0036177cc5281772fbe169200dc03d2b0a036403a835f2cc2004c140800d07260c0c3b480df0c0a1dfc00d8cb31242246c49288e910f2228418f831d07ce00ec1028201028607940288e0b00f6519c6a940518efe1bacad0863700a2105ca0440df97a6160403d85ab1b9d036603a858706be00f4b308013050200341c9826d06061da417286bd0c324ee407981ff01b2177c071877701bd038e02585ab1b0d037e38085870da64ac4913826504c6552489a8eab226503663808bf70da61ddc958922704ca098c89a85eb226d01d61af803d2cc2004c18187af0ed21e4c2f28e27323a01d417286bd01e62f4c2d58bec80eb2fec5ea8bef0c0a1dfc2898308807b004c03a820b00de00f4b8685ab15de177c0bb9329078e2b8a01ec01306be01d42c0807b00de0c0c3d7836f0ed2038c1e380d9323a00f4baa8b5b2ce62db4289948881b3082c0178b370b020d7c18187af0ed22d3c2c387810a22171c1848f190bbe2d9a03dc7ed0dee62b4483836531b501d6009806f00ea1dec3c1877f0f0201ecb8680df078e036447886fb16d9037e5808b070bca564a06cc3c7302a23c45a7407b80de2b8c1e3807b0bca2cea03dc3e515e501d6037807506be004c3b4970d0f9e24dcb8f9767312e59cc16f82e10c9e07fc16c8143111e4ac4254871712f2197c63e80ff102101d60378aea807b1794ac98af480271da401e877d00de0d7c00983030d2e0e34308830d07620ccc4ac959f0e8a07fc43b889912320c7c1ef8cb301fe037c127864f2ef64ac441985f310e63a7417689d50e2d004e037801300f601d406bc123162d01d6037803d002601d42d5802680f7004c03d80f7004d01ee01e990703f500f601e877706be01bc06b807b0b0265f4399877b0c9e4ac40ff80d90f8a634c57e82c081b3004c06c85ab198d03661af80130ed224dc2d58bf480f70d7c037801300f62d24b308bda81af004c06b802701b1035e2d580d681b3036448d923119c903660098c8481af14a448d92310026317cc699873198d01ee0138cac807b004c025835f00de0a3415a80d70a52))) (q (ReplayFast.packedGroup 6 0xe6c135876f0f2a484c3c8877b169a2bb41d982230bb60cb49d982f084d70e6c17687910f261e54626860518a21ea40318b850d8e28c4376826b126600342ed88f5186211ac62442ed8ea60e84176944885f716ec29242f19cea16bc5a5405184820142176c7d9001d0ba66a48ba085cf16e40b9412d82e616e409642e182a60b662dc8008830f054c1cd8281030e053416a418782a6377c1af8a311262237c0c3842d1b565f6c0044187830e002216ac243001d093e03b83b7050502d612780b480f70e4470a4013802601ea063c013018d024e0098092802b004c00a42cf80261ab2160c013085d0af6009853680b7004c02d4037802600da15dc0131c790ae60098c1c856b004c92942b1802667da157c01321e90aae00990c28553004c9af42a7802641fa151c0131e3d0a860099050853f004c18d429d80262c9a14dc01333910a4e0098ac48523004c5e6428f80261a3a146c013081d011e0098046850f004c88042838026392203bc01300ed09ee009913884f3004c75f426d8026647a132c0131bdd098e009998c84bf004cc92425d802665ba12dc0130fcd096600997f484af004cab04253802653fa127c01316e9093600993ce8493004c9ee424780264f32122c01327a1090e00987f08483004c3fb423f80261fca11cc01318d908ce0098c5c845b004c629422b80262fca114c01317cd089e0098c9a844b004c6a6421f802634ba10dc0131ad108560098dbe8413004c66d4207802632e2102c0131bb908060098cc483ff004c6d441fd8026374a0fcc0131b4507de0098bd883e7004c5c841f1802630e20f7c01318f507b60098c7683d7004c60341dd802637fa0edc013179107060098c0a8343004c6db41858026370a0c0c01319bd05fe0098dba82f3004c639416f8026359a0b3c013180505860098d3282bf004c6fe41578026335a0aac0131aad054e0098de082a3004c6ec414d80260ea20a5c01319d5050e0098d2a826f004c5db413380263452098c013185904b60098c8a8247004c692412180262cb208cc01315f1045e0098b5e8227004c5a9410b8026372a082c0131a3d03fe0098d9e81f7004c62240f98026363207bc0131b3503ce0098d9481db004c6bb40e980262d1a06fc0131955036e0098d4081b3004c53040cf80261de2064c0db26dd015e02b827b05060e2423d847d061e00d205fd625034101e600993d11b8501be009980080cf004c2ef991e80cb004c9b4406395fe004c2dc8b0a80c3004c883405386aa4952025c01301d100ee00980648037004c3f98066803340e40ea401380360064009806f168900662d5801b00de00640098b5c804f086417580dc803700ec025801b0026368200dc03b0036014c01d801300de003400c8027195234fc03087ed01b21af4274849117ad018648380d90bca0622029c0131ae9012e01d80ed003200242e28013064100ee2d5805300360184009806f0032369c6ef804b3116507c66187f501f200ec6e8406180321f2c009804b01e6018a029c5ab00360064009804b1b4e014c0308cc3074a2a2c00c80130096018466183990fea662c6e880791286228400c842d22de316ca2d8bf080f3377c37495a7085a316a030c0190026344c030998b1ba203e43f68dde80c3004c00c80c880a70064a0f804a80a30bd4030401b80a6006c0288079017e004c00c8ef900de184c3f6932527ee49b41c583ab0b56037a05fc079056a006a03cc01b00f2004ca7140798fda004ca0f85ab1b150146029805100f2004c00d82b51bd501e60098777017e34c43fa93de80a3014c00d806f001a01442d580fb00de004c5a280131b16004c1bd82e500de347430180cf04da01e417d8d38819f180c1728d1d1932033c17d40518b560064013801306f6507c4a7801300de2d14654805117ad02fe2d6801a814316ac0b9404f8af61e044678921154e150a00dc01b0032004c6ef80a1002603cc07b801900121dd428883030f5e01bc5ae80ff0dee013c6e8860508c2493c4478c5b017e55f207fc01900de042c1bd40f7803203dc3f68d13019303241bd40f78032377a079c777003264e49ef8ddf00de00643f68b5d06f601445f840a18026018e00c80f280a7018c00980a100a503cec458cc280a7014c00c878700de2d7466198d317e245bc4974053b11616ac02940a180c614cc05085ad07b616ac3bb9939071601bc3c385c907621f4449d923112b2687457540a1803200243c385c907621f4449d9231002614cc05040dd89d212ec25c80dd2ddd018e3c385c90f5601bc00c806301e60e3418183b130361f4449d9231343a1c5c70e8515001103ce03180ed8032009c02940af81fa4ec408c40638b56006e0258019815e018cc8e8525003607cc03780190b6e04b2031c5330032006c3e599430fea03b4057850303e605dc03193fb0762161c70591c7037e3eb2076c06f003600643e587f501da13942db81f3283e044c098805281db02bc103801a815f006400d87cb0fea1b64238817722310066c8e9943015e00640098d3e8033006400d83b13286004c1c6910e815f006400d83b10b964bd449d9231323a0dbc3e5806f0026687405740a187620e347129a1d00de2d4200cc1f30032006c3e5991d029616dc029c0131951006600d994326ea014c03192c3127a2334037801b26ea014c2e4994300c6) (q (ReplayFast.packedGroup 6 0x483c13992c303b503963c087d106d224f2065c063085a37140f981c102ea0e640f5990904561da42e28ab10bf251ba035c5ab03ed018e065933b04d6039421680cb2676011c007839b00d62bec185806281cb032c99d804701ea03940e340f581964cec035811881cb032c0ba8047244a0392035c00f048201aa072c39b001e1ae4371823f00d60c4c57640cb8196011c1e083ab01ca0e2c1d0800f047e006c03580638d52018a072c047047e0c4400d82d101120a0a065c04707820eac00781c101960e8404940cb83822e4c0658afa80a308ac2d68136808f176c028804681971dbcac04051848261fc0078d190b0e085417a800705ba07b402883652b82018a04bc5d10b3901fe1cd8132802f005c11940298dba00a2033c45f00fd00ce0ac90f2805b032c15e4029805a00a2007c00f0b5e00ca007c139001200cc1bd8763001e019ca51809706de176c539946f1b39025e09c800f2946161c6b9800900ce0c8c34f82bd0bbe34f453298a5012d003e09c800900ce00cc1cd80e5047e003c07b836f031629cc07a40f782720c8c34f40e5806604e42ed8143194d019e03380e50a2e04e401980f7188236742168ca70762134c17e85cb1a7903de09c80f71881019e03380e582720022033c1391882039409c80671b39039609c8d73027209040a8985904ee0bd40724151827200cc4d38ca6828708e41bd40f5847e176497592c5246a35841d080f5061d04e62dc803281ef145ccd540b58dba1e9491984a680670544019817701ee00cc2ec80b50a2e134c0b7937502861394281830e816b00cc05a817701ef0904c5740b58066145c0af85cb09a605ba019c0b502f203dc0af879502fe0f1c15e816f048209940b394a10b0e106401991e881ef02d40bc87cb01ee055c0bf85c905ee059a07bc3c12676006a018c7690a2a1eb43c0890f0062232c327943729f903262e085150f020d441a4811d06a615144918e1a816b032405a82ed02bd02d606487cb047e02d416881430b6e03da064c323059d00ce99b965f087210dc01980872a96080a060c0c9031a0302064cfe1019242dc1ec8e9b22fd0306060839b006e0e3410080d58b56037a060cff901820c548bf40c1871603241c0826101aa084c06040d586a60e2cacb999a8193001c06a8f5d051208dc1c58acb216e61ec8e3815d03d203248e58139036a06bc81d906b0a7605044b9935518e904e67d481391aba12cc25b8a8f238646f42298aa281933d7401c987b238e057400381b3037a06e4835810f1f52400481d8d5d02820b7c54780c908762a8a06ac23707162b2c85b987b238e05740038199031e3fe4835852d29ce20b441085eb239606f40dc8fa905d20354b2a83232d6e2a3a11bc23722fd044e08983c504b50c86a769978839b212c4138321039a3e942e594e88643212441e90330b921f7218fcaf10bd2467a18ec4ed09d2052a18dc72708b267a2174d03b2a5e3fe2154c18b00ad0396072800683f70ba4102415181ee16ac0a84181855207ec1db818086330e340964317b39e0772188c39b001d0306060800e861f08fc8fb4051848201442bd84ae861b095c2ed839b00ce64740a6806306ca0d542be858722e50c2e03183b3076a2bea184c5af05b108e61ac823885fb26a449d839524fe4cac91442638b8a17240ff42158e02098a081c21502060c2c6e082fd196e39ec5f2410396a20c2c6e0830d05fa32dc10a810306f61ae4184410385fa32dc1858dc1042a1dbc18681031b5e1afc184410385fa32dc1858dc1042a0c3408185250d8a0c265068be482070c2c6e082fd196e0ec417e8cb70616370410a8303061a5d7c3c28db50dea040c184430d85fa32dc1c8821486170bf465b821507220c2c6d398a500ce14946288d750d8a0c141d6876d06622f92185c5af04290bf610a82fd061316bc6d342fd8bb60854121839b05aa0e845a882fd0b7e6334035807485fb0c24495920f05fa3702184c215245e16ec5a882d10a490bf6ce88be4847308e4cc840ab864602ac01e821a815702ac19182ae85e36294119827d8b5603ea10dc0ab0b0e0a9c13e82150436171c17482050bb6177cd10820885d316ac07f427d81560a9c2c3835904fa03b406d85c705d2002412987ad06ca3b0c51042e98bb6177cd1080de84fb02ac153997b04162464464827d0bb6177c157822707ca171c174427d8b0e09f2155c5ab02a909f61ac82a70b5607fc12983651d863b1451042398ec60e441d6997311363a0206ec69901b908d615d8008840708d454740e599b203920f6c175295d044e101987f03da1e54089857b0aea310a0f6c79500c6044c3c8877b0bb600f413e81ed047208cc0f888711246485a13ec5af18b619845184263848212ba101c2030ea216ec2d785b902e651440044203807a080c3eb87e102261e543c8879304fa0aac2bd836504c6431c8cd427d8f2a0962131d17f231a0ecc1314203878a0bb437b81130f2a1e443c98753293642cc01e817505620e241b2825905561a9413e857b0406465c9e2965b1d8e0bcc33842ed878a4cec135c2410169044e3c9879504d608b410a83590f2206843bd8301078a00f411286eb2676044c11483b31a1109ae135839b05d909ae3c9839b00a209ac3b7879524261e443a3830105e250f4c46893312622f845f2937f32461c3c5ef42f18f26) (ReplayFast.packedGroup 6 0xc043c48077025a0c64a858136802f015c096832f0242005c09b405780ae14946af817280af1f2c21680e3025a1a5c0b9403d814204ca00bd907043d004e0098019051e4bec0ba836504b252ec121810f1f4a022402b8097051e02241cd81752976014c88a82c3000e5d3c87397fb01de00f48bf92fb2442120405b812f042a024418f91a10316095c1458f590166005c11181fc816705142d581bf03a265fc853914b000a034c19f4057a5024fcc00390e71efa0a1411d811b053900f612782cd058e02dc88a98b9000d004e01e81b5035e0064121828f25f606f40dd836504b25fcc0a28eb5002500f600c8243051e4bec1b28259214e0264cbf96250bde132c8cf4019803205d41474019851e52b400c83c503ce05f402b828f008e07a401e83c5027202ec1cd821b05e1006614792fb078a044c0ba81a50032026204bc39905390186c52800300b6000c27684e90296011c13a404f81b615d4112404984ca1c64115403180920c2403882a70062013c2d584e901da1734079404f8b56036a018c6fb00c20c2403882a70092025c02382af016616ac07d830508d6170428a86fb0f221da402780310d0a13a437288bf11e650ea059c0db041607c2024c30900e2025c023800903fe08d40aa88d1009207f2030c0613159025e0fd82d903f6025c02d85b31a7d025e2d586b9008e32a42b38bd680e31794030818880930f1c063404184ce0102001c5df0005009615a81ea800705dc0018071009204e43d9802503ae261404b97290b5202743a882410fc500960248139316a05dc00194c10a2e1d443a587b3142e01c4059975d1ff6096401240b3827262d41b2400380060032038c1772eba09b42ed81e104fe01d414d989705690126c8e858680571d8c015402f8566012200cc5e521820062009c02f0166004c03840b3805e01c41628587238a0c2415340718486472a017c1d9005e14cc009824320d640ec2cb80710157090cc3d917f027e54740468f5d033206747fc831505a901c612185eb238d015e02b81a88027004cc41402f80e20b1401785c101460b6415840a3805a0192017c071058a07640ef80e7005e044c2d785bb195e149401680a3027258940c340a3a40a312411c8102805f07fc2e182250dfe02ac017407183b201c4bae9861052609142e482fa80e3078405180710b5e17140c2407195e20b845ee81ff0c6a16ec6ac8525244a05ec038861e8147028c059900c814714ec08280a30486471a082c54120d202ce2cb85c905c1028e22a8d46812f027c2609728812717e47df407fa256472c1668fc280ef61fc005c00b00ee0b4477c407780ee002c049827700fe025c31c82d1026605cc289877d0f5604c418083b52a1a048c09b956731a21d343a9893d02fe38fc082409780fe024c3be876900ee002c19782592ace02cc3a9825d05464acc3d18097127a0024119822b110a237c2bb8c051c8a60e40ff821d03fa193c0c5409784ba09643be8769256624f444288df0f42193c2d880fb012e301414f821d02dd025e07d81f7180a391410e818b01e501fe2dd800b05a205cc13b863905a2024c3be87ab07420964ab382ff0b6601fc5d8800131f66392049c25f03ba0cbc04b40778742011c0498076812f07bc29481f880ef011c168800b00ee0b4400580a3012e4cec37182d10016028c3be83ab256624fc479996305c60a0a051c2050b5a087a04bc76906be011c16883a1012e024c099409785121df437182d10572193c32a80a302e6063409185130dae0af4a4d940d075605943d180970aee052ca478524857b1d343a9830732a10ae64ec82a387564cea144c04705a20e84049816084ff04b42db82a284eb04b40388baa84bf0e6c1d082d4821304240d1416782ce097a139c3550261096691685b904b1011e3808046816b1c0405a401b8e02006a007c321001d09ae18d800e82231c0408840238046003a033c067001d031e38080c681271c0404940038006003a014c029001d02ce059800e84cb1c0415c423b8476003a130d0ff001d097eb7f800e84b7161400742318462003a120caab001d08fe322800e846f09fc007421592fa003a109d971001d083e284800e8407109c00741f38e0229920f6d30b001d079617c800e839b668c00741c794b6003a0c6c70104bd062ebfe800e830f1c0450a417f93ea003a0bdd877001d05e6b9b800e81230244007416fa70e003a0b3c669001d057e33a800e82bb1c7c00741578e3a003a0a8c715001d050e37c800e82731bdc007411b8d9e003a08cc501001d03de27c800e81eb13fc00740e58e5a003a065c72b001d018e397800e80af605cca0811a80a7014c03585db05ae0d7c035987f00c637142ed8057061a09d43c085af17b9015e0318dc5165d014e035805707560f04029831717260e6c3c1835905aa0e8457d922f04ea24d42fc8c7080a7015c1e0824302ea01ac1b7805306ca41942d785b902da2f5c425882707360eaca7d964907be07840f281cd144a4f540e98fa480af05d406580e500ae2fc2072c5af00d5032e03580cb2676090c107806b0ec61df41cd86c71c3e01ac03185af0b760aa45df82f91761032e99d806b062e2bec518893111be48645f4817b0b5e061a035c06b02320e841688137011208ac2d881f680d707ac035822b0bb6070406582290b92486407289190756)))) (q (q (ReplayFast.packedGroup 6 0x6006802d001604e4c0a80010006006c0ff400180320024005802d0006016c016800b0006094c00c80090492006c10280270ece1e041819219029a246c000890e803716ac00cc00b00060024124800d0272605401680ff01da094c3c0804b01be05343b4800106063d22004c00b02720034c1085bf005a605415383c7128e1e54001817500d60c1c31c801904d2006c07f80e90012036c076876905b6032437982530f024864062821d124224640f0886f11920b4c2a280bd324d006e005802d0006010401a801a808316ac10240358b5600d4432800b005a01ac0068139304216fcc0a82a7128e1e54001815503fe5e4c90c810b123223246a4942103fa104c0b34035801a002c09c802d302a000c46f85ab243207fa006c02d001604e40018035001a629c11a80250b5603fc07498f101bd003601682a70b0e00d4006804106ca096400c814d22e50106016800b02720f1410d4035805a03ec00580030b5608ca00cc38b003100b6005800306110086250802080571dcc01580f8805350cc12d80f5094100561e390390016066c0ca8035023200a400a8f3e8053066c1e38279004709641b290a70bf2466a002c587000a005a00ac11b2fd6005404f809d0045001601683c5078e002c09c80030f6601240149433008206fc0db81e7036207d4029805100c2016412c828f00ba040c02781a9000a488a030d43300a2002c08d814d03520014065957b04b20a3c911404f8716013c2d78763169632bcc298c4880a3002c05c8237035209641b2805d00a1014e3c8823e80a30e2c1fc804f00a664fc02840538172046c24c82b72d9a05e2028c38b0172242c14c82670c9e057c0ae8713028a3692020c02d005250cc02483c5078e002c09c87b3006a046424a849b093206ac0d181cb03863cfc0ae828d06ca0534c4e8163055a64fc020404f840e06841168a3d045100d64c282791f5900a61e2804f0052072c13d4029809e012401683c5078e1ecc4c28f3f005205341478f3a80530a340058119017200a479e81a32cb205c40e1846f06ca00d40b180ea809f01241e2800b078e06fc0db81e7036207d402781a904b6053411b8f3d0136084410682592ede3fb402e8d711ade040c5be82ae809f002c00180a50172067412c8365051e3fb479b834f22e90126005811b078e04e40408087271a03d402484a101720bcc07287df130a0674009825924450126040802d0016046c07a9969019a0f1c9c68087010a0f143d9943300e6101c0f680cf0fbe1f6450b82591cca01740a4402780f601ba010ce91002d00461c682088017014c0058011004e01440e040118016014c1d8804f0022091cce1893b246200843458e528043008400583b1009e014c0088247338624fc15585ab11e6099410c401b8b56045a008c02700a6006c03080b9009e002c01080530b160124008826305ee0a1a008c0270e7a178c79f801111a606aa024c04f0016008402981e10b560122030c065009f009c01080530b6e005c03e801a8017009c029801b0016009c029801b004216ac100807d008f16dc00b40278042014c023804f314a009c02dc5ab040100c66a481fc804f014c023804f314a016c018402180a6036403080db004e03b404880df004207e403898a500610086181838d0b8e13a4372878725860dd421583b1127e24ec4a19759117e23cc91888a10042394c0f182eb01b90246029806101b6011c04b8090804f009c06f804703f2025c21680e92f2a03ea04bc04703f20b4419781f7002e03ec71a8cce804f1b941c68303004e07e40fb82e322261c6439a8d0f01f5009e181838d0dca03641d885cb30f20bdc1c383751276250c45f88f32462228472981e30d161a64013406180b6014c0fc809100c216fc2ee80090b5a005c16880df05ee07da030c05b0122014c0fc8061012e037c0fb8303071a0b8ca8591130f0a03ec4a680f2812f016c005409180a6006a030c0ed00b607e43718487127a237c90c80fe80af015c09440538612014c03e85bb002d014e1cd80530076053439e805b314a018418680ef2dae0b9489e4053808e1cf4029407da8a602e423887b502ee66ec21a874b0ea202d403e810880a704440294071809e0a4a028d70d03b9013e00b80710142016c18e96d7009e177c028801700e2028402d831d2dae013c2ef803d012216fc35d83af012d013e1e3805b0b0e481436f80b3044e076c02783af237d02ce2c380b7040e02cc01e40b788ce0f942c386bb016e08a40d086051d0d02de0f985c70aea3c448e081f70f5e119c35d826f05961a6c4608432814301940388587002e028410380b380b6177c11380df0aea07ca050c06500c201c42c380170d76016c2ef96d701420a440278467075a02cc2ba85c7012e07da059c0170b6e03b2050c0170d763c3405082250452119c74340a1802e07cc2db80da812f3a1c78b8ef10fbe3c42048c46708d2055201ec5ad0401005e00b82e702c200f429285e5022604b404b81393042024410f4097802e0b9c0b0803d0a4a1794089812d026e0b8c373831906065dac7ed87351a1e09ca01ec2e7002e058404b85df0079025e173801702c2025c02d814b0b8e5b5c18e85330b0e3a9c8f8409785ce005c0448160812304c410581728113000c0324057876e014a00bc2e7002e04c402b8121010604da02bc0170262) (q (ReplayFast.packedGroup 6 0x65400e9059214e04040468259064629b441d8819108e05a40b5836f0b5a00ec14080ac8033000412182d5034e02640bb81cb0582015c85b40158002064c0cf801385aa000e01080130002090c01d82c10172005c77c8611000500160008019000a056c00a819f05aa0034121859108be0092009c077002500961ec997e8043015401b4019800a030c000815b048658ec0058e9b00c500160008015033e0b540028009001a090c7d682711cce03c42998fd302b200cc110801901a658940494019827a01342fc907723b243e48fe8101007e092c2249784802b0004121800d003a005400c809303a6008200ec00b0e9e0d94205801d041e18e2010c5f921190076005874f0066102c130803a8033000412188d302b658ec010401580020014004811d001a090c05e81d5002a0dbc1e0836504b2008c8328f59003204040128533020d00560008005001a002408e80bd03aa090c00a8533003200742fc9076803b00040c14019977a234c01040158002090c00480050032003408e80bd002a075200cc13d1e7217e43ee92ff0b563dac41d85ad205a234c42f8f65003a3d8200ac00101a604f4121803b05022a0c40d83c9107a0c8c092400580020024006824302ea05dc0e581c9032a064c2f482d5210614cc1e780051eba022c000813d00760b041408d5d014e206c41e8125077e0302004c001001a090c0048015038a406400c8fc8802b00040048243002a3f240069019003317ec2fc9045021a412a00ac001001a090c0e781d10056005400c81a3029e00bc2f480270bf24212013c1a300161d3c2058213178d00660008243001a073c0e8802b219a42dc01785e90552006200ac001048600340e781d10056009c7ea819f0029009e0008243001a073c0e8802b002a067c77740158002090c01782708013000400682430012009c00a81cf03a23e040158092802b00041218009004e003480c80150002090c0048115001a068c013c1c503923dd2004c001001a090c00481cb038a406481d83d5000e0004121800d203217ec2fc904520960b241e990328013000405e8115001a090c01381d5005200ac00485e9005f04d401140098002647415482431f5a399c036800b005e001c13d955b001206441638bda805f0a9401d402badaa0752014c115001a068a013c001022a003412181d12032068c00ac001201e03f408a91cf0bf617e4822904b1cce03c4cc3845f207a1204a3e904110da153c9a1400d800206e40d981bd037e079c121800b001a17a429980150052009c015903b00623fe2013cf751ee2397c0138fbe80570004005824303ce06cc0dc8533005200ac7e4802f209661ec819831505aa0674016402f800203f40478243028e539c296882d106602bc422881d06e205ac73e82d5033a3cca015c0010016090c0f381b3037214cc014808f020200ac16a819d005e00d466a80431076206472f8e7d1e6100d68038031827602a2017c1e7005b02540324029a01e3f2c72f9077004f16440338064802b000400685e90a66090c0de81b9036606fc0f481e70336066416a8015004e00a4016907730f60f2c832402d8002066c16a81990486023c1b8802b20963ccc469802501a23aec01088231272001c22f834b204100ae0478d0302022124425883d104e31d4093805f07665952014cf771eea3efc8008d0330f621247d2883d01c1009e00082d50a66090c08780271eee3dd4800801e804f000416a85330486002c0138f39201e17dc01c808b01a23aec0a09073000e05440ab829720f6113c01488192dd65a7c240826b20d900a641d880b024a08f4128832306d64192013c5330016023c1b8801f1e6617dc0688ebb208a001c0ab8025104624e481098b920de095410180b0804b20644238e7d02d9007e6818141109220f463a4015800206642998243000a41ac81d8f5d011e040400a91c71ce2335200ac0010332090c7ae85330156153c46985ad0b5639f48de80692375003600081b9036606f40df82430b2664740068323002a0014835903b150e0404424883d023e050400dc587238d005619180148033000406b8044802b00041548593048600ec01b828105aa060400f819d00323dd400a8f708033006c7e58f311f92040400c401b802a403c79980fd00330344a8c40158b7254ba006c001037e0aa4121825906ca0a548bf4009a38e3f7c07a82a0800b00041218fa8800716ec01e4001800a00041978009005a000c07f80df2432246c918967303ed000e005802d000601040028947001600b400182ab00160014016800300020cbc2d58201001a223cb39822a801b002c09c8005001214cc1e392050b7e00b4153879500062334c908030800b0004016800b000601dc11a827d000a00b400c800b0006000403b82350b56036c07f80090a66006c05c8029001a0eb42e082a70b0e094c78c91c523f63814c4f87d901e61d840e3802a800b006c00a81bf000900560168019001604e410d4005800202e4240802d001214cc1538587000a1f7c00a82ef2fee4e34017401b8016022200cc00b0006028a006c001005a01dc005800301aa08d2004c02d001203b40058139302a00b40008077004a0024016800101fe01dc06f80fb075a0d641c69673147a223c10b80f28013002c016800300120004005802d00ee04e400198150b560aea004c5ab03fd) (ReplayFast.packedGroup 5 0x7343278cb30409006600a8005001216b42e487870fa224f446f9219040900260048015b286000a009c083022d002602b8004800f07f41008785071a25641154005800e011c0028435000500162d58004800300041214007800207e2002c00102a5000e0008243000a000c0048007002e0194249848f2982476c80291f6800f000400298a30902090c0048f270006029400583090026046407a80070b0e51b401694130a6607d4095815b280a06ac82690092a56451415f8230800f000400280090486000c8fd8f3f054e14cc00381b7036206ec82690791f86050463a93552dd5001e00081e70012000c00282432396001c0da81af209a41e472f808d2012007c0cd82d480272ccc8fb81e70bee00b48fd4007a3963f0c59f82c700fe41bc003400d86ca0032004c0010026002411782e08013647400440138012004cc8e8246802764741844009800200140058af13146002403a8078801300040028af13146172414940038002001412180090a66000c7b685c70b9235ac2bd85871ed5000e0008013033a0b540c781e10005004e00480010a66001412185871e7d00260008243001200740098f41000200141218f3f166603c4cc380b9002a00ec0ba80188027000400480050486079c00980211ed9004e000818f002500862f585ed00423daa00ec001003a06b400480050486008c7b68013833a004a011c001003a06b400280233146642400b85bb00f1008e00081ad036e00141218af1026a0c9c1b281451d6a45fa00ec001000a090c59987551e7d0026004801c804358ec7b4401d80020784002824316663cfc22f85ef209a3b1c09a8f83001b09648cf4009800200141218009001a064c278400d8002090c0028009001a05d400081e1000a090c5998f3f0356117caad80b9007500360cb84f08013000408e81e1000a090c0eb800905aa003400cc005317900360cf84f0801300040f08005048600245998f231e7d00261c581e1000a02fc00081e10486002c79f80672c590016000801d0bd200342b985330012001412185bf00160194184806728260064a9580ff06be3fc200cc0010b560b840aa82050efa4d041b0893c801b000400e85e90a6600640028009001a090c7d68eef2a562434036883b1cce008c40c81a3085a072401d908301260a0454185f91ed500760008019000a0024006824302ee17640d185871f5a399c03685f9200e54bc1918022803300040028009001a090c0058fd5003205dc2ec811d0b0e3eb48668e5f0542506407a934280330004004800d048617a4299952b1cbe16e42d590cd30f608141af90a6800b002400680050002090c00a8f410032))) (q (ReplayFast.packedGroup 2 0x1412687d3127648c40028e630022082448981ea801b006c00a8005001a17141198235000a01dc009806a801f003c00a80188037000c00780150bc600660ff85ab01d9003e00a800500ae002c00a85330006006400b846d01ee050c00285c90f0e1f4449e88cd11be007428a85430826003c00d401d8016) (q (ReplayFast.packedGroup 1 0x79400b4005800a000c00385e3054d001e00280030ae600542f5800b266203dc0324005802a001400480030036003c006842d129a00442e280068023) (ReplayFast.packedGroup 0 0x2002c00180050b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39294 : (runProg 6 (evenMask 217) (s39294,get4 s39294 0) p39294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z7160,(R u1 Z4 1)⟩,⟨(R u26 Z869 26),Z4414,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1736,(R Z5306 u87 87),Z1736,Z1736⟩,⟨Z2507,Z5914,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z170 68),Z3572,(R Z7410 u64 64),(R u68 Z170 68)⟩,⟨Z1076,Z4616,Z1076,Z1076⟩,⟨Z1924,Z5523,Z1924,Z1924⟩,⟨(R Z2718 u124 124),Z6362,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3826,Z7569,(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5093,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2072,Z5674,Z2072,Z2072⟩,⟨Z2859,Z6630,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z635 78),Z4182,Z7706,(R u78 Z635 78)⟩,⟨Z1495,(R Z5210 u87 87),Z1495,Z1495⟩,⟨(R u48 Z2254 48),(R (R Z5765 u106 106) u124 124),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3002 57),(R Z6945 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3382,(R Z7226 u64 64),(R u65 Z24 65)⟩,⟨Z924,Z4506,Z924,Z924⟩,⟨Z1790,(R Z5444 u106 106),Z1790,Z1790⟩,⟨Z2601,Z6074,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z218 65),Z3619,Z7439,(R u65 Z218 65)⟩,⟨Z1114,Z4680,Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R Z5543 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2739 117),(R Z6446 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3862,(R Z7617 u64 64),(R Z515 u15 15)⟩,⟨(R u26 Z1313 26),Z5114,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2903,(R Z6687 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z699 78),(R Z4220 u87 87),(R Z7732 u64 64),(R u78 Z699 78)⟩,⟨(R u78 Z1534 78),(R Z5230 u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2342 u110 110),(R (R Z5787 u106 106) u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3074 u64 64),Z6986,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3428,(R Z7277 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4552,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z5469 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z6174,Z2649,Z2649⟩⟩,⟨⟨(R Z303 u15 15),Z3686,(R Z7473 u64 64),(R Z303 u15 15)⟩,⟨Z1134,Z4705,Z1134,Z1134⟩,⟨Z2007,Z5562,Z2007,Z2007⟩,⟨(R u53 Z2759 53),Z6510,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3885,Z7649,(R u4 Z555 4)⟩,⟨Z1381,(R Z5152 u106 106),Z1381,Z1381⟩,⟨Z2207,(R Z5715 u106 106),Z2207,Z2207⟩,⟨(R u57 Z2927 57),(R Z6792 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4316,Z7784,(R u79 Z742 79)⟩,⟨(R u79 Z1591 79),(R Z5262 u87 87),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u48 Z2402 48),(R Z5815 u124 124),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3205 u110 110),Z7034,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,Z7347,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z4581 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z5495,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,Z6294,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z352 4),Z3780,Z7506,(R u4 Z352 4)⟩,⟨(R u32 Z1190 32),Z4732,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,(R Z5653 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z6550,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4152 u106 106),(R Z7677 u64 64),(R u68 Z592 68)⟩,⟨(R u32 Z1413 32),Z5171,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2232,(R Z5744 u124 124),Z2232,Z2232⟩,⟨Z2946,(R Z6862 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z758,Z4366,Z7821,Z758⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5280 u87 87),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2444,Z5837,Z2444,Z2444⟩,⟨Z3256,Z7108,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z7171 u64 64),(R u1 Z9 1)⟩,⟨(R u26 Z882 26),Z4470,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1760 u106 106),(R (R Z5311 u87 87) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5989,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3579,Z7424,(R u68 Z174 68)⟩,⟨Z1090,Z4632,Z1090,Z1090⟩,⟨(R u46 Z1935 46),(R Z5529 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2724 53),Z6379,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3830,Z7579,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5099 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2080 u112 112),Z5678,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R Z2883 u64 64),(R Z6649 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4194 u87 87),Z7713,(R u79 Z640 79)⟩,⟨Z1499,(R Z5216 u87 87),Z1499,Z1499⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5775 u106 106),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z3012 57),Z6964,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,Z7238,(R u65 Z28 65)⟩,⟨Z941,(R Z4514 u106 106),Z941,Z941⟩,⟨Z1802,Z5450,Z1802,Z1802⟩,⟨Z2608,(R Z6100 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R Z250 u14 14),Z3635,Z7444,(R Z250 u14 14)⟩,⟨Z1118,Z4688,Z1118,Z1118⟩,⟨(R Z1976 u110 110),(R (R Z5548 u106 106) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2744 117),Z6470,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3868,(R Z7626 u64 64),(R u79 Z525 79)⟩,⟨Z1349,Z5134,Z1349,Z1349⟩,⟨(R u46 Z2143 46),(R Z5702 u124 124),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2907,(R Z6710 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4234 u87 87),(R Z7747 u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5234 u87 87),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2347,Z5794,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3445,Z7285,Z88⟩,⟨(R u4 Z984 4),(R Z4566 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z5473,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2662,Z6202,Z2662,Z2662⟩⟩,⟨⟨(R u79 Z316 79),Z3716,(R Z7478 u64 64),(R u79 Z316 79)⟩,⟨Z1141,(R Z4710 u124 124),Z1141,Z1141⟩,⟨Z2011,Z5573,Z2011,Z2011⟩,⟨(R u53 Z2763 53),Z6526,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3939,Z7657,(R u4 Z563 4)⟩,⟨Z1389,(R Z5156 u106 106),Z1389,Z1389⟩,⟨Z2215,Z5721,Z2215,Z2215⟩,⟨(R u121 Z2932 121),Z6821,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4336,Z7794,(R u79 Z746 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5266 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u48 Z2407 48),(R Z5825 u124 124),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3209 u110 110),(R Z7052 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3534,Z7363,(R u4 Z157 4)⟩,⟨Z1023,Z4590,Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z5499,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2693,Z6309,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z366 68),Z3789,(R Z7530 u64 64),(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),(R Z5062 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u48 Z2038 48),(R Z5660 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2817 53),(R Z6565 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4159,Z7685,(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1444 u90 90) u124 124),Z5181,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2237,(R Z5750 u124 124),Z2237,Z2237⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z6873 u64 64),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4382 u106 106),(R Z7826 u64 64),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1659,(R Z5284 u87 87),Z1659,Z1659⟩,⟨(R Z2448 u112 112),Z5859,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3261,(R Z7117 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,Z7190,(R u1 Z14 1)⟩,⟨Z903,Z4480,Z903,Z903⟩,⟨(R Z1764 u106 106),Z5423,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6022,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z187 1),Z3594,Z7428,(R u1 Z187 1)⟩,⟨Z1101,(R Z4640 u124 124),Z1101,Z1101⟩,⟨Z1940,Z5533,Z1940,Z1940⟩,⟨(R u53 Z2728 53),Z6406,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3837,Z7585,(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),Z5104,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2086 57),Z5683,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2893,Z6661,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z681 78),(R Z4206 u87 87),Z7720,(R u78 Z681 78)⟩,⟨(R u32 Z1504 32),(R Z5220 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5779 u106 106),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 Z3036 121),Z6972,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7245,(R u65 Z32 65)⟩,⟨Z958,Z4530,Z958,Z958⟩,⟨Z1813,Z5455,Z1813,Z1813⟩,⟨Z2613,Z6126,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z262 78),Z3644,(R Z7452 u64 64),(R u78 Z262 78)⟩,⟨Z1122,Z4693,Z1122,Z1122⟩,⟨Z1984,Z5553,Z1984,Z1984⟩,⟨(R u117 Z2751 117),(R Z6490 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3876,Z7634,(R u79 Z532 79)⟩,⟨Z1367,Z5140,Z1367,Z1367⟩,⟨(R u46 Z2154 46),(R Z5706 u124 124),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2911,(R Z6747 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4242 u87 87) u124 124),(R Z7758 u64 64),(R u79 Z734 79)⟩,⟨(R u32 Z1557 32),(R Z5250 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2353 46),Z5806,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7015 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3491,Z7295,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4572 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z5478 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6234,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3722,(R Z7487 u64 64),(R u4 Z335 4)⟩,⟨Z1151,Z4718,Z1151,Z1151⟩,⟨Z2016,Z5579,Z2016,Z2016⟩,⟨(R u117 Z2783 117),Z6533,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4122 u87 87),Z7664,(R u68 Z577 68)⟩,⟨Z1393,(R Z5162 u124 124),Z1393,Z1393⟩,⟨Z2221,Z5726,Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R Z6828 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4350,Z7800,(R u79 Z750 79)⟩,⟨(R u32 Z1611 32),(R (R Z5271 u87 87) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,(R Z5829 u124 124),Z2415,Z2415⟩,⟨(R Z3234 u64 64),Z7079,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3543,Z7385,(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),Z4604,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1905 117),(R Z5503 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2699,Z6326,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z373 68),Z3795,(R Z7551 u64 64),(R u68 Z373 68)⟩,⟨Z1224,(R Z5067 u87 87),Z1224,Z1224⟩,⟨(R u48 Z2047 48),(R Z5664 u106 106),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u53 Z2821 53),Z6577,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4169,Z7691,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1450,Z5185,Z1450,Z1450⟩,⟨Z2241,(R Z5756 u106 106),Z2241,Z2241⟩,⟨(R u57 Z2954 57),(R Z6900 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4390,Z7834,(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z5289 u87 87) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2459 48),Z5865,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7127 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z7201 u64 64),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),Z4496,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1782,(R Z5428 u124 124),Z1782,Z1782⟩,⟨Z2582,Z6061,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3614,(R Z7433 u64 64),(R u65 Z208 65)⟩,⟨Z1107,Z4673,Z1107,Z1107⟩,⟨Z1962,(R Z5539 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2735 53),Z6414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3858,Z7595,(R Z462 u14 14)⟩,⟨(R u26 Z1305 26),Z5109,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u121 Z2123 121),Z5693,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z6677,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4214 u87 87) u106 106),Z7725,(R u78 Z689 78)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z5225 u87 87) u106 106),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2310,(R (R Z5783 u106 106) u124 124),Z2310,Z2310⟩,⟨(R u121 Z3040 121),Z6980,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3422,Z7259,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u87 87),(R Z4542 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1817,Z5462,Z1817,Z1817⟩,⟨Z2639,Z6146,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z274 78),Z3651,Z7462,(R u78 Z274 78)⟩,⟨Z1126,(R Z4700 u124 124),Z1126,Z1126⟩,⟨Z1998,Z5557,Z1998,Z1998⟩,⟨(R u53 Z2755 53),Z6494,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z546,Z3881,Z7641,Z546⟩,⟨Z1373,(R Z5145 u124 124),Z1373,Z1373⟩,⟨Z2194,(R Z5711 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2918 57),(R Z6778 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4248 u87 87),(R Z7768 u64 64),(R u79 Z738 79)⟩,⟨Z1564,(R Z5257 u87 87),Z1564,Z1564⟩,⟨(R u48 (R u46 Z2360 46) 48),(R Z5811 u124 124),(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,⟨Z3158,(R Z7026 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3501,(R Z7306 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4576 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z5484,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,Z6262,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z345 4),Z3763,Z7501,(R u4 Z345 4)⟩,⟨Z1182,(R Z4726 u124 124),Z1182,Z1182⟩,⟨Z2026,Z5583,Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z6541,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4134,(R Z7672 u64 64),(R u68 Z586 68)⟩,⟨(R u32 Z1401 32),Z5167,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2225,Z5731,Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R Z6838 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4358 u124 124),(R Z7811 u64 64),(R u79 Z754 79)⟩,⟨(R u32 Z1618 32),(R (R Z5275 u87 87) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u79 Z2440 79),Z5833,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3244,Z7087,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3564,(R Z7396 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z4610 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R Z5507 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2714 u124 124),(R Z6346 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z387,Z3803,(R Z7560 u64 64),Z387⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5071 u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2059,(R (R Z5669 u106 106) u124 124),Z2059,Z2059⟩,⟨(R u117 Z2835 117),Z6610,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4175,Z7698,(R u78 Z631 78)⟩,⟨Z1472,(R Z5190 u124 124),Z1472,Z1472⟩,⟨(R u48 Z2247 48),(R Z5760 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),Z6934,(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4406,(R Z7842 u64 64),(R u65 Z851 65)⟩,⟨Z1712,(R Z5302 u87 87),Z1712,Z1712⟩,⟨(R u48 (R u46 Z2467 46) 48),(R Z5869 u124 124),(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩,⟨Z3317,(R Z7144 u64 64),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,Z7161,(R u1 Z5 1)⟩,⟨Z871,Z4416,Z871,Z871⟩,⟨Z1738,(R Z5308 u87 87),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5923,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3574,Z7417,(R u68 Z171 68)⟩,⟨Z1081,Z4618,Z1081,Z1081⟩,⟨Z1925,Z5524,Z1925,Z1925⟩,⟨(R u53 Z2721 53),Z6370,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3827,Z7576,(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5094,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2077 u112 112),Z5675,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2878,Z6634,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z637 79),Z4184,Z7707,(R u79 Z637 79)⟩,⟨Z1496,(R (R Z5212 u87 87) u106 106),Z1496,Z1496⟩,⟨(R u48 Z2259 48),(R Z5766 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3003 57),Z6953,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,Z7229,(R u65 Z25 65)⟩,⟨Z935,Z4508,Z935,Z935⟩,⟨Z1796,Z5445,Z1796,Z1796⟩,⟨Z2602,Z6078,Z2602,Z2602⟩⟩,⟨⟨Z225,Z3620,Z7441,Z225⟩,⟨Z1115,(R Z4682 u124 124),Z1115,Z1115⟩,⟨Z1973,(R Z5545 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2740 117),Z6450,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z517,Z3863,Z7620,Z517⟩,⟨Z1341,(R Z5128 u106 106),Z1341,Z1341⟩,⟨Z2138,(R Z5699 u124 124),Z2138,Z2138⟩,⟨Z2904,Z6702,Z2904,Z2904⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4222 u87 87),Z7736,(R (R u78 Z700 78) u110 110)⟩,⟨Z1535,(R Z5231 u87 87),Z1535,Z1535⟩,⟨(R Z2344 u110 110),(R Z5788 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3075 u64 64),Z6989,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,Z7280,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4554 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R Z5470 u106 106) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z6178,Z2659,Z2659⟩⟩,⟨⟨Z304,Z3689,Z7474,Z304⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z2008,(R Z5563 u124 124),Z2008,Z2008⟩,⟨(R u53 Z2760 53),Z6513,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3886,(R Z7651 u64 64),(R u4 Z557 4)⟩,⟨Z1384,(R Z5153 u106 106),Z1384,Z1384⟩,⟨Z2210,(R Z5716 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2928 57),Z6800,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4328,(R Z7786 u64 64),(R u79 Z743 79)⟩,⟨Z1592,(R Z5263 u87 87),Z1592,Z1592⟩,⟨(R u48 Z2403 48),Z5816,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3206,(R Z7035 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3528,Z7348,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z4584 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R Z5496 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2689,Z6298,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z353 4),Z3784,(R Z7511 u64 64),(R u4 Z353 4)⟩,⟨(R u32 Z1191 32),(R Z5058 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2031,Z5654,Z2031,Z2031⟩,⟨(R u53 Z2808 53),Z6557,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z595,Z4154,Z7679,Z595⟩,⟨(R (R Z1441 u90 90) u96 96),Z5178,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2233,Z5745,Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z6863,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4368,(R Z7822 u64 64),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5281 u87 87),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u79 Z2445 79),Z5853,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3258,Z7109,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R Z7172 u64 64),(R u1 Z11 1)⟩,⟨Z887,Z4472,Z887,Z887⟩,⟨Z1761,(R Z5312 u87 87),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5998,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3589,Z7425,(R u1 Z176 1)⟩,⟨Z1093,Z4634,Z1093,Z1093⟩,⟨Z1936,Z5530,Z1936,Z1936⟩,⟨(R u53 Z2725 53),Z6382,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3832,Z7581,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5100,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2081 u112 112),Z5679,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R Z2884 u64 64),(R Z6650 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4196 u87 87),Z7715,(R u79 Z641 79)⟩,⟨Z1500,(R Z5217 u87 87),Z1500,Z1500⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5776 u106 106) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u57 Z3013 57),Z6968,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,Z7241,(R u65 Z29 65)⟩,⟨Z942,(R Z4516 u106 106),Z942,Z942⟩,⟨Z1803,(R Z5451 u124 124),Z1803,Z1803⟩,⟨Z2609,Z6106,Z2609,Z2609⟩⟩,⟨⟨Z251,Z3639,Z7447,Z251⟩,⟨Z1119,Z4690,Z1119,Z1119⟩,⟨Z1977,(R Z5549 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z6482,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3873,(R Z7631 u64 64),(R u79 Z526 79)⟩,⟨Z1358,(R Z5135 u124 124),Z1358,Z1358⟩,⟨(R u46 Z2147 46),Z5703,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2908,Z6725,Z2908,Z2908⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4236 u87 87),(R Z7753 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨Z1553,(R Z5247 u87 87),Z1553,Z1553⟩,⟨(R u48 (R u46 Z2349 46) 48),Z5795,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7009,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3446,(R Z7286 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4568 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z5475,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z6206,Z2663,Z2663⟩⟩,⟨⟨(R u79 Z322 79),Z3718,Z7480,(R u79 Z322 79)⟩,⟨Z1143,(R Z4712 u124 124),Z1143,Z1143⟩,⟨Z2012,Z5576,Z2012,Z2012⟩,⟨(R u117 Z2780 117),(R Z6529 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3950,Z7658,(R u4 Z564 4)⟩,⟨Z1390,Z5157,Z1390,Z1390⟩,⟨Z2217,(R Z5722 u124 124),Z2217,Z2217⟩,⟨(R u121 Z2933 121),Z6823,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4340,(R Z7795 u64 64),(R u79 Z747 79)⟩,⟨(R u32 Z1607 32),(R Z5267 u87 87),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u48 Z2409 48),Z5826,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3211,(R Z7067 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3536,(R Z7369 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z4592,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),(R Z5500 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2695,Z6310,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z367 68),Z3792,Z7533,(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R (R Z5063 u87 87) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u48 Z2039 48),Z5661,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2818 53),(R Z6566 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4160,(R Z7686 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5182,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2238,(R Z5751 u124 124),Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R Z6877 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z811,(R Z4384 u106 106),Z7830,Z811⟩,⟨(R u1 Z1663 1),(R Z5286 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 (R u46 Z2455 46) 48),(R Z5861 u124 124),(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,⟨Z3263,Z7119,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,Z7196,(R u1 Z16 1)⟩,⟨(R Z911 u90 90),Z4484,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨Z2560,(R Z6026 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3595,Z7429,(R u65 Z202 65)⟩,⟨Z1103,Z4644,Z1103,Z1103⟩,⟨(R u46 Z1942 46),Z5534,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2729 53),Z6407,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z436,Z3840,Z7586,Z436⟩,⟨(R u26 Z1299 26),(R Z5105 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u57 Z2089 57),(R Z5684 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2894,Z6662,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z683 78),(R Z4208 u87 87),Z7721,(R u78 Z683 78)⟩,⟨(R u26 Z1505 26),(R Z5221 u87 87),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2295,(R (R Z5780 u106 106) u124 124),Z2295,Z2295⟩,⟨(R u121 Z3037 121),Z6976,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3417,(R Z7247 u64 64),(R u65 Z33 65)⟩,⟨(R Z964 u87 87),Z4536,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1814,Z5456,Z1814,Z1814⟩,⟨Z2623,Z6129,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z263 78),Z3645,Z7455,(R u78 Z263 78)⟩,⟨Z1123,Z4696,Z1123,Z1123⟩,⟨Z1986,Z5554,Z1986,Z1986⟩,⟨(R u117 Z2752 117),(R Z6491 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z535,Z3877,Z7637,Z535⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨Z2189,Z5707,Z2189,Z2189⟩,⟨(R u57 Z2914 57),(R Z6763 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4243 u87 87) u124 124),Z7760,(R u79 Z735 79)⟩,⟨(R u32 Z1558 32),(R Z5254 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2354 46),Z5807,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3495,Z7301,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4573 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5479,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z6238,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),Z3735,(R Z7488 u64 64),(R u4 Z339 4)⟩,⟨Z1152,Z4720,Z1152,Z1152⟩,⟨Z2022,Z5580,Z2022,Z2022⟩,⟨(R u117 Z2784 117),Z6534,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4124 u87 87),(R Z7666 u64 64),(R u68 Z580 68)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2222,Z5728,Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z6829,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4352,(R Z7802 u64 64),(R u79 Z751 79)⟩,⟨(R u32 Z1612 32),(R (R Z5272 u87 87) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2418,Z5830,Z2418,Z2418⟩,⟨(R Z3235 u64 64),Z7080,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3548,(R Z7387 u64 64),(R u68 Z163 68)⟩,⟨Z1044,Z4606,Z1044,Z1044⟩,⟨(R u117 Z1907 117),Z5504,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,Z6330,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z377 68),Z3799,Z7554,(R u68 Z377 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5068 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u48 Z2050 48),(R Z5666 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u53 Z2822 53),Z6578,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4170,Z7692,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1469,Z5186,Z1469,Z1469⟩,⟨Z2242,(R Z5757 u106 106),Z2242,Z2242⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6914,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4392,(R Z7836 u64 64),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5290 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2461 48),(R Z5866 u124 124),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7129,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7216,(R u65 Z21 65)⟩,⟨(R Z916 u90 90),Z4498,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1787,Z5429,Z1787,Z1787⟩,⟨Z2585,Z6062,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z212 65),Z3615,Z7434,(R u65 Z212 65)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3859,(R Z7596 u64 64),(R (R Z490 u90 90) u106 106)⟩,⟨(R u26 Z1309 26),Z5111,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u121 Z2125 121),Z5694,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2899,Z6682,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4216 u87 87) u106 106),(R Z7726 u64 64),(R u78 Z690 78)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5226 u87 87),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2313,(R Z5784 u106 106),Z2313,Z2313⟩,⟨(R u121 Z3041 121),(R Z6981 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3424,(R Z7264 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u87 87),(R Z4544 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1818,(R Z5464 u106 106),Z1818,Z1818⟩,⟨Z2645,Z6150,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3682,Z7466,Z277⟩,⟨Z1127,Z4701,Z1127,Z1127⟩,⟨Z2001,Z5558,Z2001,Z2001⟩,⟨(R u53 Z2756 53),Z6495,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3882,(R Z7642 u64 64),(R u4 Z548 4)⟩,⟨Z1374,(R Z5148 u106 106),Z1374,Z1374⟩,⟨Z2196,(R Z5712 u106 106),Z2196,Z2196⟩,⟨(R u57 Z2920 57),Z6781,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4250 u87 87),(R Z7775 u64 64),(R u79 Z739 79)⟩,⟨Z1566,(R (R Z5258 u87 87) u106 106),Z1566,Z1566⟩,⟨(R u48 (R u46 Z2362 46) 48),Z5812,(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,⟨(R Z3180 u64 64),Z7028,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3505,Z7340,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R (R Z4578 u106 106) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z5485 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,Z6266,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z346 4),Z3775,Z7502,(R u4 Z346 4)⟩,⟨(R u32 Z1184 32),(R Z4727 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2027,(R Z5584 u124 124),Z2027,Z2027⟩,⟨(R u117 Z2788 117),Z6542,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4142,Z7673,(R u68 Z587 68)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5168,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2226,Z5739,Z2226,Z2226⟩,⟨(R u121 Z2943 121),(R Z6847 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4360 u124 124),(R Z7816 u64 64),(R u79 Z755 79)⟩,⟨(R u32 Z1620 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2441,Z5834,Z2441,Z2441⟩,⟨Z3245,(R Z7094 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3566,(R Z7397 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z4611 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z5508,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,Z6354,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R Z7566 u64 64),(R u1 Z389 1)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5072 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2060,(R Z5670 u106 106),Z2060,Z2060⟩,⟨(R u117 Z2843 117),Z6618,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4176,Z7699,(R u78 Z632 78)⟩,⟨Z1473,(R Z5191 u124 124),Z1473,Z1473⟩,⟨(R u48 Z2248 48),(R Z5762 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2999,Z6940,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z854 65),Z4408,(R Z7847 u64 64),(R u65 Z854 65)⟩,⟨Z1729,(R Z5303 u87 87),Z1729,Z1729⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z5870 u124 124),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,(R Z7162 u64 64),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),Z4418,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1744,(R Z5309 u87 87),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5962,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3575,(R Z7422 u64 64),(R u68 Z172 68)⟩,⟨Z1087,Z4620,Z1087,Z1087⟩,⟨Z1928,Z5527,Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z6377,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3828,(R Z7577 u64 64),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5096,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u112 112),Z5676,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z2880 u64 64),Z6642,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z638 79),Z4186,(R Z7711 u64 64),(R u79 Z638 79)⟩,⟨Z1497,(R Z5213 u87 87),Z1497,Z1497⟩,⟨(R u48 Z2261 48),(R Z5767 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3010 57),(R Z6958 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,Z7232,(R u65 Z26 65)⟩,⟨Z938,Z4510,Z938,Z938⟩,⟨Z1797,Z5446,Z1797,Z1797⟩,⟨Z2606,Z6090,Z2606,Z2606⟩⟩,⟨⟨Z228,Z3632,Z7442,Z228⟩,⟨Z1116,(R Z4684 u124 124),Z1116,Z1116⟩,⟨(R Z1974 u110 110),(R Z5546 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2741 117),Z6453,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3864,(R Z7622 u64 64),(R Z518 u15 15)⟩,⟨Z1346,Z5129,Z1346,Z1346⟩,⟨Z2140,Z5700,Z2140,Z2140⟩,⟨Z2905,(R Z6706 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4224 u87 87),(R Z7740 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1536 78),(R (R Z5232 u87 87) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2345 u110 110),Z5790,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3077 u64 64),(R Z6991 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,(R Z7282 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4556 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z5471 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,Z6186,Z2660,Z2660⟩⟩,⟨⟨(R Z306 u15 15),Z3690,Z7476,(R Z306 u15 15)⟩,⟨Z1136,Z4707,Z1136,Z1136⟩,⟨Z2009,Z5564,Z2009,Z2009⟩,⟨(R u53 Z2761 53),Z6515,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3914,Z7654,(R u4 Z560 4)⟩,⟨Z1387,(R (R Z5154 u106 106) u124 124),Z1387,Z1387⟩,⟨Z2212,Z5717,Z2212,Z2212⟩,⟨(R u57 Z2929 57),(R Z6805 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4330 u106 106),Z7788,(R u79 Z744 79)⟩,⟨(R u79 Z1595 79),(R Z5264 u87 87),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u48 Z2404 48),Z5823,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3207 u110 110),(R Z7036 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3530,(R Z7352 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R Z4586 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2690,Z6302,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z361 68),Z3786,Z7512,(R u68 Z361 68)⟩,⟨(R u32 Z1197 32),(R Z5059 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u48 Z2032 48),Z5657,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2809 53),Z6561,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z599,Z4156,Z7680,Z599⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5179,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2235,(R Z5747 u124 124),Z2235,Z2235⟩,⟨(R u57 Z2948 57),(R Z6868 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4376,Z7824,(R u48 (R u32 Z778 32) 48)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5282 u87 87) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u79 Z2446 79),Z5856,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3259,Z7112,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z7179,(R u1 Z12 1)⟩,⟨Z891,(R Z4474 u106 106),Z891,Z891⟩,⟨(R Z1762 u106 106),(R Z5421 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6006,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3591,Z7426,(R u1 Z180 1)⟩,⟨Z1098,Z4636,Z1098,Z1098⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z6394,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3833,Z7582,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5101,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u112 112),Z5681,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z2885 u64 64),Z6653,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4198 u87 87),(R Z7717 u64 64),(R u78 Z679 78)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5218 u87 87),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5777 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),(R Z6970 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,Z7242,(R u65 Z30 65)⟩,⟨Z943,Z4520,Z943,Z943⟩,⟨Z1805,Z5452,Z1805,Z1805⟩,⟨Z2610,Z6110,Z2610,Z2610⟩⟩,⟨⟨(R Z253 u14 14),Z3641,Z7448,(R Z253 u14 14)⟩,⟨Z1120,Z4691,Z1120,Z1120⟩,⟨Z1981,(R Z5550 u106 106),Z1981,Z1981⟩,⟨(R u117 Z2747 117),Z6486,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z529,Z3874,(R Z7632 u64 64),Z529⟩,⟨Z1363,Z5136,Z1363,Z1363⟩,⟨(R u46 Z2149 46),Z5704,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2909,(R Z6730 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z732 79),(R Z4238 u87 87),Z7754,(R u79 Z732 79)⟩,⟨(R u32 Z1554 32),(R (R Z5248 u87 87) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u48 (R u46 Z2350 46) 48),Z5803,(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7010,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3488,(R Z7291 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4569 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z5476,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z6210,Z2665,Z2665⟩⟩,⟨⟨(R Z330 u87 87),Z3719,(R Z7482 u64 64),(R Z330 u87 87)⟩,⟨Z1146,Z4714,Z1146,Z1146⟩,⟨Z2013,Z5577,Z2013,Z2013⟩,⟨(R u117 Z2781 117),(R Z6530 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3954,(R Z7659 u64 64),(R u4 Z566 4)⟩,⟨Z1391,Z5160,Z1391,Z1391⟩,⟨Z2219,Z5723,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z6824,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4346,(R Z7796 u64 64),(R u79 Z748 79)⟩,⟨(R u32 Z1608 32),(R (R Z5268 u87 87) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2412,Z5827,Z2412,Z2412⟩,⟨(R Z3232 u64 64),Z7070,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,(R Z7376 u64 64),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z4598,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z5501,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2696,Z6318,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z371 68),Z3793,(R Z7538 u64 64),(R u68 Z371 68)⟩,⟨Z1205,(R Z5064 u87 87),Z1205,Z1205⟩,⟨(R u48 Z2044 48),Z5662,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2819 53),(R Z6568 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4166,(R Z7687 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5183,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2239,(R Z5753 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2952 57),(R Z6882 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4386,(R Z7831 u64 64),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5287 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z5862,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3292,Z7120,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,Z7199,(R u1 Z17 1)⟩,⟨Z913,Z4490,Z913,Z913⟩,⟨Z1770,Z5426,Z1770,Z1770⟩,⟨Z2576,Z6038,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3596,Z7431,(R u65 Z206 65)⟩,⟨Z1104,Z4646,Z1104,Z1104⟩,⟨Z1951,Z5536,Z1951,Z1951⟩,⟨(R u53 Z2731 53),Z6409,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,Z3841,(R Z7587 u64 64),Z440⟩,⟨(R u26 Z1300 26),Z5106,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u57 Z2095 57),Z5685,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,Z6666,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z684 78),(R Z4210 u87 87),(R Z7722 u64 64),(R u78 Z684 78)⟩,⟨(R u26 Z1507 26),(R Z5223 u87 87),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u46 Z2297 46),(R Z5781 u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z3038 121),Z6977,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z7248,(R u65 Z34 65)⟩,⟨(R Z966 u87 87),Z4538,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1815,Z5458,Z1815,Z1815⟩,⟨Z2634,Z6130,Z2634,Z2634⟩⟩,⟨⟨Z264,Z3647,Z7456,Z264⟩,⟨Z1124,(R Z4697 u124 124),Z1124,Z1124⟩,⟨Z1990,Z5555,Z1990,Z1990⟩,⟨Z2753,(R Z6492 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z538 79),Z3879,Z7638,(R u79 Z538 79)⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨Z2190,(R Z5708 u106 106),Z2190,Z2190⟩,⟨(R u57 Z2916 57),Z6767,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4244 u87 87) u124 124),(R Z7762 u64 64),(R u79 Z736 79)⟩,⟨(R u32 Z1560 32),(R (R Z5255 u87 87) u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2356 46),(R Z5808 u124 124),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7024,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3498,Z7302,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4574 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5482,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,Z6250,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z340 4),Z3756,Z7495,(R u4 Z340 4)⟩,⟨Z1153,(R Z4722 u124 124),Z1153,Z1153⟩,⟨Z2024,(R Z5581 u124 124),Z2024,Z2024⟩,⟨(R u117 Z2785 117),Z6537,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4130,Z7667,(R u68 Z581 68)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5164,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2223,(R Z5729 u124 124),Z2223,Z2223⟩,⟨(R u121 Z2939 121),Z6833,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4354,Z7805,(R u79 Z752 79)⟩,⟨(R u32 Z1614 32),(R (R Z5273 u87 87) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2438,Z5831,Z2438,Z2438⟩,⟨Z3237,(R Z7081 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3550,Z7389,(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4608,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z5505,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2705,Z6338,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z378 68),Z3800,Z7555,(R u68 Z378 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5069 u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2053,(R Z5667 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2833 117),Z6602,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4172,Z7694,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1470,Z5188,Z1470,Z1470⟩,⟨(R u48 Z2243 48),(R (R Z5758 u106 106) u124 124),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 (R u26 Z2956 26) 57),(R Z6916 u64 64),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4398,Z7840,(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5291 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2463 48),(R Z5867 u124 124),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7132,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,Z7217,(R u65 Z22 65)⟩,⟨Z917,Z4500,Z917,Z917⟩,⟨Z1788,Z5430,Z1788,Z1788⟩,⟨Z2598,Z6066,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z213 65),Z3616,Z7435,(R u65 Z213 65)⟩,⟨Z1110,Z4676,Z1110,Z1110⟩,⟨Z1966,Z5541,Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z6426,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3860,Z7599,Z493⟩,⟨(R u26 Z1310 26),(R Z5112 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u121 Z2126 121),(R Z5695 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,(R Z6685 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z692 78),(R Z4218 u87 87),Z7730,(R u78 Z692 78)⟩,⟨(R u32 Z1515 32),(R Z5227 u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2321,(R Z5785 u106 106),Z2321,Z2321⟩,⟨Z3072,Z6983,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3425,(R Z7271 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4546,Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5465 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z6162,Z2646,Z2646⟩⟩,⟨⟨Z281,Z3683,(R Z7467 u64 64),Z281⟩,⟨Z1128,Z4702,Z1128,Z1128⟩,⟨Z2004,Z5560,Z2004,Z2004⟩,⟨(R u53 Z2757 53),Z6498,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3883,Z7646,(R u4 Z551 4)⟩,⟨Z1375,(R Z5149 u106 106),Z1375,Z1375⟩,⟨Z2198,(R Z5713 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2921 57),Z6790,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4252 u87 87),(R Z7781 u64 64),(R u79 Z740 79)⟩,⟨Z1568,(R Z5259 u87 87),Z1568,Z1568⟩,⟨(R u46 Z2365 46),Z5813,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3197,Z7029,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3506,(R Z7342 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),(R (R Z4579 u106 106) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z5486,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,Z6274,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z347 4),Z3776,Z7503,(R u4 Z347 4)⟩,⟨Z1186,(R Z4728 u124 124),Z1186,Z1186⟩,⟨Z2028,(R Z5585 u124 124),Z2028,Z2028⟩,⟨(R u117 Z2789 117),Z6545,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4148,Z7675,(R u68 Z589 68)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z5169 u124 124),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2228,Z5741,Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R Z6855 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4362,(R Z7817 u64 64),(R u79 Z756 79)⟩,⟨(R u32 Z1623 32),(R Z5277 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u79 Z2442 79),(R Z5835 u124 124),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3246,Z7096,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3568,Z7399,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z4612 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),Z5521,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2716 u124 124),Z6358,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3808,Z7567,(R u1 Z392 1)⟩,⟨(R Z1234 u96 96),Z5090,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,(R Z5671 u106 106),Z2066,Z2066⟩,⟨(R u117 Z2844 117),Z6622,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4178 u124 124),Z7700,(R u78 Z633 78)⟩,⟨Z1475,Z5192,Z1475,Z1475⟩,⟨(R u48 Z2249 48),(R Z5763 u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3000 57),Z6943,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z859,(R Z4410 u124 124),(R Z7848 u64 64),Z859⟩,⟨Z1734,(R (R Z5304 u87 87) u124 124),Z1734,Z1734⟩,⟨(R u48 Z2472 48),Z5871,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3319,(R Z7151 u64 64),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R Z7166 u64 64),(R u1 Z8 1)⟩,⟨(R u26 Z879 26),Z4420,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1750,(R (R Z5310 u87 87) u124 124),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5970,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3577,Z7423,(R u68 Z173 68)⟩,⟨Z1088,Z4629,Z1088,Z1088⟩,⟨Z1931,Z5528,Z1931,Z1931⟩,⟨(R u53 Z2723 53),Z6378,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3829,Z7578,(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5098,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2079,(R Z5677 u124 124),Z2079,Z2079⟩,⟨(R Z2881 u64 64),Z6646,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4188,Z7712,(R u79 Z639 79)⟩,⟨Z1498,(R Z5214 u87 87),Z1498,Z1498⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z5774 u106 106),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u57 Z3011 57),Z6961,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,(R Z7237 u64 64),(R u65 Z27 65)⟩,⟨Z940,Z4512,Z940,Z940⟩,⟨Z1799,Z5448,Z1799,Z1799⟩,⟨Z2607,(R Z6098 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R Z249 u14 14),Z3633,(R Z7443 u64 64),(R Z249 u14 14)⟩,⟨Z1117,Z4686,Z1117,Z1117⟩,⟨(R Z1975 u110 110),(R Z5547 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2742 117),Z6462,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3866,Z7624,(R Z519 u15 15)⟩,⟨Z1347,Z5130,Z1347,Z1347⟩,⟨(R u46 Z2141 46),Z5701,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2906,(R Z6708 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4230 u87 87),Z7743,(R (R u78 Z702 78) u110 110)⟩,⟨(R u78 Z1546 78),(R Z5233 u87 87),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2346 u110 110),(R Z5793 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3078 u64 64),(R Z7000 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3443,Z7284,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4560 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z5472 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,Z6193,Z2661,Z2661⟩⟩,⟨⟨(R Z307 u15 15),Z3691,Z7477,(R Z307 u15 15)⟩,⟨Z1137,Z4708,Z1137,Z1137⟩,⟨Z2010,Z5565,Z2010,Z2010⟩,⟨(R u53 Z2762 53),Z6522,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3935 u106 106),Z7655,(R u4 Z561 4)⟩,⟨Z1388,(R Z5155 u106 106),Z1388,Z1388⟩,⟨Z2213,Z5720,Z2213,Z2213⟩,⟨(R u121 Z2930 121),Z6818,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4332 u106 106),(R Z7790 u64 64),(R u79 Z745 79)⟩,⟨(R u79 Z1598 79),(R (R Z5265 u87 87) u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u48 Z2406 48),Z5824,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3208 u110 110),Z7042,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3531,(R Z7361 u64 64),(R u4 Z156 4)⟩,⟨Z1018,(R Z4588 u106 106),Z1018,Z1018⟩,⟨(R u53 Z1874 53),Z5498,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2691,Z6306,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z365 68),Z3787,(R Z7521 u64 64),(R u68 Z365 68)⟩,⟨Z1198,(R Z5061 u87 87),Z1198,Z1198⟩,⟨Z2033,Z5658,Z2033,Z2033⟩,⟨(R u53 Z2810 53),Z6562,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z619,Z4157,(R Z7681 u64 64),Z619⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5180 u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2236,Z5748,Z2236,Z2236⟩,⟨(R u57 Z2949 57),Z6871,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4380,Z7825,(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5283 u87 87),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u79 Z2447 79),(R Z5857 u124 124),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3260,Z7115,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,(R Z7187 u64 64),(R u1 Z13 1)⟩,⟨Z897,(R Z4476 u106 106),Z897,Z897⟩,⟨(R Z1763 u106 106),Z5422,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6010,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3593,Z7427,(R u1 Z186 1)⟩,⟨Z1100,(R Z4638 u124 124),Z1100,Z1100⟩,⟨(R u46 Z1939 46),(R Z5532 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2727 53),(R Z6398 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3835,Z7583,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5103,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5682,Z2083,Z2083⟩,⟨Z2891,Z6654,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z680 78),(R Z4200 u87 87),Z7718,(R u78 Z680 78)⟩,⟨(R u32 Z1502 32),(R (R Z5219 u87 87) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5778 u106 106),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 Z3015 57),Z6971,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z7243,(R u65 Z31 65)⟩,⟨Z952,Z4524,Z952,Z952⟩,⟨Z1808,Z5453,Z1808,Z1808⟩,⟨Z2611,Z6114,Z2611,Z2611⟩⟩,⟨⟨(R Z254 u14 14),Z3642,Z7450,(R Z254 u14 14)⟩,⟨Z1121,Z4692,Z1121,Z1121⟩,⟨Z1982,Z5551,Z1982,Z1982⟩,⟨(R u117 Z2748 117),(R Z6489 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3875,Z7633,(R u79 Z531 79)⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨Z2151,(R Z5705 u124 124),Z2151,Z2151⟩,⟨Z2910,Z6742,Z2910,Z2910⟩⟩,⟨⟨(R u79 Z733 79),(R Z4240 u87 87),Z7756,(R u79 Z733 79)⟩,⟨(R u32 Z1555 32),(R Z5249 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 (R u46 Z2351 46) 48),(R Z5804 u124 124),(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7013,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3489,(R Z7292 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4570 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5477,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6226,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3721,Z7486,Z334⟩,⟨Z1150,Z4716,Z1150,Z1150⟩,⟨Z2014,(R Z5578 u124 124),Z2014,Z2014⟩,⟨(R u117 Z2782 117),(R Z6531 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3963 u124 124),Z7661,(R u68 Z574 68)⟩,⟨Z1392,Z5161,Z1392,Z1392⟩,⟨Z2220,Z5724,Z2220,Z2220⟩,⟨(R u121 Z2936 121),Z6826,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4348,Z7797,(R u79 Z749 79)⟩,⟨(R u32 Z1609 32),(R (R Z5269 u87 87) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2413,Z5828,Z2413,Z2413⟩,⟨(R Z3233 u64 64),Z7076,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,Z7383,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),Z4600,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z5502,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,Z6322,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z372 68),Z3794,Z7540,(R u68 Z372 68)⟩,⟨Z1221,(R Z5065 u87 87),Z1221,Z1221⟩,⟨(R u48 Z2045 48),(R Z5663 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u53 Z2820 53),Z6570,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4168,Z7688,(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,(R Z5184 u124 124),Z1447,Z1447⟩,⟨Z2240,(R Z5755 u106 106),Z2240,Z2240⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z6883 u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4388,(R Z7832 u64 64),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5288 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z5864,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7123,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z7200,(R u1 Z18 1)⟩,⟨(R Z914 u90 90),Z4492,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1771,Z5427,Z1771,Z1771⟩,⟨Z2581,Z6058,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3613,Z7432,(R u65 Z207 65)⟩,⟨Z1105,Z4648,Z1105,Z1105⟩,⟨Z1954,Z5538,Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z6410,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u26 Z456 26),Z3854,Z7588,(R u26 Z456 26)⟩,⟨(R u26 Z1302 26),Z5107,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u121 Z2121 121),Z5686,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2896,(R Z6669 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u78 Z686 78),(R Z4212 u87 87),Z7724,(R u78 Z686 78)⟩,⟨Z1509,(R Z5224 u87 87),Z1509,Z1509⟩,⟨(R u46 Z2299 46),(R Z5782 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3039 121),Z6979,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R Z7256 u64 64),Z35⟩,⟨Z967,Z4540,Z967,Z967⟩,⟨Z1816,(R Z5461 u124 124),Z1816,Z1816⟩,⟨Z2635,Z6138,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z269 78),Z3649,(R Z7460 u64 64),(R u78 Z269 78)⟩,⟨Z1125,(R Z4698 u124 124),Z1125,Z1125⟩,⟨Z1995,(R Z5556 u124 124),Z1995,Z1995⟩,⟨(R u53 Z2754 53),Z6493,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z543,Z3880,Z7640,Z543⟩,⟨Z1372,Z5144,Z1372,Z1372⟩,⟨Z2193,(R Z5709 u106 106),Z2193,Z2193⟩,⟨(R u57 Z2917 57),Z6768,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4246 u87 87),(R Z7767 u64 64),(R u79 Z737 79)⟩,⟨(R u32 Z1562 32),(R Z5256 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 (R u46 Z2359 46) 48),Z5809,(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7025,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3500,Z7305,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4575 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z5483,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,Z6253,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z341 4),Z3762,(R Z7500 u64 64),(R u4 Z341 4)⟩,⟨Z1154,(R Z4724 u124 124),Z1154,Z1154⟩,⟨Z2025,Z5582,Z2025,Z2025⟩,⟨(R u117 Z2786 117),Z6538,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4132,Z7670,(R u68 Z583 68)⟩,⟨(R u26 Z1398 26),Z5166,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2224,Z5730,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z6834,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4356,(R Z7807 u64 64),(R u79 Z753 79)⟩,⟨(R u32 Z1617 32),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2439,(R Z5832 u124 124),Z2439,Z2439⟩,⟨Z3243,Z7083,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3563,(R Z7391 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R Z4609 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z5506 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2713 u124 124),Z6342,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3801,(R Z7556 u64 64),(R u68 Z379 68)⟩,⟨(R Z1231 u87 87),(R (R Z5070 u87 87) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2057,(R Z5668 u106 106),Z2057,Z2057⟩,⟨(R u117 Z2834 117),Z6606,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4174,(R Z7696 u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1471,Z5189,Z1471,Z1471⟩,⟨Z2245,(R Z5759 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2977 121),(R Z6931 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4400,(R Z7841 u64 64),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5298 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 (R u46 Z2465 46) 48),Z5868,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7136 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z7221,(R u65 Z23 65)⟩,⟨Z922,(R Z4504 u124 124),Z922,Z922⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨Z2600,Z6070,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z214 65),Z3617,Z7438,(R u65 Z214 65)⟩,⟨Z1113,Z4678,Z1113,Z1113⟩,⟨(R Z1971 u110 110),(R Z5542 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2738 117),Z6430,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3861,(R Z7604 u64 64),(R Z514 u15 15)⟩,⟨(R u26 Z1311 26),Z5113,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2902,(R Z6686 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z695 78),(R Z4219 u87 87),(R Z7731 u64 64),(R u78 Z695 78)⟩,⟨(R u26 Z1518 26),(R Z5229 u87 87),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2334,(R (R Z5786 u106 106) u124 124),Z2334,Z2334⟩,⟨(R Z3073 u64 64),Z6985,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3427,Z7275,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4548,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R Z5467 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,(R Z6166 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R Z302 u15 15),Z3684,Z7468,(R Z302 u15 15)⟩,⟨Z1130,Z4704,Z1130,Z1130⟩,⟨Z2005,Z5561,Z2005,Z2005⟩,⟨(R u53 Z2758 53),Z6502,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3884,Z7647,(R u4 Z554 4)⟩,⟨Z1378,(R Z5151 u106 106),Z1378,Z1378⟩,⟨Z2204,(R (R Z5714 u106 106) u124 124),Z2204,Z2204⟩,⟨(R u57 Z2922 57),Z6791,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z741 79),Z4314,Z7782,(R u79 Z741 79)⟩,⟨Z1571,(R Z5260 u87 87),Z1571,Z1571⟩,⟨Z2401,(R Z5814 u124 124),Z2401,Z2401⟩,⟨Z3199,(R Z7030 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3521,Z7343,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R (R Z4580 u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z5487,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,Z6286,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z351 4),Z3778,Z7504,(R u4 Z351 4)⟩,⟨(R u32 Z1187 32),Z4730,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2029,Z5586,Z2029,Z2029⟩,⟨Z2806,Z6549,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z590 68),(R Z4150 u106 106),Z7676,(R u68 Z590 68)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5170,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2230,Z5742,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z6860,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4364,Z7820,(R u79 Z757 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5279 u87 87),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u79 Z2443 79),(R Z5836 u124 124),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3247,Z7107,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3570,Z7405,(R u68 Z169 68)⟩,⟨(R Z1070 u87 87),Z4614,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1919,(R Z5522 u106 106),Z1919,Z1919⟩,⟨(R Z2717 u124 124),Z6361,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3823,Z7568,(R u1 Z396 1)⟩,⟨Z1235,(R Z5092 u106 106),Z1235,Z1235⟩,⟨Z2068,Z5672,Z2068,Z2068⟩,⟨(R u117 Z2846 117),(R Z6626 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4180 u124 124),(R Z7704 u64 64),(R u78 Z634 78)⟩,⟨Z1476,(R Z5208 u87 87),Z1476,Z1476⟩,⟨(R u48 Z2253 48),(R Z5764 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3001 57),Z6944,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z864,(R Z4412 u124 124),(R Z7852 u64 64),Z864⟩,⟨Z1735,(R Z5305 u87 87),Z1735,Z1735⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z5872 u124 124),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3323,(R Z7157 u64 64),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39294 ok39294)
