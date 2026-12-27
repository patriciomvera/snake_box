import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s40102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 104464342564896) (lf 90117)) (node (lf 1026919682161262724) (lf 1080962875541815348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 1135024764445753430) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 1022431474152505358) (lf 1876195) (lf 1876195))) (node (node (lf 1384581) (lf 3506533) (lf 11140923430) (lf 1384581)) (node (lf 131403519221927) (lf 138546787287047) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629901) (lf 1035953265466703916) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 846777891659677752) (lf 1859787) (lf 1859787))) (node (node (lf 11879456911) (lf 138547391594503) (lf 972881980096708670) (lf 11879456911)) (node (lf 103915996881045) (lf 131953073193006) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933395) (lf 1080962874132299828) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 7231979437793722482700) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 138549069316101) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622509769) (lf 9150548944137946316878) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 846758100114833428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597573) (lf 3195205) (lf 7010555471708161441828) (lf 1597573)) (node (lf 3825541159) (lf 1008908580038639674) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1026916379263352876) (lf 5973286981) (lf 5973286981)) (node (lf 1099004218327990436) (lf 1022413882503069718) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5033385995) (lf 3506539) (lf 972874282844225584) (lf 5033385995)) (node (lf 62125695688745) (lf 1135030259721961477) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858300615) (lf 7896044228741662457902) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 15235268670) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094675) (lf 12482723847) (lf 114362497499206) (lf 10403094675)) (node (lf 3422871575) (lf 12482936890) (lf 3422871575) (lf 3422871575)) (node (lf 51132995510293) (lf 8265060181606887161914) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 82472901722126) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357582479) (lf 123154228576300) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819308721) (lf 927837191353778222) (lf 12819308721) (lf 12819308721)) (node (lf 14765670554) (lf 1026943867054456916) (lf 14765670554) (lf 14765670554)) (node (lf 3260685) (lf 7010483406417541988374) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3490127) (lf 8117450188125295378468) (lf 565253)) (node (lf 3959791659) (lf 1008918475643289676) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1008908577555300396) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498697) (lf 1022425977802244128) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 107764488110136) (lf 9887797121270329483268)) (node (lf 3959857203) (lf 12483543098) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 1080959575597416494) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 118753900347480) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 15033171975) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 13825114190) (lf 12416622745) (lf 12416622745)) (node (lf 12617996333166656897046) (lf 8412679170193105797178) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1693419988130267224) (lf 103363622961166) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 158336117121040) (lf 837765192095219717) (lf 158336117121040) (lf 158336117121040)) (node (lf 5033746499) (lf 102265185271866) (lf 5033746499) (lf 5033746499)) (node (lf 6510338127) (lf 9298167937122211463254) (lf 6510338127) (lf 6510338127)) (node (lf 3293463) (lf 7231979443291280621590) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335879) (lf 3227993) (lf 828753597209968678) (lf 335879)) (node (lf 90673421238059478307651620) (lf 1135020364855738446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 123151745450028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 1022418281623388198) (lf 893003) (lf 893003))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 114361826410556) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 688172) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 837768492375031860) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919390896) (lf 81373255860236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410071) (lf 16912539772) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 125358687682646) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1008918473160163404) (lf 1777753) (lf 1777753)) (node (lf 14020088509751603462204) (lf 87970862596116) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11476967587) (lf 1135002771930857477) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 113260301549646) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600452128) (lf 1022399588180606988) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244331) (lf 108861986488346) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3227961) (lf 891800694129475616) (lf 155655)) (node (lf 6912598055) (lf 1135006071070359604) (lf 6912598055) (lf 6912598055)) (node (lf 127008023109831) (lf 1135030262003892320) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 1022405086275698708) (lf 1876069) (lf 1876069))) (node (node (lf 1646737) (lf 3424615) (lf 846773493277622320) (lf 1646737)) (node (lf 105015105904783) (lf 1035945571099918422) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 1135033558256893996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1022424879901212728) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 1294471) (lf 12751454270) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728707) (lf 8412679166894570913844) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 882782499758440460) (lf 1728691) (lf 1728691))) (node (node (lf 155032951603210) (lf 98964972404780) (lf 155032951603210) (lf 155032951603210)) (node (lf 4228341807) (lf 95668115193900) (lf 4228341807) (lf 4228341807)) (node (lf 136903762043033) (lf 9150593980134220103758) (lf 136903762043033) (lf 136903762043033)) (node (lf 3482023) (lf 855765299369590804) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3342661) (lf 7231952429390097743908) (lf 1597575)) (node (lf 7046766629) (lf 1035930177802911802) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 837768490630152236) (lf 7047159881) (lf 7047159881)) (node (lf 13208364209916567371846) (lf 1022431474689376278) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 13624254603) (lf 3441009) (lf 11812012080) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 1080989263820882020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967695) (lf 9150422825756193669166) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 1022431477910601798) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 13825064965) (lf 118761215164496) (lf 12013723795)) (node (lf 1396146674166186006) (lf 126456320278586) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 102762974708232082422267924) (lf 9298077849736501100602) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114357) (lf 87970459942926) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014032031895) (lf 125353251864620) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685090977) (lf 1026916383156109358) (lf 12685090977) (lf 12685090977)) (node (lf 1810525) (lf 1080989262411497556) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 747680007824130070) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3260753) (lf 114360215797796) (lf 1613957)) (node (lf 11745452195) (lf 1080976069681348684) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 927853678659469356) (lf 1663115) (lf 1663115)) (node (lf 66527500754985) (lf 124805307940896) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112159850864772) (lf 3473785) (lf 120958627840056) (lf 112159850864772)) (node (lf 12148170899) (lf 14362591318) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 9150548926545760272430) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 15235481688) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 15301927012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 126457662455886) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 8412724206189379584058) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 108861181181966) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 123705863954585) (lf 95663149137925) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 1035930179480633402) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 9150666042126304673878) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244315) (lf 104463671476246) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335877) (lf 3277151) (lf 7231979452087373643814) (lf 335877)) (node (lf 1433647) (lf 123151745449991) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 136347495596076) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 1022435873809694758) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 3506559) (lf 990895278423507004) (lf 1140973581)) (node (lf 93091568007182266614972436) (lf 15435874348) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132505178579089) (lf 8855274923874838855732) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 6493974566855176880140) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 95668115922990) (lf 5972893717) (lf 5972893717)) (node (lf 855787295844221082) (lf 138552827412566) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287348809) (lf 8486466156383682871372) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104127525053) (lf 7969732111551181389844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013887651) (lf 918833288956182580) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 1035941174596911182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890896033) (lf 1022408384273760268) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 7010501426313609642016) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 990879885260718112) (lf 548875)) (node (lf 783718705347707014) (lf 927843786745823290) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 1135033560538775654) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598382910851810972958756) (lf 1022420479438716948) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7379454317793767374980) (lf 3228009) (lf 855780693203468336) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 1117010364392734806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784583) (lf 810743596075876398) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 15235219512) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 11678031918) (lf 8117504248913009967172) (lf 1204243)) (node (lf 4228325427) (lf 123157382692916) (lf 4228325427) (lf 4228325427)) (node (lf 48933972369429) (lf 8855446060660679245876) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 936825694615896076) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579275) (lf 112159112134700) (lf 10671579275) (lf 10671579275)) (node (lf 12819325103) (lf 10603888684) (lf 12819325103) (lf 12819325103)) (node (lf 1008925627905540248) (lf 9298194954321929224270) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3260743) (lf 7010609514903689986084) (lf 1335443)) (node (lf 11342766245) (lf 1116994971229945914) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 963869282075574316) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 124804636934166) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3359091) (lf 846777891995222072) (lf 11476885643)) (node (lf 11879702697) (lf 1135032459349426276) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 9150503890549486485550) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 925807) (lf 15235334214) (lf 925807) (lf 925807))) (node (node (lf 7748434236364146507923) (lf 688133) (lf 13959495760) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 113263388508236) (lf 3825639465) (lf 3825639465)) (node (lf 52232775721043) (lf 8412643141396086767674) (lf 52232775721043) (lf 52232775721043)) (node (lf 1135043461982748852) (lf 6936723447322287325198) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 855771900802187414) (lf 131950321729580) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 104466222612640) (lf 1135002774213197870) (lf 104466222612640) (lf 104466222612640)) (node (lf 68725718556749) (lf 1135033558256894036) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195157) (lf 7674674279463350894614) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3424597) (lf 11006705700) (lf 581639)) (node (lf 12550758539) (lf 1135019265209892940) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 1035940071326973996) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738633) (lf 1022408385884373028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 7969849227131725791292) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 16107421808) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 9150593962542034059310) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 1859688) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 711652314142883974) (lf 16107217008) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638710399003) (lf 14362001492) (lf 34638710399003) (lf 34638710399003)) (node (lf 118211661586583) (lf 8855464078357723643962) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 9530228750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15100813465) (lf 1008901982968873006) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 927853684028194892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 8855473106447699329120) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 990874387702579222) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 855775194974240806) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 126452763508820) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 1080981565829988396) (lf 121509793849485) (lf 121509793849485)) (node (lf 13355938164704931299370) (lf 1022421580829409328) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 2214731789) (lf 112159246352389) (lf 12617318460) (lf 2214731789)) (node (lf 101716973740181) (lf 98967723868206) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 8265060178308352278580) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 90169349013516) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 10604306516) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (node (lf 66526963769429) (lf 9298167931624653324364) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104060407996) (lf 91269397528596) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 55528894341157) (lf 98961684070407) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 125354929586260) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709823844512) (lf 1022425976460066828) (lf 123709823844512) (lf 123709823844512)) (node (lf 3440943) (lf 7674638256163890004000) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7010510435711887654948) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 963872580610506757) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 837765192095219756) (lf 5436416071) (lf 5436416071)) (node (lf 134705543946405) (lf 9932922900) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2885787659) (lf 3359083) (lf 107763951239216) (lf 2885787659)) (node (lf 8781505959783715618958) (lf 1026943867054456839) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 8855247898978539700270) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 15235252284) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570207763) (lf 12080021511) (lf 990899676470018116) (lf 5570207763)) (node (lf 4228325399) (lf 136351522422836) (lf 4228325399) (lf 4228325399)) (node (lf 51133264076869) (lf 9150611980239078457396) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 120955675049996) (lf 8389566549) (lf 8389566549))) (node (node (lf 837756402512576650) (lf 8926167084) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015844126878) (lf 131951999451180) (lf 105015844126878) (lf 105015844126878)) (node (lf 1117015867454455960) (lf 1035945568885194836) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326217) (lf 9932881940) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3457357) (lf 103365099356196) (lf 1089541)) (node (lf 12416524453) (lf 927853678659469319) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1080962874132037676) (lf 5302231115) (lf 5302231115)) (node (lf 1108012517094375590) (lf 1022408385615937568) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217674763) (lf 3506547) (lf 8117423177522647384120) (lf 42334217674763)) (node (lf 16174686353) (lf 1135043454465704056) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 9298086850338686091310) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 124808529248336) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 14362001413) (lf 14764720220) (lf 83418980840614172431630340)) (node (lf 66524279119913) (lf 125358016593996) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232641470535) (lf 1008908577555513402) (lf 52232641470535) (lf 52232641470535)) (node (lf 136356019618006) (lf 7674638246268285353998) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1318945) (lf 138546786959365) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1008905283181477940) (lf 1597507) (lf 1597507)) (node (lf 139103322218701) (lf 8412724221582542372950) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162391) (lf 7010609507207108591638) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3424599) (lf 96768163708966) (lf 1630343)) (node (lf 33538393350181) (lf 1080977167783411717) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 1008919572671741996) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751456828358694338600) (lf 1022421580024102948) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955787) (lf 3473789) (lf 882808888037507132) (lf 113810124955787)) (node (lf 29140480991253) (lf 12080021548) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595529) (lf 8855473078959908634670) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 78074720927756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963857191810515078) (lf 16644104312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584825526706189451290) (lf 16107044948) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1108004270019068054) (lf 8412643151291691417676) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1711436585663037532) (lf 7010438369321756573716) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2617548835) (lf 1035923580733145134) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1035940075085283404) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555735073) (lf 9298276031209849946212) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227941) (lf 96767358402586) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3375461) (lf 108862791794726) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 136347495596037) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301325) (lf 1035951066443415596) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 1022435874480783408) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 125353386082309) (lf 107764890763326) (lf 5436088337)) (node (lf 134702859493557) (lf 117659421818926) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855446076609772716176) (lf 8265069185507607035956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 96766418878476) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 123155906617440) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 136354743648356) (lf 68723570810925) (lf 68723570810925)) (node (lf 103971162662587912732344344) (lf 1008919572671791182) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 25636356158) (lf 7231952420594004721684) (lf 25636356158) (lf 25636356158))) (node (node (lf 125906229436579) (lf 1026919677798285317) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1026938373388664918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 15234859020) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7010609512704666730528) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 7305793446681575456800) (lf 155653)) (node (lf 1026919682362613892) (lf 1116991672560844852) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393151171) (lf 1026943870946803808) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 1022435872199081998) (lf 1892579) (lf 1892579))) (node (node (lf 1646725) (lf 3539301) (lf 7674674293757002055728) (lf 1646725)) (node (lf 105015240155279) (lf 1008923970718318599) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132676) (lf 1080989262411497516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 1022420481854636088) (lf 1859755) (lf 1859755))) (node (node (lf 14026940559) (lf 1294341) (lf 118760007204926) (lf 14026940559)) (node (lf 134702322458773) (lf 136351119769646) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761491) (lf 1116991671688134708) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 855760901994168332) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 138549069406332) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 136355548954736) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930391) (lf 9298122896727891165262) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260675) (lf 846758100785922068) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138823) (lf 3227973) (lf 792723701350400036) (lf 1138823)) (node (lf 7046766631) (lf 1026922976333217797) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1080959575597105196) (lf 7047028805) (lf 7047028805)) (node (lf 9003074083391570215076) (lf 1022418280549646358) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9597722763) (lf 3285391) (lf 118759067680816) (lf 9597722763)) (node (lf 62125695688721) (lf 1135030260460388448) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858300559) (lf 8264979110216524578862) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 1022431477776384068) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 12483354682) (lf 120959567364166) (lf 12013707411)) (node (lf 4228177943) (lf 117660227125306) (lf 4228177943) (lf 4228177943)) (node (lf 102762974726248130400632900) (lf 8412634134196832010298) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187076642734132) (lf 84671925010446) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 105014166282391) (lf 123151745122311) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819308705) (lf 95668115505198) (lf 12819308705) (lf 12819308705)) (node (lf 14765605018) (lf 1080987063388209236) (lf 14765605018) (lf 14765605018)) (node (lf 3326221) (lf 87970996813846) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3178833) (lf 107763145932836) (lf 1155205)) (node (lf 3959808043) (lf 1026932874152804428) (lf 3959808043) (lf 3959808043)) (node (lf 1695947) (lf 1026922976333217836) (lf 1695947) (lf 1695947)) (node (lf 66528037642343) (lf 1022431475360464928) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79174300680324) (lf 3408249) (lf 8117504242315940200504) (lf 79174300680324)) (node (lf 483379) (lf 13691502668) (lf 483379) (lf 483379)) (node (lf 53331750395977) (lf 1135002771931168814) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 124809066037336) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966046916740) (lf 15033491552) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622837) (lf 117661569302606) (lf 16711622837) (lf 16711622837)) (node (lf 12617969311018801217558) (lf 8855401027962940342330) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1693419988130267192) (lf 855762001505796110) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1297089471455625232) (lf 837765197128482862) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5570650179) (lf 963872585442574394) (lf 5570650179) (lf 5570650179)) (node (lf 6376054863) (lf 8486529212276024311894) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 7674701301061115166742) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3277145) (lf 101166210285606) (lf 598023)) (node (lf 90673421184014633310388236) (lf 117653516222469) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939107644646129676) (lf 125351037141036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 855775195309785126) (lf 892971) (lf 892971))) (node (node (lf 7600842271574581174406) (lf 3408255) (lf 8117540273311982485564) (lf 7600842271574581174406)) (node (lf 64325524299797) (lf 14362001452) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178579145) (lf 7896044232040197341236) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 82472767504396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893719) (lf 10603560967) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348821) (lf 1080976068271833164) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664527069) (lf 6936714443421567451156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013838499) (lf 1135002772535476270) (lf 12013838499) (lf 12013838499)) (node (lf 125907840344261) (lf 963883580558852174) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944727638820388896) (lf 1022401787203895308) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375405) (lf 114359544709146) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286727) (lf 3309881) (lf 108862389141536) (lf 286727)) (node (lf 88859811084653856798556166) (lf 918836583665713157) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 1035953269224816740) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 1022407285298987028) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384601) (lf 3457383) (lf 103365904662576) (lf 1384601)) (node (lf 105015105872015) (lf 1080981565829988357) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 1135039055815114796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 1022435875017654328) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 360453) (lf 12751536190) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 113261777895476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728659) (lf 8855401024664405458996) (lf 1728659) (lf 1728659)) (node (lf 1108019663920054450) (lf 107761535320076) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102815008776339) (lf 102258474057733) (lf 102815008776339) (lf 102815008776339)) (node (lf 516155) (lf 98966650126380) (lf 516155) (lf 516155)) (node (lf 136904298930377) (lf 9298167932724164952142) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 855765300040679444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3162439) (lf 7969822192339821985828) (lf 1204363)) (node (lf 3825606697) (lf 1080966174076698682) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 918833285130780716) (lf 13490512069) (lf 13490512069)) (node (lf 13208364209916567371814) (lf 1022435872735952918) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 10403045515) (lf 3457393) (lf 7010609525898806263864) (lf 10403045515)) (node (lf 91882494582086001678942224) (lf 1117018060839911524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 113813078204559) (lf 9297996778346138517550) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399366860) (lf 1022435875957178438) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14161207443) (lf 13825515598) (lf 990906273539784784) (lf 14161207443)) (node (lf 1396149973103722518) (lf 131953878499386) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 102762974726246480931749908) (lf 927843783457488954) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 6125057700878335901710) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 125353386082348) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685025441) (lf 1035923582410866734) (lf 12685025441) (lf 12685025441)) (node (lf 53332555767885) (lf 1117018059967332436) (lf 53332555767885) (lf 53332555767885)) (node (lf 3260687) (lf 91269531746326) (lf 3260687) (lf 3260687)))) (node (node (node (lf 122887) (lf 3342673) (lf 118758262374436) (lf 122887)) (node (lf 12550791339) (lf 1117004866700378188) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 112155823800364) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 124805308022816) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3506553) (lf 12348801080) (lf 1171471)) (node (lf 12550824099) (lf 15033679968) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 9298122879135705120814) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 15235514460) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 15435874309) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622809) (lf 131955220676686) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 8855446063959214129210) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708437720) (lf 114358739402766) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829777) (lf 95666437783598) (lf 10805829777) (lf 10805829777)) (node (lf 14161584323) (lf 1080966175754420282) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051153) (lf 9298239994716249522262) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277083) (lf 107762206408726) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598021) (lf 3318163) (lf 7674701309857208188966) (lf 598021)) (node (lf 26941189349391) (lf 125351037140997) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 138546787287084) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 124805710676006) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 3539327) (lf 120958896275516) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 16107044908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353737) (lf 7600977391653600460852) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 7674566187574735667212) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 98966650789940) (lf 3825475609) (lf 3825475609)) (node (lf 855787295844155546) (lf 125359358771296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769431) (lf 9150548943038434689100) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104597410012) (lf 90169885884436) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 8338730055520019054755) (lf 918833289090400308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1117005967889727566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709622460577) (lf 1022418279878557708) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506477) (lf 90170691190816) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 120957017227296) (lf 286739)) (node (lf 8486285992611741450374) (lf 927843783054671879) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 1117024659587399792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678058756990325784612) (lf 1022421578950361108) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1138699) (lf 3260777) (lf 104465416306736) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1135024762163740677) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 7896017207143898185774) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 1022421581634715708) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 11678048302) (lf 936856480941473860) (lf 1543675923)) (node (lf 3825623079) (lf 125356405981236) (lf 3825623079) (lf 3825623079)) (node (lf 51132995625029) (lf 9298167918430513791028) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 114358605185036) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550660251) (lf 112159246352428) (lf 12550660251) (lf 12550660251)) (node (lf 12819325087) (lf 123155906297900) (lf 12819325087) (lf 12819325087)) (node (lf 1117015867454570648) (lf 9150666037728258162766) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227913) (lf 114359142055956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3342663) (lf 7231970443788607258660) (lf 1597587)) (node (lf 11879653543) (lf 1135009369000722437) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1008905279020367916) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365720846534) (lf 15234940950) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13624369291) (lf 3391859) (lf 103366441533496) (lf 13624369291)) (node (lf 11879702673) (lf 1135039055815114757) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416656526) (lf 9298077843139431333934) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211023) (lf 1022435876628267088) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 1089620) (lf 120960775323736) (lf 1220629)) (node (lf 8120639541) (lf 13690896460) (lf 8120639541) (lf 8120639541)) (node (lf 52232775721031) (lf 8855364999165921312826) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 7010510423617259749390) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771900802187406) (lf 131948911886343) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 104466222547104) (lf 837768497341087796) (lf 104466222547104) (lf 104466222547104)) (node (lf 15101305037) (lf 1117024657037197396) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 8117396137233185439766) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3490133) (lf 6936768496512700645414) (lf 1171591)) (node (lf 837765199679471754) (lf 1026933971449659397) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388872717) (lf 1080976068271767596) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 1022413883442593828) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96217938927759) (lf 3391869) (lf 855787289602146364) (lf 96217938927759)) (node (lf 31339638579237) (lf 16644292728) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 9298167915131978907694) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 5903597691702104670220) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7895918115861830975622) (lf 16107233392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455804051498) (lf 15033172052) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135804116066455) (lf 9298194943326812946490) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708208312) (lf 9530310670) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 15100813457) (lf 1008901983103090734) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 112160789921868) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 9298240000213807661152) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 120956346138646) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3473761) (lf 855775195645329446) (lf 1106053)) (node (lf 34637770711055) (lf 131948912214021) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 1117010363385823276) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 1022424879364341808) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 9060384773) (lf 7969876249829001691198) (lf 3288473613)) (node (lf 99517816152213) (lf 102266258800686) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855378520966094717072) (lf 8412634130898297126964) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 7010510422517748121612) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 117658348077061) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 138553498501216) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287332377) (lf 9150666036628746534988) (lf 53332287332377) (lf 53332287332377)) (node (lf 1139544861982818492) (lf 8117360107336654782484) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88253503491431971867082756) (lf 963869285229969460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 131951999451220) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709823778976) (lf 1022431474018287628) (lf 123709823778976) (lf 123709823778976)) (node (lf 3457327) (lf 96767761055776) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7305658340891777351716) (lf 1138821)) (node (lf 1384489) (lf 963872583764852794) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 918829986595848236) (lf 5973286983) (lf 5973286983)) (node (lf 1099008066820260036) (lf 15234924564) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5033271307) (lf 3391851) (lf 891809490222497840) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 1026943869403299936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 7527109347266800336942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 972881979761164350) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 12080701492) (lf 120959433146436) (lf 1812127763)) (node (lf 3825524759) (lf 138550545711156) (lf 3825524759) (lf 3825524759)) (node (lf 51133264076821) (lf 8855473082258443518004) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 9396011020) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615255) (lf 9060384812) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819341497) (lf 136350046027820) (lf 12819341497) (lf 12819341497)) (node (lf 14832787611) (lf 1080981565829988436) (lf 14832787611) (lf 14832787611)) (node (lf 3178765) (lf 9932963860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3490125) (lf 7231979450987862016036) (lf 106501)) (node (lf 12416589993) (lf 112155823800325) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1135006070465789996) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 1022413883174158368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 855785090578890808) (lf 9887652990688889487364)) (node (lf 1080961229026295952) (lf 1294380) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53331750412365) (lf 963865983540953134) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 13959454800) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645284720644) (lf 14362386518) (lf 14764802140) (lf 10182981059645284720644)) (node (lf 66524279119897) (lf 131955086458956) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232641470487) (lf 1026922976333430842) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 8117360104038119899150) (lf 2039929) (lf 2039929))) (node (node (lf 158331889188880) (lf 138547391594540) (lf 158331889188880) (lf 158331889188880)) (node (lf 4765294659) (lf 1135006072748081204) (lf 4765294659) (lf 4765294659)) (node (lf 138553499295948) (lf 8486511197877514797142) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211543) (lf 8117414151631694954518) (lf 3211543) (lf 3211543)))) (node (node (node (lf 57349) (lf 3473751) (lf 7010591501604692099110) (lf 57349)) (node (lf 26941055082509) (lf 1117005965339246599) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1080977167783411756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 124805576458276) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113811198828687) (lf 3506557) (lf 107764756545596) (lf 113811198828687)) (node (lf 33538930286629) (lf 12482723884) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353743) (lf 9150620984139798331438) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 5903624713299868942348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 16912449541) (lf 1253401) (lf 1253401)) (node (lf 11584834533905444192282) (lf 16643981396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076770979996205891734) (lf 9150512914241415659596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037500) (lf 82473304375316) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2885984291) (lf 1080959575597105157) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 1080976071359070284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 9298276032309361573990) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 103364428267546) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646727) (lf 3391845) (lf 114360350015526) (lf 1646727)) (node (lf 97318524510375) (lf 136348368306260) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 1080987063388209196) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 124806381764656) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 131950455947269) (lf 108864402407486) (lf 5436219409)) (node (lf 101716973625493) (lf 123156980039726) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 8855364995867386429492) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 101164465455116) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 125354929586181) (lf 12416393365) (lf 12416393365)) (node (lf 1423171021246464044) (lf 138553766936676) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 103972048106303450790821912) (lf 1080977167783460942) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 210014103650366) (lf 7674674278363839266836) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 810740302977712260) (lf 1026919680013271092) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217821735768226848774) (lf 1035945572643422294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827491) (lf 1022405085873045518) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 103364830920736) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 882793494874718240) (lf 548869)) (node (lf 1368103) (lf 1116991671687872519) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 1080987066475348064) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 15234875406) (lf 1859779) (lf 1859779))) (node (node (lf 1253521) (lf 3359079) (lf 828759095439196208) (lf 1253521)) (node (lf 131403519221903) (lf 1026938369496236037) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 1135032458745249836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 1022421581366280248) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 1294469) (lf 990896377935134782) (lf 10805715085)) (node (lf 6936804533563976614036) (lf 138550143057966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 1135006070466052148) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 104463000387596) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 95666437472300) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 138554572243056) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622509721) (lf 8412724217184495861838) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293443) (lf 103364025614356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3260741) (lf 96768029491236) (lf 1204359)) (node (lf 3288670245) (lf 1026922978548154426) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1116988373152940076) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 1022421579084578838) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3375473) (lf 120958090969136) (lf 10403029131)) (node (lf 62125695672361) (lf 1035953267547095140) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967751) (lf 8412553062806469427246) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 124807723941956) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 13690830853) (lf 13288325190) (lf 14161191059)) (node (lf 1396149973103820838) (lf 123157785346106) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 102762089264516544363790356) (lf 8855355991966666555450) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980582645) (lf 6493974567954688507918) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282383) (lf 123154362794028) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819243169) (lf 963865988372807726) (lf 12819243169) (lf 12819243169)) (node (lf 120960373571738) (lf 1135030259721961556) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162383) (lf 7674593214670058078230) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3211601) (lf 108862657576996) (lf 1220741)) (node (lf 3959775243) (lf 1035940073407561804) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 1080966172666970156) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243881) (lf 1022435873407041568) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918813498284261508) (lf 3424633) (lf 114361557975096) (lf 918813498284261508)) (node (lf 12550840499) (lf 13825720398) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 8265105211006091182126) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 124809066119256) (lf 16175194319) (lf 16175194319))) (node (node (lf 98966248267908) (lf 15301640197) (lf 98966248267908) (lf 98966248267908)) (node (lf 136901614280873) (lf 123159127523406) (lf 136901614280873) (lf 136901614280873)) (node (lf 12617996333166656798742) (lf 9150548933142830039098) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1693419988130136120) (lf 104463134605326) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 1297089471455625232) (lf 918829990421299246) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97322144410151951708749891) (lf 1008908581716361274) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1576312652513853518) (lf 9298185951520720978006) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3162395) (lf 8117423158830949711894) (lf 3162395) (lf 3162395)))) (node (node (node (lf 139269) (lf 3342681) (lf 7010609516003201613862) (lf 139269)) (node (lf 90673421238059478307651596) (lf 117656670355540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 126450682986540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909411) (lf 1022425978204897318) (lf 909411) (lf 909411))) (node (node (lf 7600842271574514024582) (lf 3441023) (lf 972880879913992252) (lf 7600842271574514024582)) (node (lf 93091568025198314593337380) (lf 15033172012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 8264979113515059462196) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124760752) (lf 6493947545257412608012) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214797333) (lf 10604306476) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 131955757547606) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1135019264605585484) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664527037) (lf 7010501419716539875348) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11476983971) (lf 1135002772669693998) (lf 11476983971) (lf 11476983971)) (node (lf 918844288368394372) (lf 1008919576832639054) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961617) (lf 1022405085738827788) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 990876586725834778) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 114359947362336) (lf 548871)) (node (lf 96218610196643) (lf 918836587491065914) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486430125394151096454) (lf 1117018062517633124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 1022413882368851988) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646745) (lf 3178857) (lf 7231979457584931782704) (lf 1646745)) (node (lf 131403384938639) (lf 1117010364258517078) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 6862999539014284247086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 124806918635576) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 1089580) (lf 891820485338775620) (lf 14027071633)) (node (lf 9002857884217955877012) (lf 12080283700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133264076883) (lf 8412724202890844700724) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 102263507337260) (lf 10671579283) (lf 10671579283)) (node (lf 4228341807) (lf 102265185058860) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930329) (lf 8486529207877977800782) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 104463537258516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3211591) (lf 828752498369429540) (lf 1335435)) (node (lf 7046832169) (lf 1116994971095728186) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 927840484519739436) (lf 14027399367) (lf 14027399367)) (node (lf 13208364209366475784230) (lf 1022438071759241238) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 11476787339) (lf 3482023) (lf 7231970454783723536440) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1117018059967332359) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071971074416656582) (lf 8265060175009817395246) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1957999) (lf 124807858077766) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 13825064967) (lf 120960238452816) (lf 12013756563)) (node (lf 1396149972701069334) (lf 136351925076026) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 102762974726248130400518164) (lf 7896134307331279798330) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549813) (lf 7010501416418004992014) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014031999119) (lf 126452763508780) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416589985) (lf 1080959578684653614) (lf 12416589985) (lf 12416589985)) (node (lf 68725987057749) (lf 1135032458745249876) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326223) (lf 8117360108436166410262) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3375445) (lf 120957285662756) (lf 188423)) (node (lf 11745452171) (lf 1117004866834595916) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 963882476215304236) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227529) (lf 10738229280) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 12348883000) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 15302115428) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 8412724199592309817390) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 811102) (lf 16040714415) (lf 16040714415))) (node (node (lf 118208171548823) (lf 15436144742) (lf 118208171548823) (lf 118208171548823)) (node (lf 1116994424494424216) (lf 136353267253326) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 119311441649815) (lf 9150593969139103825978) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905708437688) (lf 118756785979406) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 123705863954577) (lf 963865986695086126) (lf 123705863954577) (lf 123705863954577)) (node (lf 13624729795) (lf 1116994972773449786) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051105) (lf 8486529217773582450784) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178785) (lf 108861718052886) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3342687) (lf 7969849215037097885734) (lf 204817)) (node (lf 34637904994343) (lf 125353251864660) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849541) (lf 1008923970718318636) (lf 121509793849541) (lf 121509793849541)) (node (lf 811051) (lf 15235072038) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 1089543) (lf 103361073102908) (lf 3288473615)) (node (lf 103916265447603) (lf 16643981356) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353681) (lf 918833285667848244) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 87970325725196) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 112160789856261) (lf 5972959257) (lf 5972959257)) (node (lf 846779546229620890) (lf 126458870415456) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287348761) (lf 8412724216084984234060) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104597409980) (lf 6789149498030877360148) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1351717) (lf 927840488210939956) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 1135020366399242318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709823844560) (lf 1022420478901846028) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522861) (lf 6789149504627947126816) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 10738188320) (lf 548883)) (node (lf 1035920284480454790) (lf 102260219002885) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 1135039058096914544) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1022431474555158548) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3309929) (lf 7305793455477668479024) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1135024762768031830) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784527) (lf 8264952088618760306734) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 990895278759051324) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 12080021509) (lf 114362363281476) (lf 1812111379)) (node (lf 3825623063) (lf 126455917625396) (lf 3825623063) (lf 3825623063)) (node (lf 51132995624981) (lf 8486529193584326639668) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131061) (lf 118756651761676) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627475) (lf 113254932512773) (lf 12550627475) (lf 12550627475)) (node (lf 12819226783) (lf 125354929586220) (lf 12819226783) (lf 12819226783)) (node (lf 1117012018962432152) (lf 9298239990318203011150) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260681) (lf 990873288190951444) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3375437) (lf 7969840206738331500580) (lf 1597603)) (node (lf 12416524455) (lf 1135009369605242938) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 1026919677798285356) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720846502) (lf 1022431474957811738) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7231979461982978293816) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 1135039056419192944) (lf 16174686383) (lf 16174686383)) (node (lf 1071971074416623758) (lf 927837186387722286) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584210991) (lf 990906273875329104) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 688135) (lf 14496284760) (lf 10182836929063844724740)) (node (lf 8120639529) (lf 117661435084876) (lf 8120639529) (lf 8120639529)) (node (lf 52232775720983) (lf 9150512904345811009594) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 91268994875406) (lf 16712130775) (lf 16712130775))) (node (node (lf 855771900802154638) (lf 131950455947308) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 104465954111648) (lf 918833290633904180) (lf 104465954111648) (lf 104465954111648)) (node (lf 16980386013) (lf 1135039055815114836) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 828744801116946454) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3359063) (lf 7010555472807673069606) (lf 1237127)) (node (lf 26941055131661) (lf 1026933973664432206) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140365) (lf 1135019264605519916) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642281) (lf 1022418281489170468) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124972175) (lf 3416479) (lf 855787290273235004) (lf 113810124972175)) (node (lf 31339638579221) (lf 16912728188) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595533) (lf 8486529190285791756334) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 6493893502061884063756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 16643981317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11584834534455804051482) (lf 15301640276) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1108004270019068102) (lf 9150666026733141884986) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905573990584) (lf 6124994653782087483412) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1008894837821472912) (lf 1026916381478387758) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412161093) (lf 963882481047224396) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800657) (lf 8855473108646722584676) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326241) (lf 10067099670) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187975) (lf 3490145) (lf 104464745218086) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 131950321729620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 1135024762163740716) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 1022425978875985968) (lf 1941731) (lf 1941731))) (node (node (lf 5435957261) (lf 8926167047) (lf 882809986878046270) (lf 5435957261)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906966672) (lf 8486421107193269551156) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1666395640378834994) (lf 7674638245168773726220) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 12416393367) (lf 123155906297861) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 126459138850916) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426865737) (lf 9298239989218691383372) (lf 66526426865737) (lf 66526426865737)) (node (lf 25636487262) (lf 96766955749396) (lf 25636487262) (lf 25636487262))) (node (node (lf 88255274414891845003001860) (lf 1008905281503756340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 138549069316180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709555343520) (lf 124803965763596) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211569) (lf 7010591498306157215776) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3359043) (lf 91270471270436) (lf 1204357)) (node (lf 2751782949) (lf 963872580610506759) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 95663149137964) (lf 7047028807) (lf 7047028807)) (node (lf 1099008066820260004) (lf 1022405086409916438) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1812062219) (lf 3441003) (lf 108863462883376) (lf 1812062219)) (node (lf 1450033) (lf 1035951068658057312) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 7600896323561772761134) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 124807321288766) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570256915) (lf 12482723845) (lf 13154107460) (lf 5570256915)) (node (lf 4228276263) (lf 112162668904506) (lf 4228276263) (lf 4228276263)) (node (lf 48933972254741) (lf 7600977394952135344186) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 9396092940) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615247) (lf 117656670355500) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819341489) (lf 138549069316140) (lf 12819341489) (lf 12819341489)) (node (lf 14832722075) (lf 1117010363385823316) (lf 14832722075) (lf 14832722075)) (node (lf 3195149) (lf 6125039690877872898070) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3359055) (lf 855774096133701668) (lf 172037)) (node (lf 1400875) (lf 112159112200268) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 918836583665713196) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 1022418281220735008) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797105876965343236) (lf 3195253) (lf 855785091249979448) (lf 9887797105876965343236)) (node (lf 1466419) (lf 11678236718) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1008901980485746734) (lf 62127843434573) (lf 62127843434573)) (node (lf 909391) (lf 15235416144) (lf 909391) (lf 909391))) (node (node (lf 810731505810817156) (lf 14362402902) (lf 852062) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 136353133035596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232641372183) (lf 1080966172667183162) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528306077785) (lf 96766553096206) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1297089471455625232) (lf 138547525812268) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5033730115) (lf 918836589168787514) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 8855446079352376918102) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 846759199626461206) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3178841) (lf 7674674288259443916838) (lf 139271)) (node (lf 33538393350157) (lf 1135020364117164037) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 1135020364117164076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909421) (lf 15235055652) (lf 909421) (lf 909421))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 108864268189756) (lf 6420178585566483398790)) (node (lf 33538930286613) (lf 13690830892) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573265) (lf 9298194936729743179822) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507124990160) (lf 6051198665889813790732) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1677910037) (lf 16912523388) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 16912449620) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108004270018969750) (lf 9298086866831360507980) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1711436585662906428) (lf 84672327663636) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 3422855203) (lf 1116988374025961518) (lf 3422855203) (lf 3422855203)) (node (lf 97926681079912863791333380) (lf 1117004868378099788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1022395190134030348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 7674701303260138422298) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3424613) (lf 120957419880486) (lf 1187973)) (node (lf 97318524510351) (lf 136347495596039) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 1117015860944044076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 11811971120) (lf 1958091) (lf 1958091))) (node (node (lf 9731956877) (lf 136348368306183) (lf 114361960628286) (lf 9731956877)) (node (lf 134702591025317) (lf 125356003328046) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1008905279020630068) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 846753702739410956) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 131951999451141) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 131956831289446) (lf 12685107381) (lf 12685107381)) (node (lf 103972048137830297584074776) (lf 1135020364117213262) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 210014103650366) (lf 828743702276407316) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1026913085091496068) (lf 1026919677798285319) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393167559) (lf 1080981568917209174) (lf 118211393167559) (lf 118211393167559)) (node (lf 843875) (lf 1022413881966198798) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 7231979448788838760480) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 107762877497376) (lf 90119)) (node (lf 3154436131) (lf 1135006070465789957) (lf 3154436131) (lf 3154436131)) (node (lf 127008023044291) (lf 1117015863494377568) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 1022399588717477908) (lf 1859747) (lf 1859747))) (node (node (lf 1384593) (lf 3408231) (lf 101166881374256) (lf 1384593)) (node (lf 105015105904807) (lf 1026938369496236039) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707800064226900869260) (lf 1117019159478976556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986468854513834) (lf 882806688678707256) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 11879456909) (lf 1294343) (lf 120959030493246) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 102266661453876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 8265105214304626065460) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 882782499087351820) (lf 1859763) (lf 1859763))) (node (node (lf 1270046982567772170) (lf 98959536521221) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 8855446074954330406990) (lf 136903762043081) (lf 136903762043081)) (node (lf 3416479) (lf 7231979442191768993812) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3293509) (lf 7010591500505180471332) (lf 1335431)) (node (lf 3825541157) (lf 1026922976333217799) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 1135002771930857516) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476770955) (lf 3408241) (lf 11811930160) (lf 11476770955)) (node (lf 62125695672337) (lf 1080989262411497477) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858267791) (lf 8855274920576303972398) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 15235317828) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 13691297868) (lf 13288407110) (lf 10403111059)) (node (lf 1396149973103820822) (lf 125356808634426) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 102762974726248130400632852) (lf 9150503897146556252218) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 7674566188674247294990) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421577519247) (lf 125351036813317) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685090993) (lf 1008901984646594606) (lf 12685090993) (lf 12685090993)) (node (lf 14094516378) (lf 1035953265466703956) (lf 14094516378) (lf 14094516378)) (node (lf 3211535) (lf 8117315072439892623382) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3244369) (lf 8117504231320823922724) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 1080976068271767557) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663171) (lf 1135009369000722476) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 1022438072430329888) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112159649513604) (lf 3449251) (lf 990893079400251448) (lf 112159649513604)) (node (lf 12148170915) (lf 1294420) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192777) (lf 8855401021365870575662) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 14496325720) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 15301910628) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 125358150811726) (lf 136901614280857) (lf 136901614280857)) (node (lf 12617996332616565440534) (lf 9298122885732774887482) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775325369) (lf 107761669537806) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805829785) (lf 927837189676056622) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 1026922980225876026) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 9150621006130030886998) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 855766398881218582) (lf 3195163) (lf 3195163)))) (node (node (node (lf 204805) (lf 3244383) (lf 103365233573926) (lf 204805)) (node (lf 90673421238057828838834188) (lf 117653516222471) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 131948912214060) (lf 114912724082885) (lf 114912724082885)) (node (lf 909387) (lf 972868785621631014) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 3473791) (lf 118759872987196) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 15301640236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 8412553066105004310580) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506990543024) (lf 84671790792716) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 3825410069) (lf 95668115906606) (lf 3825410069) (lf 3825410069)) (node (lf 855787295844221098) (lf 136353804124246) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 48934106603545) (lf 8265105227498765598796) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664395965) (lf 7231862348601457147924) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013854883) (lf 837768495663366196) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 1026933975342153806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 1022407284762116108) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440941) (lf 10335617050) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 118757993938976) (lf 155659)) (node (lf 127005338427555) (lf 927843783054671877) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 1117019162029260902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1022418280415428628) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646761) (lf 3211625) (lf 7674701315354766327856) (lf 1646761)) (node (lf 131404458745999) (lf 1117010363385823239) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 7600869301964008489006) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 12348842040) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 1105964) (lf 108864805060676) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 8486511179185817124916) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389599349) (lf 8117504218126684389388) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008776331) (lf 112155286667269) (lf 102815008776331) (lf 102815008776331)) (node (lf 516143) (lf 112160789856300) (lf 516143) (lf 516143)) (node (lf 1117015867454570696) (lf 9298185947122674466894) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3227975) (lf 101166076067876) (lf 1597579)) (node (lf 7046897705) (lf 1116994970222804999) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 98961684070444) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 124804636852246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624270987) (lf 3506545) (lf 846777891324133432) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1135032458745249797) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 936862535504150670) (lf 8412634127599762243630) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211047) (lf 124807858159686) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 13825531982) (lf 13959413840) (lf 14161240211)) (node (lf 1515577) (lf 138550948364346) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8265069188806141919290) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 90169483231246) (lf 16443547829) (lf 16443547829))) (node (node (lf 720663361889681550) (lf 131948911886341) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 104466222612656) (lf 1116988375703683118) (lf 104466222612656) (lf 104466222612656)) (node (lf 68725987057741) (lf 1080990361923141716) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178773) (lf 96767089967126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3391829) (lf 11006623780) (lf 319495)) (node (lf 12550758563) (lf 1135019264605519877) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1008918473160097836) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227497) (lf 15235022880) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 7674701321951836094524) (lf 9961593089371192508422)) (node (lf 837768498751226002) (lf 15436333158) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553901350691461298454544) (lf 8855446057362144362542) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 1859678) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 16107044869) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 9298167921729048674362) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521802424) (lf 120955809267726) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15100813471) (lf 963865986829303854) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 1135009371282964538) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 8855464099248444571744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 114359276273686) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3375457) (lf 8117423167627042734118) (lf 598033)) (node (lf 26941189316623) (lf 125351037140999) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1026938369496236076) (lf 112713566560397) (lf 112713566560397)) (node (lf 614443) (lf 1022418282294476848) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 95666571689989) (lf 12617236540) (lf 5435957263)) (node (lf 101716973740197) (lf 16912449580) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906966728) (lf 7896125296833490157620) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 811091) (lf 7010501415318493364236) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 10603888645) (lf 5973155865) (lf 5973155865)) (node (lf 855786745484361882) (lf 131956428636256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332425) (lf 9150593979034708475980) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104597278908) (lf 7010510426915794632724) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 55528894308389) (lf 98964972666932) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 123155906297940) (lf 1630279) (lf 1630279)) (node (lf 1013430876934635680) (lf 1022421578413490188) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408175) (lf 7010510433512864399392) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548899) (lf 3195197) (lf 10738270240) (lf 548899)) (node (lf 1035923583082487942) (lf 102263507550266) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 810743593928343596) (lf 4899528773) (lf 4899528773)) (node (lf 130307497435301) (lf 1022435872601735188) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812045835) (lf 3342697) (lf 882802290967740464) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 1026943869269082208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 8486313017503677579310) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693613) (lf 12617277500) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422724115) (lf 12080685108) (lf 118760409858116) (lf 3422724115)) (node (lf 4228325415) (lf 131953475846196) (lf 4228325415) (lf 4228325415)) (node (lf 46734814781461) (lf 8855464075059188760628) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 990868890144440332) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 5637505029) (lf 12550627467) (lf 12550627467)) (node (lf 105015911243935) (lf 126454441230380) (lf 105015911243935) (lf 105015911243935)) (node (lf 9150593986187843141784) (lf 1026938369496236116) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293449) (lf 120956211920916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 846766896207855652) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 927853682350473292) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1035926877187244076) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 1022407286104293408) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3473779) (lf 7674701319752812838968) (lf 1155085)) (node (lf 16174686377) (lf 1135043453861691397) (lf 16174686377) (lf 16174686377)) (node (lf 1071970524325265550) (lf 8265069182209072152622) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 909415) (lf 124808529166416) (lf 909415) (lf 909415))) (node (node (lf 10182981044251920580612) (lf 1106004) (lf 14496366680) (lf 10182981044251920580612)) (node (lf 8120639513) (lf 123158993305676) (lf 8120639513) (lf 8120639513)) (node (lf 48934106488855) (lf 9298086856935755857978) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 6936768483318561112078) (lf 16577781975) (lf 16577781975))) (node (node (lf 855771350710796430) (lf 136348368306220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103366442483872) (lf 98966650388532) (lf 103366442483872) (lf 103366442483872)) (node (lf 16980353229) (lf 1135043453861691476) (lf 16980353229) (lf 16980353229)) (node (lf 3326229) (lf 101165136543766) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3408215) (lf 792724800862027814) (lf 1368199)) (node (lf 24741897609229) (lf 1026933971449659399) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 113255335444524) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 1022420480512458788) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938911371) (lf 3441021) (lf 104466221613116) (lf 96217938911371)) (node (lf 33538661834773) (lf 11677319212) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573321) (lf 8855464071760653877294) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 7674485122781442850828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963857191877664902) (lf 16644087928) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11584834534455803985946) (lf 15435874388) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 972895731106496662) (lf 9298239979323086733370) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 6789077440436839301140) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1026916381612605486) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1008918477321011276) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555800609) (lf 9298194966416557129828) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 10067181590) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3514795) (lf 107763280150566) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 131950455947348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 1026943867054456876) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 1022431476434206768) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 117656804573189) (lf 882809987549134910) (lf 3288604689)) (node (lf 103916265447573) (lf 11677630510) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609906933904) (lf 927840484922605620) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023669) (lf 8117360102938608271372) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 123155906297863) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 131956697071716) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426865689) (lf 9298276018015710412876) (lf 66526426865689) (lf 66526426865689)) (node (lf 25636487230) (lf 7010591491709087449108) (lf 25636487230) (lf 25636487230))) (node (node (lf 99517145063587) (lf 1008905281637974068) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1008923974879150166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013430876934635680) (lf 124803965845516) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244337) (lf 101165807632416) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 6789194542823244169252) (lf 1335429)) (node (lf 3288670247) (lf 1008908577555300357) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1008901980485435436) (lf 5436416069) (lf 5436416069)) (node (lf 1062975421309026468) (lf 1022407285433204758) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 2885804043) (lf 3457387) (lf 114361021104176) (lf 2885804043)) (node (lf 62125695688749) (lf 1117015860944044039) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 837765193840148526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 12751495230) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 12483338298) (lf 13154189380) (lf 10134659219)) (node (lf 4228276247) (lf 113262180548666) (lf 4228276247) (lf 4228276247)) (node (lf 64327403610133) (lf 918836584202731578) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852564533) (lf 81373390077966) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282395) (lf 123151745122309) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819341473) (lf 918829992099020846) (lf 12819341473) (lf 12819341473)) (node (lf 14765670602) (lf 1135024762163740756) (lf 14765670602) (lf 14765670602)) (node (lf 3244301) (lf 6789122477532624715798) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3457359) (lf 104464611000356) (lf 303109)) (node (lf 3154485291) (lf 963882476215304197) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 927843783054671916) (lf 1679563) (lf 1679563)) (node (lf 66527500755045) (lf 1022420480244023328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 104465953177656) (lf 81000834017446539126980612)) (node (lf 434227) (lf 12080889908) (lf 434227) (lf 434227)) (node (lf 53331750412361) (lf 1026916379263664174) (lf 53331750412361) (lf 53331750412361)) (node (lf 909359) (lf 1022438076188426328) (lf 909359) (lf 909359))) (node (node (lf 83572884127876) (lf 15033475168) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416622761) (lf 138552156323916) (lf 12416622761) (lf 12416622761)) (node (lf 12617996333166656897094) (lf 1135009369000935482) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 66527500640313) (lf 101164599672846) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 158336117121048) (lf 810743599364210734) (lf 158336117121048) (lf 158336117121048)) (node (lf 5570601027) (lf 927843788423544890) (lf 5570601027) (lf 5570601027)) (node (lf 6510338135) (lf 9150593984532266614870) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 103364159832086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3211609) (lf 8117396146029278461990) (lf 204807)) (node (lf 33538124849165) (lf 1135020364721520718) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 117653516222508) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 1022413883576811558) (lf 893027) (lf 893027))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 936852082894962748) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 13825065004) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595473) (lf 9298239972726016966702) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507124990128) (lf 7231790286609372577804) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214797335) (lf 16912449543) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648939) (lf 123159664394326) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108003719927611542) (lf 963882476215369804) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436585126035516) (lf 7010483405318030360596) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 11208532131) (lf 1116988373152940039) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1135019266887614540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517664) (lf 1022398488668962828) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326247) (lf 104463939911706) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253509) (lf 3457381) (lf 11140841510) (lf 1253509)) (node (lf 97318524477583) (lf 138546787287045) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 1135030259721961516) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 15235153968) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 138547525812229) (lf 972881979425620030) (lf 10805715087)) (node (lf 134702591025301) (lf 126455514972206) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933443) (lf 1026919677798547508) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 103363488743436) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 131951999639664) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 136354877866086) (lf 16980091067) (lf 16980091067)) (node (lf 103972048137830297449857048) (lf 8265105228598277226574) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162371) (lf 101165002326036) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 1035926879268028468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486189767) (lf 1117010365936238678) (lf 127007486189767) (lf 127007486189767)) (node (lf 811075) (lf 1022425976594284558) (lf 811075) (lf 811075)) (node (lf 3473717) (lf 855771897110446112) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p40102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f446387e6a59f1fec17252cd8cfe1b8a965d1e710254b267c382df216946a68d486f4a58f182c76852c5843a39aa961c6c509b61b7213cc23f0d2e07c413c52c18d8618d280dc5ab22fd3cae39a85830e95125e36382b50dbd09e635e838f04123cac80d849704f14afe30087270c354af687c860b207d4aee1a1830aa57322b443f40cf8096033a95bc6b70c511e4e45f879300e14ad642581bd10321f52942d28500e14ace43e88c711ad4ac62a681b4a533070c94c857ca55f21743dcc8cd0f714ab62c68090a52305fc94852ab864222ce46a88b30de94aa60de9297a52e1ef242fc85f0f63233c3d841c58fa20712953c11302914a960bb8150a3b306ec3ced1d90f394a8e2768090a543231c402529f8e3e22d646388b50de9218645f8860a53b1f343d2c8cd0f494a6e0de929990c24a5e45f87d090b714fc42d8628a52b233c3ce529383024a460858090a51f0ddc1ba8988a51b0434048528b870e0ed254dc79d119e1eea54bca9715360242944d16310054a169428792a50f2184942c8bf108d4a0e1d386dea503014c14d47d9917e1f6293fc103012149f60c18090a4f70ae415b8090a4f309041bb8356a4ef1b1c14b52758a060f3c205527387161de242cc8c710b149c60c1823b24df043c048526d90362052935c807111722b444551f9871647e2934c5fb10f220d430a825f08c9237e46f8776a4cf46644685265a42a1a1a41bc83724c72354438483d91c220f28fdc5fd23f5498635b8774a4bf040406f525d8d021c142d2525b87e618a28c6d18d06cd4966350876ca43f10ec2415145a2820db48a282cb243d460e3b787710dfa460a92bc7cd0f8b23343e252558fa61e563ca8070a2831a1412782512281494e3e88809917e2022405c86b1015494635186dca49f1b1c371489f913e19c2925c5b5249619dc3b8524d8d8e0a4a925c5b50ede492637d859ea4371c2416582cd2436169a923c51b21fd491638c8d028f0f1e1c4695243897a1b5a3c6c78d11a21d6a920c24b07220daa91fc24b0d0d48f606d84b2a45f48bc42c523b832e11248c5923984a2065c1b65237811202340ea52358d8a1b7243ac6bd0ef51e2e3c5887482b3049c0ac52338d621dd2912c5630a81164e34d92250ee9163e2c7808d0b2515760c991568aaf15743808556a4631afc1c78776a45f231c472522d888a110401b522b8eb2203c914c6b70eed18b62fe862ca44f180c36484090e6e18ea912c80f0ebd488e118861ca2a3180c3038212913745443ba48998f1a226433847ef8ce209d444d88d50fdd1fae41d88770fd5488615a83b2a43f0b3490ec4492437111c01b52198c7a18aa90bc88911c948563028607006d484e2e18774a423236441cc8ad1071483e0c9836aa41b16e43548770a4171b54904c8d311aa229a903d149114948163588776a407180439586a50c39480606d824b072e0a5a8ffc24b052d203e8f488de84f317f4338889b0f0e1fbc44388e304f218b424c877c8f1317f440788130f0e1e243f78887113e09e431684970ce11fc63f88889918e22228fec23f053e09d28a7d14f0ce147ee1f9862c90b7222c456885aa3f30b0c1a951f78cc619bc36b826b093d47d612182c306b547ce27e853ea3e3064c1b751ef8a06167a8f6c4b90da547ae281855ea3d3238446851e7915a1fca8f2c243071a09e43be87f3115a239a8f1c2110d9608528f0c05704221b2c8dd479591461e528efc3c708190c3e023823103be07fa182c3050dfa0c3a8eec165022a04d40df91db8f62476646787cea3af140c2d051d581e206ea091c12502461c2a8e9c2c506cd474602287290289473e022817b01214026301862f0d0d40160ef81fc879b01641e6843b0815400e8019009082e4012801c41d0846400a143c28706ca079412951cd885610b424151cb8022000429083daa393015c11a8090827b048409e51c7824205ec09e51c5887e1a1a8e1c089010e01d410a8035081d470680b86d1201946fe1d08ff28187010c06151bd87460eb484947d7919e1f5a8dcc057237146ee118805703be08528dcc215003e02428dbc0570466085a8dac011000e000403883f50f1e20ae466882aa367138404851b18d4a1cac3b651af86920d2c04851ada35a1d84468878d101a22c41a9866d0de946b632f866323571bd41a991a9916a231c40851a7823e050a8d2c0850b21228641d86710f1622828d1c4fd0ac614fa8d0c6cd096d467e0c68191006d467628191590b4e466e223840ca3332384406519785860d6c8cad1650eed464e2e0912e89eb45cc2ee44ef89de022427a51918e6a1d3a8c7c36b06d219e48c6c6fd0ed9462e38485a6a3130dbc8c3c685049e094489fd13f0b4d461625d85e0a2bf17ec38f869722bd460e33c8366a3030b14186517f8ac617728bec6010c3545ee3de88bf0f5145e621f85a4a2ef0d0c184517588661d2a8b9d14910dd45c6392876ea2df0f8401b516d8a0645ae221859ea2d3110c2d351678e361a6c1bc875aa2cb238c8b1c8d5101d45861608352a2bf07c430a515d897617728adc7a5119a210a8acc44322af140c2d351558d7e08fc8a9c77722a319c4471914f91aa226a8a6c70f0d321d6a8a5c3c708561c9c1f4514991c2237a8a3c78b11d145162d2870906d9450e2d58522a283169489fc5090a1600da209c3cd0825) (ReplayFast.packedGroup 6 0x1e8645187a090ef228c44947ab91461eaa424c8a3109120c64518830905f22fc4484823917e208a3dec8bf0f791ece45f87b2903722fc4174801903620023f6c81b0fd9214e43b8852907721dc41d4897915a227a44ac8ad115521f646388c48ffb231c3fe4851918e2142436c8c710f9206640c886c90532064414486b9032225a432c81910c9212e40c884a90672064419482190d622523fcc86b0ff11f7643587dc8fb721ac3ed4723919e1c8a3c0c8cf0f0120764678820902f233c40b47c7919e1f1a3bfc8cd0efd1c8e45e87228deb22ec37a47e191721bd23ccc8b70de91e5e45886f48ce3227433843c5903a0f12123c7e1048d01c63cc80708f231e5c038478f8f2201c23c1c78f00e100663c180188f0b1e1400c47818f02006298cc8eb0ef9486635785fd2431183e2fd860e8c2717ec30946118bf6184230ac5fb0c29128602c84a0a60f014c98352f98c0a4be2952c0552549497e029925ea583180c96052f389aa4bca96bc6a325ad4ba635192e8a4eb016493a51e1846247828f1c05723c54c5e08380c2a447180491151df80b2477a900c6cd2401056602a8158a4271af4909500584624012143c0b1050d471e02291c6827b011409e5315814a030a108c0570421084e02b8212842b015c10a421980ae0862207c059081d103602c840c88170164205441180b21042209c0590825085e02b821683fb011c0fe40c78086031a0f5c60703d50f4630283d0828701140a1413f808a04fa070c05301c1039602980e48c77180c31d51a7808a469a0a9c05502a5055602a815482af01540ab40e380a6038a06ec05301b9037e02980de818b010c06240c9808603220a0c0450281054602a8150828b01140a2461d8c021872310c6010c4118e630186388c6f180c31b46358c0618d2319c6030c6507ee02381fa8407011c10141ff808e07fa100c04704010f9e02483e687cb01241f243eb80920faa1f4c04907d10fb602483ec8c3f180430f46238c02188a251c05309454bbe02392eea6271a7c95f515180ae45428a5c04922954c4612e82591de14c3e22186868eff1dfc00c530d81ba02b4985c0af0d0d0f3e2078605079e1c2a8cdc68304a2093c38585078a0a141c01b51478d6e18aa420c6bd093e1df48a388408947040c2519306894312848cd53098df21bfc3a55307815e037a982c05300ae0a52981cbed0b863002980c7270e954bfe34b81f104c14bf602c8556a5f710e425d849e9b173d1413790749b07362c2e085bf1b05362e6c585c31b8141de83b911e8c371c9c8ba861a99bb1cd42ac86fb0e9d1d5635f86b719b91d4e3a986f70ea94be6217843307a14ab62c592aca5eb16342fa52f38d8a10ec25952ef80f2009c0ff52ed8b1617d296bc6c509aa1b8a969c6c509be1b8a95dc6c509b21b7213cc49704f1498e1a18304a0ab09041c591f9102b205440d92d694ab06742d34a458b52169251bd14910f109e613c872906864aec514c7030e9921fe4c283891319144e2fe86bb25f509e64ae851300924afc9798279137e27ec4f386930e2e234a13cc95d0a264bcc02492bf0e3621fc34d827913aa2894469c38d20a909e64ae851325e609e443f81f111a6270c1c592f891a70e3c02381f1207d21fe4c2838f10fd20362f187f3a4c6234a3c4c1cf076909e64ae851325e6012495f8073003e02041c3821125ca09e44df89fb13ce27fc349824305860d4c10486bb10261e2445687f313d909e60398081003e257428992f304224b941c38049257e4bf434d827913aa2894552823f22c2082435d88130f1222b452a87f38fe61b14976827484f3257428992f325fa0afc1c381f104f2270c1208353101a238497a89ca84f3257428992f325fa07c42fd801f00361a6c38d807301020844972838700fa010c01080470092020c11f8a2922c2203447088790fc62344977861504ce1d8433e86c50b521164070840d0916291413c8a36945307c4972804725a628a297ec38710ff144c43f52fb841218aa979d28f13ce0de44c650558d7e47a24d6ca0d0b62285a43fc71b00924afc4c2898d13524584349878c8fe31bec2a4874e8a27144c39482c52575144e0398081003e084497280470086012495f92f30a261fc41bc89bf13fe0e3c104901904be3bca3f8c045008e26144c489ad071e082480c82e11edd144e0398081003e084402180470092243428989bf13f627fc35f823f071e17ec104906920323bcc305825b0c561fc413a451380e6020400f8211008a010c023851313aa2a941c78209203241947798f6f04b60b7c82a83a720b5144e34d81f1057e1c6c0398081003e084402392f9071e144c17283172039144e2fd87ff100222b440d887f11ba22ec30a87610dea144c4e552f9808e40fa97bc7fb05ca0cbc3a652f58e2e1a4c2fd88790ff6234430a82eb0a421d82979c39312094bc638b86930eb54b9630192e4900b20444638805064d4bbe3f1826125db0a7436f47e9915a1fa2975d0391f0a0b7c85952e980860124272848ca5cf1b1436f516184864582972c73325814b8e102829d04e94b8636284db0dc54b7e36186dea5bb07c481251e98eb6237e8f488de907f22b441f478d8f1a203283bd0770c4e443a95dc045008e4aea96dc2cf0e154b66121838906a54b5e4759228a5ab21fc45687fea5a7082480e52d184c2)) (q (ReplayFast.packedGroup 6 0x126479e548d821e13e2a45c47909f1522608484f698e719cc33e848898d331a42b8856b18bd31a6634856318e5521e0c08596a90b1b4489e54838c7a0f72a40c127254951fea0c813f0b321ca4091520b8d1a482aa3ed0a70ba6427aa3dc41d0f2551e63968772a8ef11ac23d8686a8eb05740898137019e1ecc3d45473825a1c2aa38c113026d51be09b9411115551b60f181fea8d717942c8546984620842a33c54d02a951962978590a8c7048409f54618b060552a00d401026d517e08a8136a8bb0294062545b812a033c05e9459a52a1e9aa2bc13528220522068c09501a1515608d818902921ef43e4479b83121f143cd5453814603f406f5451a2921dda8a9d153289f1bc4a26c777289745941a95449846e07fa905d20b0eb1511e38c85ad0eb951160af943102361ea43de8148a887140c2ac544190fa1d0aa1fc71d0e3e1c44681543d8e221d0c46488c125724524306943b8cba1ddaa1cd1a922c150de3a294358f2e2302a19c0ed01d63fc2a18c09d019d50be07c80ef1e4939a67558e690c4e3b12a16c51b026d50ae3c888210cb550a634d87190eb5509e2838558a84b48a490b88a2a847090c13b48cd88562332a10c87d11c9507e8be83e3119950760248043090d506e27e8b64a83305f40a254178302164404481d4a82b0414064541382e6055aa08c7b10f75503e3648686a81b03f4064540b8d7e1df2a04c2bf279d501e1148794a80b1c3c3ae53418e324d02a01c69527d550063d087b48af71e54431857aa7ff049c0a953fd9a6612ec69253fb8ac21d2a9fac72127ea34029fcc6c9272b1cdc9ca53f783e21c7c30753f58e3a345a9f9c2bf11694fc6396876ca7df1cb41c1876ca7db07c417253d38d324f4a9f5c3d90c29466e162919b23a54fa61b0870aa7cf1d644078778a7b7160c9ed53e58e6e1c2a9ccc6c927314f8e35393d18e5e45f29cdc7272735215e38d869b27a1213e4278856a7c3028c01b53df8d361d629bbc72726ed336635f8cd8a7bb1ccc9eb53cb87224f2a9edc73527ad4f662b28540a7730b0c9dc53d78e520d0c3a753d582e205429e9c69b18a549ae9358324a7a30de43b053cf8bfa22d218ac3151169235636088d4a79b09441b553cb84964e3a9e4c87d0e894f1e32f87589b671c3c38c8db2a78b1e5c46853c3a4aa06ea9e0c08b0b314efe1049074a77b0fbc2a2522589fa48929ddc70f26494ee615f8ce8a2ef1ca48bb53b785860d529dac17702ad4ece11a8216a4cb021c04581d486cb065c0ca836524c94ec63328774a75f101401b53ad858a0c229d5c17302a14d9e27e9366a7530cbc3a253a789fa148a9d2c2c50e154a16213822f099b4a1426653a391c61e1c3ac53a18d261c5c3ac539f814e030a953c43f254d4e7626985b30be54e6e3998638a733102425653978d921bdc9cac4090c654e4e38c8563272321c42ef538f86fa474a9c6c3cb07c94e2e1c8934aa7130d0c3a648e191ae0fbc47053879036211a438c87110de1e1c8a493858eb24e0e32e8774a6eb0fbc31946398c6618e433986cb2447488c9ba8210a70315843a0537f901e1d6a9bec6cb0c654dee0f181faa6f3214c46d46ab8d561a1a9bbc7330e961d342b083490a7e0fbc31986390ce6478c9bac1df0c394dce2c79128a6e30f1c20552b78b5e4c9425d92b711b54dbe2dc9334a6db162c3a5536b903a0f729b4c719264920a61ed882900e14d9e2b2853ea6cb1a94395876aa6c71d049b0c88511810f8e35383e322f94d7e45988e2a6bb0cbc183533d8d4a4cf29adc0ab01b94d663c388c2a6af049c9aac17502a14d4e26e85f4a6a3074c8d7534f8e2218fc3a1534d852e0a641248214a697092c1b3534983e22312072c0ab01c94d1e339917c855b1e443fc82aca68b18fc8dfc695237d4d0e467913ca6831a6c3b0514387b2158c27e871d22854cfe3dc8782a67b1cac8be533b8b121d4a99cc72b0d4a4cde2da876aa66b1aa43b5525f8156497a999c0ab01bd4cc633b876aa65f134c21d84aca6574cac472532d85660ac4048532b90b214fc994c5610ea54c9e160835aa64b16bc991c6990eb14c8635485b70ed54c7e1bf91b0a63b110c2da859ea6371aa43b6530d8ad644d297bc10d03a94ade3c585dca2ff16b48bf52a78b66167a948c1b9076949a6392874ca3fb049c0a851f78e2615c43a051f58f221fe415751e58d3216bc91551bf87b218328cec24306b5465e8be861f0e5e451e11b81fa91c3216429f48d5847e225a257c67d095d233e865873f226923361e3840e918f15943a048c58e3e4bda45fc69724d122f636091f69177014c986485b8bfa216a30dc6010c3522e635f91e4916f01648ce48b18716465a456c5fd228d1fc638087f09157013495348a38bfa4ada44fc23b2521227635a91fc91270e248fa4891874646fa306c5fb0c1904d601e81348c5317f431441f5807e07d20f9c03f03e50f7602083dc87b701041ed43df80820f7a05fc03b017d02ee01d80ba817b00ec05e40c1807603020a4c04d029104e601e8138819b012c06640d180960342105c04f041504ee01e813a826f00f409b43f780a20fda1fcc05107f10fd602883f487f701441fd462b8bfa18aa3f2c8d50fc9213e46a884e90f7235443d479791c21e5a1e2c8e107892216470888490ab238442a401991460062412c8a31049) (q (ReplayFast.packedGroup 6 0x3cbc28e860b14dd154e0288f49009e3cd47a9806102ee10bc0aa8595023e1ca48a587490e4e3c7c7a38f3f061e3cbc16f860b13f901860278f3500a23d24702806102ee153421781550066529c318840e80c3013c79a88fd046a1d4c79f8f4d1ea61cfc1198e0500a23d240308f2923863d140b98a830aa6529c7a88151039e0e2c1c78a9f145e277c2e0920114b52a0e0278f3511fa08d43a98f3f1e9a3d4c39f8a7d00c23ca40b98157151e073c2b18a8291fb38140288f49009e3cd40308f2902e623f479f954302aa00c4a5386310429550e0278f3502e601447a48e050aa61544a5381e702a2085420081cb11da47228e1c1730346055c0a881290aa123f60308f2902e6013c79a80511e92381447e91c30aa6529c0e58150a38705548e18631294d4a6622184b291fb01847948173009e3cd40288f491c0a23f410a803103ce15440aa48fd9e9a013c79a80511e92015470286312a8a3d4ca53873f02aa23f420080908aa315442a9870a80c306e40278f3500a23d2470280610aa2154c38594a703ce4a6410a8219011608cc11a8151072a0ed294cc0511e9238142a985510e1614bc7a69543009e3cd4004805d00be55147a992990e7e3cfca4b82d105e23c7caa5c1c30f9e1ec409a529980ba017c031929880c33d340278f3500a23d24aa586250c6255147a98e05294e550c0278f3500a23d2402e805f00c60184aa68f3f0e7e29f40aa808d02e23c7c0e1851d0fa23d1c41783c70cb218241f4554d82ea525c0aa82c902561c2aaa5cf4d009e3cd40288f49119a3d1caa591bb1e5e18847a9860b14de2a1c2b28aacaa97552c0ba8752aa97055401887532a9308d410a4a839e9a013c79a80511e922a0c5348565153e55144668f470a3a3c7caa3c11f02e20552aa2c6310e95550e2e88f50aa83077c0fd505384e6414aa9fc30f0c6954f6165824f06cd54ee0a8855d02a954e60cb93cca98b1c44a625537821a043c1d95535820e043c2434cbf983a32fc0f88c90a97b15c4a5e85deaa6703fc9ad46db8db61b643435531974217045d3552f80aa014c0db552d9226244455e83932a57064c90d9188aa53461c1b65527887e16cc2d151898326462290dc709243554962fa95238dca0eb43a954e787b2539aa90c4ed09d6547e8d78752aa3b19f433b86dcaa3708e410155198f561f2a9f8c38127e14dfe9bf87748dcf49ec372c6e70ce61b92a8bc6a309ca1b7292dc5fd24b554563929258aa271d649ac8740aa231c9499054f7a9ee1b4aa87c3ef097212b2a86c17502ad542e44288d0aa13236444a86d2a437169c224921aaa0f140c2aa550588121cdc2aa41c58f260712a81c55d03261a141b755018c961d02a7fc19306d153ae21f9156a87b064c8b45361a986183a57fc0f3055202ec94a87f495f3530c3a047658e824d8431446138eca2be43928b030e5a2bc457b872b15fa483457a83d90c262bcc2da877123061a841c38b010c960ccca1e461395f21cb457885b50c260dcc56b461395f21cb457882c10e562bf457b8765241a2bd41ec872516061beca6d87710d422b5c580824103e2192ca7f88790c251d9657c872b15fa1c94581872d15e21beca6d83710ece1d941bf94eb15ae2bcc34b824103e253fc43c87e30c1e0984325863f053a2c0496f8afea9ff46641ac81850b4153f63bb866906a553ee3fe887d116a0b9c2888744a9f31d0ca7bc87d115153d639b863295f32be458086a1266d53ce36186dc839307242c285f495f32be4a78c5b50edd2be69b78af50d1e2be458194db06e24cdc33b86a50ed22b5c57e864b06fe2bcc120838315e20b040f894f10c1e13ec43c919906b206142d254f18bf60b040f887992572183aa77c73f0a4553b644b8798a9d70e0c1bf8af105822bcaa74d4210eed2be62da8af8a6a707349a954e78c1a116c41d8880a2eb45d41f64af9a6de1dac3b786890d4a0e0c57b8af515fa0f642fd8ad729b62bc40f8861510f24ae4a73874b0b062be427e82bf0f310b5616a8796a9cf536c39a8af909fa539615f8796a9c30fcc90985c311ce20fc24d54dba9b62bf438e8af6a9bb0e0c3b754dba9ba536c57854dda9ba2c1435294e0a9c71ac434784c50da55386a6e93ef1609537e1208352a9bb1c6457b54db8e422bdaa6cc6a927dd535e1208ad6a9671ac432594b30eed53560e785f2a43f134c90f54d3888e0f9aa68c3d30915533e1c38776a6bb239c47292b910fa183c3a181ed26b953363818306a97f52fc47354c9858a5322a65c43f2472122c2418109018553268c0830702f604fa43dc87b114d5106a2088e4a98f192c30794c30e855316325860ca98721ec46154c18c7a1832a5fc8950da952f68b98774a977481c3ba54b98c4e44eaa5bc18506b552d6281870aa967481c36954b18b5a52be38c8758a84f13bc27c8103096d052e018802b0296509aa56c123293152ae0ba87490e8e52a60aa94a7825604a438554a5814603f406154a387ea528641987aca93f092410786cb052552760bb854d02a5526e339867d090d12362468677090911c624084710d0d4ad607c92b5099552660bc813e8417189c105549782ea08d41a647df8c4e082c1fd88330fbd525601d80f50f05524e2db83848ff30bec0a047918e5e188a25ac8330f8512be25784b485571e443fc82aaa923176c89a548fa13a) (ReplayFast.packedGroup 6 0x518c2cf850316d2158c2df91351f32164429084332239581e2d485ab0b5a2cfc21f85a2ac0316a45ae85af166610fcb0056058312580e3e287aeac0357fc2d1859f0326140c5908b510b7e0e2c88455ff833e168aafec41f07761244ad7547182ba51c2ad4d5a5092256a2afdc79510c615f2afcc4af119a57241e686c90965565e1f295c9079212b2a39c40b2b2e103a097c12f28e557de22a95f5812a03a405e55f38d4e1872af8c3bb2b7d57be24895beabdb172c2e255eb88461e52af4c041083e1e52af3c025003a05f421a8090a92f525c05e55e5885e0242af1c6cb0d0d562e04e958aab3f00ec07c815f2b3d578639a91a4abbf1d1c3a48122abbb10b4253840aabb720cc03855d988ea0312aebc7d30379556e084955aabab179c0c08598aba7025403792950f6202f41ea8136aba312d41fc55cf8056030a2a9c5530af15736082847d0189572e08280c4a3b704d48ed81baab930f1c21583e4ab8f11d427855c588661642ae1c0f508a602f2ae0c097017956ce0b295b2ab53211c422881b252a56a4adfc41907e956f60af92a9029156ee0748453092a516a9ffc19b27fd56e604a80e9019d56de34f86deab6b10bc20555b3822655caad8c12702a9561e0d39586ab5f14f41fa55ad823e06b40a955ab823e018aad4c0110179569e0909578a8f70144a3d40238036008c04842fd824604fa177c2fd05de1c2aad2c4190922132aad1c4590179568604280890b31567e02693c2ab3b22cc443862c801f003c05e51d182824744091559b8e6a1ccc20742ff80a20eec41441ff85de07fa178c14105e20bfc3855599878e233420595978d9218d2a2fc16528bd565617b91c6ab27029c0548686ab231254067558f84625502ac6c7d10375562e24980ceaac700f4ab155898776189c1fb558782ee4ffaac2c043020a0242ac1c7cb0f4202f2ac0c70f0eb50fae1e583ea850b1a7c961427d84fa0a14343557f8a6e0522abec03f02c601342149406aaf704540b4851b10bf04dc42f8578aaf305f409f51a581124692a37c15d022651baa08d411026d00164188795000a0fd2abbc4f709e21a8c2455575815a09f40705573837a476c09b5571808210843ca556f886211cc1f2556d813a0332541c2ff150555ae5609569871a2af2718c5371c61559e07880c0a88b02ac90a4e8381d65112705ce0b1caa3a0c1708e0eaacb03ac7004e099c1205a472252c588a603d40604ea585ba059c09a4ea39a2a34643218d169cb73a8c752841f1d71394672892c51cb5385e0b681651c2d558e3ca87b5026d558604b80baa89318043039448aabf05f42cc4e5781f603b47004e1182e2047c09f4e0b9cae384416d8e0a9caf0b7416f8e56aabb040c051955b88f20312728c22904463942751c42708463a8a6f9c0f101f237ca73dc2fb11e939ae05180e09cbf397c73d821f1cd5397e11682231cbd55660c19557885e1662aaac7bf02912a6654c8ed0a9671a2ca594a998c02180c54c555382f20512aa8c1630a6a553e0a492af0af1470e090814295332a648e1954d8c86192c5ba554381d21e52a9fc7a50199525e3ce81bc91eb180430388f49b9f373c6e6864b1ba1373e31f86431b9d522e01580c4a3eb057c0a44d9981ee47d26cbc6010c06366431f8d96a8cf1bfc3828558a4033b44764873f1d21470e30086031e9f2df431f8b769e9b03542594f239d4e14747644ec38c0218141f44eada52a02ea744c91712360242717c911122602425f2c43107cd2ab631e8ed0953f0c6c70e42ab82ba0aaa54cc6010c062a3e5bc8b830c7a2dfa541c17b02892a06300860316b22d5c31e8b5494fb18f45934a6f8862042423a84f894d339543058e8894cf2db431e8b6e945f0424a454a05821213c24fec42f0e9527c62e18be493bf06440c6921491eb08e40ff48258e3e182c17246319d5a3b0c29b8e2e8c5f043c27b46198e561dca02dc04d00b63c82181c6730cf20a5a09cc1e7059d018e0bb946680c305dc2a6805f885e165202dc06100a23d2402d854d1e9a18c41818f1f00be3d1c8a583c711fa1cbc30c8f5280bf0c0c78f863100a23d2402d854d1e9a3d442978061009e3cd428e88f500be27c4031862f0c120c3c797860b1ea5018e02a85d10b9e3ca47a58173021a02448e482311e7e0b7c797405f8a3a14bc006800900be018c168872d02722a043da87b7104a21941ed8579089616bc2e385bb1e9d0c0e31880511e92016c2a68f4d00c2469c18182ff0e521cbc7978f3f11fa3d1c7a9873f0c162ab247ec3c707d118c60288f4900b615347a68f510a5e01840278f35011e1004216842b237608547a98f4b1e8e3cbc01885cf0c1618bc28e8f1f234e526439785f5153118be006805f00c615e41ef8553904a218a02dc061009e3cd40288f4900b63d4c2a98f4d0c620234047842b02ae05547a38031024e047c10a8f231e3e18bc28e8a7d14ce1cfc2b58f3f14d2525c0e782d123ba3ca2318c5531e9a01447a48f530c6205540b9817102ea3c7c79f87530e7e29f4547851d0a36158c7a38f4f153e0f1c1f284730be918c603080511e9200cc08f840f1e3e18bc30c872f07d23d1c28e8a7d14de1cfc3058f3f05fa3cba30cc061009e3cd4a4b8f3f0e7e29f4502851d05be3d1c797861907d118be0288f49009e3cd431786f70e52452c393953f1e8e)))) (q (q (ReplayFast.packedGroup 6 0x5c361ec94c4ae17211cad2570989a65c1e36684acae0b549cb49919eae071a2c32586d2ae0312f436956ff8d66192c34583d9097a5314b7ec87b0da55bee11a8290adf3051c2af47dba3ce09d410286348ce321b433847858fb61e12b7bc5650a4d53ee38994faadeb10cc1f256dd88765b72b79c249041e07aab78c02f00660662b77c4d32ddb10ec24456d787b25b5a8e2c6a323895bae39b92c0add310e423156e78d3a225ab72c88b2d0d5b8e0bd9462adc32e145c386431701490e3599242adbf190c36a56dd89a612cab6dc24b06d5461e8c3921b06d945be397916e88ff192c6ed446f88de11fc34354c78d16531ab6cd59301895b5e345864b298a21ec36a56d5887648f2b69c10701915b46339867d09055b3e21983e8ad9b1ad436a56cb8e6618d28b7c6a722fa45bc30e56c983f200dab63d17d2d520f921e4c3c907c95b16ac99316ad8701c442584caad831c9c9cd96bf8c3a188421583c70d4e0f92b5ec5650e895aee02c8407006d5ae611a8212ad6f12e424656b5910a2292b59c20f006d46ce8d9859e816702cc0528488ad63015402981b4ad5f57248be56ad8e120d842d256abab1e1872b54c08f2d4f07ec30e56a5a30e486c1b756a381b606ca8b7c1f922dd4d1e9a38632ad431a8c362843b25e612b4a5288fd090d48f6366923cad3f092c1cb836e8ee7029406345b98b721dca403c24305860824192827523ce201a971c6c30dc24b8c960569da07e097c78254cd8dee5332b3cd4bf2cf25a32b4dd2b9112a183c12c86d482a705d40a956998d9618d206ac0d5095d54a60c99528a43b1c24164921d0b4d5a5e2d085a30a165a562248036ad271424223859ea3671c1434344e789ce46cab48c37715c10286161824311c602848b1835aad1f1b14259568d8c965a2ea209204a97f1ac434592050c9652fab44c6a118cd49ae104926b2d0f18fc28956858e3e192cb3b56838a064a9ab40c6950d16358ab3fc3b307620a7419794f9a9f21b52b3dc3732cf559f634b871f0c9659dca6193f6a9bf508490248dd86f208fc14f916725fe1fb63f688dca54713ac95143c38c7a144a103c1cf072a0eca08ec2c106e6537a050c8e711ca225c95088b501420c9408e83c3040e006600c87cb031159ee160824106a6204c40887e90ffa1c7c0f892ff05ca59e614e832f075d59de1998742ab3b17f4ace56758d1a4e8ab39c68d23d158fe0b2963e8aa710842a955d382ca574aab9c1652ae556a607a95a885ff105c17f42f182f60bc2002c05100091f7e20e87dea957180ca5543cf80b20f3ab30c6a72cc1592e212964aa74f1c649d355bd823656f2b33c15f0379052e03f814aa7ab047c9ea54e18d7a5382a0fc6a7283d513e332944ea3bb00f48ee56458586599ab0cc4292c8904ee0b3813aa51b0154946559988f25862ac5c0ef2b1556460779590ab13108cac4557f88565662a2dc1632afd4db6074945a8417088c10545ff8e664db21e2c5ff078907fe11c81feab5b05c4ad654c58d1653123fcc17b0ff1496e35c925aace31a7ca7940d181d20342b37c23703f950ce0779432a85f03eca1753d38d1a4f4a455c15d11552bcea968af2acab03f4b2a566d82f2518aabac1012ae9016e025805a91fb10ac47e4e6b81fa39aab35c4331d854dc62159370894310b425051e183be47828efc42b23bd40160239004acd31b3406d829aa32b0e2c8ca91f8accf09041c58352a7474e8c3bb5633859258ca42fc16910bd599693688dd0eb9598eae48632acc353cc6d0c47322f93586b308da118c21a6c34e8da51ac21cac99056618d2e3182b2fc65d0cc65132b2ec193248149f611d927cacb722cc4018324abe70f94af983e8acb304240645657886a16523b9c6a90ee5223e40e888eacab028ca2986cd01b94d6e0d396550d9a4d6ab2ac1a72665594e02681630f2559460fd93d103f9593e393861c851b0934146930aac9b1b34258542d822a05a4a16564b8b9e1254265564982de1e4ab23d5cf027d59160b7873f0afd590e0839314ac8304049ad515ba2b6132a001c001000606223cec79d23a904ee16f813aac7f1484ab9563d821211e4a2e55e782fa579c09f563b8e6a157ab1cc0b301621a1ab1bc26f15ad58d608684f8abb30424aec5633858e00daa34c1df28d158c61e3956eac5f040c278562d8d461a1ab15c195006d4a360b9928ca5130b0c196928906a5154e2a983daac530b1c164922cac4f09f408088baa74f16c49d356258872116ab11c6fb0e021d3a3f8c5570e6a1fc42aa4299885a1032148c2990cfe0a42b10c6b504ed587e3b787250e5a2c6230cc6a50c3158764719163276d586e162837d22ed586623d80a524ba564ab00d601248e2b2ab0bc3771649121624284890d4e23f2b0ac8d925721852b00d2472c0216b456a54c18d165302b06c0ff266558069238ac6abff0ad493b54ad820a4c52923d601039e071c0e585a9248e584421f95ff0b3e1bec38087052c1a52b4b0a893f12864624592838b2206146c7c65615839e2d4a8c4c7092311584e387937eac1b16a4b08843f23de58340c885a2ac232d4c2d88b36a48f073c5b94f89a48e3e22b07c243116158362c884350866030c246560b8d8618cab03c7010df61d2ab00d6072c0158268a4921290b70fcc31f885aac0f073c0e385ab0b5a2cfc21f85a92c0e) (q (ReplayFast.packedGroup 6 0x598c96f82b705722f5c93d834d152e27d4520833307b242d25ebc14d038e5de24bbcc951866343467882430d2e17ec21c94ec92eb140cc0d8737164a0e2cc0486a127de1b3cbff981f2cc64b7c15b820312ea1bbc4bb8cf91b0a3164199967b03e20e9c813497787162f5c5d38b930d3a10e48aa49758e262ee44bb897518065f5c5c9581f8d86180c21f85b7238a16940588253303b00c40cc581bb0326022444c643111221f431583170e8560663508496a6eb10e49ba849ab02f021c069934cacc71a843959662afff140cbff9158b01360241c58b2483831594b5e83190a8106fe0df806d0381603ec0785fd16d9605634f8496a4a313549285813a646203c909580d86221d0abf0c5030b4e60348eb56b38d8e140c30194f5080e5f842dd859f23ae1a14224818d2d660a4abf0c6c7087e47148ab80b104925f82c08c56516bd6026592980916e5603e5af8b6f16da190ca1a580d887e16eac05c811112560261619807a7e22b92286c50d116960063589674af7f1c4cc004dbb8e76163c2fe8e9b0aca36ea6e0c73b1b82163cbdf573b8e26192cb9d53f184820ddcbd6926706a50e061c091d30cf24fc2c02c2412dcd600e21f85b723dd5b9e21c96e6b00313f42b28e9b11694d163899344afff1cdc20495052902157abfec66906b55fee104862aaff3064c90d9502afef22cc45a88e311ae50eabfad16729ca2342bf9c6430c515fc635e8774ad431354b5054358e2613f4a1a57ef8b6e45b2badd1652409572e27e975a814b0294ae557ed865e0ed2bf5c42d09f15fa60f893f72fcf4b541754bf78d8a13545fb88fd0905493e15a924eafcb159427e871310a25d1429457e3858251361c686bf04865132bf0c18d006d0b4e325868b0d62239c16988951866325414f86d485a7192c345871311ce2394bee92b910fa183c1698742afaf0dccbeb57df8d221a3c62757dd8c9617ec38988e711ca4ae443e973b11695f6e06d86cd247a1a1414b57d98bfa1adca7657d7858209042fd869703e21e6437a92b90fd2200493693f725fe099c17283530ca61944079833b071a0ab2beac6a10ee15f4e8cc8878afa319f48f757cfa5e616eabe6c37323555f2e4719163023946ae74d91aaa6830ddc93c9340af93036c0da57c7845e4f0abe2c1ed04c55f0eba988e4a87750ec3ac57c189f65dfabdfc56522055ef61f083d0ad2b5a4cb4a859eaf771d6434d8ae4af7318fc45657b78d6e18b2469c3770d36234abdac64b1b995ece21f91eeaf63159427e885926ea14fabd7c87d0e26190c9e7850d0e815eb61bb9428accb0dd4b3257a78d16225abc5c23305755d7e2d893229ae31cec2c785bb1ace5e2c6b84cd38e26331466985b126465e9cbaf57ab88621b82bd4c69527d55e9e3898cd3199a4c8c34c93eb11ad5e96395861caf4719f48ab57a1acb25b4c371579f8326475abcec4fd2efd5e6e39d858f0b762dcc5af978bac225e2abccc6a10ed549e69339278ad935d8cb645797ac222dcabcac5bb22d95e4e023804506195e46b988810a7d70cbc1ec871310da21449f591bf03da1cfc18281330a59598e36196628fdf17f435d82090fdd28de9028a372e19598eb31917caf1f036c148578d87da10c436e578b8aca44cabc4c1932d3d1bc68b186f0af0f1afc3bb5577a4ba55dc2d25255a29248125fbc4d524aa5bb24f8c9f117ed32de35f8cb6af0b1ac4b3957838c96531428c874091bf1afc46f578196e64e845b5577d90225df2bbfd44f0dea22d4936977d91ca53f2a27c66d289d5dee06b80b4aef306d40d880ab01c132de35e8cb6accb59948b0523f8d8e48fabbbd0e721b614747c25775812a03a405f577388661662bb8c6fb0abd5dbe0cb819524295c66a7d88d68a17142c0cc46f18de222caabbc5090a165c64343541d81060124021807d2aee5072b76c6a309aa5bb2bb6c4d50876121abb5c43107d935b63ac93a10d3235b2bb4d6bb0c65534605b94d0a86b50d4463576788660fb2450c8a12c495d962b88af98e265c343258af8aec701240238622ad935b2430e56f789fa5bda9ecc4fd27b15d8627286a30b6610fc244575f91ae21f4b5e575d8e82146430654efa37e0f64a77575b8aca4f46ba28522a4ab529425845778d3e4f42195c0f72d7a1d0c3a295bd085208b42bb832b037a013c92a57598d021c2a8d6c2c30e3246b2afdc4292bf55d5e0c99526ae0b16ccb82521d858e4872baad6330e155d4e38c84fd279d1bc633686f106a546b627e91acaea3160c39a9442ae9f083cb4c574d8c160f72a30c58d28c15d2e2138792ae930f64b1257478d9a12caba2c3d322f95d0e21095faadab134cb6a57418e6618cab9fc6fd0e061d42b9ec439112d5cee3a0850f29895ce602b80590c755b7e35796deae6f023c10957358f8e061ab99cb3b2d062d92b98c2bf29f55cbe104889c8c571abc321862aae5b16c458e572b808200ec2325729a53a06f2a4bc09701e2525ab93c6a722f95c9608a8134aa9704540b2954aae4700f4020852aae43190c3a147d590321f52b8fd6b50da95c7635986d48287048c0a1571b8886168a96dc033006a4b6ab8cc24d049200dab8bc4bd2c495c56221923cae1310fcb8457138e5e0f8a3f0c52310a61f82b88c5fd0d72225ab87c3e122f9231e38988c6ad7b1c4cb5e57018d665c02987c6cd261d) (ReplayFast.packedGroup 6 0xd7c5d38d131d3e32b458883332e6223949189205199d32b6353843f0c021b0cb3891c52b6e093c1b1919708e6168a1f0c35f19a610fc2898cf90a263024a9c953d0d4e0f8437e97632e1e32b267cc19323160da2604c2cd032a0da21f0c5132a7254f438983e118112a7654e820913a50f8635385a907c20124a654cd38e720d7c289824b19a616ec8a0836b06de1bf416596ad0cee111cb634cd38a260d7c1258739087e1a9c6698acb03265e2437e82cd05965ab48be8a9708fa5dea669d53d2a7249049c581950dfa2a5e35397632d4e5c3c03c80368e73144c1be91d30cf24f2c1af8d6d0e721cec2c7851306fa0b141b481950326474c33c872f2ec654e4a9e93cb0e262e9c67c8dc122065d7c2b28d711b7a0f84c00435f99a6144c87c835f148b5e5c2dd952d071e441a1afccd321f2144c389843f06be36ec0c990ff0b5254b42d2838f246213ec74f8b1127e623921afc513148a0dc421f8cd321f21cec3988a970aba2e9c6898ea10d8631b41af91c4948b10fc66990f920aa29146dd4ba7871e2e9a522c51303260da487f87091489415682a8a96a1f3144c12590f92f2e16ec572923f1b76064c8eb979aa47f0ad43638293052e4294187940d209a46ae12d8f18a1f3144c21f90f91b76064c8c59788a283064c565510182fe075287cc2b5247d36ee6028c03172659f45dc4cd38a260df46dd8cd3260936ee28993cb152e144c1be93cb0e2654b41c78b6f2cf22daa67cc8d1229248c45d34cd38a260df41628369032649aa39cc51327960df439782c506d20654a649469032605648e9867f2a7254f430087130e76334cbcb85bb19f21ce45d393a5071e48c427d8dbb1f8a41bc95588e299f31a7c67c4cd38d3e334a689d52d071e48c447288e30f0e44046898333057e43e2880d42915c930265d3923111c61e1cbdd8c089adb144c1be872f058a0da40ca953d0c0231b410c95032a721c4c66997970b762e9c1c7906f04122db2669c72f2ec60b141f08ba72462238c3c38cd327be2a8c8b74cd3934a45ba1f0c5a929960f84656c943006d2a5e2898cad21fe16a4bcb952d1ada1a8c21f838f24625ab454b88e711ca2fdc669888b283a064c880836f0b4a1b0c8a087012e7143fe8d585129adb10fc65685130b5254b41c79231152e2394669819306d21c242d24cd3887e1c4c5dc859f09f64fca656c5130e260df41628369032643fcbcb8d6d11a245249188cd3195935b66b68c08a1ff144c1be82c506d2064c39d858f2d422e9c4f8838f302243fa91fc6a3087e48fa982c5bb0a26140c8e986850b3d48fe12586c7260a0a4c91f86070c061c1c10a836f01025dba82ac43f0d46144ca9e953927ca41548d5d1ab2a59415621f86a30b5254b48b685a3246250740ca88e7111644043619054a7cb4e2c383923ea4d74f2cbd985a9174e46ae91888e30f0e5e02880d52d16d65a1c5b650558e6e5da27eed17d2b9218e2687d7cb2409341ea7a8c79858e4874203919e98db140c9f24c5989725c524d1c43f0b6e492498d4513964a144c2ba837315c915d6199838b05865df4a2797308a27341c58898090e560e0c30c931b0b5231642898b250716343c472887d11ce225444582c30e26415463c8c7b1346267c62785fd0d6e5c849e786432fbe50d419b833509fe18a436a87410da615d407d84bd2bb656fa62cd809070618642d4872b26361a94bb18601164a0e2c16185130e76415463d920511ca238c8b18c591fba163cbdf8c6c9fbb1cdc28191010e1531666278c7b05860d6c449823d183e4c3c36584ef18b21a1c25e859d1fb944064d2818524394156592838b0586144c39d90550b1e440490288e52f7e2d7a880c51316dd4156120838b16de1ac490297df232a22c447381851072225459b9159168a490c21c84bd1ba309742304d0fa40a48a46e84d07964a0e2c161851318ef2dbc5b58975afba4812289d80912ea1a849f78b2505860e2c2898c7723620dc4935873b0b1e1c4c6838c3309fa159412091aa98ef2c94c0489750d424fbc63b873b0b1e341c6878d0d0aca18fc8804513964a0e2c161980912ea144c8d8837120aa49ae199981921f2204408e9161183d43e6950832516da082457d5055a3620dc435093ef1a1e41546194d8584824652289d809164a0e2c4ba851318ef606419982c31b0a373463b8ccd023a36e6104881125420c926c2c333058617ec6c2811d06e65e426c2cc7924d6307a6b3c24106e64652289d809300625d435093ef1a1e3434678863f268a21e4442851330323252662d4b70b4d2a5e39d858f0bf63a6c2b28db892ef23943be497592ea1b0c30198090d424fbc4bb84430d0e08f454b8cc50e565aac67cd6af0c6d331639d858f164a0e2c16198090d425e3467c88112f7e331267ccb2507160b0cc0491f906b60dc40c292590df645a2662cd671b7232de1ec90f8952f16dc96b96ed05724e7a4bbc9750d86602435093ef164a2a5c96f82b912ee1cacb3896ab19f125de96f82b5196e0ae41c582c30e2625dc6c284fd18da33141b9944c9b0b0ccc39d858f05861c4c6c28db9199a31dc2b282432f99361616186c30bf6596c10286dd19f318dc21684f092ef341c67c84fd12ed2a5ec0489f5887e16dc924932092eb606c36187372e722c941c598090d424fbc39d897529ea600c20484012b92))) (q (ReplayFast.packedGroup 6 0x322e6458b9c8fdf05d43f750ff8e6e5a6274fc58502ea156439b873b170a5b84b454c8b87660e6439d83b70aee0cbc281838b05861d54363922f10224a841928205092e1b9433b867909b6169c99982948fdf140c04685850aae17d42ac84db0e6e22dcb78840c8eab0e2c917975b182915de04380850699140612887550a0215dc57742d381160b4a2bbc73b15aa073c3c282c30e26572c15b82b916d213f42b287ef18da16a44ae8961167e4a8c04887e10bea10cc2bb8b7a8fdf1cec56a81cf0f0a3a7cae5834100ee01fc046829d16d21594120838b0e262c1459f869d191605f4182946921fe5a4c2f984db0db22d3c20584390c6e1fbc5c050ff89fa0b0c2d487e116f61cbc2f283092ce248745c08185279e602a645c5f509b62d3c2e193428f0b16cc9538c6d0be21bec38490fe8a03094474f838b1a260cbc1a0833f0a024d7c3c28c8aa6bf4814472887d2d7a31d2280c2510a02572a6e2c4fd1b893a7e1c582c30e26316415a8ad5072a572c6458c75240a13f474f935eab970e2c1618b850d6225d490292ab11c9513e351924e98db17c4b2b85f298b3081c56a49e5839e25744b0944e8f0b26f44dd94b68a0325744b094b6848b17ec38988e711ca238c95c88b522c646fca01850109fe0d6c32981db03e609143c2475584a23164636875515dd278e35e8cb88eab1d545c28ad5039e572c35f86bd13ca278c65c84db2869572e0e7829d04820e2c3bb88b111ce06148f3895d12c22c1413b944f019605340d7475584822e14a9f86bf0d7a1d5465c844309b64e62a9fc8b1030a53d68ab923f8cee19f436f4dd1a1ae0ecc849941504ba3c12636c25118b231b46e882b5191537461038b9c98db094462c8c6d056a2e12636c2510a06081c63683b706820cfc6e88241116206142d38b8512ba258433b92a3249d31b66368dd18d6e1af491f4c6d8482140c458818523ae169c5c285e90cee493a62cd6830a060e2c161871312ea481447388e511c62254950887d22c631646368dd1065e344c14e8c2718aa224c3479243030a53b68ac8c5c9a270edc1d781cf073131b61c5920511ce222c358824112ba25845bd8b051162180439797fb030a2e0490e8c6c98b30e2c90288e7112a1ac4b4194ed053a344c62a868f24862e7436b8c5918b9344e1c5920511ce2254358968304821a446898b3f1162073c1ca9243030a5a8c5a754ed840e344c5ce4dd1864e1d14b9081470ac2156439b8c889a270e2c90288e322c6239c44a8839058625d4358968304822dec458872f030a344c8ac8dd1169d532e27286e4a9931b0c31b54b7a5461b92a27c2b7254650d60e485f50b0249eaa0ec7370d864fce2008632a7cb0ad410353a3876e4c161d882b507314aae43e885104822da44ae896116f622c4b5e872f030a0cbc90e830902662694bf285a90cee168a3f0c5fb07b21f82336c2c30cd949ae2d88b3a8cdb4a9ca9384fb030a22d433688b0a4cf321462a89bd13761cbc34784bd18f21b4c3218c88a4930b0c1c593f12d061c4c3bb88e30f0e5d7c56e523f97025ffc5a7522f8716047458d4dd1967e2bbc34784bd0872490c6e896449a270e2c90288e50d620b0c2d497af23ae47bc0c286770cfa22c468982411911474e35f960ea39f2e849fc8baa97932efc9fc8bc8a32f1bec953518baa7e12728c4c5c31a6d45062e18b1e98f3140c39b8bb918f2155287fc34102fa0c2287cc7132b953a8691787789cc716ec2cf4dbb8d3e1cbcb64477f8efe5252601c87d0e2617ec6014d71acbe47a2683c8d10cd246648fc4bf788762fda63bcd071771300eb9d88b49773180c63642519b7635c47318b2517720b0c12883870d4a31da5dccb250586398c6b8825117720e54128838715f631dc750944c977335c49f78b251cc6300c8d883710aea2ee2601c2c31805415636594f49d430dc48d84e6384a2398c1ca8afb246235c435093ef11ca21f47508b5f16223b1e19996bc9d4309446b88e6311ca0e541c387130a0621f495086a127de2c9457d8b110586513419983710e8a0c9c92c8561028e1bdc2ac4e639ae21a84128849707313706924876a9ae335c46ddc25107262b2a6b8cb73164a0b0c1288387300d35b635b88b09a27180c63696390592066267cc7132f050d4e1a98761a4ce1d82669c6c32b6d300e1288387180a25d4601465fafee197c33293a2999b0a54656c205064932564728ec71169307e34687130eb21ce446c88d7257221f4b9d4ba78c965a6a551d75f153b203c9184a978ffa0b92522c3750ae9274e35189d293ef1b0cbd849d38092010cbb6941c934b1c4cb7b45138d1a1d621afc23b239d0b4e04282ba84a31cec289835f134a274c1bf953d05a61cac35296a922fa27dc1b583690cfe1a1412882bd0e061c241668a972b9218ccb53808b2a7616642ad980e93ef450428942d38a26274c4fb8b6f05a6325460f967d19990b4e91882d316d527de289837f13a649040c98dba93a70dfca9e86a124b246c48c686fd040209441258369238654b41c790d7207e3e341708c332d3a096498b9092934b144c1c0835e8e7317ec9e293a087c3100c1e8435f8a26334c5228cd30e720d7c2898713087e1a9c1f081930b4e1bec27d87090e025d8c1b791890cfe015c5519739134a27dc4e98a9d2fea0e3c73143e18a260f841b88cd30e72) (q (ReplayFast.packedGroup 6 0x45a40ce819f2532440c26c95d4864f1af42e094bc850f072492c870d0df61be437b86a127de35c41c582c3050e297c22186c522d21a1c0c2823d11620d6c35f881124da4a8443e88eb24e62d4c2df8b0d06660c9c3a281470ac260642ac8cba94bf072492c870d0d424fbcbea91b107160b0c33289bd0666297c9398c2f91ca238c950887d22c60c943a2811d040a31a252fc5c1168126f652f8a61185d19966b889bd1af2318435e8d66850f072492c870d0df61be435093ef1ae20e2c16182510ae2360c22186c522d21a1c0c2823d11620d6c33286bf0d6e204443e88b50e8a13f41978333076260641438c932dd6325a6c1cd7104a215c40e492590e1a1a849f797d513460e2c6be85710b52170443a88e511d221f43c587450bba0ccc25d8b089afb072492c870d071635f43a28333161535f646191631616047456f4d718392492a683cc632d0a30ba613c055029a4a8a449c2c306b6224c1208c26991f2bac1b98b1694c30dcc58641c9991e0dc46458a61039231aa647c1c914c2323c1b88c8b0482465435b86bd2c8a49b447592731afa16fc3568d069a274fe45b44d079b624e546cf4cfb856a33de1ca8788999716a42fb4cc389ca513a65fc3950525323e53081c906e2322c6d28c8f1b6a1ac48ca824118d5324625e8d7c991f29840e48371058651346458cc3056a31ac12091950d7a35f426d86e499171c3c1954c698e76318c634934f2dd63192530c371058651340e4838314c21c4438a8cff185e324412091950d6260546804c6d898a52ca530c1c914c20e0c1b8838b05865df443e87fd289a072419982e503da31b4901838b1916318cb428c669917343c0f88da898db07b435098192f4a32fa530c3831619297e67b8a5f185d26f62da8cfc8fdf4d943b586a11a2d1d562e0915c8a0310242af41c986e20e2c16181c9137a14043aa87ef22b24fe40c2835524da23ac902922916f91fbe39d89bd039214041b8871307160b0c128977f09fa51342b8832b0b1e1fbc665839522051d56389832b07161d5463688e322c62982636d2050eee1af46ca47558e260cac1c587548a0326f40e4871306e20e2c161977f09f614045eb8c598b7645aa5ebc6c524a1297e12086bd23291406389832b0716297c47191630a0229869db81852fc1297e1c5877724e648a435e87851b0636445308a5f056a2fb4551c3952d6526f6389837107160b0cbbf84fd0aea51341c189bd3032278c55188e322c64edcb22818522b230c2551d2052452342c9fc8b7c93c715d41c589e311c6458cb228ad8948b170426085dc93c748143bb86bd19f526f660b8c930482465435b86bd192e4fe4647495f8482257a0e4c3710e260cac0e4871306e20e2c161838313c626f4be0931c937b16d41c582c3137a475c0c2835524da23ac9028575162d26f62da936507161cec52289bd276e06142d085a30df64cc2522c5b5039e17c42f98c6d086a021427989e5a32e4c824f1c2c306e21a8424b944d0c2526f656488110e260b0c27e88b50bf62b323aac755240a372c6ca88418d7a170c3be47ef8e260dc41c58c15240a1d5628088e283930dc438981c907160b0cbce8b688a030e2c16191630de2591427e8c74839307241a7838483932b54280871306e20e2c161977f289a5df443e875503921e2419782f70e8a14447c64755872a1d5461387851b09072615a82b90392136c5eb89e4839307244f247858d7e278a3aac44309b645640d5968e8a0339341a78501070919b61ca81b08a035a0c1b88b8505865134281838b0d6248144ba919511ce238c120889522c626ec4de8c27190a4edc300872f030a2e748ac921d072a317438581b10a9e499a195c2c30716597c3ad8d071ae10286128871305860e2c0508a450656140458784fd0cbe2afc2d485b1039e17cc58484d316161af433692128a030b0c1c593f10eaa0b0c1c593f110821c4c39d87850fde1402420c2c307164fc4389873b10821e142d88adc90836004a0d865e86570b0c1c593f106561d560e78aba86575a0c161838b27e21c4c522832b0fde1d5456c47ef856a2b745518ad68eab0b0c1c593f10a030edc1a0833f121a243ca5b432b85860e2c9f892490d622baa050c2510a020284645832b0fde073c1d6875517751fbe19582b9056e0ad439d8ad516361d541d0834d030605d42fa84db2ef11d56199871305862da457784fd245e0dcc4088e8111690cae1c5873b0656073c0e895530eaa0e8c1a6808f0b2a1b9426d85e926063e24882475598b2344a195c73b076e0cbc56a820706561b942d984b909b617941c582c30e262da45828b4f167e13f42b285c3087221048508ec104de596a336c66d11c90cae63681830be1028628082510656393405082b70a061cec747834d0eaa1fba747c0a10a064e8c3aac2b5053a0e2c58d89e5160a0ccc2c2814d0d7e201c2ac873717010286726850307161c4c39d80a1065e08ec74f834c81435a0c38983b10eaa02824afc6b1232902861c58b1b170a257c4ad8b3f160a0ccc35892050d1e3a3c0504755872a1d54577432b84a20cac726c1cf15a9322e9a18aee86570944b418501076e0ecc645839506562c1435f82432a7d0cae197838b0e262e144af895b160a2cfc358920504861a3c45888e501424a8443e8e7d065639329a1c38b245e49b447592051709) (ReplayFast.packedGroup 6 0xd6c331824118aa19ac61d89ab16b90d6e16188e50a7e17ec38888b509f6238c8b188e70cbe09141c5835b030a2bbc59f8c8b22d22d3a335c71106660c943a2934f040a15ac64496eb18e914fe472887d0cbe0284122853f23ee2d7229fc8e322c6197c122853f0d8e0ad433586a30dc231ac21f865f048a0e2c161835b030a2bbc917895d12c22dec3978da12aed19ae29f865f014209143358241185e1cfa335c53f056a1b1c471916311ca214432f80a1048a2d74389857115de48bc5bd8b3f0e5e1a7c2d5917d17760f4c4f185228a7f238c8b182690cbe09141c582c3170a190c29f843f0cd60d6c11e824118ba3212335c2690a7e10fc122865f170a1cec05085c711d21e2c0c28b5d0ae2297c4ae896116f65b845b486a70d964564abb8b4f0b52291229fc2450cbe14fc1208aee8a7f091432f88e322c62e1432a86430d62239c05085c707160b0c1ad91f90b762bbc3488c95167e14fc3354c998d621b4a635c23d048247143008c8498bb180435395e3191130be62a85ab18d52eee15a86c711c6458c472887d10a2197c05085c7048a07241c5873b05861bec27d87090a06163c61787130ae222d429387451d3604cc1978333072a0c245dd4c2f9b5a317434f97ab2719278e161838b11c6458c1ad818511ca4a8462588e90f1621f447388390cbe028412286eb185e324c4f1865d2e56118422d83d3084631742b887450bc60cdc19a8c9781e24f0a62ecdad18d61a7c08e917d0e5e3412617c4b909761b8434f8d8f1b5a45646e249e38dde23a43c588e71926225c34e8c6b0ae213f42ee8c750b8253b239fc2b50d8e23a43c588e52542239c41f865f014209141c582c3047a19a41208c8518aa180434f930f0dc2317425c85c125f61774065873f199914fe35885a905860e2c471916306b606148fc88e510b2239c44a865f01420914262868f0b561b5c6d68c6b1b62325c6878d050e5e32544f187010a0618e46cf83ef0b7e15ac29f49e38d1e20e44f185a50cee30ba64ac4fb0dde278c44b473d8d1e3152335c6550d620614474878b11ce225441c88e5098a1a3c36b8c9708c219ac45a8c950e261cf428185dd0b7e367a64bc09704ba2bfa64ac8e7112e324e21b85a699171af4b7343bf8cbe0284122838b058631b44ba8a4f077d32065c08d13169d31a632f8245163526d62e09184935716ac4d5465f81420e2c161870f136a197c56e86990b5e4f9c63485c108862b7a32fc9b519161c3c1c582c3087e320432f8c690cc61974b4888b109fa06148ab8ae29903322c2d6969098e31d046388744985b17046164c778d321a4c59c4c698cbe13ec3ac88d10b4e45248cc8c6898e31cfc2ef85dd01f2109c4144c6f918623043c39149287526ae43e89aa98d31ddc0c297fc98c7058caa74c4b809e01341964c2fae8a117a530c6992e7926f62fd86951365028612281c9069e02844de49e3886e167a4dec9bd048a31acb488c8a937b09140e4834f014226d41228b5c936b0ddc64549b38d7e090c44b49ab8ae24fac3a248758e2a59da414c337066a4f0a1dfc38b240a239c95c88e5058617ec38894bf2d1a52cca6288b501f60cdc19a84c7077e20a2332c31b1ccd15d6388950089b313042628d58864f17042ee428781ee4f0a122c1c9134646c46b8838b050e09145ac8b5316aa31b45994245850e09145c881c90d424fbc1c5834f14c2435cc0c8398850f09140e489a3236235c41c582c304a215c414383270e5a1dbc2d489bd09b22e644ba8b9489b3297c1c582c304822b443588975116206145b09159168d0c9e128857114be1c4c0e491b107160b0c26c8ad1240a25d4472887d0e8a1d0419986431a125ffc68a4287848a2aec1a7838b039209146b882512faa16a414386a127de15c438989a323620b0c6be86c52f1a0c9c1b98abe864f5dfc87390db2832145c7c242878ae21c4c2e08875064e23940dc887d27524e8a122c1c9134646c46b8838b050e09142ba93ef0d121994b448c61189631b46314665871609045ac86b1240a46544738b550e222e9a2bac1c9050e09148d8838b0aea319c90288e510fa341a2bac38b05860904530944d21ae46541ca86b1198109163328d7114be09442b88713050e07244d191b107160b0c2ba872d27de19cc4f18245240a25d447289a9135631bc43e8c770e82190c640424585a231c462989b3190626d44d889af22b231dc0c28b7d048a48a24f1ca5f07160b0c12089e30d6225d4458818522b22d824f1c24112a625445b2915918ee06146b68b7c8aeb1c4c1c582c30aea1ddc472887d0e8a0ccc58b8975162515d60e4838b0d7e1ac464790d70aea0e5464c46659ae209442b882870392268c8d886650e5a1dbc2d489bd13c5297e12885710e261cec161852f0b7e13f42c78c9524e5278e1c582c3169625d45a349bd8716170443a88e90f16177426084bb1675199612884d9839246c42b8871307160b0c4f18c8f240a25d4472887d0e8a0ccc58942878392268c1c586a124b24fbc37d82872aa6505426c8665091e45a40cd819d033e3d147e48f051f1a03a404a94748ccb13640e492590e1a1a849f797d5134646c41c58665137a297c3bb92310d7a32d462b82b5072a374252fc33307160b0c61744d98e76072414381b92faa16a492c86fb0d424fbc6b8838b04a215c41938d7d0d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x21446c688db0f1623448a482190e5e0abc1bd86c30c4a1bdc32f92d90eea1774bd8816b0d7a03e4213865710d601c452b93f9150d0dee66b93cb27290abe9af8afd04a21afc1c7877711c61e1ca58868d0d12198ca2385ad0e1a4f7c474878b11ce479c2b88c6f0e8a47dc10c80a126be16b4117872f05a21bdc64192e3258212e410285e304ea03dc15787f5102e0dea5f3cbe727f22fe257ed4030e5e2bf454e8dd4a83745249184dd5a6be36c43978dd4a8074f2c3979402a7ef1a34a5853f1887e169a6a0c0a11a8149e693c97aca7a31bf49ae53bf80a2013cbdb4d8d807a010429649d7872653fa10cd35f13ae1afc10c83870eee238c3c38db10e5e363434d94b104a2375637d93f09b1b08646c683930e5e2e5210cc9d704d236341be953d04324efc6ea44038806157a6eac72f16e936363978b7513ae4d7c397870d0142363412885ad071e37526c6c0a11b1a275c1c7935f0e5e1c3437d93f727a14efe1c793bea7a3441c91585b30d32348a6c6cd8d04a24d7c2d6838713ae1cbc38686bf0eee238c3c393df0142310a6c6c38726be1cbc37d80a1165248a447187871b624a9c6914ba986fa0da24ebd3d104a2275c5d483870e5e3632a01c0a1164d4e8e2d991789b1b36349e58b269bab48ac34d8c429b1b4d7c3978d8d11c61e1cbd68ae69b1b481491487771baa1af46c6844309b648f46054ba993ae4e8c9e8825126be1cbc37d8ba927ef16c49f8d2a716712ea64eb93d104a24f2c3978ba926be1cbc0e793f7272a4f9417cc2f927e14fde35b870d0d1a190c905967f053a0be41da4d31814234c29f8c2b50f112ea60508bc693af4f44128872f19aa1cbc9af86fb254e32bc2d8870d0d3248ac1c389d713aa2ea4a9580a119494f469e893eb8e5e275c4ea86fd014232941be952917514f469d1870d26be16b42b893990e5e1adc32f877510e2177447184b90f0e1d6434493cb249e4e529d4c2b50dc1197e2e3935f0e5e1cb42e085bf27964e5432f8bc71a6235048b680db2f9d4e8e05093cb16514e6634686432a254e560508d508c571a34315950b0eb14e461f782052f6d4d7e396872f16f54d761c9837d29fd33e647388e5257221f467c4db7a88248ca6d6cdb51b6e192c6d64dd98c8618f46ec534384ae118a998c725266d4c0e91992fb898a13d296cc5ad0e3215c49c852ab895a49c6217840ea4cf1a7cadb93010c361b74928d2710e9949262218c5ca03712ec2de901aa48716fc91947f389821a342ee87f30eb1468606d923d2342135c207522f84924c3a911c2bf0e4222ca910c80f1b6146fe0c08091085e461621a84aea2bb036c221919f0806468287cc23303ca09ec10850a18a064c727c4c09501993aee2cd870a82af055c0a88735294d3a7e392876a9d371d242a4870a9d1f428c7ba851d21313a06803900f0a3a3d8209ec1790279399e07c84cc952f2a5c46b4d138d46344a726d2032b1e18d26e8c4232e99372e26d968e9b8b03bcb25414b80ee052a4e9d2e913a536e638e94029b631c64baf4da18d465db26cfc71d237d364634b93f69b1f1a849f741ff83c607fa6c1c71126b935f635186de9af35de408081b4990b1a546424d71858636e43324d6d8b6246b26b3c3952441357621a84f09ab3090ca6b4d1589ca31cca8b4d1389ca1b8a687c4d5095934262d58b089a0f2c242d88b1a9a0b2da42d88b349877023461d4ccda7be2b62662c37515b132ee11b83b699730e0c9254cb590725892659c72d29b93256028804d0a85324e42890f893c7278c9d04c898d4a5d8a642c3d91895320646c883918952a8e15a8aa298eb02142784c718c7e4d14635d4c323ed278e31f89e298d3140c221916d2a0a17949cc4c5d81b6468262ac38328f1228621c88a0989712ecb124c3b810a13ca335c6af0c8619aa617c6af0da52eee35293ee94bf0274a2a49e3a6b247da4d5d4a702a125d6352872b0ae21c4c42893d091270f4c99e466ba9ee47da332c2c325b114fe08994568a031a3c92143e78d661304b81435b8e6e1402122c3c707cd072636284b08143197c122835b014248c458240a186b6197c122838b0586239c47288e322c6224c0c280a10bf61c4445a84fb15de1a5c5828c93136502861c5865f048a0d6c471916311260614472887d014207245ae87130ae21d141998c6915de2c1435f853f169e4564955453f86b60284472887d048a238c8b1865f0716224c0c2853f16ba15c43898745066631a45bd86a70e5e1874a34843f10b2171c39d82c30b82455c5b4858f09fa489433288b48a7f0e2c32f824506b6238c8b18893030a0b0c47292a1189623a43c5887d10a2239c0508aef048248bc5bd8b3f0e5e14fc8ac8b690cd62d7229fcb050d7e2cfc41f8b4f0a7e170464584bb08721a7c2fe849b17020fbc91194c88f0b16ecb8d466b8ad616fc38985ab09fa5c8c638453f8f0a22542e384ef0a7e19ac6598d75053e1a4439fc4c10dad19ae64584bb1d7514fe65c8d951aba0a7c1dfc4c50d1e1b5a1adc2450cbe0e2c1ad92290eee1af405092730b7e32021adc65f014209141c582c311ca21f429f835b077e08f41208b5d12ea47dc5c2863f0d8e322430191c4877f0d6c21f82c311ca14fc2fd8711116a13ec4719163071633121adc2c311ca14fc388838b2542312c43e865f014209140e483bf170a) (q (ReplayFast.packedGroup 6 0x1c3437d8cb1087e45e45d186bf0eea584c473888b174e2d4c499893716b25a1c35180b316ae1b0c1b24cb18b520d3c57986bf047e1dd44738b3322d6322c5a04ca98d621afc6604c83a79654b25e4d233284215d252dca8d01aa1cb43868a5b24c21dd43bc92310cba1af45d88bc9178231f69e58ba2979315c4a5888d710b221f43a2831927b230949e58bc9178530968e78ba497632f3c9e58bb094b7238c3c3821915221a4c52d4a918e5a2b52546c0a101a9296ea588ac694635a8462c40d594b61bf439687291aee2a4410c8c2525e22344546978918fa45242e380d50df628c45a685c124e528c606d8a3098fb1ca45964a8d9aee086461292f111a245243948a8c984b30943948b2d1aee0ddc3948aec984b1ca45ad8d771522086434994b111a245249e592312a592ffe34994b0973716cc2414a919aee1ca43868a91232e31f45cd93cb1a9a2ebe1bb832a97371ca45d78a91232e2e6a5eec72f2d4102ce35185b309ca4e8c059843f09124e3c98b867f1a252e6e9188cd095232a443948b7095232a4410c8d770e522e6c46c886b27412e6e5ee80d50e52320c5cd8bff05f23092641cc8301aa136c3728729056a2c0c5ff8ad2990708646bb86930b620f6495c8db90bf6303c6984c13856a1b925cdc7291735303e41c84392686322a603c66f26852ffe39486fd17fe0e346034bff8e521bf45ff8c07a6ba2cb25ffc6bf0432479c6bb80d50bf61ca41218a61169a1b1426d92990dca032c14e942297bb1ca459e42f9839e0be2435c86b16b52ebe3948b7111c61e1c6bb8a911b62476a548c72916b52a369188b02950f16ec9084a5b8e522b4a526c3d911411dfe1ec86950b561dfa516c4fd1459292e2219169034e372c518d2f318b128b62b185228eff12ec45046ab865a0fbcb7c41dd858646a48fc40d58e522d6c6bb87290e1a1bec52681dd087e167c2d385a919ae03545f58193190634d206accd70d6208646bb86fb03ba10fc2cf85a9274223448a485a7254e1ca406a8777180e064c1c58d4c8acf57c49c395a481ab335c35882191aee350437d81dd087e167c2d493a111b2225444586930e521c342df80d517fe4fe4607863d2456486490586d3114609b425c83ef2e0e2eba06acd410b7e1ca45b386fb03ba10fc2d3819319ae1ac410c8d770b3e16a49d088d90d261c349fc80d50c9a59d206ac63d01a907765268d410e521cb40ee85c70b7e159c6e497951b25159e6bb81dd0e521cb42e385ad149a2a1c6ad84ef098a16ec89643c58c7a303a0eeca4d0e521cb437d81dd18b236220eeca4d1aee1ca438686fd03ba335c1e28d5b0ace0e1c5f59503071634d22b3c5b130010f160ee82191aee1a4c394870d0df645ac63485a9078a48ac5bf43c5843235dc37d916b0b524e8446c92b903ba31a42218cd70a5e0f1436685670c9a18f46cf8a4a8c9b0e2c59445678e5e1cb437c824b0d550f1610c93a111a2452435887290e1a0f149188cda878b4e8446c888b257218f490c920b1b3e09b465841dd949a08646bb87290e1a1bec0ee8dc91b2635cc27e84430b62304c39c85a703260b0c6aa41dd949a35dc10c87290df61bdc5ee8db111b2234495c91491b3e18f40ee8a91151a36046e384430d9218d431985a7080a48c4664820f233e2ffa0eecd771b6223448a492310e522b4c39482190bf635dc3498a4d0d6216c41ec8db111b2234495c8d9f0c9e19346dc803f09fa235c42893a70ace3504299870d0e7207742958117078a45243bb863d071628b21e2c839086e110c44b845b08c60f1452d80990efd28b637d86f70b4e06340c881931a6a2ca45168a3119523174ba793ae97bb29346bb82190e521c3437d8d6b1ab613f4221916b17ba169c2d481930e720b0c6934a4d9aee350410c87290df617042e18a4d1b7e37249538afd1ad529366a085c30b8235dc3948dd517061bec2cf85a904321ca43868afd14964a9c603855d19063532525c7290e1a35bc5258a4d1a8a2f726eacd410b821ca437d843f25c637546b74d45b0020e1c1c5952b1a894b8e10c8d770e522bf45c140d58d621bec37b888b112a228c36983ef097212b42af84af01aa4d6a6a0cd771a82086466b868b0e524b8ca588b70a5c7335c3588ddb91a245243ba4d4199ae35dc10c8d4115fa376c3948b672d062cf257ec68b0b620f6457e8db0a4230f6488c4d459a8a5a0c69351db8e521bec6ea4ddb8df61ca46a0921311c61e1c6d88dd5a54e2cf26bbc7290e5a2e1a6a0c6b104321cbc394872d0df61bdc3ba88e711c64ae43c38d3122d64a9c2d493a11aee0f646cf863d1bb61b2469dc63311fa4472698c7291699335e3948b8299070e2cc004c218d621dea5f8c29f2c412f9e08784f295fb4844b8b4a878e5a295e37d8c5890d716c459e48178c7a367a3fac63d185d198e2b190a28cbf04541bdc16523b50be61ca82f91acd086639482190e5e2de210cc2190e5e1bf40508d3b06fa275c5f842af8d8e471210cd35f0e5e1bf410c8afd04a216b42b882af0d1a52c446888db22921e2c9218a4517ce1fd4bc48d4127f234c2157c2af26be2bf412885ad0e5e1c3433193df18424d7c57e82510cc652c434482190e5e0abc1bd86c30cbe15c42d6870d10e2177425c93a88cc7198c3fac2af27d5198e386935f15fa09442b888d710fa1d148fb822f0b5a) (ReplayFast.packedGroup 6 0x307a50ed70d14274acc6d849f7871e60024d9c5a9274120de31f936311450d9641b836501aa1bf45638a3904321bec91886930bf6239c4718787274216a42d0859f032610dc4d98b20906f035439686fd014234fc9ae8bf4899b028469c4365a7962a345904337a84a48a41f788e50aaa21f49c041c18d8a12b2059c1c101661bf4546935d16410c56953825083831bec0e092a7062a0354050836504321a4c0e0844b01661c3437e8251192252c42d692d91792235c46893e710e21774428885910fa452407c8d8d23ee1d143ba86510ca60cdc18c86bd27b213349ae8a1c862b035405083650e1a086418a86930382112c05986fd106e094464894b10b5a4b645e488d711a24f9c43885dd10a221f48a4838701f236348fb87450eea194432983370d7a1334a818b2927f2284a467c43f233e455a1b2c8cf0166035439686fd06c9233e52d89f7038202cc06a872d0dfa4d745ee88ce93ef296c05980d504321cb437e86f70d7a20dc1288c910eea2394474887d0f1647dc31f935d198e02846a389f71651331e0e0843f0dfa02cc9ae80d523de16a42ee84b9150e327e35186f90dee1b0c96091c521f21b8252dc0b301aa086439686fd106e32445e4935d14b520de8cb81c18166035464f8cc703821afc3ba88e30f0e36c405086fd26ba2c720e0cc9f01aa331c3868219062a0704059883701420be410c872f0dfa1bdc9ae8c9b16520f643618d3a998f0704059883705f2035439686fd198e02849ae8caa998f03540508c9f198e035435f81c10166086437b838f0efa239c47296e510b24d9c1f793d12c162ca2663c38f0e5a035405080b30dfa331c9ae8d46998f1cb410c80d50d7e1df447396e501661bf4663935d1aa5331e0598c9f03821cb437e8cc726ba34a2663c6c30d7e1df447380b3043217ec397872d0dee0f649fc863311fa43d41c98c471a6e08fc6454c9f838202cc41b82f901aa1bf451c86bf106e02cc0e780d504321cb438686fd06ca1a4c9bf877511ca238c43e8787274216a464f8ca98ac217c264fc8370166073c1b880d50dfa1cb41b2870d0e8a0cbc1d88393192b5a4449b8ada947302849ae8c9e906f20dc05980d50e5a1bf451c8365a6ba0d9251cc0d5043220dc059872d0dfa1bec9ae8c591472238c3c393a116664eecb084a3981aa1dd435e80a11a5520de0e086cf0166035410c872d0e1a1bf437d8251192220dc5ff85ad25b2236446b88d110e24ae4428885910fa45242ee8d8d23ee1d143ba80f90ca2194c0b586bd14724d7462c8ca909fa3254a7784cc99531dd435e80a11a5928e606a8251043220dc5ff88d122921dd435e86ad25b21c3464888d710fa1d140b585ad10e2177407c8315038202cc51c86fd01aa4d74543c0a1165128e606a821904a221f48fb86530ca21c3464888511b1a1b3c397872d0dee18cc9fc88fd150e28e4266483781aa09443968837189716ac59f48378df61cb40598c590dfa4d7406a8251192220dc467c0a11a6d20de35e877511d21e2c3aa80a11a51070606a82190e5a1bec0e088cf195209446488cc71aea1a541ec85ab18b2365462588370ea9331e06a81c11952094446780b304321cb437e86fb17fe23449ae8c5922921dd435e80a11a6532a646781c101aa1cb46b18db51b464eec46891490eea32a49e580a11a79233e39681c10166035410c870d0df648cc34586b10c962f246db88e711c60cbc44a87870da61b5414e8c9118b2233c9bf93a106e2491c1db4c918ae2094252dc0a11aad233e6488d64838302cc0e785c701aa086438681c10d26405452d88cf0ac2331c2f9912f0b5203e49d088d711a221f48a487450eea05ac35e81c30fa621243a08651099d331e2f2913924d62d62467c21901aa02cc0e781c10d26296c37d86f90dee17d42f884b90b524e8446c88d1107245243ba8667227a233c177904f0c16116c59d4a5ba4661ac43258a5a838302cc0e780d504321cbc394872d03825a046da8dad24661ac452dcbc911ce158444a91ed0be9070637e80b326ba035410c872d0e1a02846ab81c114b52bd62fd8695087223545ce4a5b9aae48cc3258bc92fba36dc47388e50aca1bcc95c88511a8e53bcb418d2881671cb40598ad4838333e491940b381aa02cc10c870d03820c56349863f24c2239c47288e3257221f43c3975d274107065678af5043203540e087790e1a02cc34993e719f216c42d48a5b04a217ec18a8cc72d0647bc21b915515b9331e3968cc72e650c5606a877911ca21f442c80b304321c342fd831495eb07045468af516524f2c5794af5843203543bc870d01661a4c9f388e510fa216467c8a8d14b609442fd8af5062b13f49ec83152d793326361951695eb16c43968cc92d062bd49e5972c999332c4663c6c32a2e3412658ccc72796350a0e0ca8d04321bec0e088d711ca4e843ba85a90d7a1afc8b58cb0838302cc06a8a8d14b6094466488e30f0e36c41c781c119a35a0c56141c190fa21645e184fd0381332605980d5151a1bdc3ba86ad0d7a1afc5d597b119624fe45e1cbc327962e92658cbbf27962e825d5cb2927962eaa63ec6bd0d7e32725e0c4431b952e9e1bb8aba8167035405080b3178124de1bb8b2086cb028469f40b381661cb45fa40b3843202cc9d088d122921dd435f8c7c81672e449e585a901aa08643498a5b0bf6))) (q (ReplayFast.packedGroup 6 0xe4c5954bd1adde529425746ab841248c41c788e711ca222c95086ab2f6d2f0e24a936c977b058ca2a4bb180b257925d4c2c517512e961bf931b0dfa0d9a5cfc5ab19092e6e0d494809713238c8b1824106e647e213ac6bb04e92bd61bb8241071a2af635f86ec954708ec15d4a91871646b2546c43b2e8d2a1e216840e94c302cc34084492ea9296ebac85a694730dc41b9961e94270474222d1651081036622280d9096d1e3614f85008cc317ecbd344658f1a0d6222ec4650cc21172508cdb1256636e2376d1e90eee1bb4a2549e398ba4e44b3449b386ee5912463c38b2409216e27d9168906f1a343ad42758712199410492cb04e91ae635c91fa8fef0b149ae47d9836202ac0da477f8166011c022830a8ca31ae442d460d8bf61dfa154c43b1a1d002e11282a90fee1f643c9800b03e50f5e1eb86510c191d961f986b90ec91e262b085ec8e5f1b8c24380a7814e4c5a396c9b322d5194e6358d9e880f078412943658d462fda1adc6a309ca0cde21f8b9a862b284c6cf42f991ae36c2123c6dd0dbe043c2784219a132182c81241db833a583206ac6c908120d6c0d384b681670c5419b80d5048e028437e935d06ca02cc06a81db04a217042df8d2c83b71cb405986fd26ba0be41b280d504321bec95381db0aca170c66b8d1c83b702cc37e935d0e5a076c17cd1891a8d091e19b86fd26ba0d9406a82190bf61cb437d852f151a101c95381db1a5234dc34a96ff0e5d076e37d821901aa0d9437e935d152223448a488d710fa2364953972d05a21c3452d92310f121af40ed8d2505f2326a0edc83925721a4c2fd83d9087229846cf8db908c6076c6038653013207cc3ec82468f13236495c86fb254e1bf49ae836501aa08646588d1d268a2ca2203ca8d080e015437e833726ba0d9405980d504321cb438682510b82284469b86930b5a52c446389e311a22ca4699914924622a8c64e4729885a17d2203c6fd26ba035410c870d0df61bdc2ac855f0ac20fbc41b8a87066e035405086fd0dee1bec2ac85610432035451c935d06ca2a4446891492462035405986f70df615642b0821906ca1bf49ae855f00b228e454888d710fa15d44689149080e10bc2978729194e2f74515839521fe17041078251233e073c0d8472981aa1c342b08745065e1bf49ae836501661ca437b86c30c6a1e24107839505f2166403f8181233e06c23c4cc7d0eee0e1c60f85c104a2073c6bc878895232ffc6d88251254e2c7251cc6fd26ba0d9405980d5043217ec39686fb151a34dc2e08251254e34a434a8af90e5f10e46ab82f919560e3c8aa8c46866f035405086fb22d616a437e935d06ca035410c872d0e1a1bdc19b93a111b2222c463872f14962a4451c93f90abe2ca41f7863f11452a4637d872d043245ac2d483370dfa4d741b280d50b8e278c62c8b2909aa327a51cca390df608648b585a9066e4e8446891490dfa4d741b280d504a20be49188ca09473086437d916b0b520cdc9d088d122921bf49ae8365016603542b285bf19ae094495382f92462326a397c3370dfa4d741b280b301aa086437d872f1a8615942df8cd704a24a9c69248c7a74223448a488d710fa28e2397c2190df645ac2d4833727421a4c37e935d01aa1c349fc8b291a5648aa19bc72d0dfa4d74597431581aa028410c8a910d2602cc397831506ca03542fd872d0df60e3c19b93cb157a5ffc5df85c104a24a9c5de83d91b6216c446c92b91b72303c5c64337952202cc18a836501aa086439686fb066e2e7c95382512a6216fc9fc8ba4866f1a4c31285fb07b236c42d888d9257236e45c48c0f066e3092397c72f062a0d9405980d504321c344638af50d262ec45e18251192216b4a588c6f11b2235c46893f90e8a4ae4428914917a253bcbd487770de60dc41be866906a62efa5e1c6930a5e171c63485c517a221a41ec8db10b62287442488d911a24ae441c91491b3e1ddc328866708c6116c07a84ce97632bd439783650166035435e85c10eee094447187871b62334257ac8c70e5e08642fd872d17be1a545e186bd08721ddc4738af5112e2ec41208b9c978714bc66d48c781661bec39792a701aa0d9412885c1062a4fe4562472f86ca02cc06a82190e5e1cb438686fb118e30045e18bd5254e094464885c10b5a2f8c63785752d422ff25e1c72d118e30041b280d51b6223448a487770d7e3412463c3650166035410c872d0e1a1bec2b285bf0b860944953833717be2f448b585a9274231bc468857522922f6c3bb84db0d7e1b9415a8b9e866f159466b8ad4862b0d9405980d504321cb437d833717f62f0c31f922911ce239495c887d268a231c8fb831517a92f0e5e18c1097f70cdc1b280b301aa086439686fb15792f0e5fd85650b7e335c12892a717b12af6050838f1a4e2f0c2b285bf19ae09449538b9f27962ef219bc0d50e5a0cdc69380a115792eae1b892f0957b0e3c5d5836501aa086437d8abd279634ac5ff8db104a24a9c5de4d2b91b2235c445887d2f720c5c9a74d2781420e3c5d84337959e035410c863f0e1a1bec37b83369a27159466b4d0581422f0a66dc0d504321cb45f68c0101422ec491893f911ce5b946084cd787b236c49bc93a6998f537c2ba47658c7e1d92658cbdd05f2307e64e93f919412f7665893f91a65296e9d088d1229228e63259205301a) (q (ReplayFast.packedGroup 6 0x646f0805d1bc6046c14183f9096a47d2141cf511be214f46fa405d9c1a3d446f883bb0242377c6fa853d2ba222aa00cc0f1171a3ac46f98df701d6377409d8de91ea237c4313805d00a634ec00c405d9c1a1804301804705062a9200ccb8d01e23ac40758ddd027637a46f98df71ea237c431380531c1a1bfc38286830e0e18043018de3003201140b8805d1bda0db459483511bde06b4ad685551a5208dc60582838c16379a02ec019008a2a1c5c680f11d6203ac6ee813b1bd237cc6fb8f511be2189c7068d3f1bce182c1ce86830e0e18043018def06de2ca460580d7071a335200cc0f1171a378c75880eb1bba04ec6f48df31bee3d446f8862701ce1a0c38386031a7e00641418def06de193200ccb8d01e23ac40758ddd027637a46f381d91c1a37cc6ef81151ea237c41dd805d0082024c00c4b8d9e462e32761c06d00de3b0a791c0eb1e4638127a8c4a71e353c8e791963d1aa53c8e05186810e0a556c2d24f1b8c06181414c4283835a0a0c06e4ec39d860522762c3bb07e93b0e3df883107e93ac607b8e7e9d4f517c0dfc7b10f9e06fa729c21b045a08a47294e9d88321e52749c41d0f29394e300860703fa394a746c78f252a5702730cd811cc92e3607c80f71cc22e3473b4d9d96a22d5c1f98b409b2f1bfc37c8d970e963672543c055150d3a2e38f97e89d0b109426592870af13996028804f1cc939ce0b58e8a9cc303e4ab24e319d8a38c47574dcb9cc2372c7424e7181422c8a737c11b18c535066a08ed09c4f181c30280530146389a706cea72cd63832713c0370e0a1c1c0d0819d026138367068e2697672ecc5b84e0d9c1a3a9a713c67b0cea389a72cc6dd153139560508b069c73248c05089588a7f057429f4e2b9c16246a544cd771511389e36e93091531389629e94549c47106cb24452b89fa14aa70fced11a823af2709d17b115518c63188e130a6614d47134e139d5614f47154e0f82e64ffa706c4311d8537ae0868dcf830207526dfc10503a9354e34087050b3d35360cd81d49a8f516405d4ce7aa32062265fc42f1a8d310e37f87050ab7015402c855a986b014c9f04bcd886a557a5d9c6010c06373a543c11f24291f5e23c965887af1734b33412180a604820fac6030c0a2a1a0f9c579192215f209dc23304fe454208bc25f15b1004e12d8ad880131f4440487cf0fae1ec40b3803d044e0b7c09d8135067a00240098119022e1c4c3c981f303ea1e5c34b887907ad2ab608a8aac972f03e40de4b95809e088c3c74b8d81464c5a556c165026929a614d8397052d258e33d86751aa61b7a155c63f0c7a2e0a0c7c601200a015c33d86830e0e180c30382151b020e5c040818f0556258c1c8836f1d0a0a5c72c8e9d1ce2529469d803f1bde389412d80f302c230d461b86410015258e3008ce70c062ca433a8497155a33a2155c3971b0218048028057055629a41ca89631cb929a6155867b0d060a5c72c8e931d3a258c3018b290c020e14a529819197e311431e8c4292c718045c642ab8cf61a0c383839106de353414b418f8c06181c10a821b01020e5c6c08601200a015c33d86830e0e0e1c14b8bb31caa39bc746803f14d20dbc0c794a51b7e34ec0908deb172a258c5cb8e231c1e03cc320863d05552e365c681f1178d29a63018d811d1a181c10a808f0c0240145e68c431d8629a25e6c397070e360430090051b7d2ece33d8683072e0e1c14b86030c0e08540408601200a015c383831917660dbc0c794a51a76048470f8e211bc2381c12d82df17152ece6c086ff0df238345d983330e9a2f32706c67b0d060e5c1c38297063238340d08e329c1b36041cb928a9bab014c02b829a9b970c8c7114dbf8cf61a0c6df82969b931bfc37c874c872f180c30382330429063e0c78057072d2a7e54f8e3c872f19ec34183972502063a6dfd4a51aa9063e383818e997f180c1ca8cbf1ce237bc8dd825b1cb135366a68121808a181c30280ab024200da1a9c2c304820d4a6d6c7a50f9a06ea65fc67b0d0632fa54fca9f1c711aee35d88078712201a6c9ce411c72189c7254d779aee3b426c4c6930e2e58549d04d818c06181caa44d779cda189c758418f831e5a7a6baced11d4e182c72e418f8316063c90a4d459a8a39e26b9cd912fa60472011c023018535be94a95669ad719ec33a86e29acb3c8c70d4d559cde395412d8dea9aa7180c30382b7056a084a6a6ce591d0a0b7c7094d478c0618142a6840e9a8b383428e8e729a87397473f825b1bf135063688e7e9a7f1804303966e9a77049ca2244ff90fa2144293852d09fe0f743a2881d06721e3a69bd5a11a6b10d427b4d338cf219fc36f4d3181665e4c8cd4d2d81e234ae0b281ba9a5310d493f4d27a09e429c12d8f1a9a1f498490b97b69a0b3fac776825b1fe5336e1288b7099a3404c89685d3227132c684f904904b63c4a655c3791d11329e211933e9943010c023904d2356429264fcc910e89327637b86fb17f9326e7a5849922413216387939898fb44bc89284931ea131be39a859898d701dc03d859098d310e4a704c47aa221662612c7252669307e217843509593046b49919f2d2d301e21780630a9a00cc2054c0186fe492a5fec05500b2157a5fdc2bf066653ea5edcbdb15a12f7e2d984d309192f76281873514b52f6e595819317b654bc4a8952a97b7) (ReplayFast.packedGroup 6 0xcec59184ff163e184c9cb8b288c2702cc5838b210e4e2c9c3928b2f0c262cac18a8b2517fe236495c863d1b222b6a309c7250e4e13fc58f83150df628c219dc315164a0cec2b18b2086770c5459285bf09fe2c7c386833b1656490c47288e310fa1e1c3238b2d17921d04593864316521b243094647862a2c943928727165e2c845ff8b2686770c5459285bf09fe2c7c362833b165a1c943938765165e2c845938b2909fa2ffc470974086771b3c18a8b250b7e13fc0598b07123a2484386872d1652498447288e311d221f43c3878b0e821d1431f86490c8e0cec593872b165e2c84992917f1cce4b62396c315164a1cec27f8b1f0d8a14bc3098b270e5e1cb459783370d422c842c7913317ee16ac58e472f81662c1c3868a8711ad1cb627f8b1f0df61cb2309c315164a16fc37b872b165e2c84bd888d711ca4e0ca5844ff862a2c942e0870d0df21d8c27f8b29153e2cb43928727165e2c8459392b70c2616b45ff8b1d1656236c21f86c32e821a8c3c586872296177425c872e953f1d8c18a8b250b8202cc583870d2fe22394543c87d14ab0ccc3a244ff862a2c942e080b3160e2474490870d0eca2cb4bf888e511c623a443e87870f161d143a0833b0c7e191c593872b165e2c842d692d9256e511c2ee80f905ba13fa3b2c315164a1c943938b2f16422c9c930880f17fd1d8e18a8b250b821af43b18b2d0e4a1c9c5978b21164e376c5ff4763862a3244590473985be3e0a329d3f91651184e2d687f2862b02cc5838613165a1c943938b2f16422c9c2fd865316560c5458f8afd163a5a0c59184fd2426488c47143158c262cb43928b2f0ca62cac3938b27164202cc583870d0df64a9c58e972d07b2284418a93230c7a235c594885127f22c8c27e852b05b21ce2329cadb0c262cb432980b3160e1c945978b210e4e2c9c0f88379070a1d8c3b286e48ec713943b1972d0bca43a23b2c2b7040640da3b1c923123e5482329c613165a248c48f86fb0dee194c59185830aaa549421684ed2a3d194e3098b2d1246247c2e18b1f1582136c0e792ed25ea1b9a309cb210c262c9c3958b2f0ec62c8c0598b070e1a1bec37b9683163a5cb499188d711a24a8443e914915820afc199887524621d1457985610ab2051c194820521fe2ca42fe864329f62cac1b893e48c271d8c591873b01662c1c3048731066e194c59597d10c251d8e39d80b30df615943b28b270e621d8c2e1931d163d1d960598b070e1a1bec3958b2f254e2c74b96932311ae21f476347638e7602cc386860917921cc459586130d8a1b0c58f87651651194e3258adb1b224ae446488748c271a8436f872b164e0cdc56d869701662c1c0f886a10ee20dc459086f9053a5b1415a8d150c262c7411f92d11b710cde19b8725165a2c842da8c910e562c9c05986f7226e18fc3258b2916561b0c9608633061e23f4825860b222d0cde2da87630e4a2cb4590872b164e1bdc592858f066e18fc3258b2916564fe436193f30b6e091a1e7c69529cd0cde32985b716390a0e9f885ba82970a0c0a5965901ce030c33d95988297295414180e7153e052c5c680431c1a0f4c33a940d1c4e0cdc880414b94aa0a0ca0a8e0d07a619d419b8a9f0e0e1be430382830c02052cb37830b14aa0eac1d28e0b01ce1bfc34086f9262a455c1e7874d0b1d0f3e383868306ce38341e986ff0df21d3c6b28d03014233820a5ca9f14aa0a0c02180e70dfe19ec34087070c061be45b18a871c4e514c5ea81d5246e06040a583cf09592f5670683d30cea0cda54fca550506039c54f95cf02f21c1c30086070df22a1c0a08b632cde0eac1834a9f94aa0a0c54f8a87171b0eb45b1ce571bfa03bc73b4a9f8506039cae74a878086181c3028c34850737e40798283150e519c0fa8a9f1cea38840798e790a6e03a46fe86ff0e0a1c1c37c8b630242296a5b1c0f31c1a0f4c6a28b50953f2a1c141946703ea00643018a9f072e0eb470e8e451b26390429b8b62953f00641cb8a9f171a38cc18d8e6c971b0e5c1d28dca950f2a1c6fc42839bf203d41418ebc954b19ec33a86de85072a946fc80f301d237f47a88a55030210d414186ff0e0a157c2c84aa594aa0a0c6fc80e9154a3d447024aa5875a10d437f87050df21d342af948694ab006472742839bf203cc07480f5003238341e986810cea180c1418a55150e17ac0fa85e51c3a37ec71d8e411c8e392409d853d08b2364c2458d68950f03d475e4a559d7a1bfc38285eb1bf619367a8855e85071bfc38285591bf203cc07480191c1a19341418aa5171a295470e85e90c622a1c7164b8d9c1a180c7228e031cf217a409d86311d7e39a422c8d68954b38341e986810cea122c2f48e4e94ab171c07980e9003201b40378e0d0c02180c52a8dfb1c76390409d83bb0a6e364c1fc8d691b8620ac1ec885d0af1295670685e90c622a1c76542838c9a171c6fc80e901ea006470683d30cf61a0433a84871c8638a47008eb314aa3adc2568282950f116428c8d5e94ab1a043828a54850701bc0738283266638d2326c5c71bf203a407a801900de38341e986810cea07d42438e431c5238047598eb91d6e14d40e782831c6a048470a851d1b2d0a0e29a8e0d0c02046c6318bf907b22f5202ec17903a900660378e0d01e203ac7588b8d1be6377409d8df71bd23d446f883bb0c4e)))) (q (q (ReplayFast.packedGroup 6 0x2384c0c8aa894a30dc4b228811058624cc0c785fb0e3a22d427e8a65156a2a5439a82790d4629441ec8a1b14e302cc9c44a65b0322542515c99d137660644d8499d933a24cc0c78a65137628ac392876d0ede1aa44c883d9134316d44c886cf00fa012404189a109f2131488a4a659486231c1c5807f00fa020404188e322c604747444a43831e01140239262933b1ac41b8899d070636144dd499d86e21ac400e801f059e26746c28a2b937623844d4499d86e22674515895f14f626ea515c6b11b0a26424cec3710d6224cc0c783d914361c944ce8879145636144c4499d92661c742fd82c30716063c8cc87972c8a4edc27e818517ba2672515c93307b2457c4864a1b93762824b2297d322bd284602380490d4e188a4ffc6b10da927ce3508e9e92d71c8415f87970a2e0baa1a9c38b06ee0d4a3c8c8572566457a3bfc045008e3512287c04915624c4c55a43138e2e4c920c7ca2b12ae1c3c4868313031e028450b93cb13de459c1bc81f106660afc54b418f921a28ac03f807d0102020c0c78cab279636dc4ab418f92ae02840c7850da796247a0c7ca2b12ae1c3c18985fb25e2235c287877f116a13f446c92b91806243428680a10d3609a400f808113ce28044f9824b0d8e0e4415a8293042a063c8e289e90b620f645088c0f27f227b23bfc957065e0c4c51592f111ae214446c92b9121a17ec286869b0e1e1d5c02180490de60af4188877f2f0a47a450086bd13da368468394ef13d1143e4ab831314564bc446b887d121a17ec28680a10c121c3c3ab934f0e8a5af428788b5057a1e443bf873113fe2ee44f9479180fe02041a693cb01662ca45dc8a1a8a1f011402485110a1e3e3a286d16706f20ccc15f97188627243451589570e1e01fc02480810a1a235c43e8791069a0c4c53689fb06660de417387448627255c05087910a1a23448a488d710fa4a841898a2b12ae1c3c02380490c42187c37b86fb0dfa19cc34f8a4314ca279cbc4896a94cb143446b887d1456255c3878a55145624341bc808100fe1e441a6850d11ae255c387804905cf1ff419982bf29f60b9c28e8e86948729c44f78a750c6a0ccc15f9233040a1d141948561028e14d42ac8a648f23255c023804901664f2c31080a114491436515890d0d36255c387804700921e42189ca2b121a1a6c4ab870f008a011c2fe8a4311ce2394471888b10fa1e1c8b387590eb60dc41bb8b8d157222b43a18741065e0c144f783130a19290e515890d0d36255c38780470092290c3c8d1670eb21d6c1bb8b8d17f64f2c3c886a713592fee51589570e1e243434d875b17ef01fc03e8081010632aa5c6c9fb27962892521ca2b12ae48a41c3807d010201fc04186252372243446b8a430c862ae455486c7056a0284149824b14492ae62fe80470092190c30f86210d3e02cc53a8a0106f22fea521c8d710fa23644458a2b12ae48a43878743062e22b2515c95d148628ac53d89909487290c55c8d97141228ac528807f0086011c0408c89146a092c1a68bf7171a1b1c15a8d5523892e3655a967d171a2ac2644c34f191133568a48d689487238451580430092335452186a9087e16dc2454cd592ae376c6ef8cd5134627a266ac7110d2e01140218047060a335419786b10c96531ca7c825904b63bf266acd8f279633526efc9331bb637840f882d112ae01fc040834d1bbd378690689269bbf01fc0228047010616646488f69206a0b748154ddb92ae0dfc6dbc0a1123d29ee35485b70086012421f848a945725746ef895714f60f6403f8045008e01240408a2b014226349e5837f069a26241998f7920520b848564a2b94f60f640218049014236dc9e58d8f070628ac358864b1bc136de53d80a107b2238403f8043009202041a68ddb13ce0e441bf934b0dfa49645008db70d623786b6b8f0904ba43626edc04700920ccc6ed4ddf92ba377647089469bb707c48144a7b94f6028450b93cb13de028450b88e114da0dfc4cc938b2cfa1bf492c8a749b97096c4864dc380fe01f404080831d12011c024894707b241040f8890c9b6f27ec3258a009b2f02849e58a348eab1d548b997f09b273c043058f02904b20948af4d698b825fc26afc6bd26fd35161c192629a2b17ec94f4d038d1a1d7a670c3f323e533560508a2a9913028451a4c35944a238451a4bff8c4229b25fcc6930d3626a25fbca0906662ae25efc09501d2351c7c44bd58bf622643f192fe971b011c0248b638d4e187a54fc1f120851d8616087210b621a643b04a87808601245ef4a5787b2457a3b0c3750ec20d52518c68d245523863958c88902b205408e476580ae014c342867d05351d8e1dd8071106651941fa472f82025e2a355c1030d5509162158244815f0384017802d015a02bc804973708191cb60c582cd2d3d1aae21684a709e5184e01d804b2a8513fe07795e885fb506405982fc86774a5c0dd433799b62d4a18ac0a1170d035618a84ff163e0cec591916d066e295c27f8b1f08860cec59186fb1582456406a8b290c262cac0598b070dee1354b8a8af3057e1aaa323c8e510fa47dc59046138c262cb40598b070e1a1cb459486430c8e184c596872d1652190c3588315164a0cec59184ff163e1c348b685a9066e2cbc34693990eb2173ca84472d86762c8c27f8b1f0df62b0422180d522b1191e1998db68c27) (q (ReplayFast.packedGroup 6 0xe9c1d5902f1fd6059c1178c968107011c81c40498042243403f8045008e012404188e1031e545492c8e9720723e1486d870d04f207c44f783d90a3a27a4873920d0b3109e64fd8aab14da0b7c16c851d0a2e50da0c7c01d0042238400d837f031e27ecbf18c34831f007435f890d047e00841bf8043008e012434b8a7b031e245c0f88bd51de2113c821418f803a08fc35f89e9141a4bfc1c694510fc500866c7801d121a08fc35f801b1256465451a401f85b61ce200ec00b1221006e00e818f003609e400f829f0041007e13c801f003a063c0058baf138509e60058911003e00740c7801b0d620e3cb39898d01420b9c4db418f8e1a1c6438b8a1114d9008600e801b0d1a1ac4021804924620e3c4739801112a16a4b5b86d6803f002c495890d004226fc1bc801e80430074495890d008e01240c78b630041063e4958bf71219008600d8021153a50a2010c9ef11ba29b200fc00b0042272c4f7871b003d0086005807f00fa020404187191c5e007e00d8a9d106d007600e838f04f1007600d86b1001627144e587190b6259d4376892b003e0e1c00d800b138a272c6d888d9112a00844e886ed0d1a1ac403f801d12ce073c4768155031d23b6367800b00fa020c39a85830bea12e427986d327f227643a5863d0e4e275200fc00b137e006c4e289cb1b62235c43e8719003e011c024808113ba28744ea821106662224b5e89d9139a1cdc31a86730c3d1bb600d800b0dda27144e589c311a736c44688791a292231a376c01b0dda285c4d6871913ed1bb61c68279924e24cc00d86b10e3216c4b3a4073871a24ea010c01b0042011c02488e30f0e4fdc51e932506261c345ff40218b8e006c3ab800b248648c44e692330b825e544e3401b920a09e400589cb121a006c13c89ef153a459a00dc00b003624ac010893f130900863c8801b12561a6435f80211352289411f83770dd9008600d892b11da1c5c469891e803701cc00e801b004236ea3c8c2790f2226624a3c6c32e81241613c8a7491db002c495890506e223b45fc898510fe24ee1218abc920b01140238305068624123c8c27912761e42376c38d0dd924fe4ea89c30e2e2eba49dc0b30016272c51e8a1114da1c5c49588d3142d1e4613c800b13de459c46891492462272a193c69f0f2109e613c895085cf0114023837124c64a3a13cc00b064e09e44ee80a11386002c4ee871900fe0124040898512560d344df916706f20ccc46b82e7279124ae022804701660df48c04791808e012430f42798102002c00f82110e321d5c024931325ca27544ec869304f219e435189c5130a16c41ec8baf24561e444e18387271e26fa193d23111c61e1c6d883270eae09e43518926864f24ac91888e30f0e36c4474878b0086012449d89e9140610fc351835b1b42121c4e98cdb192227b425c85a9064d24ee6d88719008a011c05989050d362ebc9ef9429296216a41b88cdb25d24604506492ba46224ac91888e30f0e36c48b3893b0eae09e249dc6a3132124ae471878722ce26dc47187871b62239443e871900920ccc3a28c9106b6249a482c0b3008a011c4db80a111da46044c648ed86fa2632287c2bf1a2914369198257901e144a005c50f04ae24cc024800b0b6216b4290893f124e5a0c543893b1256170c88e418f832606c2005c9330a1a1ac4287868d0e32144c46c88950016251c4868927031e12e425e892b2e2a24120c7c8ed031e002c2e3850f12661c64286851311ae1ff446c88950d1a1ac412b807f00fa01140218039008e012404080830dae326414e822d054e328465885e50bd21d4c740832f068605947448cab038a0afc172842304b63c2a4a3c043008e01242d9848d209a3c6425c8dcb0dad002e005843f0a1e24cc38c850d0a2623448a488c7127e247c48292430aba24ea005c50f0eae16ec4a3807d0106143436784f90a1e24cc38c851311a2452446c88950d1a1ac412b818f04d2010c01c804700920b449e58343133a444482390c31e1e1b5c64c816704b603cc211800a933b231c51084c51419251e2878757126616ec0c780470092249c6e187270c41143628787571266063c024850d128e254498982790d4616ec4938dc30a1e24cc2d885ad1481251e286818f0a1e24cc03f807d0092020404189512626330c4938947121a3a241ec85b10f211436023818f068601141828371279624cc28787190a1a0cac4c6450d9266143c38c8baf0a19095e499850f0e32095c5d7890c84af24344ce818f0092095c4d081f1128e4c4c4a849a18a1a208603f807d0102020c744425784ae26721ded53b0709095e28786b10d3624cc38c818f0e760114021803900923b847c78e1904be096c12b8f85106e3dd446c83a70756222c44a88971efe3d844ff83bd089e089c0b580f10c16108c6e88827103a20843c793bf0cb1267602280471ed5143e4ae88e1128e143c0c7872506fe1db4354839123064964499892707b226744d089b0933b4f2c1bf818f0e4a1db4354892700fe01f404080831d1224cc1ec804700922a7a287c91f031e2674515850f137654544d8450f9266143c38e85fb148601140238241149228241b981f103ba286c28b8f629493290c499818f008e0124392876d24b21aa45008a4906e607c41ec90328a1f063c28788e10e4a49645544a2b933a063c5158a510a1e) (ReplayFast.packedGroup 6 0x249449880290ac214a427d92a680531a4c5fd85b310f2221401484e10bee073c48140298c1200a447788ad2c464a9a477c94b11de0f0c47d402989ca17dc0e98a4100520fa41ad494f857e0ba2456c34b069228ac27385f68dab1a4c5fd886d11ae252c36a8bab115a291c9f2896c915b1a4c5fd886d115221e401f80410c7a32644ff8d8909720a742d488ac8dab1a4c5fd887912961b5431e8cc322925a0c545894f2e12484c52c494f99865a0c2d988cd129e29642698a8d294a12324a7c5b3091e257236accc30d262fec43688a910f200fc0208d89180616a44a783710d5e1b4c36a84b9053a22b64429149245222b41c3820507660ebc14885ed03a60d240298a28928b255439285b526ca32cc4f98e9f0ede1a241b8837f128a00fc01e8987134e262c38f82c12fce303a4a2c03d129e247448a89450c7a0b044f44611807e010431e86109823131422e4c0f807e010438f86148de721443fe97230de60baa601c69325e24acc5fd4bff80760104b744bfb807e010438b86148a2b1c644c641198232145409b400b801634a25fcc00b1a7529860058a609763002c5d84bf780165a925eec00b1821233e00588ce97ab002c8ae46e780161b9a5c6c00b237d2d8e0058c26957b002c63c4ab9801650d255ac00b230d2ac6005919e9557002cb4a4aa980165fe254fc00b2e092a5e00596ba952b002c8b74a87801654aa273c00b09cd29ee005921c94eb002ca944a6d80164a8a532c00b2519294600596289493002cb194a43801649f2520c00b2a3d277e00589de947b002c90d45078016141a51ac00b265928ae00593509453002c9564a2580164a4a44fc00b113d2886005927a943b002c8a24a1b801644fa50bc00b239100de00580368123002c0484a1181660e7c1d1966d141b28a48bb4a038412280a504c4170ec5230677f825b207121d643a89bf11811ca62c187352ea2541c0d481a30e5222da501c6b9242e2102500c00b086a49ba4fdc7351d35268602889a084eb109413a493f927e51a21a9c69b06a50f5e07883d693ef014471149ef858a34c24f6c6952e91133612884cc93d31a5c745424f8162093a499c05112651fe6b3587f891bb12f446e44ff809613fa4f3c1731a9927762d68c4a8c571c3c3154389871235c24dbc5bf136d26a60ae89a893b3045475249178206245a4eac4171d89063e217818e8e5f09fc39743e18a0a0f824e9c0e91f11274605993ac939b02cc9d2430781660c1a186c0b306190c2605983088e6302cc39849cb833a54ca4e3c6f90df61bdc178417b82f605f43a949c58166360a3f0c71d0fc1270e38d9664937f1c54a7249bb8e22531a17fc04105fd1f7e11187de936f16b49c949b18d1e5c5a4d6d5910ba65ca24d4c1130269268607c8e9c933b114c482499982ba044c29e89272aa909d62e7827484b309648d88b27160e07c481f82030472264611b83ae84b3435c8d8953d040240fcb4e82592126590c8c7498d953a4c8a4c4c6730cee12c24c2c16d02d61d124b3c05900aa140cb1d495da54e549cb41937124ea10b4217848d295a17ba4abc4d3265e12bcb2a8c7292a34fdc4079242849f002c127962a927f002c36391bb0e66563c80280b324cd0f360be955f079a1cd42c843cd82fa51fa185c0b30615038e94d81f281071a8c4a392e50c064b7ca79808321f20f3436d40df801646ba056c4a301c6037c27b84f1015a1b1cb16493b8a7a56f2499c41d0dd924ae01d8e8c8013059c078800923a9249e3d58831019e00441fa43df8776105c1ef491f807603a43c14917894e037a3fcc17d086616642c887490e8e577c17887f90a0a57ca31dc44b07720f92204c0f101f23c4a06cc00b0d9a1cdc204863b18ba0364107922d0a0e053c2af49118e1e1c6c922490daa4e5032482c0f12b81240620f8427221923b601e803b1db50bf60be82fc91c31acc41f84bd26e9237621c86b3093521fe348823f053e0982410c00b0e061c245fe83e1006d1dfe1c58bc48e7306a49ab46ed807e501a296c1630291149626284bd1a5d145e3998b28881f14b4375852485cf002c173432780164942173d27d0e990b6636596cb2b1e5b0213cc69f2c9d09d60b4853503e64abc455418f8a9a018c019840e81071a8c36184e30db90206a0a96d3076501fe3818a7080fb02cc3a640498d0a121a023c71b0a25011608e81f123322312021d08b1df2097c8124039848609d2010c71f27d9007e00f90b105c23df200ec6a12661006e34b8bd48017243400e801b0042002c02180391bba07c4024807e8087280414f89888017008448b807d0036002c04082bb007201140238043204a3dd416f82e1210e422c1cd837f10fe424a021c01b0072377403e800b01020aec02392dc804324ac6db80390efe255a00dc01b12ba0084486801d003601140218d8f0092020c12d8eff1dc20dfc0c781f105be30d477d838d07363c120c7c01d0d7e36144f34083921a00840248d8f122e01fe023903906fe0074bf1891e8093010c0239310804300840248371007254546c7807f0102063c1a68082831f011402382db05ba3daa041c045008e40bc1708f7e809300e46c788208073006c4ae40218036012401083271561008600d804900422824480801d121a08fc02280430072011c0f892ff0fce21b48af8d910846020c8128f6b1de2))) (q (ReplayFast.packedGroup 6 0x23a43c589b493031c6c1ba832a92fb1c84bce41d3858e07f20e8c1d103a6162c2f586e683a7074c52084eb2a4525ee1f089df15623aec4b9c1e90d0d0d5e121838d06ad25be2238a6092db587446349558c7a36424a7c1fd067e32ea0c5c2cd03160da24a5c713193d1d0e388886d10fa183c3a181ed065e0c1a410c39123050b2e38182cb059a15fc41042ab85565bf4a60494586fe268a49cc6a91dfe596487049258b564c0a485d2890a7a18b2481c68f098a30ba12bc257248523fea1f8d190e4236aa47dc6b70d6233621e5c3cb07d123e604b818691ef044c75248f388ea0f92478c03b01e61e52477c5d702da154a46ec1630afa4abc29647558b821d52456c0f90e8a1d044c29284910b2c9c1bb8b7a90ff046c0c448778c021c9c385484f86fa27ba3f8ca432df51fae0be95c48fcf046c29a81488fc703a4b9489d28efb0e34a0546f3875e08dc18346d58e661a56393874c8cdf10b4253962e8cd30acc06f92688c2b545435086148ccf0e0c58b465d95da2c6408e8b2c8c2b1ccc96f83a724d1164e35b877c8aff09141f597670aa9151e47e895689435cd43d3446382660cbc184445f8d8a1a8436e445d89be3d32175c1cb038e0242014c29f2d990006000857f06e200fc01e82eb06fa11745508a071372117c15f8029155e303c38f97e6805326e42508ab3140e0afc4dc803f007a118c4f083910a8e00a4472454791fe490c5498aa91301118e231887e894300ec01f869f092e278411f826708c7506c3f1445f86e21a2432e86910d3a2acc5278bd7092e29fc52e89e10e4212842e0838f12ed117622e869b121511763af88d7122a24c438d84a085d7117c22e40298ffa00a4175445f8afe0dc44ad890b0082383401f845f047a19a4120823f143e27042c98d890b82288c50786a7261d117e34d803b007e117a22ec57f06e200ec01f845d149e263c505869b0c29117601d803f0082151c4ad86991b121d7c46c88390fd211745ff8463097219bc13389a7132a1a7c91a45478cce00ec01f8aa114662acc4dc82410d1e151c3f582668ccf00ec01f80410d321d7c46c88390fd2118c3378267133e151c4d746158482117e22f875e8aff0dc41c1837f2a2224c448e803b007e245439084a10fce2494485869d0482099a2a3c03b008230422a2d051208a189c80e4539821213ca295cee31e2a14dc78644a1807e00f4379445f8fda099a18ec71d29810ba601d804108721a3c25e845e8387496c90b92128003252c4a2800112b5019e0e793530a8a17d2014c72114fd00064aa894b0052000403389290a560a142fe82e90386073c9ce84a085d32a2c5ed8a73058625f438c84fd0f2e073c426939d063a291a0e1c97312de0ba40e1896c894314ac250853905d223c417c8a0b118e0b0cbe1453991e614e22a2c4d701bd14e617c8a15118e238c8b189b3132d12860e788f7273a0be45318a3f14321c642d8838b1461070e35385b3243e5a0c46684d30b662f42033ca5311f217f4020803d00ce15842c18a6b150a1c6427e852912f6213417c87970586288a033c97b14d61c6447c81cf05f217c42fa8a230b52136c1c58a31154d00064aa802912960104706803d091e000447c80670b862a144bd85830e6a4f6c25097510e520be48ef814d23a2288c1c58f8680cf070c35b854511ca29ac38c80670a71151647c877d071625ec17c8a228a7300fc01e87fd0ea60cbc1a1894f13f1070e1f783f3150a01ae2c184a080cf010401e85610b062a1427e91f3109e14a2000c94b12aa14e41f986b72426239c445862911ca216441f85c31a1e14ac3938029007600f4308800100ce23740348a3b11e61a9c1f1941f22fa3c347c8847502f64484368909d146a2722034c85909fa151cba940678b8e0194033806b00d2196c4ed882f10ee1f444318545064625f40e181cf072a4002000c95512960fcc35b921311ce222c314848f00520004032806b00d200ec36793130d3e125c32d88cd111a3c343d28e6b019a3d222a3c3210a8d1516033806b0a8e151427e857e8c230e3c5014539927214ae2c187352601138636987590972332a17cc393150d0ba638c831d10a20be2014c94b128a00a434a82e9156e1c5c5fd888110a6138418e8a7889c31a544a28ab717f62204429883b10f2221438b85c70076010453c85b108c611745ff86670a55128639a950685d300a44a582e909c21a545fd88811076214c43c88850e2e171c01d80410942118c22e8bff0cce24c4295c06500ce01ac0348d8d0afa218c4248005099e18f431444a18b5216c453185830e6a47bca8384a10bd9138638b869517f622044298931063b010401e85b10a550ba64a282e90e3a29fa174c695007e010430a888110a60c741748a7e863b1a54020803f0c2a220c4008753007e00f41978343129e281a174c041007a15842c1852909fa2a4a014c94b128a25540148a4f09c2330c559863d0d16184443c888511460fbc90c88831002452495c86b70bfa0c743be82e9140e4f6c54983f32e122972174c3ef007e00f438f82bf0f320ba429c832f1526160c3f8431d807e00f418e838b062e28cc9e58a070e3e0ba2270c9e12d062a4c4c09757039e28cc9ce84e1071a210452e44e191ca2144020803d254e29fc37d84fb0e021c749fd85288053010401e86930e2e2fec44088530daa) (q (ReplayFast.packedGroup 6 0xdac1d98081039e26441c383b3039e19e41b583af0ce619dc6588525100e072c02980df183e581c2d345258a4a4ff46a545258a4a34842608d1c93230e1c61e8c450a2e310418180db098a464c61f498f87162b024c3cfd91fc61b447f3485baa6e13e2412c08913ce169a403c4b3096e54dcbf547db81b60c0a0f1c3872362078c10183491321078e8d8838706860ebc1d8823703fa00c40f19499061119068038eed2b763ca231acf4b13a63c4a311c5d30ba244a230ac5d31f9d15fe33c86731ba9145e1c78c1888bb0e2c1c78ca287db085c50b873313fa18ca1e1c1f1118a255428b4325871630f41bf838f171e597460d40138026238c1929163023a2b72192c2bf0026239c445800107da314c61e837f23622b9c19287030e664e2c62883c318350c96392837f0eda19cc8d8800118a62b9c47292a111ce222c934832f064a081431a8c510c7a0f0c885839118350fb61f682d108ba2ca41bf825907262f6222ec01308ba239c8f392b905a2255458e837f23625cbc12c8391195d11760008b3a87db004c47292a100021c9439984df08ba34941bf83ec89bf1ccc39286a51fb91176399801311ce0b44392845d1a460dfc358876d04b219cc1c88caf053e08fc3ed445d8e66004c47292a122921c949a4837107db1db49348673065e32b431a438983c6188a00ec7331c99004e00092051675000639286152a2a1a846c78371130e263c2bf89970026007400083ed08be31444c98c4f08ba164c2e085bf18920e24626445d8c2a00044cb951506e2261c4c7857f00261c943508d8f003a0fb422f88e322c64584c0c8c1a87db0dc46158cf519e259148b289eb0b2617042df8ceb19de0e2626f91908003263c1c48001130e54546c78615162a0dc491488e322c659121c4c001131e54541b88d8f0c2a30dc1f6832f0712606460b43ed80261d4a000c0132a2a00041cd87528003004c3a9857f08ba0f64a8a8371130e263c009845f0afe18246c78349040654541d383a913e6004c4c3873b0c2a16a400086cf133e0fb402790f71ffa43cc846903b045210a40b68d9889bf4aec1d392d301bd1176a8a8371130e263c2bf801308be1c7c160801d0d4218543928c6118ca11742c988e322c60d540c284df10b61bc226fcc570872261c30a8c65003a1c94350801318c211742c988e70afe263c4de9819183911764cd85c10b7e315c62f8b910d8a4aec221873508ba037c3a7445f858235cc08e881310221d4c95c87fd065e209212dd06b06363f0a0f7c9f10b8216fc5f140138d4227cc4cb845f03de0ae412d86dd0d5a15fc3048d8f056e080c30a84972a2a5b4c1ce83ab053a261c0099767283217ec4c7903f13b619044e08d9300122c544038af0855b08bcacf425b8bca35720f7c6152a2a1a846c789f3130e15fc4cb801324d21cd437285e5234a2722009c6092ece506439d85a900021b3c1a483a907360e9c10184970dca4eccb2c85e51392039c08189a7055a19044e081ef04b6182c84680131e01096e781909104b6137a4e0cfff0c163ff2320cf8b0c163e1a0f7c1f103de013c0b284df0c1642346cc864115d1137e84896371e850ab6027903d1fd23d94810903b1e5a108c116816504de0ab222fc6a12a2a1b1494186a12a2a265c36297a113e615fc30497671b1e50644c3873b0c2a16a400084970dbe46dc15b83ab073a080c22f84df13b640f480c902720763bbc211822f009e05ac64b44df9fea3fa416f8f5e88bf1b1435086df056e117c26f92bb138249a439a95150d8a1a8436f839d0c2a125c8db92c3132e4aec2bf898713c2363c58649e18c120f64bb38591216a41a40bb831b1f8127064cb857f0bf6263ca8a83711b1e30ac4f58241012216246768cef0e3a26be27e81dc932f16dc4f9497b806600d4167466d835e19b40704815811e022c2c8457f8afe270413c457f8c2a261c4c78ae70afe363c6d3881519fd15fe573898f130e27cc6c786a10c2a1c945ba8b13129217f4160811d0e42204493688b511d613ec27e85930b6a4c845b08b6b0e6a15fc2e08acd168e45a422186c512f5263e35084970e4a263ca8a837f0c2a2ca44c38d8f26420fb48be89c1135e265c4f089ef073627a40f88209183127bea8a837f0c2a2ca439286a1092e263c1f6917d138226bc4f08d8f132e4c844f985b5130e49a43a98735283246944e4839d13b627a681d83d91639276e4ed860b259127861048ca493b73e2c16f90bc93931b9436f86c51ab92706350872507da45f44f985b51b1e4bbc101808f010e022c1a48a410b2226e639a9268935f1a84392898f07da45f49908497130e1ceca8a861513e616a4000837f0d9e267cb6983a707560e748db905b20323fbc8398ef320d208bc078816b0c16108c513942a933f0fb4392932113e616d43508497130e1ceca8a86150b5200046c786cf0dca1b7c362899f09e2021c04280e70206043410b8145134e0e6c93495e10ea5269e80c8fef20e641a47b78f330452182c2118165009650aa4cfc08d011e10d40a282170ea60e6c83690690a3a3dba1f6c725264227cc2da8d8f0d4254544cf92032ece0fb43a98431074e1b924cfc99f074e451c3a980352de9267e37286df08621b141f284f1006a021c0fd4997841232324cac28909461a1a4c7d51513170dfc590498787160e3cc0c8af2930b) (ReplayFast.packedGroup 6 0xc7422582590e6a02041c1837f06e2000439289b90736113c1c4868996a6112c8ba86890fca0e2c95e87908fcb257c573468998ce34046d4838b0d111e46a71879111491c7e12c898b0101113e352844e864b0964563431d84b202041bf837100020c74a8883251a3e257c6b146298b06073c314461b81fe04041da431d84b202041c1951119d9097e1b8895e84b3097c040838300022c5c040838304b2097c1bf837112be2c1a12fc08106e2097c18e895f04b10e26040838304060d24934425f81020dc412f951100020c7412c872507120b04120873516762ddc0f893491b7246644408359107606145cf915916950c76a8882590e6a02041c1837f06e21c9458e861b063a2c9a30dc7350e4a07c41ec8db91c1a220ca5a8801057a186c010425f81020dfc12f8b250e6a0204392871e84bf1cd4040872504be1c7e2c1874f075218a62da85f084bf02041c18b1104b2544439a808107060dfc1b887250a0618a4352825e8c532cdc160873516d60f6410e861b865e49a2227c5030e6a1c9412fc61b04be21da18ec6010d4a186c18e42598e4a3cac0408ae506fe2b6c0008aeb07122b9c12c87350e4a4c848ba83250b560f642628e0d06e21ac488d9195222a1da411e8d59261e13ba1c4c73501020e0c1bf87250c021a9430d932106390c961928012863b52d412fc97b2d8e0f941c4425981020e0c39282591e5630ca12cc25915ce02041c1837f1852000461c83710d62097c60b82432329097e0008081070630e435287350c36171c39282d9264230ac2628b8b072a097cb8a8c2d225d097e27784f9291a1b34c0b425981020e0c000872504b24c8461542598c121cd42259175187213141ec844b0b8e445427793f9186e18f418e887b1205020612f808115b246c40408ae70bf61c943b7862904be1db433a85a926361c7c12c8ae107b2113c57184fd145a5394426444f8e6a52d48ba81431f1e436c16e82e1218207fc821425981021c943b785b515c90206392876f0b6a0204000885b04b2113c3f28b251ae601143998a668fcb216c22780810e4a4c6c0098259000207c43448b2b164236e443c8881229220ec9219229173e2c8c59493f9163d1a260f8811d102649b495c88eb1b7248145ac444f8e4a097c98d8b0904b2216c2fd87250ede16d412f80810eda1a242d491b12636113c5868b0716221c741ec8241098a1f9445f9149098a1ac492188a124522c3c58593f916291f9686d976b21c1113e12f8001162d0966000825904c70d3c5ed425984c60a7c1a7825f010209641c8952c84c70d3c392825f01024c6c131801304b20e4c5da42cb8e6649a2131c34f00022f6c392876d04be216c000868901020b2c4a781f1069e17ec35884c504b21b5c1c888a9114e54b443687e5047e457c8a7844f04c5253e4a78b168597216c392876f0b6a097c3b686770cea46c498d8001162217ec2d4871f03e22d4c5b783d91b720afc43c88810f2e20ec27e89b116be2d1439a94b524760b2a42dc85b2362020412f834f04b20e4c566494f898a1ac449cc6d7240e481242dd1b100022ddc392825f010246c498d876d0d62216c589801323622c9c34491b106e609048a990e11272113cbb590da90b71c943b785b504be46c498d885b19e61314686485b8e4a1dbc2da808123624c6c00984c516d519a62628668900f080c1a487528cd313d4610404585820dcc022462984be0204392931b0c17004c615457f835606741d9454589ba135c048445f86e6117a292d491225d0b3626284bb16950ace5b78b37097a2d1212fc3430e4a1db433a91b10ede0acc184825f0ea50ace381926884bf097cabc82fd02fa00c439a81fd129e023c2f3859084bf0d0ca66830505fa4f5a10ec02125aa457a040c7250ede16d404041eb95ce0dcc58941e384be182c5734081871607ac1c387250eda19e433b83ed0afe02041b387030e120b34334953d0e964be4a9c8036810307ac1c383ed05660ac4392876d0afe078c98d808123620004403834b01be087450084310e961ccc594852520a229f45954525a362151478585251e3915168d88adb04be436c87885258c162c9a10ec1e3070e1c9498d8081043a3c4c82490e104be2b6a10ec1eb070e0fb415987250eda15fc40380df082a0eb41a582b103c64c6c04086730cea46c400085250c521d1cbb38bb10c662624594827f01b641dc2a28157043a182c6a48d23098a354210ed0171e3a42047eb821d2b3d18a600087250eda07ac14e868923621d2c3998b290d6e2c9c42d83ef165618f4b8f862890b71c943b686730cee12b2403c1eb070e0fb415887250eda15fc98d867700020ec493487530e02289421a9237085e492441285251f9e0c6486243ed871e2bca1e8c089011e0aea0f5c1e30e4a1db433983870cf219dc98d876f00020ebc1d983490696201ca9b85e910b60754277807b086a10b421887db0e96581c1e883ed0e0607ac55885a6900f0e2c1c383b303c61c9498d80810eda19cc33b8001131e264c0e7819d100e064c4c885251961264e392876f0b6a1c943b6838700024c6c33983b3075e0d2c4c9953d0cea055c1a4867703aa03fc1818211100e266c1c79530933741fc1918fd493270e1c92581d501fe0c0cab5498f87160e1c0f1872526361db433c800106d6264c4c749978a6a23724c9c679070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4591807f165a1a2459587030ad616fc92188e510b221f4444874516520c649de937c81630b141c580b5165e02c45928791164102c61c582c500fe2cb405a8b2f0e1e1a24595868d0de21ac44918387058e0b243848703039e03640588b290c86222439288a911ae1382058c6cb26fa2a5c06b80b1036503661c3829d0c8e2ca406c937c8c8f222445496de81b3073c54b84010fb2053451a40b5858a0e2c3448b2b00fe2cb437886b10dfa0e0c05a8b250b722c841038bbb163a0a74b6b8b26816b0b141c5868916561bc43588923058e0b2438487070e06205c91988e70c8e20fc3258643164e2ca435286cb26fa036454b83ef163e035c12695932c72130405a843709351c962b089230e1e1d0446187870e4a144a40bc9230b822c7c5ea91688f230b141c586891656248c37882c70b5a1c6412b850d1646170453d8bd5163d1a26162838b0e061bf4344938916591a261c582c5058e1bc46c78b2f071e2bcc3c88b250d122c8c387892305921c2453d8aab17aa16a4402cb1f15b635a440793de8d131a24387856b0b7e247449088710bbe177425c80f92e2a2c7c6b484bf11ca20a49e447ef886213e23f2c34307611e4667d82ed27c908762c5821c8e4b16a455546f187160b1456046898b5a2c82334c5830be9199e0838aa28c5326146b4445b8d1e20e4449845a89bf46648a482c3071653f2227c6b107850f2e34d8af4878709041bb91948017014c005438988661d1c3a481ff07961c2a192c3bb1036208ca4183f685ab114420f80f50996211c4228823252a472cad142cb883256ba12fc1e103f5096608d84251cde324446e41dd845e00f40b3947a816302ac058829682a711d4b2c4143821210c4ae34081824e054a00ec11323e9004e0c0859080030004227801d00260964040837f06e2050c0ee82d505960004040837f04b2004c00e844f0286077416084fd04be2b9457392431a2a239212fc44f01020dfc12c8013003a00040a1825f03b90b2e009808106fe096400e844f0002050c0ee837105960b564af8ae28597004c36a800101020dfc12c801d089e050c0ee82c10e420dc427e82cb279e257c57442cb90222394921964515c9077656d8b23164a13f492188e711c64ae426f8b270daa2ca42fe922282870004227801d04b202041bf837103ba2b6c5918143165217f415f84fd0e4a1c843cb887907864ce4593414381020dfc0ee82591646113c27e872526de2c7456d80010e42007400983830c061ccc36a874f02860e2459397670bf607c426f83d91ece40a416a887883bb1c949b7844f00021c8400e801304b20b040ee8ae315ba0c941658ae8864b13f42fe879710f216d49b2881715cd07762da936504820074348800105821c949b7844f04b202041b886b103ba2d8459a85fb03e236e443c919911320d6421c81852e362d0a0eec44f09fa4d9412080010e42004c12c808107060dfc1b881dd0bf60b2c3144001800202041bf83830649164e2b192430b7e13d2284c563248616fc97d44df92aa0b2c594444f803a0204570837f04be2c8210ec58d146a33da00ec08106fe0004595808106fe0e0c00093b9002609641b88725003a340461c8d0b07160904b2284fd102249b4475821d1a361b549fa8d1707d717ec0ee421d89fa4f3c2c9871d0b7e1fbc2da8d10803b000412c8b65000202041b8825900260dfc1c193b9003a13f4390838b0de2221c471884105962df42fe81dd047a09041218b9918b6308c221839513c500763928d9b18ce0904b22838b102649b48cc8a13111623ac6bd801d1b5e1ccc36a93491b5100761c58d9b0c4a1adc2c985bf12162fcc6d18209263a330422185092341004e12c808107060dc400083eb0ed208742278013003a199a009c21d000202041b8825907d6113c6cd8c672c8a0e2c93688eb0b6a004c6d18b7d0b7e164a00ec72115d62d9412084fd03ba17ec2fe8b77003a2df2227c21d010209641b884df0d12113c57182c10e420e2cbce444f8d12137c10e83eb0b52020412c83830e4a30c41c585b5264230cc22785630b7e19a238fc71d0e422c4a26fc21d0716137c344c21d04be020226fc25907d602041cd8c5f0b6a3184101c5bf2211004e1a48081070609641f58769003a080c399821d07360dc400087250b6a4c843448012803b1c9400e421d81020dfc10e8b20803b00749cd917d0d924dc210ec08107d616a412c838306fe00043c8821d19c633a438f886f0b6a339426285630b7e177210ec7210f22112c10e83eb04b202041bf800116462c9c59584fd057e137c59493cf11ca490c2da8b248f2302041bf8790843b02041b8837f07060cbc10e87918e4a4c8458e421d87b2087238fd149248616d4672421d960e2b6c15f821c87d702041c1837f06e21c949b2879109f61c041f5871f07162c1c56d8b270e4207c415f85fb0f2e23121f5c08107064d94392876b0d521e441f58701073609641bf8371100a1f945938b1316c20b0c4be47e5996e1f9458e4805961a2b84590804516a918a65938b130e4218a23f2cb09008a2b7228bc38b0a2d1e46392876b0cee167a38fc08106fe0e2c590462995ce2dd45b082410bfa26ba009c0810706004c676461587162c72305c6151f45113e04083830c150c961b88667160e257c56c4259864a18a412c431d858620149db42598e3e) (q (ReplayFast.packedGroup 6 0x52ec36b4c218d161a445734c1d83162ea40a04c1b805a030a60cd39f06d5305ea459498980710d46014c1186860eda5f4c0d917d1303e524838481b3036464d8c7c981b26f47a591211f9e44bc84f80ed0c8d265607780fb1e7924864908ae69177265445d4be997da2fac6428be8981703cc07a909e937303cc4dc4c03820613ca165c4910595263e0008384923b24744c74a0388664e34bb396f50e4e280a320d00d0c8240525ffc5e509dd2fee36784ef17312fce0b2815f1eb52f8e211841d221d2f660b2816b1efd25ce4b9870a930b097c34344b1930a29a454995b315e1091612294d309612f4680b86892019247e70681c5123e105c7544bb581d603c476c4b999732138459989dd166d2eaeb2183b497330acc8964b9195a602845604b8f8da244525c5c48d0d524d94244843d07d107960f28210966b1b447a94ab7956e42a248ec0f712392cc60218aba95eb057c0b58fb695e33f5c7d786d11f9d2ade82c86272139264e368910a930b264c4c24ab3a1060c648474aaf9f923eac18b8fb69557046c04e8a7903752a9e11c937a95473be478e86d11e252a861598a9f946e44c2549cf751f361b447c94a8f81660bdc3a64a8b84564f0a542d12d214a1b4489d4a7fa14a3dd42909098843308648544a7d886a13e253cd257031129ce00085ba93d73c4c4f58f4a94d704041734a69a3823fca238d39f08e1299e0a091d10056030c2454049852e0c0c0244a638cea1a04241448b8cea1a0424541d383a60c22378d53d03161bc20e9c1d3060929763418a6894b329241844a5388660f22523c08f148d2946163830a949f02240428594948f022c2ca49f18832109c84d4215806a08524f0c9e113e2407c1149084947f060c1a6480d95822afc1ba8ad488ff11fc4c8868d101a1d7a51dcb1116e60dd459247f38e361fca51bc6cf146d0ace36782b3059a13045984a37aa9a2a3a519c42f082128b6ad881b48aeb1a2c38893610ae928ae0b293c2944f05940b58f7a944705dcad84a1f8f3e57d239ec68d0d221cf223fcdd908fe375a50cd449046e4dec3854a15807a010401d8ede93c707eca3689e2933f267c50a49e193e227824cfc0f7133d28564cf80fb01e63baa507c03d007e00ec76e43c5878a30343218c0a84b7283c12d90b6941f283c7d883171f49283e18c832320b9282e18c832320bd281e18c83231fd90f1632583c49407181496d49fd81f201340af95e92bad268629e811b1d85240607c81bd0fa21f4c3c989a11201247e02080f9123d264e07b899293f30c5c7ce4985930a264a4f9c1152ae5261607d898493e308b4112822b043e40b24f7c1fb006a077ca3949eb812a475406687cf053e3ab2068c09500761e4c068879f053e02ea4f4c9e9212e105c84d49e98846107484a49e1843e27824f1c6070e15087e10d9541043d2786113822f2045247e20f81c481a3247c3d280d093b7015c11980908c4756e4a188ee48a4b188c29246898d9e1a244c8c99116e126767ec8ef9133a42624e4c05701212706929833c937b26f4898841d224126f62138419224d26e607480f51e7126be79e936d1df11ed63d787b50f4a1e84adc84bd2be9269e79e958b2139267e4cf80f101f23bd24cfcee901ea3fc24c7c98f1e4a03a4774499b9336267c07a80ef1da5267e77580e91e4d266e07880f901d63b5a0fbc1f70615266602980fd0121264ea19942f1e71264632197b48d131a2432584d8931f03c40758ed49317176484f4989849a4c2c14a498581da3c9a4bec059085602424bdc11b2aa1253e89885d92275231602b88c49243192c31e8c86923b03b40798ed29217351cadc490382ea56c2462ca49006e077c18648c39b5a033a460c0511d2522fe04e81889133042427c4893892e0ad4181488788965702441c04d007a1e0c440c7b90b2214bc4554597885e15340bb859690f70604ae246f3867e1bca436c6750d02121a42dc4932b1652844ea42f381ea1e0c3c987a50f3e56e425d80bc844302cc179870a843f087c110822f0456415a10fd063043e421a066c1bb253a033218ac315165d21160bb8bb0905308bcba5481797624df23ecc53728b612d41fd479184fe1c9611982108de34f3401b4689970613142608d5a8c8f12644cc45b9883212444cc44e189c216e478c84511e1516e622984552235138688a8f1308b244b2202cf3d0926427206ccc7d092a12447a440d7844e08ac8124043808602d698888c081630b140588b2f016a363c59540b5858a02d459280d7165a02c459794d917762c745939765164102d616280b51656035c59680b1165e01fc37e936f163a2eec5938a371641035e16280b100022cba05ac2c50162363c59740b1858a02c4592892300fe02d44689149240a5e1c3bb8b2b15e61af458f8a5109b648f456040b5858a02c45928923058e02d454f8ac0816b0b1458e82c51b622c82058c2c50e120b1c03f80b111c61e1c56d869b29622c82058d7870ef22bcc2df8ac1102e2c8a03fc38b07da0b141c5807f165a02c43898b2081630e2c16280b1164601fc59680b50aca2c8205ac38b058a02d45928b2107160b1437e8689165601fc59680b116461c0c37880d7165e248c1638a9f14f62c74b968ab11b6232144688b2922924df49098405163d035e1c185b916422eec58e856515f22c9a05ac38b058a) (ReplayFast.packedGroup 6 0x345398a8f0d9e29a4517844b08e603048018eed202e405480590071e5212641928a1e818329a4005821b0d9e2784247900311da3bb47b090171fe6402c80380f3064a07fc3cf81671fee030411c8d04850f34b414387cf054a35ba0ffc0511411003636785870962159c51780070a9a1cd4547852f001a29f427780e70206123c0ff80d1929e034477c909d213226f479e494f9e3a449c88f89bd1ea5034650a8be3045a03444a781651dc23e3c78f89bd93aa0254a5080ce929f016c3c991b50f061ea441580cf13aa3d1a068c05b1f223c347a4816501a10a8678e936d1ea507fe2a487352ece1c9c43b874d05da253c62e93e91405003636785870962159c5178735151e11cc50a844b000e15342c4800d1eea3be484e909913d205940788051189a2784005848f04361d8a006c735151e11cc50a854d0b12003478e8f9b224e447c0b28051082e0a1c10d82a1054a002c5ef8f52801b11dc23992bf0e6a2a3c225800d0a921cd40ff874913f64fa4176949283ff2e6c1da400d942a1534006816517b23d747708f8f1f2227ec48283bb03fe1e7c7b588231ba10036116854d17c603dc2c48c5717c63f84786910f120a24ac3cf804f001a016c41190790016374411890448acf001c2a684b10e6a2a3c2c485870a5e159c53940c5818a02a48ab47a1937a1e822b3c9bd1526059401e8c2d0896220c23e8b8f0ace427c61990a9213a03e42e983252e15159e2258c2d01ee27c489891270ba612442b349f1937a08b4368912100a21d8ca5280d8910726f45498165007a2a8c4cf88830f42427c61985d313e1220e89891270ba656a23d0c22d0da2315c890400789621cd454785870d9e14bc0038a691f4628bc5398473090323b40268eed1ec2405c7f9900702ba22ac11680f3194d001e24084b10d9e29cc23b8473257e161c5178735151e162429780070f42220a327c64f07b9220e0af804d1eea3be48549099115603c421187bf18921bb444182d1204a088c18790588f43161c39a8a8f0b1214bc07b815f08961b3c51787a119363c723d0c0f702be1b3c517844b08e61e8464d8ee08f4308b407b815f1156220c3dc84230f9a47547854007951e2fcc7718faf01e21b3c7eb822d000e1f4c8ea400780761eac4608fcd000e13bc337848f2b723c82003c7a10076112c23980bd1f96001caf544818e6a2a3c549803d15e2057c026852f11561efc3dc8481213e42a407c84270f061bb4111822f204a416484382f52b1d1206578852f09621cd45478a9311561ee43e687bf007a057c07b8c9f15e20134650913114e6089623e8481257e447caf4822b044a433482882f52a35328611686d111821e548908423171e11f4ae44c9f82be47545514c9b8376003e3e687cf0f724a54007814898bf057c0dd4a8f951e50624c3ca690a5e261c5788c2182be046c5e7c33b02912f1e08d91f4973b4ac425744df98422e743af88d911a2225426f8c99165218f45e34b9d979e257c5ce4c39820a373a258cc9b150a317cad084b11b9e29a461c83369937317c367916d1a6d325e281917898bf000462f84b118ca2a12646cb7104a22fba644c0eb037926b607c89ac97ab2f548ac4c8781e256f23f3c16d0fcd00a63488028927f015c49f495d8b66257260bc105182d297633d8a5c98fb05e46df48f3886223ca21ec43d2f790aa636282a897f31c0417e444180a62fe21f0c44107c10c9e21a8326925703c44954abd81662af23f9cac5159617043f94c7986ba0ed23f9cac515aa2b2c3f98abe98e72c8459285ad165d319656a8acb18c316b45634993932643f24a7c7490b12055a258c4b1129e56548eb494f89620ea4258818318c21664aac8415086a2a4c534803d02ca0cdc54285d91316253c89080f7045a315a630cc5f14d22a148f797b3185a19dc2e68e9f2f2d317e367916d2f6613ba62ec39b0365316e0d683b498af01449e149eb93d606ba629c0010b3112c625891d698a32bb40508ada988305744414c31ad9e23f4282855e97f710d408684f697174cf4901843327824dea258c4b1033a06ac1da4a618dee5dc2270cf991862432a258d5a722da47bcbd98a5309c202941da81a90d9e13bc25844e1a2da5ecc8f78a530cee140c5308bfb0ed6138437b819b0302555c2af4a61a3de19dcb49979f0a06259c39a8e9f14c20e12258ca85152612c42908b8e93d705342a691850b31138662784e08c8313345b844e1923a1b3c69b8b8b091a569c29784e11882190415989ea935f427c20289ae989f06a41da4c4da14e523c4d74c419882429c7d78ef91eea3fcc00e929707ad312e8498faf0632421a624cfaf0a7e3dd24f0c1031a69087e10f89e0988b153c0da4c419dee3eb479d8f732bea2a6c4554c3d987a22aa61fc8ab0f721f346954c3d8f761efc94a87ab2eea0a7c4e944b194d212c461cc5cd18592e3e88f8b8f213121fe04e887e986f0c6418b8fa695eb107432349eb95ea27aa5cbc5d9172d27c64f892b4986b5c6c98385a29867427c248909c98630b7c8274c2fa1923f4c18c9106985b44bca4290a698573f54865831922112e2e9b2843317165d9a307d6fd0c1d1146228912b1e2e114c88c49ffa40a481c4ff4c298c0a180c340867b255511466148f0708a23c42614c45508b2444a149c6730cf20a4a613d08921da1b4486f4c238d62))) (q (ReplayFast.packedGroup 6 0x294c2ce90ff267a06c45e88a9f0c8215342048440856300340008287000e1da436783d104fa1cbc1bf821f08da190487f933d08ee2a7a143c00d00020dfc5c882e70a06001c1d5821f2da6266c00687670d9e00041e882b107065064ad0839d06fe0e9c29781b503664ac462296b1031a05dc3858a1901220b3cbb98b8b141e105440b81e701b20a1c344894e85cf00343b3932084ff014c535407d86323dfa006c27f2f2a001c13f821f05ce01f41d3839d0c3610ec8ac964101560ac4366827d095a1a9c2a58bb1001a1624398407d84fe087c54680070d9e140c8ac9299095e590ca4d854d0a9630c403e836110ee0f4203ec007074e1b3c03e83d085cf09fc21d8007073a0eac1d3821f0d9e2e74b58923d0c36157417383d187a20b4c2cc42e78b0e1cd4173836381660e1213fc007043e09fcb6985bb1732294c8f74287a0f60d8c111913084ff087c143847f0b0e001c2408007074e0eac1ce861b29d6069c13f977888ff001c143847f0903497cbf0447f800e087c1d383ab073a0a1c30d805329d6069cbbc8a350b1209fe0c9827f0c82096c23bc4c106b911065ec81bb0ba63e643e890cb224a077489e43bd99a20ef480685cd225d0ef62e585d920290d8e890900d144e014420493c2850f087c1438587086610bc03d8007073a0eac36785612fc2590c24685a90a0610fc97c84870d4e0f44398905517d231140c88193181e52d2143c007073a0eac1d3821f06e214bc14381b52fc25eccad396430b520d8c1348481077a16244b38a34877b32342608bed17c22fac34686b10e32584c30585d323d20c647fb4363800e0eac1ce81b506e20d8c5f68ba1153a340a1b1c00707560e740da821f0d9e03642a582d3074e15842cc807d06fa1fca143c007074e153c0bb97e10b3247f4bf0819300fb01f41c242258e6a0c9a10fc6cf000e10d4317948d2fde0a1c00382250d9e10d4317839d07560d8c045858922da590c367948d0c5e10ec23b83bd043e12a4b1343bd821e06d406d82ba86c7001c36784350c5e45b421a8599044a1b3c0038435291a11dc2d48287073a0e9c08789db0c5e489c1d5843b09720dc439a91eb094e4ac425286950d0e0d8c26f4287800e1b3c21a948d02ee311c0038177086a089409386cf0c5e523421d810f0b3205dc02a854f05ce02cc1de42258d9e001c21a91590c5d001e00382250d9e387c21a84b1145e1804301860700020e0c1008ed11a862482112c4b1000e1bfc70f84350da2350470686010c061be42d483710ac25f841438ed11ca6108c220847f044a393a220ce33009a052c706804117e64f0a143c6cf1c3e10d45178e0d008219ec3408cbf0882509c25b844b17f639fc7688df91c9e386c02d842302ca0a1a368ca8f2abd18d633b91568c67362c13682711e6912067c986351c263f3a1fccfaf07c30c6484943c5a9d616ea1aecb4d01422c7a062d4eb01890a8604e89ac83330eec20b83f8825f1f542e240d18ba606f2060d4eb14e5003e0788c20801b04bc0cc83612969001e00384b1001a10d4aaf86cf145e14bcad08d372baa166427c817708e6030400789eb036a0d741e282a130061b3c21a8a2f2baa247469b95a109f211cc1f084770b3201dc21d848f2abe14bc39880d10a06233c2a584a512e50f1699e93e30709003e003800d0d9e34dc25884352b4213e4239859902ee4fe4aea955f0a5e129c5309727001d0a862408fa2801f28dc00740c1896200343678435000e568427c859902ee060c0458d372baa28bc060821f88e611dc225843b27f2123c10f93e30c3e5c9c37b91eb094a261210fc3c50541030621a84f908ee12a445d83b4801f42a47eb90171f3603dc61f400d801e001c25895a10182031400680550a92153c0bb8e110b2e30b4bb98599011e16ec99e821f034220945c6867d0c662a8210fca93154600ec534899f02ca1b4419b400d89622bc4026852f154616ec00695d5075210541cf8383043e5064549815d11561efc3dc88f1292a2aca006caf10a5e0032441c01d0f431ee43e68d2c818312c400780c102ee153c2dd876713551b462e9909f0f4244c2060c007001e568406080c5a8ba0312007c007001e12c436898032b42152498a82828da3220c0078007185a165c708852f0da2066ca7546d188961b42441c00f000e165c7088c2d089656846e7852f0da3220c53441ffa242449c368909c801f003c00381fe854b529498a81b683ff568498a94ea801f001c06084b115462bc4225852f001e5754217843329d6569c0ce8a93137203644558c0d129e1efc36887ab2b723cf2007caa315e214bc534899f130e057cad38a93001e34b2060caf10a5e56846e7800d94d2267c4c395a7187e2a4a003c4b10d9e161c39a8589000e0034b1a92f707520e7c3a680b3193a2a1ca49400d896229cc258800703fe15240068c390002066c141400d83fe1534003800d01b2112c55180c10a9a26ba060d36d018107fe0ff82a5000d159e45589270f7d0a9639a855f0df608961d4874c83ff2bc42588007001a1cd45478a930b12161c2978059185a0574026803d03fe427c8548f3d092a265421388ab0f7e1eac3ca95b90436561455141ff82ba0134225803d018203b461e88ab15461efc65082252261030659a8f4a801b162407f81d5033a53aa003c5890e6a161c25880070a9a) (q (ReplayFast.packedGroup 6 0x26440ce8e0f00020604372889307560adc4908bb1128e085c22e90ab1f720c6c8324991800226424c2d52f17ed25969238283150901262c78049130e12040e59169033a20545c640499326064c2c780011326383c024818128c612cc43d8a3b21a642bc18c8fbc90f702cc50641ff8e124be2024c9651326064c1d58993033a383c0ff8013102a21ec217819d1c1e491c1b88979150a16eca56949b2e82526c024898483ff521c21780d91afe361c5788c2d0a7a07fa4c9c9650b1e26464c3898f850616824c3c6fb0e021d324c2c21708ba260e7e490bf063641d24bfc435002525e66de8dd31b462a446a549739326424a4b2c0010b1d21fe33b867d087e5b62344cbb501d23ca225dc09d01de1a2443f84bb2b0521b670683d310d9215e4b2852510ad2596292900e929f0784b37490b88624e321e4c431079123b604b809d1db122e626a86c52b6e2f9242bd0150b9e403209ac16902691a4e08a96052e491a26074864190fe5464a184375812a242a0f7c1ef0c0e181492e8ab115961a4c0f7c34703de000464686890c8107be4a7834703de0dd4b8d84b286eb07bc1a383750a6243a21bac34703de2c945b98a3b06ea2b2c2988fe520220d448ee91051f2a0e54266954715f62dc47e881af0686032c863831b117114c62d1843f2f2d0abe299841b0af907be1a381ef17ba063449082af058e23b47088531087e167c4b286408a635e5c87490e31f7614d45af42af868e07bc4908bdd12f214c421f859f055e24ba259cb5f0b862d12157c7010df60abc3a584b28a632484bcb8b7316be2c945a98b1115ca438c74a88570e3214c416093c4923b044c63141ef830a0d1c0f7877f123a2e4c5f79279178907be1a381ef191a0d0c9828c1083df0d1c51d897303de25e687490e523863e0428d8b5292e70d1c221859f0df61c043a58c8c92e3000419b49698c9627124b3d29d28612596380962327ae0d2c0a0494f8d120d1c565492f96e62b94592844f16dd24865b9961715c9247663f8d4f0482353c6e986b1116123b68bb864091b72dcc588837915c9233e51b860a91870b741bd48bb8ae215ac5a8482580fe0c2232fc2dd0cbd159e29b856684bf563c12f96688fe70e348ce47e1965e2c6c1b98aee8fab2cac5c2837715d5030eacc80c28ed355a41f64767991e2caa3aec38b15b51d56346869115dd1cc61e58ae2813710fc22184ee8133026c04c889685571abc155472f81d6230a386c24b072257fa368c611165111b69eb870322ed0a5634d846c841f083c14a41e5846a0792356c37718a11a561bb8379160d1a4e7658ec90bae393a344c193143918be26285ab0b2517662d585710ea913a627e87e0868f176431742af84920aba1a2c3470689138e27484e3012119360468c748c5f404c89985d12271186e4ee8b5d0b5e2cca306c22d0f2917662ec90150bae44d22ecc5c90b9a403a259cb7104a2358469c85d91b4907de19f81f6818f2ecc76840a9a94a031cb2c80a90965182e2f18b8283ef0b1c0fb45e381422caa2ecc073197902b608180ac8b97449489e862720fd145e34d824108c9137e790826f1f5512c636284b6877b05f4bb94363886a1b92173ce0d0846105c75742258d02277c8ab400d800200341de85890b0e0894173897914410b9e112800d000e3012112c00d077a16242c38007044a368c6e983631a960b9c6d18dd312ce28d46678c7b2fc20e340c293408903014c02c84ae801b00341de85890b0e259c51043c5a24652e483e400d800200341b1800715a10d8ebcf819307890036000800d077a16242c3836314420ad4491898312ca0f2c4b44363801a0ef42c48587044b0eac1ce96b11441003600083bd001a16242c38007090208941b1448192fe28d2112c371000e0ef400683ab073a259c60a944711a245241128bcb071a2eb2112c587090248a4112862f272e2df2006c3bd0b12161c003800d06c736d469e8a77146a33041e58c66801b0ef44b385890b0e001c1d5839d146a0d8c317800d0b5a1c64240851706a62f6a240d1092002174c87e400d801a12c21b1c39d07560d8c24044b19b2a17048844481ad621cd42c3827f044a2e7223bc5031cc5102638d8cfc868b0d1404843bd800210241de85bb247e47ba1ded7b3081235f435686e509d248fc1de84770902162439a85870b52157497b837109621c343a4875d076a23441c3945089631d344b880de890348fc2ae800117e911debd984091afa1ab437284e9097248fc25892d7077a161c1b885610b5211cc2ae93130e3211dc06f8481159512c620483bd247e15740008ad489532c8457b83cb15c112968b2877c8903511c46888db22921e2c2f181b908ff533c1da4477925e25244a186bd0b821a4c9bf446d8d262b9a220c02d3039102600383bd15a20e4c4a98aa887a31c6419543bd931e0d8639a8a7085cf16b45b7428784825f6210fc6bd0c19047635e811d24da4c62006cd57071a337a003c007001a0e9c1d5839d1b92087c30086031c9e3b4475e89910ba63b3a10fc6cf1b9210d437f87050b3205dc1e8864d14b90036143800d043e001c367800107a245b43b486cd088609f494c42b1887609f45464287801a087c00383ab00020a1c1de8336850f00341c1941900025684367800707a20e741bf83ab074e087c3b482870e5e09f4a5293070562) (ReplayFast.packedGroup 6 0x394417a89e30b76006408483a1261238341e98e5b00821bfc30186050df2171c2c1858b24e209fc730891f036a2acc0af93b51c0d0bd633d8683281a0a6c33342e79d32386c1708e5c821304ec1db83432612060c17a8e0d07a61364531848b02121bfc533930909b219d433d86df05ea38341e98a63091610d417386e329110b9e9848d811cbe180c30285c70b0649c473082e71c9e2acc70d44d982760edc17a8b5f08f213625afcdc9113335ac70f8b5f1c1a0f4c3008d7516ed1b8e8b6869685eb354c98486ff0df21d3417a84350cea19ec36f85e5113213665af84d885eb387c33d86750dc60bd25b6c30b07092ace706804100322a8e0b281c4827704ec6a942f59c1a18045ac8b7707b22cea006c583001904ee6e48ab302760e9cb1e82f509b338341e98601154504ee559930905ea38341e9867b0d02180433a86030c0e181436e8b6f001a2db49388b8b16ea2ddc6bb8e1f2d7204ecb21964d090e136475e4b8b9c1a4b1c72e4b6fa61219ec33a86dd05ea38341e986ff0c02180c30286f90b06162c9388c291d9e2dbc70f827f01b235d45a34b6f96ca170c5a54b6d85ea38341e986011aea2daa59ac01903892bc659a813b1cc928ee1a18a3a93c738343008af085eb1bfc38286010df208e417a89e296bf38341e986750c0e08e4b284a7794ee383255ccab91ce6391259ac051009637fa57dce171c110f7e3c7881d07bd2bde1a1941895e338dc71f8de503c6392a55cc16f02da38f2559c6810e0a169a550c02515412abe0829646954735d46a18ae6954301dc09f4a51a8d229441084a9fa1fa176c8814a5d955e0c6452e4531816614c2549cff506363fba547d0eb21ce17548704a8d811a023c1a64a8788f2281253bc41708423aaa061c1090186596253ac6030886503a535c10b00b926f6082910092ef26f44bb4a69a9d21d1218ec38b0639298611188c0828b469c8e19419028a023445b4a5d8646418a52ac4752b91285650a909e94330adc50c4a4d80b20bac21686e4945b0d8c2cc4a278c66424c82c82731e79287e2c18cdc943b003466e4a1980aa2d8c55c4a15a13a3cf484c885b1fb1283e33c92cc941b173c8514a0b8f7a14b2504ca0b186e3eca112c225245e2f5245bc5030aae156439b88b694073d5c7b683231eed26f613689bc90ff455c112887e93f71a0443f4403806e141c20149f9891a5b44a5296dc93e31bdc37d855893d71254a1849e98206129c27b49dfa8d247848ff45898b12161c04849c593f23e7a4dec2711e6126e6212857c89ef10b427b4977a0a63cda238c10708e1226e0b994a88d2f060c2c8426783e21a5c13342478d861a84b38872b048e10c48be48038e2a2952345c6bf047e226a307c70f0a190e3e345860e81531b14a5292f301510cb6104838f0d6e17f415f897711665674401853d065925de35f838f057e4f3c4bb448989ca1a8c24449af872626124d6c193147a29d24d5c6cb2e8123ae36582968aeb192c2ba42498bf62932107c249041d1b2636483ff2e811996332926d11d648c24cfc70f0e8124be27e82c10e4250e2490d2212425236e40794048fef0d0c1c246b9a39a1042190c4fd07e6236446b888b10b25d4c35c83212652150a3c2c3850761145eb5a86d2899b064c4cf403992e200e2259c42713250aa636496ca807300e43fb82a880730aa401c84cd12422dc2024c38d0091102693688eb2f0d0aa62048b6f16e62c4428b84b311b60aa4572440996e6145c25988db081112ce28b8b73162228ec572892f055312cc8b4878509aa5a8415486fb0d4653cca0f44b38d361c6c2598d5f1689145e0c9818516e62c4438d8b2514760b0428b8ae4933f0e4c1bf83690dfa49624c6c71b1319266eac78d26932703bc8ad94308ecb11242238765006d102635884090d1a47a44c8c387130b064c4c2497fa1ce3efc29a90ee92f31f6c24b496587de0aa2490c3430ea5102638c84088ea31ccc3938750807300e42c748db87262ea446d4811872a5f223bec39317511bc616188b4894b0e3425291608a631c0ca5443578efa45943f941b38e8e0ed2070c7050dfe1bc2024d78722ca0d5a01cc00101c20e1c1ca83930366012414e892116e62d7c57d8b2516a600e46b68b6d01062cda024c0e107260004024881112ca2dcc5af8b2516a614c4548496580020dc46088a3a902306cc1b180e107260e540008049030a31ac8d280df076e0dc45b98b5f15f62c945a98357152213f4161871910225e5c9e7808316d914c62d4853083ff041c01141b381c20e4c0ff4101945a06ca070c96500925ac400080e112f22f5c0808183130e31624bcc04912f107fe000892e82030adc50081fe81c32594024800112fe06c40d9817702aa0404aba802b02520dbc07082b5125d25fe0248965144635e415a8979ad620004543892e92cb01244b2834307660004b588a87070906d60d98903036925961da80498092163a449cba906991bc638389df14b5012602481cb075a1bc41b1894301bd1bc60248343075a00041d183a90026491c21a8c6b150e28ec86b8979184e1174bed84b2809301241d2858f0de20d8c00946f192fe0004024819f130e25945b7404992fe0122240c987247e169a0ffc6c50902547460f86e68093012444981932a5e0604372951d0dce0eac37881ff06d1224e2c780490396)))) (q (q (ReplayFast.packedGroup 6 0x10b42794545870e1da45c8834f17ee2f6c0ca81970c02181228ad3d3096e23448a488d70a0654142a2943d0a29151630592050c0e199a28ac5032a0a181437c42d3a7a612dc468914911ae02cc16983970eee0e1c03f8bb907920d3ca81860517b50f261cb87770c16199c387860685a74f4c25b88d12292236444a850322d212e42a282d30c161ac433d43758ae217d42d493db00d610b4ba8867518762f9c1ba82f9040e14541e488d122923cac46380d48a2b2cec5ac851516010dd60ab872706e919d69ed8674840f0e14103467580d610b4ba8850309ba110ca82916901be049c33a933b2a761ca43c246f9970602845ed467b8dae19ec9024675824e47f49aa933a85db1cd4059874f05da1fc2169c5450d724f2c47782d328c515c62d993d30bea16a437c84b711b2235c4688895229219d443e84b90d62481436b8387053a0ed4197891f05f248141c383b5076615c42a28384923f2b2456396bd15a51be648f892505f20f2446891490ea6019c2b8c6b10eea48141c5857087931be464a83c8924b2b2456386f911a2452434a875309ae137406f491f96ca2b445ac82f916561f5454848f582064cca477cc79076d14c61c28d66801300242984471801211c244dc0091135088600482209173002491742b180120ac244cc00913110e26004838888df002423740ad801202b2436c00917f10f3600483cc85fb002417e483d80125b1240bc0092c4d1fc600494b482af00240ab428d80120a323ecc009139909f6004827c85df002417742f180120bc23b1c0092bbd1b6e00486da8aa300242a8470b801251da091c00902451a1e00486868e0f002438547058d1a3262279c57709e50d0619f834114d9151619f83410a8919b63368b5a8dff10e44d884bd106a20f424f46f9a7a652ba25bc759096e36ca371c0a116790fb61c583ec8dc319e433f86dc8dbf00bc01a844714351aee22197068d730df44e84695a4262b12344c69b0d322b72341c695198a2b6a340c69f0dc119ee14e928a8ceb2b4417c860a8cdb0284590466787162cb2302cad515a62b3c25b870f2456181446b463f8d5e5fca224d15722b222dc22480890cd918c64638b2c8c0f180c902460591122b3a301c8c711122ca2300c7372e9e2a5c82a45f99a0649544684571a2822c8a2afc08b28c513669049700896f144c245c7190e1e2d6a233c0090b364fa2209c513008e1c6458643c9a7a61d7a1cbc6b10d7a2d2a1bacac3158e2b3456a8ad115fa2b121b7c4d313f10d7e50f8a1c864f073c50c43258b7e4c3217ac4130d710bce45c86e485cf15c44924121811e048214dc0b70d1104260748374811b0234084420f8d96083a13fc467079107d6020876283c7012c17940e382da038a0dac3931839033607580cc824301e43f84109811e205a070c41b0fb1031e21183248033146447740098d021c142cf80190dfe1c14004807b018e03842f38bfd290d031e004807700f60064063859901c30024621801900b201543008603127a25644a4894d0c7e38c2063c00900b2015c02a86ff0e0a180c5fe80c70bca18c454440c780121c1437f8bfd00ee01ec00c85950be90026063800902121be407081f5036a0024084801904fe1f5c0f1812084ff19ec33a82f483eb031c1d580c7074e06d40848019024348041938b7081c3038453540c78012031c0bc8120836b002408480190dfe1c142c7955f085e38442af412185360022063c0090212006433d86750dbe031c7278bcd1d9e3b4476485d1176500260fa8009024234fc1d581b483eb002409086010c0e59bc3eb83ab0cf619d436e827e8013048417381f5024234fc1af82e71cba17e47278e1b1d2200246fc435f874e0482193cecf1c9e174476442f58dba031a173c1210dfe1c1438386f92c86296a063c019018e3b3c75e85d31c9d09fe76880191c1a0f4c38386010c0635d418682e71d4507d669f81b482e3043c21a8a4282970dbc5b6413b96522ba41bb8b808243006433d86750dbe2a62084c5c7021217a42f2827f021e04ec09084eb06be288469f8ab9240205c40a541e39cf606d2090c109024204ea0a5c0191c1a0104301814b28ce07d41cb8af10c6239446e397431cd104ee13f81090cea078c9618f1b15e2179453b85e90b8e34fc57d8963027509fe084827f154a048214dc6810e0a518c2d341218b66179433d86810e0a3844a3385a703ea0484a3184b7187509fe084867b0cea1b7c0f1c5e51c1a0f4c6b28a811da104ee70680411c9e394459a4109803219ec33a8e58803304ec00c8109004a5264383860103c645dc9778e2a83c7042403b802500320ea41a188f51236050417341099b920064084810d261210d406f41099b9200641d6889880331bfc37c874d26122bdc08486010c0e04ec38380192cde0c3200cc13b0cea4c24084823b030638341e98681289200640f1953514c610d41738e8883c70424a24813b2da606d200cc10904764c240c1832f053a04ec70683d30dfe19ec34086830e0e19d430186f9003254d413f84351b020c9c00583a106ce0a6c0f1427f821208ec70683d30d0219d4a9a867b0d0621b436e82bb1b020e84a52829a83c7248c71786bb129906d670686011d323b446fc81e31cb9006609d86750df24c243b680190bca16ea00cc109289204ec33a86f90eda19ec36e8d810742) (q (ReplayFast.packedGroup 6 0x2cc29796e31eea089e29f8faf0e7215242a7909300fe1c1a040c201214a428c0408faf214e14d416981bbadc63dd2040d0a52146175c08c820103721ce404090930a5e06ec059807f0aa2427420d82270be22b2a113d0a52146175c0dc81a70be23cf407580e2837717c45884119840242940dc82d1238e3dd408c90a30bae146c1134119823203c407585671df1046608c852f04020b448e38f7502ca00f40dc81bb0f9a1f4c3dc88ab1f5e1ce42a683b3213a003413282d7843623048544265947e080208cc20103060b448e38f7502ca00f419790a51cfa240c7d78265070e0e6c84582e305ae0b848128239060206ec3e787d30f6251c408c8a7f0866596c2ca874721520814111957f11824272180c0f901d6427c0058f3c84cb08040c182d1238e0cbc0dc909307660dc4191831f20b208d41a6874904ca039c07c8a17086a427a132d0a91eea05948528e7d03761f3c3e987b128e204643908a7f0dea10cc40082e503da24ccaf983c72139089e2f88b52810302042f8803884034a44100908703523ebc11382d1072a0c6c82c9469204a0b7c8e18f74840306e447781b9044e0edc1688441070a0b449b28201159a4b7455d4227a5220e1c843816b030a42940dc88ef076e089c0d583951e7a429c1ba84830f9e1f443d88809060206a47d789a904ca3dd2180d1d3160d09961b883830602035c19e873b062a31443878a9d064d089e1b8816b157e2b041c182c306aa2aec56a88130d36090423287e90e1e099413091d5044e2702302c423215117e67088fae8b3b057c0b28faf27aa3dd22b3d4a51e79156e84e84050acd145e2ce909c891314d474244838b9a32221f4c6b50c86145cbfd41ff8b061cd479586fb0ab61d4c0ff86e509d613b406f41ff83fe160c3a9823b0e6a3cac37d855b0696051453685f883ff160c25b81d0820f2da45a78611170100be01781d129961394a8e85b3091201dc03c807b03fd00bea6584e52a3a16cc24485f70b1a162c017807903fd00bea6584e50b6617dc2c5951d09121a8c2418107145208dcb2783e9005e4c5a2fcc753075a17da2f7c51b0af1167693a85a08ae3027408987cd0f9e1e943dc87c50f6255b44558187135224bca384545a376077c8f197408097025402580f10076078c0e240cd84e20332298cf3506363c8228ec1450be111c623896d28a2b0de401044f38d360c9c3f68260896f015497e447f90ee1c9c310973f05de2a9a233c37f2fa911261b997e288271cd43f8425f84be563c11b978e87d705142f741f7980207dc00080d5165a2b6c99c8b270b6a32e4bcc8b072cfa182a0fbc001069e07dc33684fd0b6a32e49b28c510e3e0904925837101420fac5bc440d80022e421e4c0a116fd0dd6579837515ae0ddc1e4437595e60dd457994db00020cac58243c9960a00041bac0a116050d063199092864f1a6c3ad431d8d061f8217cc0ef0926249a169c163022622ac28d941084c716042c28a2083671c3ca8940d381a60be40a285b301a616342c581b3063a098c2d48bd3176e26345d14263828a034c2c5858d03660b4c131431d868613ccad386b885a71c642d486b10a2623448a487690eed098e169826301a506ce1c88a3517ee0ecc0d983b50e92119a069c2d3028a160c2d4831d064e160c2c68341070e04041f6858b043a034c06f43418bf2481447187870a261c6464a43278eae1f541a0431d85a605142c6858b063a28d42c185a907321da41ba85f9064e0dc43f243758eae1f545958b65235a2d62193c6b1064d0c7616981450b0616a418e43278eee203c209431d8eae0c7419383870bf20d065958b6515222d62193c3b30fee0ed218ec37118221a0a169c1450b1a162c2f286e6850f0b0414342538c86194a124c6e31639081e98f8b38828b16d40a241f79ce22d9a0a2c5f50b5205140fb85b304a60b4c5a78b3f16ba12e417c8b2f07160c9c5b4806b085a57241ba84b9167e2d3c597838b064e2da4035842d27b65d4435e8b8517ce1cf41038b0504860c748ab8677257e09245bd431d828e06140d483b3076a0dc4197831c864f10e435e84fd1082170c47388e5107220fc42c89ed09362dec1f993771701094e0a281f704a60b4e17c831484a7019c3a941f795aa051625b85f505a6136c27584ed0b520f2417c8a4106ba1af4206870f03ee14c425b85f505a613941e484db09da13ac17c8a4106ba1af42d4840d0e1e07dc0a284b90d7a1a241c284a90d061d648738f8523d2236428e8cb50c2907de17c84e50b520d041938cfb0b3a06440fb8689006a1d6412988d10db6452423f440d85f21512193c44922ae0c9c91f41f7957a136c2758ab1081a155c70881f716c50f2625b85f505a613942d485030792145438786050b4e128c2b846058b52139426d83c911ea15c65c8834f0e1a1a243b48af311be1d6228ac5f505a60f2456944b78bea0b4c2d484b70ae21452300cb67167a2d6c4908b4c8ae3139426d82f906ba15143878e712426170c47191350f0e15949918b328a8b2d6c596871906a6314228ac5f505a6136c25b8ac9158e2b1456985650b8644d2279c37d156912de2fa82d3079313ac1bac4ed14810b4e2d985710bea16a41ba82d312224f4c25b88d12292235c46c88950a2a0e5c3bb8545072e1ddc1c393d309720be430583c90dae1cdc14e9507076a) (ReplayFast.packedGroup 6 0x17c85185e70bca427c00a8faf1c223dd40c38f3d2b0e171c7f980f902ca06f43e792950bca427c2f38ff3002a3ebc02a86df121a16ccb7a899c830f3fcc85380151f5e05dc0c395b11fb1061e0b282a080bf00547d780550ac205142f490a700be14bc299909d2a8e00547d78e0f1fb2427c21290a70b8e3dd40b481871df20414a528f3d092a0b8a0c3c03d002a3ebc7078fd9214e427c0b98c0b021207340d0805b1e7a1254a1895bb0f5242643c9821b12f9042600a94131f5d017e00a8faf00aa15840a2817300be066c8fe405f802a3ebc02a8561028a17a419c805f1fb23be400a8faf02e6171c84f90a7084a3dd40b4811510be147c2b08e8f0a22042479e80ff0342025c605803b120e061c3e48188830f10942e3881b10c21e4c4dc821b12fa427485484910c920fea084c115012e12545e181092b72112c22684570f521e9cae4881b0f661f1c84e9725030e0a1c1fd43399fb200547d780550ac205142f4909f084a429c2e394a500b63cf44ca8495013a264c06787a90f5a1ecc430884b099e1a3c358805f1eea00f40b48793137215e4b9287130caa0ce4a7c42e39326112c0644289824e066c9d5405f8bf2005600a828900be427c2f290a3214e14d40a281bf896e24f202fc05f037e00541448aa10289017e1718f3d037e00547f995a702fa429c7ec84951d0614bc29e909d2af20bf4217805f0066566a171d4a51df2014c0df80151fe603e425c815f0b8e06f43e7929505c6570c05e90990896572484e90a70bea24ec1ebd5a71fb10b8e00a8289012e3f64ad38144837f00547f980f9051216a40af85c71cfa3dd408981bf1df206f4ab987cd0f9e1f4c3d287b9252a1ec440e884923ea26a427e82bf24461c843cb8799114e21341718f3d00a605142b08523083e114c4fe95c3258a4ad426880110d22193cb8e42e3abea274cadc8095089a115c46a80ba837f3dd408980151fe603e414485a90b8e39f40df90a3214e0b8cb33954b0f9a56f449d95730f4a14ec84e82bf0e4210bc3cb884d0a4627f410d8331210e060c4cc843a85c73f6400a82890b661dca0dfcf75002a3fcc07c82890ac21094a5281451e7a01642ad40158b8e005484f81bf1fb2046c17185e7214e428c29a8163084a318c29688dd0f761efc3dc92950f8e1eac1eb8f751d1e0f6c77c95cd08fa028cae489a687b7046c84f804d1816025ca4a9561030e14fc1b9833921160ea484343d785c6179c85190a70a6a06fc7ec811b0a5a1efc3d585c7002a427c0bc83d71df2302c1ed80ff087727ac79e43db884a058c02685350a5a1ee4a4a821b0f7e212446e83db08a642644be909d2152124432480e087b7134432a90a887af05e455742e3a14a06fc7ec811b002a427c85382e31df20f5ca528fd91e7a265432043d7a13e12542b342d5ab9242620dfc1bf04cb59b47ba41bf85aa429400a909f037e3cf41eb815d022609920dfc0151396076c35d94a503b612ac0df90990856005416a84852b910f5e0df9099002a59b47ba82d5214a146c851843307ae0674a5289cb03b61b34acb843b090a255a1ebd66d1eea429c00a909f1e7a26542dc909d037e4264b368f7505aa429428d90a3086600541e383d70a5e57e4ada43d7acda3dd48538f3d002a427c24a85c711561f0c40c85c485ab59b47ba81bf2132005484f85c70bce429c8518535084a0b5479e89950c8e22ac84e87bf2b9221242258dc485ab429cb368f75213e52944e581db1df2123c60582d50896572435d42d5884a14d408984cb1416211a0dfc3d32cda06fc74785e714fd06feb368f7502ba005484f81bf0b8e0f5c1ed94a51df2302c16a90a50bce429c24490a287b7005484f83d7037e107c2e38f3d132a132c423884310461e941ed8011019d0f5e24781db05a73cf4147c495214d099613294ad1df10996a0095f6837f112c2298264802b171c2f585e9214e428c85281630a6a06fc84c8519084225ec7ec8c63002a154c225845904cb029477c41bfa14e17ac85185350bd242940df82d31ee906fe0df83c70bd6428c85385e90b8e0a3cb3695dd1fb209944bd8345885242a2147d0a70bd6428c29a81631e7a59b452f8fd8837f429c2f590a30bd242942e3909d083606fc7ba966d0bd209fc2d141bf8a6a06fa144cff30be217cc0408fd902363fcc85290a705123be41eb809714f10a26a938344836306c40d78e6b05120a3c38543458b8e3fcc7ec8435214e0d1426d84411276145a220cff301d60d56a068f3c868b14e424783451276190484e84a71e790d1608d815f01d63cf4355909d0a7a38940088ec285c7302c04b84550f3602f2132d0a50a5e428c28c90991c223ebc2f885ed0aae59b452a8fd91df2089e04b8bbc837f146c48e41bb81023f62090c8810f99020685280810233173485340e782260dea040c2010376080408c8081024206fc39c8faf0b3a2afc85289a90f621f3c5cb909f01ce429a0dfc59d157e060c84981bf2b2a3dd411389031f5e26a419187b120b21f3c11a8301037904861008121037506fe0dc83b2824306e4100811901020b8c2f990a701ce06fc7d781270e72069ca30909304ca15dc09083ec837f04640df89a881cf059404084350402060c08c822712063ebc29f89a90a7a1ec484e87cf00b206f40738301068a291a113c0b30a5e089a171cb110072))) (q (ReplayFast.packedGroup 6 0x525c0de8ef90fa621240dd909902a6427cad290a6837701440208417038906c602f8ff301d6316c79e4011830e4294225909d00323ebc0b0820b1fe606ec7ec811b214e173429e8e25292e24ec0088ef901f23b0c84f848f03610bd640a90a28417006419782f504163f6217ac187214a061400a96010d521dac37d917885e70cbc0fac1a51895061e84e80510032086c0c38ef9007607d47f9805f1f5e0584179909f181610643c182d30f4a3f64ac582f485e700640fa8ff300be3ebc0b081871df200ec84e847321320b4c7ec811b05e603a417acf3d034a0f82179c41700a2086c00a87950f7e516c0a490a30a5e2052169c0190433017c197820b833e312a0fac1871df200ec225909d00a2006410d808b02d603c40fa909f08e6426420b892b1fb2518c5158f7483eb03c401d909d00a210640fa96c303b3174c85341878896427400c847908fa427c84c820b1fe605ac07c81d9030d082e84e83bb0032017c7d7816103ea061c4ca819d214e26847ec41f5a13a076624890a6830f014420f804104361e0c41582ff0116023c00a95f12d8607d433140198436022c043808f210e285c11c9059204a42a40ec82d31fe60d140a18019213e061c84e82f308960bd423e909904320eec1ee8827103e1f74415820b2b1209a42478e6b08090bd655b909f01f2409401f9059009e0054852898b038a057c0b681651f5e428c7ba811f0ff2271c10c96d10c4218dc6e642f3a13e050c11c9025010e023c0458a1720b2086c043945d1fb2113407c803f009e1e0c3d2958b06a90a665cb90a4830f421c1a281430472409401f8087011e022c50b9059009e0b4c7f98019213e03e410d93c302be05b40b28faf214656ac7ba4019a10e0d140a182d31fe608e4812803f010e023c0458a1720b2013c10d801502a6426410c8187140a5224543844b08f61b3c6be90a525be1b1c7358f3d01d60bcc14c82f5077214bc1ee8019103a428c3c7854d02be3eba179d0a9213a2adc1dd8657111e0f720c3d087068a054c11c808f010e00541698ff3030e13e423d861f145e429410c90a70b9a2daa0c3c48f0472086484c8143204a00fc043808f0116285c82c804f2152086c00a86cf25ae51740c3940d1fb23cf4a1887a9103620bc3c995890cb6057c0b6909d0e763ebc2cb90a2828742a400a84270846107484f9099213a050c53783c705e50d16853908705a63fcc77c80f10472409401f8087011e022c50b9059009e42a410d83452146115c211841d213242741e380150472022c04785990e9257ca22bc21b210e021c047808b142e41640278239204a00fc1698ff31df203c49e18ff3089b057c0b28faf07b738447ba434582da10a42e881c4867314d485342d380be3ebc043808f0116285c82c83232379035e18d905880bf005402a817300be3dd406b909f021a279c97b8fd90342429c08a805b1e7a0bc4048821b05a60ce485280c1902a03042cc433982e6017c06b909f021a00544f392f70342016c79e8055214e3dd47ec811505e2024410d82d318a6491a169d0a71eea3f6408a82f1013a428c19c90a5285a580c1694339a1463f647ba8115002a1f5c77c80e906723a3c23984f1121645a219cc169068a558a178cf75082a10d4218842d21464264747909d02d20eec24c853307ea20b43d8813685a706247ec4109801a166206bc05f1eea04241d4908702ce0a247ec803d02e6005406b81d50342429c02d8f3d132a1254a1887a9048b20a485440d780be3dd408483a9210e059c1448fd9097200f400a808901fe04140e582d31e7a23b477c936d15962b142258453098a130c84c8ad103c64b4c36280d70c2e0912084c05500be04240d181731eea06e4448908721160544019802b14b20b7455f410980be3dd41448fd92116045484983510212068479e8995214e027424a84a128610426849908b05123f640b9801502a2504c094812b06d20424383854f0efe28348534109a1260d4406a405f823e526200ac01500be428c0b681091fe5005602f80151f5e04247f9816b02ca421c7ba811f050e017c0848ff3002a3ebc0b28f75023e056c0aa42878a9e152417841bb81023fca02fc05f02123fcc0dd83db0672171c0848ff300be0a1c2208f3d030a10ea220c0eb12ce3222143c05f050e428c19c90a7030a04247f980151f5e171c1ed843b1e7a027464484990f9a42743e2949d0222062221dc10318690f6e02f818523ae00547d7805f050e428c0bb805502aa00c45ee433980be17cc084c05f002a3ebc08483390336475a19cc287214600547d7833929023f6219cc10900be0a860c291d682130a1c85190a70bd6427c00a8faf1c1e3f641508f75022a04240d08f3d132a027424a82e399ce033a150c0152a8e3eba143c2871eea0b8c00a8faf039e4f52143c56100be17c4143805f214a00547d785c7215210a4150852f2af63f64093819b26a90a8602f90a5002a3ebc7078fd9285a04543d787c52a1a0684150428780be4294143942d1fb20b8c00a82891f5d0b8e02f8ca8850f0a1c84342a1917e3cf2143c05f214a146c2e387b710ca586485441cd845e23020c3c0f101d60d5477c405f839a017c85185e71fe600547d78e111eea05942f2909f01f2429c2e381bd0f9a1f4c4158849030e16042a6909d092257c4af795a50c7642620e6c52f030f) (q (ReplayFast.packedGroup 6 0x6479e81a71fb200447f987b128be429c0d68003002a05dc005909f0ba609445b88039001a0eca00cc01100323f6405d80631f5e06a41d94063a14e02ec0088ff300323f6403180812b4e3dd40b280eb00060054089808b030603242cc81210e8e06f485485d3213e2bd484e96312132108c62082290446409482c81df03f6166c17740c9882a10bc323909c817702ec29780111fe600647ec80632b4e3dd407590a7019230fc7d740c980c602ec006852f00323f640088ff32b4e3dd4075801502ee1534bb9909d2132126420b89270fa634aa05dd0a7002a00e400c8fd900c600447f980812b4e3dd42e9909f2c7a3be42e0809502ca1cba045d08b00223fcc07588c3210d018e85380111fe6428c0b680150ba232243e8886101161094031408b80223fcc851816d0ba232243e888610f9e4a543e687a500323f6404085a901d6005473e909f2c7a3be404a80bd01761f8cadc869d047e1b04450842100c707cc2978038803300447f980191f5e057c0758aaa8033384400c404b8f9e34aa00cc0111fe63dd40758d2b1eea045404e8a788023429c02f8faf0006005400890a30302006479e805301fe002c0d28bb10122427c849909d086614f484c95fd10661f0c18c88ab210e3dd419194991506416401887630246552439b858e80330044851805f1f5e005400c852f0a7a427421780128033032c00c80112146012c21a8433085e2852025c00305d6006402f80cb036e3ebc7ec811b00b2427424c804b0f7e082c1d1908680971eac41895b92b16275477c909f02a6426200cc265033a3cf400c909f132a0044851805f1f5e000c2dc909d00b210bc1754019833e424c00890a30302017c7d78003021a10d44e4832320b1004602f8faf0a6a058c001801500223f6408d852d0f761f0c3e38865038e016c84f810d00960e8c00c9093036e0ea42e4908b214a0d4447c955d1df1012e843801500be3ebc0088fd900b6427c0868535038e046c29687bf10621584001804b075e069479e8063086210b484c909d09322752031c1bf0121016e29a85cf04b1012e02f8faf073e0f82008c219210e05fcb3680108033158401c81f3096e10540484011833e424c0ce8f3d00be3ebc29a8561000600547ba811304ea427c08682f10122272425b9059052209cc4e7400380320cbc001801100be312a008c0032fda0062001c04b1eea006400190a302de00447ec819f035206ac7f98faf214e3cf429a85d101d60076954801c809700442af8fd88007000c00882d31fb1000e045808f002a16640088fd900323fccad38f7500063ebc08983f903563cf4075804b001a230c845404b9fe600447ec90a700063ebc00c832f0402569c7ba816b0116023c00a80390ba6427cb1e8ef902424752001c0111fb2000c09380628023004400c80150096016c7f9805f1f5e058408d80c9007214bc0a487c310ca0464851825903e6427c21081ba8233016c7f9805f1f5e046c00c8161002a032401c852f02921eec3d8804b030a061c00140c980b63fcc02f8faf023600640b0804b0022061400180c90a5e05243dd87b1214e046485181878a96061c1cf908b13b20bf47ba4187a94a06da064c04b0022032485190a7023317242e790a508f2427a064c0151029016e0258011030e11e48528119009600440c38475213201040648f3d01d6016c00c816b0006086c00a8039038a14bc21095bd214615347d74187a8fa00440c2801529d600e2064d4a50097004422580191df2012c7f9816b0f3a2412025c04b0032017c179404b9df2025c01d80110896000c00c821b00b63cf4074804b1fe6017c7d7816101921e4c3cf80bc8193032484f84272151032600a8605213211cc47e90a526ca5802025cf3d00b63be4008844b030a000c00c821b010e023c00a816b26da525c495848f097e427c27b86a325be53ac20840118006006410d8087011e00540c3805b1e7a0a3c7f9816b01d6012c27880c9091e3be4adc90a7007611043d487a70b9a17443c990a521460f34008404b9fe605ac10d8087213e07d40648ff300963be2147c1871e7a016c0c2828f282a3be2147c01900be3ebc0b08087002a000c10d808f007603a4147909f09e2123cae495b921321ea43028792851f03a405b803b0032017c7d781610006086c0fa87830f4a0a3c31141f5883e0b520c3c019065e061c7f9805f03e9061e00180150cde427c00c81d9281a05ac00a866f1df2302c01d909f037a250412287d0802358c47ba9099022a574a001c0870022000c0648ef88007061c7ec803b003242740018ff300be3ebc08d820b0f7e20c40b08011010e023c00a82d700de302c278848f214e14f41fa89d507720f9484c420b80be3ebc0b08149036314f48534003a13a000c77c80f1007642a400c816b00a2086c20e93c28007000c0c3808700f200543eb887f213e00e42ed82f48007429400c816b030e3f64008909d00a2086c04780152e36281484f898b083203e414c81c50f9a1f140014187830e004484e808728ba06c41698ff283633be485380f100763ebc00c821b0a7a06c40d58f3d093256e43d487bd13ee007485195a71ee906c61fc8018830f017c00c832f03524a447f94011a13a006419781870022017c0d88c4f1fb106ee23a90988363017c7f9801902d64294225832f043606c408c805f1fe6) (ReplayFast.packedGroup 6 0xbec843822f215102060088ff3002a000c02e80ff1e7a05e497b909f18fa3be402f8faf027a12ec7ec406380223fcc00a8003003a428c02f8faf00c6422c0408acb1662021416882dd210e46f4191958f20b102160998abf0a7e11b42b58ad28103018c00180111fe60054932801d00be3ebc08289bd210e0ebc18d9059183608443a983911721018e0088ff300be012e1d4839f189500760088ff30006005491b83cd1eea000c0088ff3002a48dc0c08599003a0034a0b401d80223fcc02f8faf0302000c00a92370b3207540828ef901fe3cf497b909f003a421c8458b3111ee0c6c3da9059127e2b4200ec015000600447f9818100be3ebc0ea9237137a46f41d183a901fe422c598859906460d0c000905913be2032008c011213e000c00a804a802300747ec80112146000c03194811f5d018e0408011214600747ec95a71eea10d40318ef901e2000c00a81471a561f3c0909295010a060cafa80bd210e312c79e809306360374145905881030044851801d1fb2569c7ba80631df203c4001859d01023cf40558917214e42740518faf022614f45e740a3800600747ec80112902428a040c0631df200747ec80112146000c2ce809501023ebc093949d214e427424c872e8103018c77c844b0022428c00e8fd92b4e3dd407880030b3a005408980810a5e2f3a040c095086a1644326848f0e5d018e00e8fd9010200747ec8003002a58f484f804b83b22b2a00ec04b01463ebc08d804d0022428c0c1801d00c6000c2ce80152152050c05d86970a5e05243df86ed204a08e44cc8a5f1e7902ee00e8011214642a421a843306c610bc84f9099213a000c00a8acb294a2b4479e8405098a562c06387a88147004485180030192035a025c0112146000c0518faf27aa035c7ba804b001a4ed2051d08700c6004485180030b3a013405184150866426485480412f8d028e03190870632007400890a3002a39f41e68f7500960dc4a528f3d0ae234aa025d08700c6197c845401d8022428c00180151df200740be93d51f5e012c84380a301761642051c0112146105421a909f055a42a2025c0030022428c00e93d51f5e046c77c859d002a03f40478415086a10bc025909f215247d4acf8229044614bc81290590a8a163a00ec0a31df2018c0c280112146000c2ce80e31f5e007407e8435213e47644ce40fd8022428c00a80bb0d2d00768438f751df2000c2ce80630076038c7d7801d014642648ec95c107aa563402687b30f260cc455640e39eea028c00890a30372000c00a817701ae032484380e30b2200341db40e380c6061400890a3086a10bc84f90a9213a26740ee879e81af00448518177002a0cdc2cc843528f903260bb874902ad028e77c80a3030a004485181b90006005421980c91f5e05dcbb985910a9200341db8b31050646c41c440c98022428c001859d002a035c2c7852f0191035e00890a30866018c001859d002a02ec40a8697210e0c6c82c91d92b82112cbb383e50daa0852064c09728a902ee08d80030b3a14bc0258148814700740c280112146000c00a80a3214902be1de800d0fd5028e56585ab0b5a2b0c56a8c97184a163a031c185000603e407880eb213e3be479e84a32aba168a025c7b90f9a475200ec003158d0066a5194308023429c2e880151596000e00a80111fe6006479e80631f5e000c851804b1df203c4051909f003a3f6404090a70ba214d4057866f08e6426421080e2815f000c85180631f5e429c29a80111fe617440258ef901e2005484e841b01c5007600c8f3d0146427c0088ff300963be4078801d252a000c85180631f5e057c00a811b120a112c337909d0676516a051c003214610940088ff30bb6012c77c80f100c63ebc00a90a70a6a038a00ec0631f5e00447f987bb003a028c4558bc71eea5b8c7ec40a380c63ebc0018339214500763dd801d00c6312a00ec0032146018c7d780191e7a00447f981ab1fb21f9c8534003803a00447f9800328f9022e04b8188809700642b34003803a018c7d780191e7a000c005817d0306421c1f08f7500323cf40088ff3002a06ac7ec90a70b9a4294045866f089611e477c80f1120a4a54025408b80c63ebc84e853d0a7e0b4416f90252b1e035a00ec0631f5e006479e8003002a007484f800b02fa060c7ba908701160c64849831b20b20a2c05188ab03624272051c1030cde27a425386a3015d022e7ba80191e7a040c0088ff30f761ee43d887cd011603c477c80a302a64c547ec945f2ab629fa045c0631f5e0044b338ff2803b00447f980631f5e057c07c808b1eea00740318faf01163dd40088ff301f2006479e80bb0356424c18c90870306429c0af80150a7a42740de842f024102ee85380631f5e022c7ba803d00223fcc07c815f009a00547ec9667127656f43e8909d0a5e10bc34b8245210d022e85383d702fa00447f980631f5e057c00a808b1df2321ca4b852f08a61fac84c408b80c63ebc00c8f3d00223fcc00180fd13322ec4219909d213214f4afe84b5178d018e1ed90a700223fcc00a813300c603e4078909f1df2054c04590a31d1e17445a9408b80223fcc00181770601018e03180111a563fca031c0111fe6059409980191e7a429c0d38fd9002a1f3c3e887b110c2517c03190a31d1e1744a168c91214a0abc84e95c9089611f4a4b8ef880c7))))) (q (q (q (ReplayFast.packedGroup 6 0x225414f93f9158a1704280950715962574561415781862b4406c8ad500ea23448a488d72452055c569870f1111055e06c8ad501862b443588abb037205640ab858301b22b5403a88d12292030c568926115961704562916d0b76140c006873524520e1c55d88d925720874a9e8c092a722afc100803712aa153421e8acc82af056439a80d915aa030c568807511a2452491483871576236495c88d7047a2b0410e8abf0e3625545668727281213ec2ac887702ae05d4b9f415981b22b540618ad10d622aec0ac81b987862b020acc1c301b22b5403a88d1229248a41c3926103722b2446b85bf15962b1cba982bd0ed205641128311063e4d2c1d48fb68387036456a8ac900ea235c468914924c216fc5658695158e5d4c22181c32b4e08f4560961b057e2afa11ec0d915aa030c56886b107862aea0e1c5a301cb179c06940c381860dd406c8ad5153a01d2061cc1301b22b5407286c701862aec03a88d1233245244d9877915820e1c12593cb056a266c92640e581ca2b3c06c8ad500ea23448a481c3158a1af42e085c315962b240ff8777070e2e4438688f50371070e9fc84db159216fc56540e58d6e036456a807511a2452446c888b056a039456592610b8248a4562838703861aec1f7862d249e081414941c381ca036456a807511a2452456592610b7e2b242e08ac522da13542dd40e5856a17f406c8ad515761a6c03a88d12292236441c8cc3158648a40018387182612e426d8ac50d2a322c21c8ac9047a0954230850324ee16a4251859e81b3039456581c3158a170406c41d986e612920e1c1d901b3070c1ba86bf01ca036455f800115a61dd4472887d0666252c56341d981ca2b2c2df8ac922da4fe48ac8ac70b6e2b3c0c28ac303b2000498f8ad318e22b320ecc1c306ea036455f8ac12ad6090c20493268387103455d80d9157e00041bf931f07222b4c9a58acd0dfa59f492c8ad081cb16d400080e515a21a843b8837108ce2b0406c8abf2fc60656c0c837481cb2b4c07293651599039635880d9157e1c5455d864b03e215d41c78561097217b206ccabb197202cc5658d8f00022b4456986b10d222e449e583750ed248c414f823f11ce52fc3f491e7112a2b3413b8085077e1a9430e936d2f8901d603a8acb01b2096456840d9849e2f5c03a8acb18c24e845668ac50b82036456982790e4e4c4c89c893f2cc2477c2e58ace81b301d45658c610e1e091203acac7032a2b440e18acd0d3e01d45628db115861394661952712ba039406c41c3832a2b445638609274236c42d48ac32d2613941ad96cf0bd906563468ac70e3236c4289875b158616a4bd992a72a4e2b2427d870904b62b3c0ca8acd0c7a070c562854706dd0656bd98ac92d2610fc1b88ac70e321a9c5d38ac103b24e2c8d98375032a0cb455f425b8b52549c95387010e1213ec37d969304b62b343538ba71582076453a895d0c71096e563837104b62e9c560425b83b20d9c1c3920511ca33e42878ad3157e0d0c06393dc84b34fdc563424f958636c456341958cfe2b04058923906da06540b74245a7be2aea03cd3591295007600e807880bf007402f4225803a147210ec01d109d086600e83ea828b00740a240d3803a034a0b8c01d02e1085600e8224841700742c44201803a100a0fdc01d135907d600e82ea83df00740f741e3803a138a0eec01d0439074600e81d080cf007403341d9803a093a0dfc01d140106ee00e896e837300745fb41b1803a2f720d7c01d17a906ae00e86e6830f00745584183803a2aa20b7c01d1529058600e84e682bf007453d4143803a29b20a0c01d148504f600e8a3c824f00742834123803a28d2090c01d1451047e00e8a248233007444f40fd803a2882073c01d143500de00e80368123007404840df803a037a071c25b01c6174c0738fa91f6a0c5c7e340e781ce41c418c906081cf0c6c19190ba81c7038c5038a9281c727147d040dd8d5e190c31f950f0da5035e3a188a881935424ac040c785fa0c2202cc4f50ee9015e8338055863642ca029c4c12261007600e896100a6000471c40539212064c029401d9212007402a81931245015602c89530d62031a00ec01d00a70e4ca97401d924601644a9805700a601540d7952f039e0e941ca894300060dd400e82a309be474c137907f0b82190202cc909135e248c02c894d0d6e031e1e1890e80b3016402b94c8817748c41ba40a38d3601cc1ba40958d323204a5840858d661cfa040c6a7257d01ee0f684f280f302cc524870680ef0b0c1ab407588862f04362881725c1018e23e8c1680bf098c2c285810dce48fc2f291ee80972a7c800403b801a0bb2013c039159500960b981a327aa054416483088047047c1438154803b007403b807b00f201d4011401d80ee009401380790096050478f891b00763d04170801c807700ec79f80571e6a0154790839b06463d12025ced900960a6c794803b1e7e015479082d100be0bdc0738f1e80bf00ec79f80551e423b6402b8f351e820c8c7a283a100060974487404b80763cfc02b83ad0746000c1488633122500ee02a80570a6100760fd8f2e802b00e463e401185f6563a001c0111fe6017c001804b2115000e1b88015000600447f980631eea31f477c805d01fe3cf404a801d214605e497b909f084a00ec02f8faf02c62b2c59881e30102) (q (ReplayFast.packedGroup 6 0x9541218afe80ef01ac04f807500360374143844b0d9e01dc9098b69019a13bc2dd82730b8244aa066c1cf0197017c11240778b52277492382730be217cc2c1858d18062da4066810080d7027c03a801b01ba0a1c22586cf11ce238c474883922c61e1c3c58db100ee032c2d489dd23de5e7c8eb82730d0a19f4597818500d65d4416187f3034e066c0d483750cd20a5c2168be68197140c39a868f13da58945bd83d308fe15842c18a4504e501de471878711ce20fc04f80750036037421c86b3050e112c3678db116d2170c634849b17020fbc39988e1043e4df433e83750b4606140c98077165d027e03a801b01ba10e4359828716ba09dc473883f112a032c5a885c3013e31a41318b5316ae0dd445e866102ea2d52065c68f0d66239c44a86d7053a238c3c3883f126a24c421c844b0e6a140c11e85c116a6160c03583ef2b92127423f80cb16aa4e8433087f50b5209ac5ab81b1041e0dd213bc9af118e2c8211ec52f08721acc4739149107e08f424d8b5307de01aa0bac6d5068605d2131c0dd08721acc14388e711c620fc3c3849b1b620fbc4d58d9c843f0a3c89740cd870e210204fc68f0b86308c90988e7112a1c1411684390d6620fc24f80ed09360fc4028883905d2238c3c385af00b20c4c4d8856d07bd008634784d91b61006e00d80010eae037435982870d1e0084925827304ee2d6c2d5826316f22e7c10f83d9106a20e441d86ff229221cc457809f0ef629144da80850ae60332131c75704e62d6c2d5843908b6239c91940218036492c01041f7a3de07da010c01b0eae037421c828704e6008430c85a908b6239c6b440218eae09cc06e80210bb22d52010c3e719aa229200dc01b000203741b886b306fe2cb46c28aec8037006c2d480010eae0374143844b0d9e098c27782730042001c292862884c716d400d40218eae09cc45d937280370dc400080dd08721acc143837f07060a8c9b2801b01422b6c5838263164d006e5968aed16322de412082c10cc2006c3ff829d053e00841ba832f19ee01d2151c97108961b3c27780dd050e464a147c4ef17fe087206ec0dd02672d3c147873b02650a2e1c6829f1271037606e813381b20d7206ec28b01ba160c15140dd81ba16c45a040dd96860a2c358892d12520a1c34782ad0e0a1b5c116829d054615845a08db10e3213f446b8851274e149c211813301ba0a9c56f42ad914e22943c39149008e1d7c9028b0b06e21a541c381cf0fc90a8e14c822485171d5c22585bb08961b3c2778b450b5e0a1c89585bf1686475cb49850300ea1cd40c98191163e00744c08b0a850f112c15984bd05160a1c5a1805f09720a6e2fa8299839e01d2145c4bd169e0a2c147c00116990a2e25e8b4f097a112c5a082b30b6a12e49b28b470f122be2143c4bd050e23448a484bd05161a544d7835c851712f422582b3097200045a7828b0d2a073c06985f2851700045a788e30f0e0a1e6d88b4084ef2dc42e08b4c84eb26443bb427392e22dca002c0f909220012137c11b132d09161228b69164609bc5b08717175e2b8a137c26516ca2c8c34f8731092e0dd2132c6b1164609145b483c315c5098e38a864b03e20e3a12dc39300e9096603a824f918e26bc59142459ce200045b3423d8b5e183c262868f0d6221bc45288d10bba178436b86d326d210a40b680f7045a15ea10ec5e9028908060008b1883d71c4c38a871119fd035e32580d729c5070e39d858f064906ee1998a688373216467041758e4e1ccc2ff86d51e565b049cd834913dd056628181bb08ed055e2f28144828f1b0c27586dc8247074437285f705720adc09040dd81ba17942f58f971456404a06ec5c7150a3e4c2f38aa32019017e02f80d9935e01d202fc58300be182c35880dd01b215842da8cb326ca31440918147198e2be4b418614828f2c9c0f58d8482472cb451c8d8481bb03742c19683049103760a380d91b6223448a488d710fa017c2c180dd0c622e0a06ec05f01ba4fe41cb80d90e3216142c085610e8a1ddc197807507da048c67b41478b060c5206ec05f2d06160c06e8b2d17062dfc35785fd01b22cf4347814702ae16a49b28b79146e2bb4281859f1b3e090421b867082af03642c18cb916321c8485085b5169a4d9421c84bd16f228dc1e741478b062e0c06c8b8710d61c643338a3081bb178c06c814701421c4c2b080d5165e2ca4321936f15b62c743a0869115f22324593888b112a4cf4b80802914a62c7c1ba86cd01b9051e06c856101422ca464296832e5903662c18075135e19b205dc177037d01d606c8ad500ea23448a480bb018615840ab8acf01b22b5455d807511a2466446b887d0ffa236495c89b315824f2c55f837910062b4c16c81468187036456a807511a2452405d8157159e030c3998abb01b22b5403a88d12332235c3fe89b315824f2c55f82bf02b20cbc28a93011599056655d80d915aa01d44688157159e46644d98ac127962afc1bc80c311ae1ff446c92b90ea2051e56685fb03e2457c4b58ac68187036456a80c315a201d4468914911ae21f45699205028e2b2456385650ed22e4440193cb157d051e0618ad101b22b5403a88d122922b4c90283872466055c56788d725421cdc0ac83751722087455f9699057e0ccc1028329028e510a0acc157159e1cdc06c8ad501862b4455d807511b2) (ReplayFast.packedGroup 6 0x14400580171ff601c4545883321160fec08789db0c4e419a04fc0ff16a609445b885870016005c7fd809f21c22b2c0758fdb08823d0408181ad014a03dc8458141076103ae07f8acb002e3fec0d38f4101d6029204fc52f0a9a027c86e4111807a00fc1108f8481ff005c7fd81111f0a059407f85f50a9a437487085c70a5e027e20c800b002e3fec877809f256a1f34225882b2be256fc86d83b92de9044607f80170bea153c17e40ff802e089400b8ffb0032171c052c52f014a030e0bb80171ff605ac0b290b300463e1200cc0f101d6006477f8f4109a65032052c00b002e3fec877812f0379002e00b8ffb21de123c7088f8502ca002c2e380ff0186006408a854d0bca044486e80a5093206f47a087cd034e1f140674115802e08940054111818603fc005848f21de15342f290dd09323d0447a843a81ff01d40058017091e43bc07f81a71e82125424c90e121ba10b420582250bca5a4a07fc00b0b8e005c7fd8e111f0a05942478fdb022a030c00c81bd2ae61f343e28157019f3e147ed811521d6148486d81890126025caec8efe8187005c005848f21de43842fa849104d5002e00580750072002c00b8ffb21de174c2e890e121ce10d4056c1770b21002e00b8ffb21de002c05690e70ba22b2a056c00b091e43bc2a690dd092212648708f41086a02b2005c48f002e3fec877814d0016174c2e685d121c243ac87384350a9209b42cc8f41034e2784a8a82828017053400b8ffb1c223e140b2803d091e43bc5a9825116e2030c2a6826d21ba3d0424890e10032002c0de821b0fa6230487840c38e6a3e1487397770a3643ac061914b0e95030e87790dd0aaa1244282956f21c102967088f85091e005c7fd90ef0a9a09b486e8f410922069c8708fdb13e6006607b80f101d6422c77f8f41281a39ac235847b04f9005e00c81cf002e030a00cc01721ce006487090ef0b9e01aa00cc019002e439c08680cf02223f6c0a880a50342053c7a09499013a3e1406e8169022a03fa052c0cf0149054608891d700310446067810d13cd033e12a85e90542006600c9412814b05cc97b40199c1e3f6c00b90e721de06847a0809d2a8e029400c80cf21c2043406e8f85022a439c0b4809d01ff581409b40ddaeee09fc21884730fde13c4ae484b0819f173c01c4019a1ce3f6c7a0809d014a17a400c40a59fb63e1408a90eb2c0a50b200cc5c71fb63e1408a90e702d23d04870842501de1254a1889930f521eb422587b31096133c09b80dd2eee57242574017802e073c9da805f002f05cc08880a5002e053c97b4017814a10d453282891fb604442a6852f02e643bc0a881a103463d0486b826d002e52647c240179e82043421a90dd0032000c0768017083a43c200cc23b13b642cc18b9066802f00f47a0809d0436014406780190f52005c3c98167216608ec11a90f112ee1f7c83340a585123f6c088854d21ba14bc87790e10832124407f81a11e8203bcac5885b00320be43d390db077221a494a95ed21d6029477f88872de903fe87781110a9a4374870849108320a2402885490a9e14bc0b992a527aa00cc0948f85007a03fc1d2800301f6062c86d89d510660e8c859817502ce01c20c5c4332d9e21dc2cc40ffa1de4374870849121ae0da40c580ff095d062e1c58bbe822305cc0aa8111276903fe07f8dce8223383c7ed82631dfe025c08890ef0342068c0c58f4101d20992136d0ef091e1264135cc0721b9099603582450b7a0b8a131c12b022200ac7078fdb21de30e40d081a303163d0404e81890f961eac2d0955b00d6091487085bd01de50c212ac2891fb5093e875814500d5088681c8221234d090e2399767236216ea11ec0eb043f52947a041998632435a0cbcffb216605ac01e87930fa205dc62f8fbe82eb42cc11790f0810f08d4833808f0232000c04392650746037c86b826d06ea0a440ce94a52482010c62841599f0a4bac29f4057847208c402b411f891e124c0ed8f4082130b24183410581a217ac0c08108820308dc08f40d1886a17ac00940c58e661cdc2ca40a588fa029205bd45b096a02da052c1050bce02942dd8001018a163a05ccc6f0b2102de29b8198813f03e40684099886a51aa03bc233023d006624c801880d70cdc56580270a0625c44c78193164a0e2c565802712e2140c4c78193164a2d4c39a806b1596009c4b88503131e064c592818516a609cc59b81590ec22c42035c18504e65ecc2d4934115c9008600d802100d6036418a402180d60374143802100ee026490980d904c9026647388e3112a1e1c6d8914d15c20de464a878d19062c3203bc50300ee239c47188950f0e1c146d8914d0c862b845ab8379192a1cdc3ec8b0c80ef026419b9205070e01d40c1807711b236c464a914c80ef48141f6868f0d66225436b829d00ea48141c3818300be073c0a28077293e06c2010c06b01ba10e435982870d1e112c5ad886b0c0236c457e802111b220e441f88952c4a118436b83d501e608b4576878d017209541ba971116fe196482a888d07de462a04cc5c10b5e183a03bc70f0d1e02845948643193222a4452888924a900de0cb803680d701ac04f80750036037435982870d1e1b3c03b85b1004236c490988d9112a1b5c116824f019a10e441c8461016e58941e9844b09de16ec75a84512f3e225c04c85c1164a))) (q (ReplayFast.packedGroup 6 0x8ac3ca801d884e43c200bc00f21c23fec03585d321dd003e00e8435002e003c7fd8181021a0304048400f802e02947ed80051f7e00743eb8eff012e00447c2815d001e14bc8d2858f23b202f422585bb2a2a29f200ed0eb003a3fec03585cd21dd007600e8435030243ac2cc917118c900760c08435002e3f6c0028fbf00223e140ae8599003a435c0d28f4114be14bc068401d886a043406f80051f7e0c648594017802e14bc00e8435021a060404880051f7e004402b808702b1007600b852f00223e140028fbf1ff651bc00e80231dfe58f423a90eb0a42436a011c0051f7e00444418f84803b005c29780051f7e00447c2811302ba05243dc87cd1ff610d400e8d2d1dfd0076b1e916d1409005e06880172c7a3bfc877801d21ba58c486d963d1dfe3fec078843501321a5c87890b300223e140028fbf009a108c1178196803b3fec0028fbf00223e14089853d0f4247d200bd0ef21d603447fd85cd004d004600b8023000a3efc08d80170022438400e803301a200147df805b21cd00ce01990e7002e0044870801d01a100ce3dd80331e821f1c02094a51dfd01060028fbf0236022a019c0051f7e046c00b801121c20274019806501d203b477f908b0082436c23a941480830044870801721e21eec0028fbf0082419c03090dd085a046402a40618c4e02da020c017002243840868179000a3efc02689db046610b486e83bb016e1e0431281d704260a0413d870b2cb100ce04e80051f7e058c3df87ab0f76046c00b801121c204340bc804d2ada09a4019908b21e255f481c8237012210c421690db21ba01041dd80b714c21e04312906703ae084a019c0051f7e058c00890e1009a43c4214822d2ae2184c86d81531dfd005611690f0802300cc00e801700220054a4c85e7024a163c0008282802b00cc008886d0b4100468738425000a3efc026801102c6005477f94950f7200cc7ed811b00b500560088017002a439c0028fbf02c600cc7ed811b00c6436ca528f4109fe1efc02dc97f0a590046878822f002242ca028c5cf21dd005600a90e7084a3bfc07a90eb08aa12e454780331fb657043d1884b0996123c0028fbf0f3e1ef408d801d28b643749b890db091a1464599401589722a3c019801d002e005460b9499024a4e8a00ec0172cda007486d805121ce10840028fbf02c614bc00b8fdb023643bc29687bf0f862124432805b12f607cc28c90eb0bd243840308c170896371410f4061802e0144873852f000a3efc7ed811b21de14b43e1886502c6007486d842100b607cc4bd851921d617a487095530f764a543dc804d1dfe025c229949501ea05d405f82fb075a010a02dc52f00a2439c0028fbf1fb6046c877852d0f7e155c00e90db0842058c00b8179009a171c2e485cf21d6438497b842d03ea1f5c10d8eff11e2184c8458f4101fa27a2028c01d21b614bc00b80051f7e59b4028842f086a160486e90e121de57f4248881b10ce57b4875949928320494141863527dd014617e801700b643ac00e90db0a5e05e40028fbf0a9602e487790dd0bd60eec87082cb0922206c43395ec803b14bc00b80051f7e0144219966d1fb6046c02d90eb003a171c2f590e121de01842a590dd092257b4433886910361ef442495ef02920ee403696f508965692030c2fd00a1007600b8051086605e400e405b82f2179c00e4051802e00147df90e721de155c1e3806100a255bcb3690e100b63f6a028c061000a439c29780171f7e43ac03880511dfd01c64f8876f248e31f2030c0050aae0f1c00b80611dfe018c47985ec80c30014873852f002e3efc028d66d044e3f6a019d66d002d008eb368fda802308a411190390022419a00bcffb21de005c2e385d30ba2438487384350799007605c82fc802f01ac00b80051f7e3fec00c801d0a5e569cade8fda803b3fec00c801721de05f40028fbf1ff604fcad382fd00663f6c00e893b21b9007621780c524e1005e112806a800b001400b82250016008c01340058016001401180171ff6551c5118f851d4e3f6a005c0171ff643bc2e890e70ba6438421a80230b8e02b2002c023002e3fec87780050ba617342e890e121d6439c0bb8098800b008c00580171ff600148738177003a469440a8591108a10cc21a90dd21b6438487880510082288c0aa80c31fb600c44808441045a088c7a0908b0f22419a00ec00521ce005c7fd801900e2018421781770046005c7fd954714460554603818f1f0a3f6c019802b025204ac06282a92a9621dca55801d061e4baa038c0171ff6006400290e702ee008c00590dd00a2027c87084192a8e05540618f85006606f495a803d0f9a1f4c22581c510562124b7a84cf21b60eec03883f6813f005c7fd8019000a439c2f280c3000a439c01180171ff606f43e687c52a8e288c067401981f200648704005802e158411280171ff605b42b08023001643bc12883372a8e3e14bbb851b21d6027c86e841b0a660abc42e8863105621241fd83f5077255bc00290e0813f4dc4466914b2a8a0aa2011d0ef002e3fec01190e70ba203fc035400581f2001426780718c8a43c2011c54d21ba15242a780ff0a5e005c7fd90ef0222030c04f85d30b9a438487580a50046105c12190da804743c421a805102ee005c7fd80712166008c0b88f85000608b451540a581e208f477f4071845e) (q (ReplayFast.packedGroup 6 0x85c2dd86a305a21b7402d81f9087a5c4c0c380b902b605dc098816f0126009c1f686931fbd016e0fe8035005a5b3c98b949a80af16c404a4055871625b2028c0051499013e044808c809b07ac47f404b8bca0872020c3af000a0ec201ec393112500e636782aa8067005400f82b9056e00dc009887b0ea605f43f5803c8027007c00283b10726004a008c01105720adc01f801f006e0054019817d0fd600f4a0c40338022001400f83b104b6007c008887b0025004601f801f002a0adc000839d0082004405d8a2302ee03f40aa84330dc200c4094931303fa052a008c033073a0ae415b801f006e005400080750072012c30d8010809701041ce82b7003e0ad4000872521f229440f391f1070900ce025839d007e001400f82b52dda00cc0bb8d7900e9012e1ce8005003e2eacb69898722f100ce35182b701fa00cc21996d10db9010601f82b7003e05f401989872a3a569c2d2403f803e1d4a01bc1210ea5007e15c80df003e1b84a8e83a1074e00fca9e836706d61bf43818709025a1d2c97c8036807f0d0c1d38012803f0d2c1d38015056e00040028143037e078c2dd81ee802b0adc15c87350416005406f9607003e10b42aa401f8e6a0ae415b820b002a1d2c37e82b501be50748db83a1074e4c041b0880703fe14bc00080050dc20d9c00f83ed0095007e39d845d1476433c7fc90d12062419486a816d01f200fc114804f2bf5005615b82b904161d4a009c00100390016002817928c60eac14c810b000a05e40ea81b50026010400a4013816601040858299000a05e40ea83ab075a0e94923813f1c2230bc084801f0b7608dc4ed83e300250106002817907560eb41d291b12aa604fc00982c90de500f69898012806706fc3a9401f94ba260a002c3a5075a00cc00f8a5d05120eac002813d06d100161d683ab00ea00cc412801f000a0eac1d283ed056a1d9c18e80410eda4c6c33c86152cd2006a00fc03307da01d41d58005074a43e401e8367075a00cc412958f0216071c4ed82b505021d9c18e91b1000201043b7931b0c2a11c402688cf20a2007c08b8f1c809b006c1ff924880830e2c06a403d875a0eac03a8033104a43e41d281e70f22483c0f382cf008204b40db40338756001403a81c70066042c1d683a5217e0b740268233007a066c7e491090a7e14d429e9103176243ea01ec033075600141d683a5217e0b7403a82991fbe01ac01e8fc9040614fa01ec3ad074a42fc1d5800505ba059c0d0803c809b00cc1d58005075a0e9485f82dd02ce01d44c1828903423f7c01ecf45013a1a4a019c033007a0eb418b8f7e80673dc41d28f8d07560eb4412958f00650106094813880670eac002803305123d741a883ad1efe0e9487c836b060a3dac16d8b06807b0e947c64033874a3e347ad83ad00f9009e50180271ede0c6c7ac402786320c5c7aa40119412004200ac31d0029008ea568c18803b0c7400740198d5a0c5200bc021049100561d5800e8027074c09f80312cde0422008d06f14123f1418d90b8801f004c00280a51ff5001600980151e8203a477f80ef21c201bc00790e7000a3efc0088f8502260574877897f0a5a1f0c43280170fae43aa00bc5c90bdd0056a5280131dfe03cc84580051f7e0eb485983a50331004e00790e70026005402890e0802b005400985c7001e439c0028fbf00223e14877897f0ba217247fd90eb021a0374a374015801e439c00990ef0b9e438408185d11ff600144bf8fbf00223e14089815d007a013429687bb0f7e1ec400b8795002a5ddc09b40158862005200bc00f21ce00147df80111f0a044c0ae856f026d005610d817502fe0242009c00f21ce00147df80111f0a044c0ae803d1d2e005400b851f0a22004c86e841b00321ecc4309653026a15f415f8875137e0cd411492ce803300447c280051f7e05743e88847003206f47fd4019801e439c0088f85002a005c28d90eb003243842f4806a8033007400c8fda803b003c873801321ba106c00880051f7e3e1408990ef092209bc26780e10c8643c200cc4b9001e439c00990dd0836047c26584cf004212bc35d89ca8027003c87380111f0a005400b851b21d65ddc0028fbf2b92112c239847d21c23bfc2128019003a3f6c009879f108e57d42658f41091e076a009c00f21ce00147df80111f0a057401e88612ca6004c2be401d8226570454d852c80330044007801721ce3e1428d824e802f00147df801128de3e1200ac00f000a25fa009c33521660eb400a400f800a3efc0088f850226057474b800f0b8e004c7fd8019002e55cc0de87cd0f9e1ee43d888ab135213f439082bf066253943fd82e5045243c200ac0150005005e00780131ff600642e380051f7e00447c2811302ba00f402681bd038a1f3400e87b921c222ac2f2852f21de43ac29e963f21ba436cae484d326e1004e14c800f801e00147df80111f0a004c21790dd002e22ac29e90ee802f43c487080051f7e00447c2815d007a1efc3dc87cd002e23040e6822d2166422c1d68d2b1ff5005e07a80ef043e3bfa009c00f21c200147df80111f0a044c0ae80170302004c2cc852f0e7605243e087bf1016009c85980230636419c03b800304560cf2013c0051f7e00447c2815d007a013408c800321e203ec213860c804700147df80111f0a057401e804d21664bac080800301f6) (ReplayFast.packedGroup 6 0x3144a0a860b00860a7c802829306e901e614c83a9001e01e4932833f03f60c7203cc0750e7605fc1a682990752003c002832f00fa0c54628869b0e1e580449b80790eb101f61d1877d27964e3c4e5837503ca289a03bc291144e0dd2039c8d711ca4e12038c6fb0e024d1c1f783190a8501be42688512292235c9c2406d80b61d4a033c24d11320a3414b405583b602ac285916a803f28dc7a78b82801b0d8406680012fc20004066806b001a061401389af003e0e1c1ca837500aa1c6c03389c330022caa02ad1d3165d007e000800d030a26bc00f8b85165e0c7402a401f819a01ac00f80678b5216b42d797b31665007e066806b004e1c6c4d787350a060004bf08981031a035438382cf027207a40068b2b300214341f685c12cd22c7a006c503001a007a031c60b098a0922030c2dd004d016e0e8821909da13ac06f403f802207442d485f10be613b401f405786920d2c0a18122807f48fc01d858b0b3e037c4c3403b8bca00de00886e480672cb41bb8b86804f015c013803b006601ac01f8b170d8a00dc02d88e30f0e4eec58486a32dda20f496b405b806601ac02b803722da2c3c2df877924c21dd41c38b150d7e0dd403a916b0362097c38496f2806f00fc58b803300d6009c01d870f00ae123c48a89190b52016c587856b0b7e21c42ee85df00c21de43ba86bf00ea00dc1ba40618e1e239403088e280b7016c03a406190fa1e1c9dd88ac80b7015c013844300dd00ce02d8b0d007616cc5848db111a245240308b1700664812030c0270076015c58685b3161236c446c92b900c22c3c9fc8285162a4d1458940618b662c2402b8b0d004e00ec2b28cd7050a2c4a02dc057004e1cec221916d007e2c5c36284db0bda17cc60f81810b2900fe013803b0e1e1d5c358868d00ea00cc8f489af063900ee0138057163600ec98e90a10b6a1bec5878b0d2f32159458b89f526ca2c2457c8b128077009c01d85b7161201ac5868057007e4fe458a8c7116264c7c72a403f80d6009c0e18b0e8077015c01d8b17004e01ac8b68b0f0ad61cec586858f26ca44cc1b28d08807701ac02b916d161e16fc013856b17922c4c30c837f1ca9009e58c802700022c6a013c05700b62c643ab807522d600ec5868027007e019cb11403f961a1d5c02b806b00c200fc58b405b9632015c0008b1b00b601840008b1b03a2034a02dcb1900022c6c02d829901a5016e58c8001162e01ac586803f9636015c4a88b0f007e01d202bc05716360804031805b16122c2c03585d91619018e72a805b1612015c58d8021162e1a842da97990dee2c343958b1300c6111c036979f00e901b60108b1716162c3c2e184fd0aca194458a81470816582a031c05b1612015c58d85b500422c5c3508dc080b7015c58d805b13ca01aa02dc0571636080402b8b1b0b6e2c2c72a84671ad2239c44a8b1707ce4c7c589405780da016c5878063087e015c58c807500df157472a4057ad06015a031c05b161e01b40378063163101be58586bd00de23448a4807504ea3952037cb091b622c32031c1ff00ad016e02d8b0b00de01ac031921280df2c2c0368b0d0eae1c640378b091a0e604a037c5c3005e2c64bf8856511ca21646708cc9162901b658b8b0b00422c240369683161e170c34687570d7a2c3438c937f063a5d5c03a406d962e2c2c0358b0d00cb170438c85ad0a19018e471878729622c32030c6c500d62c3438c85ad00ae2c3c2b185bf10e2110c8bf84b917ae2c2466b8b130d3e1a1c13c868103c2451a02bc001161a015c585916d17ae16ea02bc06b16360184584805707a60f649898b1280c301ac2e08b1b0e3216b4351801125be2c5493088e30f0e3332019c03b00e9009e01f8b0f1636009c58b8951240a01ac47187871b62073c9ce8b08804f00fc5878b1b0066009c58a40338d92251c1f780330b7e01840354027804e01ac2c580618b1a136c0d540278e3216fc8f2802712ca2c2201fcb1b0e3200ec9fc8b15007e160c03585ad2456016e34d8ad8807f2c6c01d87350e3245b428185a90ab260045258b1680770e1c4c2838b160d00de06d838b0e1a2c1a019cb1b0e32009c035802f050a341c63b93e6804f3a848d1400d801a1cd42ac819b044a06a40a68011076a0d24006800100d6215c1a381e30b75007e000800f03260d8418e401d967e00845c24015870a0072009c0130686010400883b714221202009c34300221b9491f89870026012c2cf401380220d0c1be80b30e9a1ccc01d8371002656dc3628665048a1b4458f401380220d0c00983b5070e0df41b88001003e0a5400a807318e5007e3328b2e802b0a5446f875e80270d0c00886e50ea60d8c0824011856a000400f801101b2004c1cc83850081004e06c801100020e140094011802a004415c82b7003e00dc53940158166004400f86a30066005436c847308d21d3498986870e06253c1854015856e007c01986b9004e005400282b9006e0ad404182170ea64ed4035839901c500ce00f801505720adc01b803f0066579c3a9403f8fd61d4a019c6a3057210fc243817b2c8d009e00882b9056e007c01b8001006600fc2dd86a3004e02bc0be95e70dba591ca4d40278066004400a82b9056e007c01b8001007e16ec041843f073a02cc15a8bd7130e1d34381830b004e1b6c2398081129d009e381830b1466)))) (q (q (ReplayFast.packedGroup 6 0xf60008384807700042dd403980022dea01ac0a7141d00ce0009600805b16fc01640318e3a1bc2016c38b2c8a45943bc402ba2924ec43cb4023807601b200fc03b0289006e0668074801f1a34064400b81be0ed2004c86d131d001e0c98074800327d400083750016001c6c7802715ba00242248b1c80130024003c01b00162cec00780070c96081a007c00b167600041ba86bf15ba0a7c0148691114a27fc8a4838d163a09d403a4001801600040078249001e001c00f802700160dfc98f938b16721bf492c833315ba2cec0f889ba801f003c12583911749003e000866d000260643058007003e009c007806b192216dc01185bf2f660912011d23311ca21f4401401fa796536400dc00b00020922007c5b50016003c00d8b1d06fe208200dc94501aa4dba005c007001601f400586fd06fe275c03a400b80164c7c00593390016112c003806b004617f4377802b0036007c016824711ca35a45a4402d8036001c035800b0896007cbcc82470b5225d45ab402b804617f4003800100564fe4018402b80d609142c788bb0b7e3b02011c06b00161a942258007000201d4015869d005a00cc01a82450b7e008c01c83752d5e492201cc2450b7e001c0ec802718aa16a402c4035a7f2085447d83750cda182c031866b05162ca2019c4430d4a1b14343803322b208540c88407240500ce035800703860912016c00700d60004016403187922ca2015c00118a1008e59582e71641002e011800b000e0004015806b00622d542ec8b46806301ac2fd802d86ba1af46b485d911ce2c84c028ae0803f007c5a5402b8046002c00d85b50ed65e64575867716962ddc595824123de17ec645824511ce484a011c00b06fe4964a78800700362d2c035801f8bb22d62007c0a1000d002e003800100160e0c6c78cb9066e007c347800f16aa31b403f80d6803f2ddc5ac8c7116fa4fe45b285bf22862134429914910aa232c3bc93d90632252a005c0750016001c0138001066e007c0118c91009a26bc305819504d21afc1f681ba804700045ac925906fe19b200fc027001e2d5432594e3115221f4b42400f898a1a3c31797650cd62d849fc8b7480174cdc33b85b503ed001e00389450002536458c86a913464c842db843f06e21bec3959179030a03545768b7904820b041ac881325721fa48af94d104cd001e0008007165a0dfc0fd8074800f001c0008aec800f0d3c000800b0d3a2d6c0038d8f177632cc65c8b8316f216a45b8801b098a1c741ec8509007209149fc8b7e800f00045ad800b069e2c640038b7914ae21e48cc86670cb9001e0008b1906e6002c120834f26ca16d45b8800700ea1cac352869d0cce197440987e9240607b4130917d053a57249248375053e4b9c5c1400b80022cf2003c001000e2e0c0108b3d00160004a6c8b1915da2e24921980304b1002e00080071706008459e89451659001e0008007165a00262668074800f00045768001169a0d3c2e08d8f1632199c08e4005800e001400680090082067c1c9850329ea45a4a7580788013007c1d1800d000e003c0028009038e072c03b800b142e000c12e8077054a3b649888f0504e2077c1ba80352a91007e1d1800d000e003c00280030012071c0e5857f003e023c01e82a5001609747828ee706a2008c596401f8396071c04882390746002400282a50086002e0118aec800f071c00281cf00120ea41af800b06fe01ac00385570056023c1fe8401085a10ac028835d267a182c00f80528057071c00281cf00120e7c1d4835f00160e0c003837f004e554c0158083033a22da015c66d00d60fb43338c91005644d2003c37f000e28b4305400b800a0ea4004835f039e01ac1cf800b005a26bc18a83710a0617041ae916922da06142d4808106ea0124bc388db165900b61af806b135e0fb4015c5c101020d72005c3a900120e7c61540098342068c0028077034606840cd8005038e002c1d4802d0066551c0aa8009006200ac18594692376021c4754033809e068c0d08005046251a401991ba809f3844005802d03360ea40af830a806700d40fa402d838e068c00583a9005a06840cd81cf000a072c01391a707da00cc8dd84e10112053c0278091041a019a044c1550e5a09142df806a806700140d081a3033600b401983ec810f1a14073400b80160fb401640678eca455a027c08f006a5e8c9a6403586061b2c10787370802019c02781270aa900ce10788eb0d0a0934073402d800a06840d1808700160dd40e3819b0682010411a946903ca08441b58035005a00c40f38033000204fc462834c8067005409f830c8017068c02081cf00d606840cd8005038e5b6c1488303046a022400a834318a2002c0118032811300049f7834c810f021c00281a103460ea401391a7010742fc7c682df207e563c1488082810f068c0d081cf000a072c04389fb247e01ac221809b22123d1478290fd092a0b349b64087833602cc2d391570e02226a041c34106e902060d787db117101e600b860a80b31cec305824500c61ac42df856b00b1008e03c800507520e8c01192590d4234cc8c6807d81420352011c73b00f205fc14c800500fa0ea41d18003069a15dc5469265047208d4040860b004602d45754081800a02043b680a1130a0352040c6a9052613e41f6897280fb0ea48d883a300064fbc6c794d90702) (q (ReplayFast.packedGroup 6 0x1d4402697b711462e5415384c91845009692188e90f1616fc2ef85dd0992317a00cc11b248623a43c588e510b221442df862f0ac6468c2c985df078213242638c5f06f61f3c9b5840e802f000400980430012000c12086b100d6490c47288590b7e16a4027856323460fbc4588017026633849cd804c802f0614b8d40138012000c035801186ee00b2001c00100d6014c575895115c10006019800100a6004c38b8375302a2b9a000c0330dd601ac004803d06e2006404080170b7e002c008838b0ef20d0c0018c110e06010412e9177072a0094000932b18fa0fbc295403d805a0022019c06b001200cc1ba8013005a005e00480170031004e01e800915da19940098080806700f40358009056a00fc0298aed0eba0cacc0a85bf06e2020414a8c1100664f9a01fc2b5001200fc1b880190102002c1a18c110e0601048bb839500ba05e491b810d035500fe004802d00d500f60508008806316b438c806f0a4d007e00480530266090401e8081009e00241c5884111ca2164120803d0b8613f401883f3009a4ddc00f8066807b0e2c22291f8806f0744008803709d613b406f83b7007a004c1ba8cfb00e900ee6618375071a04cc02c85c31082239442c976106b6013c01a846f0aca3384361804c80630d0c27e932a80471b342d99527273a5b5402a96dc80431ba49e3401f8bf600c2007c5ad15c1002e005800f002e002400f824506c2009cc0a803907160044029803d08be0114b3d8749072a1b946f583b6803f022c03a838b004604cc5098052802f01ac00483750026009c03a800d048a16fc04084a4801f00244c0808a8017002401f81ff005e09140e8801f0022015c1db8371001601245488b3280170744008801f00ae0edc1b8800f007e002c00b871706a62a4457040178022074400f803f00ae2d541db83711521003e008872726264c0437284330e9a13b406f400b802207fc161800b00720a14c0a8cd3010e0dd2005c03f00da1584274804e8013005c005800f007601ac02580090e8e086402d834906962cac0b08021163900260328245001e012c3998b2900162c7c1f985c300a2017c0048b2b2466343c47280691641017e0328245001e1ccc594800b163e01441908b208013012c007803b00d600fc3998b290016014400493a1164d012e028803b00d6003c00b80d30016012c58e80211656015c00780d50e99012e01d806b001e002c58f8065048a170c35e805101aa00bc595868d16421c649bf874d0686020200bc03b053201aa005c03b00d6003c0058051002e0394a6a8074802f00ec035829b001700ec035800f09b62cac358805109a62c749e984d709ba12e45908db111b2234444a91490dae481414e8075070e073c005400f807601ac0288b2d0e1e018458e869900ee017c25c84db0096135c59586b1002e47a48a6800f11ae192c129864310b221f4593824516522c848b5856509fa5af49c6807080bf00ec0358075039e01dc0308b1d00a22cb438780d50432017c59082452e5a36c468988d7164e324c22197150ce61a7c256837516562b6cb5f823f002e0a7c03d407780ea00ec0358061163a014458f8021165610e435e8b2d0d321c3c56d801b048a170c766937f0d160dc49f2837480c301d401d806b00ee2c7cb6a84d306ea01845958adb053e073c10c805f148e293c15d800280c300ec030806a80ef2cb403b8051007601ac04a809680ef01d40288b2d0e1e00ec0358077163e5b5404d83ed2f09026e01d809700d501de01d806b00ee025e0308b2a80ef0144596870f007601ac41b88d12292484cb41824480cb00ec00d806a807701442e38b2100ee1c6401d82450b7e095c27e856310e201bc8bf80731656148c25c885907a6468c1f78065163a1a8c21f848715b652949ef81c911a2582458f4065964200ec12285bf00a21c642e3807700e621648d183ef10e245fc25c82571656406c58f8443038100ee0288b210e32171c03b880500ca2c8402887190b8e01dc9fc916d165200ec35184d515b61a6c04b922b05620fb2032c5c700ee2c840288b2b01121a340328b2d163e324412981b2812f2c8402894b111a2452496b8d69163d018604c8b1f2d060914028802f165a1c3c90988e30f0e01841938ada80c35a0c1228b2100a200bc596870f06e2159427e835b07a6026458f921311ca214443e8529012e01843a2409981525d8204bc0b100a21c3c1ad83d316421594b5e84fd08c614a204ac097004e02c4346801701660dc400d8245242623944b4887d164e1a9c59096bd08c65f9200bc0950e76005c0508097004e0dc40588b1d164236c4b9688d711a2214443e914901360264122409b934a118cb5e40998d621ddc38793f90c05025e1688080812b0284028409380ea02844d78050812301642278b2c811f459ca238ae0811b190c34697fb07d20824445862b119217544cf408b94e2009a044c00d00e9008e008839512f1002601f931304f2008c8ef91bb07890006000886d0bce0022000d5a7000100260bc94630b4100060008008802b000400a40198002006200ec0010039021e00081068107000418a408180020c7203fc001027501f6000898e80f300043aa4077800231ca033c0011109018e000895a80b300045c3405380022bba028c001165d013e0008b5c809b00045c0404980022cfa021c0011709) (ReplayFast.packedGroup 4 0x588a000c013000200541a1800907960dd403a81cf03ba0892009c0030012182c62880a10121004600880830006004402180790d6200240298241089600042e3801f091e0e2c46388b111ce479c44a8023001209041ba829f17e200a425986d68023000c004801115c2113c5ac401180121c645d78011002a0d0c00480030e3213f4575875d240a5e1416188e511c65d4c459807f0bf61b54573401198a2004c0044003802e000c0088082802f00dc000401180020024008866d00270ddc1e8401195c22bb456e87130b62344cc098ae7050a2b7a001c0010012330c01784e52ec202641ad8375006a00ec237838d079612a4361978715da2b7c2b28ae911ca170c0dc40018002000c004801109162eba008c0830003000c000806b0022004c02180790012010c921838b0586239400b804d279e13f40274017a486239c8f38895002e0dd447288590b7e26ac1f791a3009d005e14f972f113a02140268205055204ca009c01100062ebc0044011800601ac0048011002600e438e804e8027002400182410002004c02186b11162005c03580130002010c921807900121ba400182410d62239c44b80190102257a00cd24311ca216403c85bf00324894027401986860b4492188e7111616fc03186090e76006439187cf004a15842b685690a6e))) (q (ReplayFast.packedGroup 3 0x3c0474017802e006c03580b3058a4f2c2098bb906ea2d6c0468b56802f0224336400f86f2003c023400d802201d2005c0830003000439a800b0019003e035800f00a5004e1bb80a2801b00345ac40058166001440881af24920b1c2a8400d8086004c2d68719001a13f42b185bf136e00c4438807322fe216407c85410226005c15f837a802f01cc01588b511a20082006cb6500ea26bc006860a802701ac03a89af039e032c0004011935e000600082448007024c02c40018012000c008800100a62bac57088d315b90006009801506860044001800904820004021801d0d6236144588371030a45a43848701018e) (q (ReplayFast.packedGroup 1 0x40048c51002600141ae86bd0785000e00680070112000a003c00f11a2452400388c70011001e00d8503000e01f2007c68d003601aca588017004e) (ReplayFast.packedGroup 0 0x1d40008003135e002a000c075002201d400083930305000603a8003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40102 : (runProg 6 (evenMask 217) (s40102,get4 s40102 0) p40102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h63 h64 h78 h86 h91 h96 h106 h109 h111 h116 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s40102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R (R Z7460 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z915 u86 86),Z4298,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1799,(R Z5027 u15 15),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6078,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z166 68),Z3782,(R (R (R Z7632 u64 64) u116 116) u128 128),(R u68 Z166 68)⟩,⟨Z1162,(R Z4583 u106 106),Z1162,Z1162⟩,⟨Z1970,(R Z5178 u86 86),Z1970,Z1970⟩,⟨(R u117 Z2747 117),Z6493,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3967,(R Z7789 u116 116),(R u68 Z366 68)⟩,⟨Z1331,(R (R Z4780 u14 14) u78 78),Z1331,Z1331⟩,⟨(R u57 Z2093 57),(R Z5378 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2937 121),Z6848,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4113 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,(R (R Z4896 u14 14) u78 78),Z1533,Z1533⟩,⟨Z2273,Z5722,Z2273,Z2273⟩,⟨Z3319,(R Z7134 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,Z7503,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4394,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),(R Z5067 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2610 u116 116),Z6186,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z193 1),Z3808,(R Z7679 u111 111),(R u1 Z193 1)⟩,⟨Z1189,Z4665,Z1189,Z1189⟩,⟨Z2004,Z5226,Z2004,Z2004⟩,⟨(R u117 Z2781 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3995 u14 14) u78 78),(R (R Z7822 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u27 Z1355 27),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2154,Z5525,Z2154,Z2154⟩,⟨(R u57 Z2956 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z736,(R Z4162 u86 86),Z736,Z736⟩,⟨(R u96 Z1637 96),(R Z4926 u15 15),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R Z5768 u106 106),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3376,Z7193,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3686,Z7542,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z4486,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5108 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2669,Z6322,Z2669,Z2669⟩⟩,⟨⟨(R Z254 u14 14),Z3858,(R (R Z7711 u64 64) u128 128),(R Z254 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z4737 u14 14) u15 15) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,(R Z5273 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2822 53),(R Z6677 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4023 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1432 96),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2212 u59 59),Z5553,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3073 u59 59) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4197,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1672 1),(R (R Z4969 u15 15) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2409 63),Z5800,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3428,Z7257,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,(R Z7585 u111 111),(R u4 Z146 4)⟩,⟨Z1098,Z4548,Z1098,Z1098⟩,⟨Z1948,(R (R Z5150 u86 86) u106 106),Z1948,Z1948⟩,⟨(R u53 Z2724 53),Z6406,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z330,Z3881,(R (R Z7758 u64 64) u128 128),Z330⟩,⟨Z1305,(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),Z1305,Z1305⟩,⟨Z2067,(R Z5330 u106 106),Z2067,Z2067⟩,⟨(R Z2908 u116 116),(R (R Z6747 u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4044 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,(R (R Z4870 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2242,(R Z5665 u106 106),Z2242,Z2242⟩,⟨(R Z3183 u61 61),(R (R Z7081 u64 64) u128 128),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u65 Z843 65),Z4245,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R (R Z5002 u15 15) u106 106),Z1744,Z1744⟩,⟨(R Z2478 u64 64),Z5962,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3521,(R (R Z7382 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3583,(R Z7472 u116 116),(R u1 Z9 1)⟩,⟨(R u27 Z935 27),Z4306,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1808,(R Z5040 u15 15),Z1808,Z1808⟩,⟨Z2560,Z6110,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z170 68),Z3787,(R Z7649 u111 111),(R u68 Z170 68)⟩,⟨Z1169,Z4604,Z1169,Z1169⟩,⟨Z1974,(R Z5185 u86 86),Z1974,Z1974⟩,⟨Z2753,Z6502,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z3976 u14 14) u15 15) u78 78),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z373 68)⟩,⟨Z1337,(R (R Z4787 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5384,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2944 121),(R Z6861 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R Z4126 u86 86),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u27 Z1564 27),(R (R Z4904 u15 15) u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2278,Z5735,Z2278,Z2278⟩,⟨Z3335,(R Z7142 u111 111),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,Z7514,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4402,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R Z5074 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2634 u59 59),Z6210,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u65 Z208 65),Z3828,(R (R (R Z7687 u64 64) u116 116) u128 128),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),Z4678,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2013,Z5232,Z2013,Z2013⟩,⟨(R u117 Z2787 117),Z6630,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4005 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R (R u27 Z1365 27) u59 59),(R (R Z4821 u14 14) u78 78),(R (R u27 Z1365 27) u59 59),(R (R u27 Z1365 27) u59 59)⟩,⟨Z2160,Z5530,Z2160,Z2160⟩,⟨(R u121 Z2976 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z743,(R Z4166 u86 86),Z743,Z743⟩,⟨(R u96 Z1644 96),(R Z4931 u15 15),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2348,(R Z5775 u106 106),Z2348,Z2348⟩,⟨Z3385,(R Z7224 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z4498,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5127 u86 86),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2675,(R Z6338 u111 111),Z2675,Z2675⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3862,(R (R Z7729 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),(R (R (R Z4742 u14 14) u15 15) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2050,Z5282,Z2050,Z2050⟩,⟨(R u117 Z2844 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4028 u14 14) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1438 96),(R (R Z4854 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2219,Z5566,Z2219,Z2219⟩,⟨Z3094,(R (R Z7021 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z791,(R Z4213 u106 106),Z791,Z791⟩,⟨(R u65 Z1692 65),(R Z4974 u15 15),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,Z5811,Z2455,Z2455⟩,⟨Z3445,(R (R Z7264 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3754,Z7597,(R u4 Z150 4)⟩,⟨Z1129,(R Z4563 u106 106),Z1129,Z1129⟩,⟨Z1952,(R (R Z5154 u86 86) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2729 53),Z6430,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R Z7763 u111 111),(R u4 Z335 4)⟩,⟨Z1312,(R (R (R Z4763 u14 14) u78 78) u86 86),Z1312,Z1312⟩,⟨Z2072,Z5336,Z2072,Z2072⟩,⟨(R u57 Z2916 57),Z6781,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4056 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u125 125),(R (R Z4874 u14 14) u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2247,Z5675,Z2247,Z2247⟩,⟨Z3204,Z7090,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z854 65),Z4266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),(R Z5007 u15 15),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2495,Z5978,Z2495,Z2495⟩,⟨Z3531,Z7402,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z7483 u111 111),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),Z4378,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1816,(R Z5049 u15 15),Z1816,Z1816⟩,⟨Z2583,Z6130,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z174 68),Z3795,(R Z7658 u116 116),(R u68 Z174 68)⟩,⟨Z1176,Z4612,Z1176,Z1176⟩,⟨Z1982,(R Z5198 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2757 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,(R (R Z3982 u14 14) u78 78),Z7804,Z387⟩,⟨(R u27 Z1342 27),(R (R Z4792 u14 14) u78 78),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2140,Z5399,Z2140,Z2140⟩,⟨(R u57 Z2948 57),(R Z6871 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4142 u86 86),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u96 Z1581 96),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2290 u106 106),Z5745,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3352,(R (R Z7157 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7522,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4412,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z5079 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,(R Z6226 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3833,(R Z7695 u116 116),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),Z4686,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2026,Z5255,Z2026,Z2026⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R Z6650 u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z436,(R (R (R Z4009 u14 14) u78 78) u106 106),(R (R (R Z7842 u64 64) u116 116) u128 128),Z436⟩,⟨(R u27 Z1396 27),(R (R Z4838 u14 14) u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2190,Z5536,Z2190,Z2190⟩,⟨(R Z2998 u106 106),Z6961,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4174 u86 86),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z4935 u15 15),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2365,(R Z5781 u106 106),Z2365,Z2365⟩,⟨Z3413,Z7242,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R (R (R Z7566 u64 64) u116 116) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z4506,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R Z5133 u86 86),Z1935,Z1935⟩,⟨Z2680,Z6350,Z2680,Z2680⟩⟩,⟨⟨Z304,Z3873,Z7736,Z304⟩,⟨Z1288,(R (R (R Z4747 u14 14) u15 15) u78 78),Z1288,Z1288⟩,⟨Z2056,Z5295,Z2056,Z2056⟩,⟨Z2878,(R (R (R Z6710 u64 64) u116 116) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4034 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1450,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1450,Z1450⟩,⟨Z2230,Z5573,Z2230,Z2230⟩,⟨(R Z3102 u116 116),(R (R (R Z7035 u64 64) u111 111) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u96 Z803 96),Z4226,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1706,(R Z4991 u15 15),Z1706,Z1706⟩,⟨Z2461,Z5843,Z2461,Z2461⟩,⟨Z3471,(R Z7287 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,(R Z7602 u111 111),(R u4 Z158 4)⟩,⟨Z1137,(R Z4570 u106 106),Z1137,Z1137⟩,⟨Z1959,(R Z5161 u86 86),Z1959,Z1959⟩,⟨(R (R u53 Z2736 53) u61 61),Z6458,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z345 4),Z3926,(R (R (R Z7768 u64 64) u116 116) u128 128),(R u4 Z345 4)⟩,⟨Z1317,(R (R Z4768 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2078,Z5356,Z2078,Z2078⟩,⟨(R u57 Z2927 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4084 u15 15) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,(R (R Z4886 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2254,Z5691,Z2254,Z2254⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7106 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z882,(R Z4275 u106 106),Z882,Z882⟩,⟨Z1770,(R (R Z5015 u15 15) u106 106),Z1770,Z1770⟩,⟨(R (R Z2503 u111 111) u128 128),Z6002,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3539,Z7428,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7492,(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4385,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5059 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2606,(R (R Z6165 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u1 Z181 1),Z3801,(R (R Z7666 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1180,Z4651,Z1180,Z1180⟩,⟨Z1995,Z5204,Z1995,Z1995⟩,⟨(R u53 Z2761 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3987 u14 14) u78 78),(R Z7812 u111 111),(R u1 Z396 1)⟩,⟨(R u27 Z1347 27),(R (R Z4796 u14 14) u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2147,Z5405,Z2147,Z2147⟩,⟨(R u57 Z2952 57),(R (R Z6880 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4150 u86 86) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z4917 u15 15) u86 86),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2294 u106 106),(R Z5756 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3359,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R (R Z7530 u64 64) u128 128),Z35⟩,⟨(R u68 Z1010 68),Z4471,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R Z5084 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2663 u116 116),Z6298,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z238,Z3840,Z7701,Z238⟩,⟨(R u96 Z1228 96),Z4722,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2030,Z5266,Z2030,Z2030⟩,⟨(R u53 Z2818 53),(R Z6666 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R (R Z4013 u14 14) u78 78),(R (R (R Z7850 u64 64) u111 111) u128 128),Z464⟩,⟨Z1409,(R (R Z4843 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2200,(R Z5544 u106 106),Z2200,Z2200⟩,⟨(R (R Z3050 u91 91) u127 127),Z6976,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z758,(R Z4181 u86 86),Z758,Z758⟩,⟨Z1659,(R Z4945 u15 15),Z1659,Z1659⟩,⟨Z2388,Z5796,Z2388,Z2388⟩,⟨Z3422,Z7248,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4537,Z1087,Z1087⟩,⟨Z1942,(R Z5141 u86 86),Z1942,Z1942⟩,⟨Z2690,Z6366,Z2690,Z2690⟩⟩,⟨⟨Z322,Z3877,(R Z7746 u116 116),Z322⟩,⟨Z1296,(R (R (R Z4752 u14 14) u78 78) u86 86),Z1296,Z1296⟩,⟨Z2062,Z5303,Z2062,Z2062⟩,⟨Z2895,(R (R Z6730 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4040 u14 14) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1472 u61 61),(R (R (R Z4864 u14 14) u78 78) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2238 u111 111),Z5657,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7044,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4234,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z4997 u15 15),Z1729,Z1729⟩,⟨Z2469,Z5860,Z2469,Z2469⟩,⟨Z3491,(R (R Z7342 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,(R (R Z7617 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1155,(R Z4577 u106 106),Z1155,Z1155⟩,⟨Z1965,(R Z5173 u86 86),Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z6474,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3950,(R (R Z7775 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1327,(R (R Z4775 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2082,Z5366,Z2082,Z2082⟩,⟨(R u121 Z2932 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4096 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,(R (R Z4891 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2264,(R Z5710 u106 106),Z2264,Z2264⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7120,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z899,Z4289,Z899,Z899⟩,⟨Z1789,(R Z5023 u15 15),Z1789,Z1789⟩,⟨Z2507,(R (R Z6026 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3550,Z7444,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7461,(R u1 Z5 1)⟩,⟨(R Z916 u86 86),Z4302,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1802,(R Z5036 u15 15),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6082,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z167 68),Z3783,Z7637,(R u68 Z167 68)⟩,⟨Z1163,Z4595,Z1163,Z1163⟩,⟨Z1971,(R Z5179 u86 86),Z1971,Z1971⟩,⟨(R u117 Z2748 117),Z6494,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z3973 u14 14) u15 15) u78 78),(R (R Z7790 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1334,(R (R Z4781 u14 14) u78 78),Z1334,Z1334⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5379 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2938 121),(R Z6854 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4116 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1539 96),(R (R Z4898 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2274,Z5723,Z2274,Z2274⟩,⟨Z3323,(R Z7135 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7510 u116 116),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4397,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R Z5069 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2611,Z6190,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R (R Z7681 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1192,Z4668,Z1192,Z1192⟩,⟨Z2007,Z5228,Z2007,Z2007⟩,⟨(R u117 Z2782 117),Z6606,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3996 u14 14) u78 78),(R (R Z7829 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u27 Z1358 27),(R (R Z4817 u14 14) u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2157,Z5526,Z2157,Z2157⟩,⟨Z2972,(R (R Z6931 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z737,(R Z4163 u86 86),Z737,Z737⟩,⟨(R u96 Z1638 96),(R (R Z4927 u15 15) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5770 u106 106),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3380,(R (R Z7201 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3689,(R (R Z7545 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),Z4490,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5109 u86 86),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2671,Z6326,Z2671,Z2671⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3859,Z7719,(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z4739 u14 14) u15 15) u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2041,(R Z5275 u106 106),Z2041,Z2041⟩,⟨(R u117 Z2833 117),(R Z6678 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4024 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1433 96),(R (R Z4850 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2213 u59 59),Z5555,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z7007 u116 116),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4198,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u1 Z1677 1),(R Z4970 u15 15),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2418 63),Z5802,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3430,Z7259,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,(R (R Z7587 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1099,(R Z4553 u106 106),Z1099,Z1099⟩,⟨Z1949,(R (R Z5151 u86 86) u106 106),Z1949,Z1949⟩,⟨(R u53 Z2725 53),Z6413,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z332,Z3882,Z7759,Z332⟩,⟨Z1307,(R (R (R Z4759 u14 14) u78 78) u86 86),Z1307,Z1307⟩,⟨Z2068,Z5331,Z2068,Z2068⟩,⟨(R Z2909 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4051 u15 15) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,(R (R Z4871 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2243,(R Z5668 u106 106),Z2243,Z2243⟩,⟨Z3201,Z7085,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z845 65),Z4246,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1750,(R Z5003 u15 15),Z1750,Z1750⟩,⟨(R Z2480 u64 64),Z5966,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3527,(R (R Z7387 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3586,(R (R Z7473 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z940,Z4373,Z940,Z940⟩,⟨Z1813,(R Z5042 u15 15),Z1813,Z1813⟩,⟨Z2576,Z6114,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z171 68),Z3789,(R (R Z7651 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1172,Z4605,Z1172,Z1172⟩,⟨Z1975,(R Z5188 u86 86),Z1975,Z1975⟩,⟨(R u53 Z2754 53),Z6514,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z3977 u14 14) u78 78) u86 86),(R (R (R Z7796 u64 64) u116 116) u128 128),(R u68 Z377 68)⟩,⟨Z1338,(R (R Z4788 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5386,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6862 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z637,(R Z4133 u86 86),Z637,Z637⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R Z4905 u15 15) u86 86),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2285,Z5736,Z2285,Z2285⟩,⟨Z3337,(R Z7143 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7517,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4406,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z5076 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2635 u59 59),Z6214,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u65 Z212 65),Z3829,Z7688,(R u65 Z212 65)⟩,⟨Z1205,Z4682,Z1205,Z1205⟩,⟨Z2016,Z5233,Z2016,Z2016⟩,⟨(R Z2805 u86 86),Z6634,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4006 u14 14) u78 78),(R Z7837 u111 111),(R u65 Z428 65)⟩,⟨(R (R u27 Z1366 27) u59 59),(R (R Z4822 u14 14) u78 78),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩,⟨Z2161,(R Z5532 u106 106),Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z6946,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z745,(R Z4168 u86 86),Z745,Z745⟩,⟨(R u96 Z1646 96),(R Z4932 u15 15),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2359,(R Z5776 u106 106),Z2359,Z2359⟩,⟨Z3386,(R (R Z7226 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z4502,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R (R Z5128 u86 86) u106 106),Z1924,Z1924⟩,⟨Z2677,(R Z6342 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z281,Z3863,(R (R (R Z7731 u64 64) u111 111) u128 128),Z281⟩,⟨(R u121 Z1279 121),(R (R (R Z4744 u14 14) u15 15) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z5283,Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R (R Z6698 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z523,(R (R Z4029 u14 14) u78 78),Z523,Z523⟩,⟨(R u96 Z1439 96),(R (R Z4855 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2223,Z5568,Z2223,Z2223⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4214 u106 106),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u65 Z1694 65),(R Z4975 u15 15),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2456,Z5812,Z2456,Z2456⟩,⟨Z3446,(R (R Z7271 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3756,Z7599,(R u4 Z151 4)⟩,⟨Z1132,(R Z4565 u106 106),Z1132,Z1132⟩,⟨Z1954,(R (R Z5155 u86 86) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2731 53),(R Z6442 u116 116),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R (R Z7765 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1313,(R (R (R Z4764 u14 14) u78 78) u86 86),Z1313,Z1313⟩,⟨Z2073,Z5352,Z2073,Z2073⟩,⟨(R u57 Z2917 57),Z6787,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4058 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u125 125),(R (R Z4883 u14 14) u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2248,Z5677,Z2248,Z2248⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z859,Z4268,Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z5009 u15 15),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2498,Z5986,Z2498,Z2498⟩,⟨Z3533,(R (R Z7410 u64 64) u128 128),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R (R Z7485 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z966,Z4379,Z966,Z966⟩,⟨Z1817,(R Z5051 u15 15),Z1817,Z1817⟩,⟨Z2584,Z6134,Z2584,Z2584⟩⟩,⟨⟨Z175,Z3797,(R (R Z7659 u64 64) u128 128),Z175⟩,⟨Z1177,Z4613,Z1177,Z1177⟩,⟨Z1984,Z5199,Z1984,Z1984⟩,⟨(R u53 Z2758 53),Z6534,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3984 u14 14) u78 78),(R Z7805 u111 111),(R u1 Z389 1)⟩,⟨(R u27 Z1343 27),(R (R Z4793 u14 14) u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2141,Z5401,Z2141,Z2141⟩,⟨(R u57 Z2949 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4144 u86 86),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1582 96),(R (R Z4914 u15 15) u86 86),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2291 u106 106),Z5747,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3353,(R (R Z7162 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7523,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4413,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z5081 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2660 u116 116),(R (R Z6230 u64 64) u128 128),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R (R Z7696 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),Z4713,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2027 u111 111),Z5256,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2809 53),Z6654,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R (R (R Z4010 u14 14) u78 78) u106 106),(R (R Z7845 u64 64) u128 128),Z440⟩,⟨(R u27 Z1398 27),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2194,Z5538,Z2194,Z2194⟩,⟨(R u121 Z3027 121),Z6962,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4175 u86 86),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z4938 u15 15),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u109 Z2376 109),(R Z5783 u106 106),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3415,Z7244,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3713,Z7568,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1070 u86 86),Z4529,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1937,(R Z5134 u86 86),Z1937,Z1937⟩,⟨Z2681,Z6354,Z2681,Z2681⟩⟩,⟨⟨Z315,Z3874,(R Z7738 u111 111),Z315⟩,⟨Z1290,(R (R (R Z4748 u14 14) u15 15) u78 78),Z1290,Z1290⟩,⟨Z2058,Z5296,Z2058,Z2058⟩,⟨(R Z2880 u64 64),Z6716,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4036 u14 14) u78 78),Z541,Z541⟩,⟨(R Z1469 u61 61),(R (R (R Z4861 u14 14) u78 78) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R (R Z7036 u64 64) u116 116) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4228,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1712,(R (R Z4992 u15 15) u106 106),Z1712,Z1712⟩,⟨Z2463,Z5848,Z2463,Z2463⟩,⟨Z3472,(R (R Z7289 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3761,(R Z7603 u116 116),(R u68 Z159 68)⟩,⟨Z1146,(R Z4573 u106 106),Z1146,Z1146⟩,⟨Z1961,(R Z5162 u86 86),Z1961,Z1961⟩,⟨(R u117 Z2737 117),Z6462,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3934 u106 106),Z7771,(R u4 Z346 4)⟩,⟨Z1322,(R (R Z4770 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2079,Z5357,Z2079,Z2079⟩,⟨(R u57 Z2928 57),Z6809,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4085 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,(R (R Z4887 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2255,Z5702,Z2255,Z2255⟩,⟨(R Z3209 u125 125),Z7114,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z885,Z4278,Z885,Z885⟩,⟨Z1782,(R (R Z5017 u15 15) u106 106),Z1782,Z1782⟩,⟨(R (R Z2504 u111 111) u128 128),Z6006,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3540,(R (R Z7433 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7494,(R u65 Z20 65)⟩,⟨Z970,Z4386,Z970,Z970⟩,⟨(R u4 Z1827 4),(R Z5061 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2607 u116 116),(R (R Z6166 u64 64) u128 128),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R Z7671 u116 116),(R u1 Z182 1)⟩,⟨Z1181,Z4652,Z1181,Z1181⟩,⟨Z1998,Z5223,Z1998,Z1998⟩,⟨(R u53 Z2762 53),Z6581,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3988 u14 14) u78 78),(R (R Z7814 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u27 Z1349 27),(R (R Z4797 u14 14) u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2149,Z5408,Z2149,Z2149⟩,⟨(R u57 Z2953 57),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z732,(R (R Z4152 u86 86) u106 106),Z732,Z732⟩,⟨(R u96 Z1633 96),(R (R Z4918 u15 15) u86 86),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u109 Z2328 109),(R Z5757 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R (R (R Z7172 u64 64) u116 116) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,Z7531,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4473 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R Z5086 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,Z6302,Z2665,Z2665⟩⟩,⟨⟨(R Z249 u14 14),Z3841,(R Z7702 u111 111),(R Z249 u14 14)⟩,⟨(R Z1231 u86 86),(R (R (R (R Z4733 u14 14) u15 15) u78 78) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2032,(R Z5268 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2819 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4014 u14 14) u78 78),(R (R (R Z7851 u64 64) u116 116) u128 128),(R Z466 u14 14)⟩,⟨Z1410,(R (R Z4845 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2202,(R Z5545 u106 106),Z2202,Z2202⟩,⟨Z3052,Z6978,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4182 u86 86),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R Z4950 u15 15),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5797,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3424,Z7253,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3721,Z7579,(R u4 Z143 4)⟩,⟨Z1088,Z4543,Z1088,Z1088⟩,⟨Z1945,(R Z5144 u86 86),Z1945,Z1945⟩,⟨Z2692,(R Z6394 u116 116),Z2692,Z2692⟩⟩,⟨⟨Z327,Z3878,(R (R Z7747 u64 64) u128 128),Z327⟩,⟨Z1299,(R (R (R Z4754 u14 14) u78 78) u86 86),Z1299,Z1299⟩,⟨Z2064,Z5304,Z2064,Z2064⟩,⟨Z2901,Z6733,Z2901,Z2901⟩⟩,⟨⟨Z546,(R (R Z4041 u14 14) u78 78),Z546,Z546⟩,⟨(R Z1473 u61 61),(R (R (R Z4865 u14 14) u78 78) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2239,Z5660,Z2239,Z2239⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7052 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4237,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,(R Z4998 u15 15),Z1734,Z1734⟩,⟨Z2472,Z5866,Z2472,Z2472⟩,⟨Z3495,(R (R Z7361 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,(R (R Z7622 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1156,(R Z4578 u106 106),Z1156,Z1156⟩,⟨Z1966,(R Z5174 u86 86),Z1966,Z1966⟩,⟨(R u117 Z2742 117),(R Z6486 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3958,(R (R Z7781 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1328,(R (R Z4777 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2083,Z5369,Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4097 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4892 u14 14) u78 78),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2266,(R Z5713 u106 106),Z2266,Z2266⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7122,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z911 u86 86),Z4290,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1790,(R Z5024 u15 15),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,(R (R Z7452 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7466 u116 116),(R u1 Z7 1)⟩,⟨Z917,Z4303,Z917,Z917⟩,⟨Z1803,(R Z5038 u15 15),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z168 68),Z3784,(R Z7641 u116 116),(R u68 Z168 68)⟩,⟨Z1165,Z4597,Z1165,Z1165⟩,⟨Z1972,(R Z5181 u86 86),Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z6498,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3974 u14 14) u15 15) u78 78),(R Z7791 u111 111),(R u68 Z371 68)⟩,⟨Z1335,(R (R Z4782 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u121 Z2123 121),(R Z5380 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R Z4122 u86 86),Z599,Z599⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z4899 u14 14) u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2275,Z5732,Z2275,Z2275⟩,⟨Z3325,(R (R Z7136 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7511 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4398,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5070 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z6198,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),Z3826,(R (R Z7684 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1195,Z4674,Z1195,Z1195⟩,⟨Z2009,Z5229,Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R Z6622 u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4001 u14 14) u78 78),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u65 Z422 65)⟩,⟨(R (R u27 Z1363 27) u59 59),(R (R Z4819 u14 14) u78 78),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2158,Z5528,Z2158,Z2158⟩,⟨(R u121 Z2973 121),Z6934,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z739,(R Z4164 u86 86),Z739,Z739⟩,⟨(R u96 Z1640 96),(R Z4928 u15 15),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5772 u106 106),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3382,Z7221,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3690,(R (R Z7551 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z4494,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),(R Z5111 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2673,Z6330,Z2673,Z2673⟩⟩,⟨⟨(R Z277 u86 86),Z3860,(R (R Z7722 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),(R (R (R Z4740 u14 14) u15 15) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,Z5278,Z2044,Z2044⟩,⟨(R u117 Z2835 117),(R Z6682 u116 116),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4025 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1435,(R (R Z4852 u14 14) u78 78),Z1435,Z1435⟩,⟨(R Z2214 u59 59),Z5556,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R Z3075 u59 59) u64 64),(R (R Z7008 u64 64) u128 128),(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4206,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1680,(R Z4972 u15 15),Z1680,Z1680⟩,⟨(R (R Z2423 u15 15) u45 45),Z5805,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3441,Z7261,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3732,Z7588,(R u4 Z148 4)⟩,⟨Z1100,(R Z4554 u106 106),Z1100,Z1100⟩,⟨Z1950,(R (R Z5152 u86 86) u106 106),Z1950,Z1950⟩,⟨(R u53 Z2726 53),Z6422,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z333,Z3883,(R Z7760 u111 111),Z333⟩,⟨Z1310,(R (R (R Z4761 u14 14) u78 78) u86 86),Z1310,Z1310⟩,⟨Z2070,Z5333,Z2070,Z2070⟩,⟨(R (R Z2910 u116 116) u128 128),Z6767,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4052 u15 15) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,(R (R Z4872 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2245,(R Z5670 u106 106),Z2245,Z2245⟩,⟨Z3202,Z7086,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z849 65),Z4248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u106 106),(R Z5005 u15 15),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2491,Z5970,Z2491,Z2491⟩,⟨Z3528,(R Z7392 u111 111),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R (R Z7478 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z944,Z4374,Z944,Z944⟩,⟨Z1814,(R Z5044 u15 15),Z1814,Z1814⟩,⟨Z2581,Z6122,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z172 68),Z3793,Z7652,(R u68 Z172 68)⟩,⟨Z1174,Z4610,Z1174,Z1174⟩,⟨Z1976,Z5194,Z1976,Z1976⟩,⟨(R u53 Z2755 53),(R Z6526 u116 116),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z3978 u14 14) u78 78) u86 86),(R Z7801 u116 116),(R u68 Z378 68)⟩,⟨Z1339,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1339,Z1339⟩,⟨Z2137,Z5397,Z2137,Z2137⟩,⟨Z2946,(R (R Z6868 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z638 109),(R Z4134 u86 86),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u63 Z1568 63),(R (R Z4907 u15 15) u86 86),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2287,Z5738,Z2287,Z2287⟩,⟨Z3341,(R (R Z7144 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7520 u116 116),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4410,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R Z5077 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2639 u59 59),Z6218,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u65 Z213 65),Z3830,Z7689,(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),Z4683,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2024 u111 111),Z5251,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2806,(R Z6642 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4007 u14 14) u78 78),(R (R Z7839 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z4823 u14 14) u78 78),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2162,Z5533,Z2162,Z2162⟩,⟨(R u121 Z2979 121),Z6950,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z748,(R Z4170 u86 86),Z748,Z748⟩,⟨(R u96 Z1649 96),(R Z4933 u15 15),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2360,(R Z5777 u106 106),Z2360,Z2360⟩,⟨Z3390,Z7234,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3707,(R (R Z7563 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z4504,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,(R Z5129 u86 86),Z1928,Z1928⟩,⟨Z2678,(R (R Z6345 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R Z302 u15 15),Z3866,(R (R (R Z7732 u64 64) u116 116) u128 128),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R (R (R Z4745 u14 14) u15 15) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z5292,Z2053,Z2053⟩,⟨(R u117 Z2848 117),(R (R (R Z6705 u64 64) u111 111) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z526,(R (R Z4032 u14 14) u78 78),Z526,Z526⟩,⟨(R Z1444 u91 91),(R (R Z4856 u14 14) u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2224,Z5569,Z2224,Z2224⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z793,Z4218,Z793,Z793⟩,⟨(R u65 Z1698 65),(R Z4976 u15 15),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2458,Z5838,Z2458,Z2458⟩,⟨Z3469,(R (R Z7277 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3757,Z7600,(R u4 Z152 4)⟩,⟨Z1134,(R Z4566 u106 106),Z1134,Z1134⟩,⟨Z1955,(R Z5158 u86 86),Z1955,Z1955⟩,⟨(R u53 Z2732 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3895 u14 14) u78 78),(R (R Z7766 u111 111) u116 116),(R u4 Z340 4)⟩,⟨Z1315,(R (R (R Z4765 u14 14) u78 78) u86 86),Z1315,Z1315⟩,⟨Z2076,(R Z5353 u106 106),Z2076,Z2076⟩,⟨(R u57 Z2918 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4073 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u125 125),(R (R Z4884 u14 14) u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2249,Z5687,Z2249,Z2249⟩,⟨(R (R Z3206 u125 125) u128 128),Z7096,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z864,Z4270,Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z5010 u15 15),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5990,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3534,Z7412,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R Z4381 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,(R Z5052 u15 15),Z1818,Z1818⟩,⟨Z2585,Z6146,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3799,Z7660,(R u1 Z176 1)⟩,⟨Z1178,Z4614,Z1178,Z1178⟩,⟨Z1986,Z5201,Z1986,Z1986⟩,⟨(R u53 Z2759 53),Z6553,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3985 u14 14) u78 78),(R (R Z7807 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u27 Z1344 27),(R (R Z4794 u14 14) u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2143,Z5403,Z2143,Z2143⟩,⟨(R u57 Z2950 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4145 u86 86),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1587 96),(R (R Z4915 u15 15) u86 86),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R Z2292 u106 106),Z5748,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3355,(R Z7167 u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,Z7526,(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4414,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R Z5082 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2661 u116 116),Z6270,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z225,Z3837,Z7697,Z225⟩,⟨(R u96 Z1217 96),Z4714,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2028 u111 111),(R Z5258 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2810 53),Z6657,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4011 u14 14) u78 78) u106 106),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z461 u14 14)⟩,⟨(R u27 Z1403 27),(R (R Z4840 u14 14) u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2196,Z5539,Z2196,Z2196⟩,⟨(R u121 Z3028 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4176 u86 86),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z4940 u15 15),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u109 Z2377 109),(R Z5784 u106 106),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3417,(R Z7245 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,Z7569,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,Z4530,Z1079,Z1079⟩,⟨Z1939,(R Z5136 u86 86),Z1939,Z1939⟩,⟨Z2684,Z6358,Z2684,Z2684⟩⟩,⟨⟨Z316,Z3875,(R Z7739 u116 116),Z316⟩,⟨Z1291,(R (R (R Z4749 u14 14) u15 15) u78 78),Z1291,Z1291⟩,⟨Z2059,Z5298,Z2059,Z2059⟩,⟨(R Z2881 u64 64),Z6719,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4037 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1470 u61 61),(R (R (R Z4862 u14 14) u78 78) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2236 u111 111),Z5581,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3104 u116 116) u128 128),Z7040,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R Z806 u78 78),Z4230,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1723,(R Z4993 u15 15),Z1723,Z1723⟩,⟨Z2465,Z5853,Z2465,Z2465⟩,⟨Z3475,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3762,(R (R Z7604 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1151,(R Z4574 u106 106),Z1151,Z1151⟩,⟨Z1963,(R Z5163 u86 86),Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z6466,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3935 u106 106),(R Z7773 u111 111),(R u4 Z347 4)⟩,⟨Z1325,(R (R Z4772 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2080,Z5358,Z2080,Z2080⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z6823,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4093 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R (R Z4889 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2256,Z5703,Z2256,Z2256⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z7117 u64 64) u128 128),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z888,Z4286,Z888,Z888⟩,⟨Z1787,(R (R Z5019 u15 15) u106 106),Z1787,Z1787⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6018 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3546,Z7435,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3621,(R (R Z7500 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4387,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R (R Z5063 u86 86) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2608 u116 116),Z6174,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u1 Z186 1),Z3805,(R (R Z7672 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1182,Z4656,Z1182,Z1182⟩,⟨Z2000,Z5224,Z2000,Z2000⟩,⟨(R u53 Z2763 53),(R Z6594 u116 116),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z3993 u14 14) u78 78),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u1 Z405 1)⟩,⟨(R u27 Z1352 27),(R (R Z4814 u14 14) u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2151,Z5521,Z2151,Z2151⟩,⟨(R u57 Z2954 57),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z733,(R Z4154 u86 86),Z733,Z733⟩,⟨(R u96 Z1634 96),(R (R Z4919 u15 15) u86 86),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u109 Z2330 109),(R Z5758 u106 106),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3373,Z7189,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3680,(R Z7537 u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4474 u106 106),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5103 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z6306,Z2667,Z2667⟩⟩,⟨⟨(R Z250 u14 14),Z3843,(R Z7703 u116 116),(R Z250 u14 14)⟩,⟨Z1235,(R (R (R Z4734 u14 14) u15 15) u78 78),Z1235,Z1235⟩,⟨Z2033,(R Z5270 u106 106),Z2033,Z2033⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z6670 u64 64) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4016 u14 14) u78 78),(R (R (R (R Z7852 u64 64) u111 111) u116 116) u128 128),(R Z487 u78 78)⟩,⟨(R Z1420 u32 32),(R (R Z4846 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2207,(R Z5547 u106 106),Z2207,Z2207⟩,⟨Z3066,(R (R Z6981 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4184 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u1 Z1666 1),(R Z4967 u15 15),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,Z5798,Z2406,Z2406⟩,⟨Z3425,(R Z7254 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,Z7582,(R u4 Z144 4)⟩,⟨Z1090,Z4545,Z1090,Z1090⟩,⟨Z1946,(R Z5146 u86 86),Z1946,Z1946⟩,⟨(R u53 Z2721 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z328,Z3879,(R (R Z7753 u64 64) u128 128),Z328⟩,⟨Z1300,(R (R (R Z4756 u14 14) u78 78) u86 86),Z1300,Z1300⟩,⟨Z2065,Z5305,Z2065,Z2065⟩,⟨(R (R Z2906 u116 116) u128 128),Z6734,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4042 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1476,Z1476⟩,⟨(R Z2240 u111 111),Z5661,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7067 u64 64) u128 128),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4242,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1735,(R Z4999 u15 15),Z1735,Z1735⟩,⟨(R Z2475 u64 64),Z5954,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,Z7364,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R (R Z7629 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1158,(R Z4579 u106 106),Z1158,Z1158⟩,⟨Z1968,(R Z5175 u86 86),Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3963,(R (R Z7786 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1329,(R (R Z4778 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u57 Z2086 57),(R Z5375 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),(R Z6846 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4105 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),(R (R Z4894 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2267,(R Z5715 u106 106),Z2267,Z2267⟩,⟨(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z7126 u116 116),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨(R Z913 u86 86),Z4291,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1796,(R Z5025 u15 15),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6054,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,Z7453,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R (R Z7467 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u27 Z928 27),Z4305,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1805,(R Z5039 u15 15),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6102,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z169 68),Z3786,(R (R Z7642 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1166,Z4599,Z1166,Z1166⟩,⟨Z1973,(R Z5184 u86 86),Z1973,Z1973⟩,⟨(R (R u117 Z2752 117) u125 125),Z6501,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z3975 u14 14) u15 15) u78 78),(R (R Z7793 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1336,(R (R Z4785 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z5383,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R Z6860 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4125 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1553,(R (R Z4901 u14 14) u78 78),Z1553,Z1553⟩,⟨Z2276,Z5734,Z2276,Z2276⟩,⟨Z3331,Z7137,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,Z7513,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4399,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R Z5071 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z207 65),Z3827,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u65 Z207 65)⟩,⟨Z1198,Z4677,Z1198,Z1198⟩,⟨Z2010,Z5231,Z2010,Z2010⟩,⟨(R u117 Z2785 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4002 u14 14) u78 78),(R (R (R Z7832 u64 64) u116 116) u128 128),(R u65 Z424 65)⟩,⟨(R (R u27 Z1364 27) u59 59),(R (R Z4820 u14 14) u78 78),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨Z2159,Z5529,Z2159,Z2159⟩,⟨(R u121 Z2974 121),Z6940,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z742,(R Z4165 u86 86),Z742,Z742⟩,⟨(R u96 Z1643 96),(R Z4930 u15 15),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z5774 u106 106),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3384,Z7223,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,Z7553,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1044,Z4497,Z1044,Z1044⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5113 u86 86),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2674,Z6334,Z2674,Z2674⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3861,(R Z7727 u111 111),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2047,Z5281,Z2047,Z2047⟩,⟨(R u117 Z2836 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z493,(R (R Z4026 u14 14) u78 78),Z493,Z493⟩,⟨Z1436,(R (R Z4853 u14 14) u78 78),Z1436,Z1436⟩,⟨(R Z2215 u59 59),Z5557,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3088,(R (R Z7015 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u96 Z790 96),Z4210,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1689 65),(R Z4973 u15 15),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z5808,Z2454,Z2454⟩,⟨Z3443,(R Z7262 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3753,(R (R Z7596 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1101,(R Z4555 u106 106),Z1101,Z1101⟩,⟨Z1951,(R (R Z5153 u86 86) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2728 53),Z6429,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,Z3884,(R (R Z7762 u64 64) u128 128),Z334⟩,⟨Z1311,(R (R (R Z4762 u14 14) u78 78) u86 86),Z1311,Z1311⟩,⟨Z2071,Z5334,Z2071,Z2071⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z6778 u64 64) u128 128),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4054 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u125 125),(R (R Z4873 u14 14) u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2246,Z5673,Z2246,Z2246⟩,⟨Z3203,Z7087,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z851 65),Z4258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5006 u15 15),Z1761,Z1761⟩,⟨Z2493,Z5974,Z2493,Z2493⟩,⟨Z3530,(R (R (R Z7397 u64 64) u116 116) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z7482 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z956,Z4377,Z956,Z956⟩,⟨Z1815,(R Z5048 u15 15),Z1815,Z1815⟩,⟨Z2582,Z6126,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z173 68),Z3794,Z7654,(R u68 Z173 68)⟩,⟨Z1175,Z4611,Z1175,Z1175⟩,⟨Z1977,Z5197,Z1977,Z1977⟩,⟨(R u53 Z2756 53),(R (R Z6529 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z3980 u14 14) u78 78) u86 86),(R (R Z7802 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1340,(R (R Z4790 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2138,Z5398,Z2138,Z2138⟩,⟨(R u57 Z2947 57),Z6870,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z639,(R Z4141 u86 86),Z639,Z639⟩,⟨(R u63 (R u27 Z1571 27) 63),(R (R Z4909 u15 15) u86 86),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R Z2289 u106 106),Z5741,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3351,(R (R Z7151 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R (R Z7521 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4411,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R (R Z5078 u86 86) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,(R Z6222 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z214 65),Z3831,(R Z7694 u111 111),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),Z4685,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2025 u111 111),Z5252,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2807 53),(R Z6646 u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4008 u14 14) u78 78),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u65 Z431 65)⟩,⟨Z1394,(R (R Z4824 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2189,Z5535,Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4173 u86 86),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z4934 u15 15),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2362,(R Z5779 u106 106),Z2362,Z2362⟩,⟨Z3412,(R (R Z7237 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3708,(R (R (R Z7565 u64 64) u111 111) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z4505,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R Z5131 u86 86),Z1931,Z1931⟩,⟨Z2679,(R (R Z6346 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R Z303 u15 15),Z3868,Z7735,(R Z303 u15 15)⟩,⟨(R Z1282 u91 91),(R (R (R Z4746 u14 14) u15 15) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2055,Z5294,Z2055,Z2055⟩,⟨Z2859,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z532,(R (R Z4033 u14 14) u78 78),Z532,Z532⟩,⟨Z1447,(R (R Z4857 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2225,Z5570,Z2225,Z2225⟩,⟨(R Z3101 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u96 Z794 96),Z4220,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u65 Z1700 65),(R Z4977 u15 15),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z5839,Z2459,Z2459⟩,⟨Z3470,(R (R Z7282 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3758,Z7601,(R u4 Z154 4)⟩,⟨Z1135,(R Z4567 u106 106),Z1135,Z1135⟩,⟨Z1957,(R Z5159 u86 86),Z1957,Z1957⟩,⟨(R u53 Z2735 53),Z6450,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3906,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u4 Z341 4)⟩,⟨Z1316,(R (R (R Z4766 u14 14) u78 78) u86 86),Z1316,Z1316⟩,⟨Z2077,Z5354,Z2077,Z2077⟩,⟨(R u57 Z2926 57),Z6797,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4081 u15 15) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1499 u125 125),(R (R Z4885 u14 14) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2253,Z5690,Z2253,Z2253⟩,⟨(R (R Z3207 u125 125) u128 128),Z7098,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z879,(R Z4274 u106 106),Z879,Z879⟩,⟨Z1765,(R (R Z5014 u15 15) u106 106),Z1765,Z1765⟩,⟨(R Z2502 u111 111),Z5994,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3538,Z7414,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3599,(R (R (R Z7488 u64 64) u116 116) u128 128),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R Z4382 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5057 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2605,Z6150,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z180 1),Z3800,(R Z7665 u116 116),(R u1 Z180 1)⟩,⟨Z1179,Z4650,Z1179,Z1179⟩,⟨Z1990,Z5203,Z1990,Z1990⟩,⟨(R u53 Z2760 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3986 u14 14) u78 78),(R (R Z7811 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u27 Z1346 27),(R (R Z4795 u14 14) u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2145,Z5404,Z2145,Z2145⟩,⟨(R u57 Z2951 57),(R Z6878 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4149 u86 86) u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1593,(R (R Z4916 u15 15) u86 86),Z1593,Z1593⟩,⟨Z2293,(R Z5755 u106 106),Z2293,Z2293⟩,⟨Z3357,(R (R Z7169 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z7528 u111 111),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4470,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R Z5083 u86 86),Z1871,Z1871⟩,⟨(R Z2662 u116 116),Z6294,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z228,Z3839,Z7699,Z228⟩,⟨(R u96 Z1226 96),Z4721,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2029 u111 111),Z5261,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z6662 u111 111),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4012 u14 14) u78 78) u106 106),(R (R (R Z7848 u64 64) u116 116) u128 128),(R Z462 u14 14)⟩,⟨(R u27 Z1404 27),(R (R Z4842 u14 14) u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2198,Z5540,Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z6972,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4178 u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4942 u15 15) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u109 Z2382 109),(R Z5786 u106 106),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3420,(R (R Z7247 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,(R Z7576 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z4531,Z1082,Z1082⟩,⟨Z1940,(R (R Z5138 u86 86) u106 106),Z1940,Z1940⟩,⟨Z2689,Z6362,Z2689,Z2689⟩⟩,⟨⟨Z321,Z3876,(R (R Z7740 u64 64) u128 128),Z321⟩,⟨Z1294,(R (R (R Z4751 u14 14) u78 78) u86 86),Z1294,Z1294⟩,⟨Z2061,Z5299,Z2061,Z2061⟩,⟨(R Z2883 u64 64),Z6725,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4038 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1471 u61 61),(R (R (R Z4863 u14 14) u78 78) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2237 u111 111),Z5582,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,Z7042,Z3158,Z3158⟩⟩,⟨⟨Z811,Z4232,Z811,Z811⟩,⟨Z1726,(R Z4995 u15 15),Z1726,Z1726⟩,⟨Z2467,Z5855,Z2467,Z2467⟩,⟨Z3489,(R (R (R Z7292 u64 64) u116 116) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,(R (R Z7611 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1153,(R Z4576 u106 106),Z1153,Z1153⟩,⟨Z1964,(R Z5172 u86 86),Z1964,Z1964⟩,⟨(R u117 Z2740 117),Z6470,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3938,(R Z7774 u116 116),(R u4 Z351 4)⟩,⟨Z1326,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1326,Z1326⟩,⟨Z2081,(R Z5363 u106 106),Z2081,Z2081⟩,⟨(R u121 Z2930 121),Z6825,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4095 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,(R (R Z4890 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2258,Z5705,Z2258,Z2258⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7119,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z892,Z4288,Z892,Z892⟩,⟨Z1788,(R Z5022 u15 15),Z1788,Z1788⟩,⟨(R Z2506 u128 128),(R Z6022 u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3547,(R (R Z7443 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7501,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4393,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5066 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2609 u116 116),Z6178,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u1 Z187 1),Z3806,(R (R Z7677 u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1186,Z4663,Z1186,Z1186⟩,⟨Z2001,(R Z5225 u106 106),Z2001,Z2001⟩,⟨(R u117 Z2780 117),(R (R Z6597 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3994 u14 14) u78 78),(R (R (R Z7817 u64 64) u116 116) u128 128),(R u65 Z415 65)⟩,⟨(R u27 Z1353 27),(R (R Z4815 u14 14) u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2152,(R Z5522 u106 106),Z2152,Z2152⟩,⟨(R u57 Z2955 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z734,(R Z4161 u86 86),Z734,Z734⟩,⟨(R u96 Z1635 96),(R Z4925 u15 15),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z5759 u106 106),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3375,Z7191,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z4477,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5104 u86 86),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2668,Z6310,Z2668,Z2668⟩⟩,⟨⟨Z251,Z3854,(R (R Z7704 u64 64) u128 128),Z251⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z4735 u14 14) u15 15) u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2035,(R Z5271 u106 106),Z2035,Z2035⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6674,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4022 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R (R Z4847 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2210 u59 59),(R Z5549 u106 106),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3072,(R (R Z6991 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4190,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u1 Z1668 1),(R Z4968 u15 15),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2407 63),Z5799,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3427,(R (R Z7256 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3726,Z7584,(R u4 Z145 4)⟩,⟨Z1093,Z4546,Z1093,Z1093⟩,⟨Z1947,(R (R Z5148 u86 86) u106 106),Z1947,Z1947⟩,⟨(R u53 Z2722 53),Z6402,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z329,Z3880,(R Z7756 u111 111),Z329⟩,⟨Z1302,(R (R (R Z4757 u14 14) u78 78) u86 86),Z1302,Z1302⟩,⟨Z2066,Z5308,Z2066,Z2066⟩,⟨(R (R Z2907 u116 116) u128 128),Z6740,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4043 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1478,(R (R Z4869 u14 14) u78 78),Z1478,Z1478⟩,⟨(R Z2241 u111 111),(R Z5663 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7073,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4243,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,(R Z5000 u15 15),Z1736,Z1736⟩,⟨(R Z2477 u64 64),Z5958,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3506,(R (R Z7369 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨Z1161,(R Z4581 u106 106),Z1161,Z1161⟩,⟨Z1969,(R Z5176 u86 86),Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3966,(R Z7788 u111 111),(R u68 Z365 68)⟩,⟨Z1330,(R (R Z4779 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u57 Z2091 57),(R Z5376 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2936 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4108 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1530 96),(R (R Z4895 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2268,Z5718,Z2268,Z2268⟩,⟨Z3317,(R (R Z7127 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z914,Z4294,Z914,Z914⟩,⟨Z1797,(R Z5026 u15 15),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6074,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3568,(R Z7459 u116 116),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40102 ok40102)
