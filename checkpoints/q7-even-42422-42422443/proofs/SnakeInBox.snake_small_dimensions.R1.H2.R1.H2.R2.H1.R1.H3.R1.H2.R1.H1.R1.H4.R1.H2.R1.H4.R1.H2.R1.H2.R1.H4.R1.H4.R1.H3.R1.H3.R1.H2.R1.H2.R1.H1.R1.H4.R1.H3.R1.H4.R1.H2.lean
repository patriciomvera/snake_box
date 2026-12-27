import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s31847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1135026961187029036) (lf 1368103) (lf 1368103)) (node (lf 5302214723) (lf 124807187382286) (lf 5302214723) (lf 5302214723)) (node (lf 1974385) (lf 1153029267484344352) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 963869285229969460) (lf 1138699) (lf 1138699)) (node (lf 16040583311) (lf 981884780365381686) (lf 16040583311) (lf 16040583311)) (node (lf 64327135043605) (lf 1022424878559035428) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 1153030369411907652) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981059645284720644) (lf 1144027563506122757) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93694038668630720082395158) (lf 9298185936127558189114) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6107619407) (lf 1022438076188426328) (lf 6107619407) (lf 6107619407)) (lf 3260675)) (node (node (lf 14832328845) (lf 1135033558995271782) (lf 14832328845) (lf 14832328845)) (node (lf 17114325179) (lf 8486529212276024311894) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404841) (lf 1153006176934510612) (lf 132506789404841) (lf 132506789404841)) (lf 3391797))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 8412535051706494795828) (lf 3288670247) (lf 3288670247)) (node (lf 1613965) (lf 1022425976996937748) (lf 1613965) (lf 1613965)) (node (lf 958515) (lf 1153025969217847332) (lf 958515) (lf 958515))) (node (node (lf 1206988890464952324) (lf 927841587722567734) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 16174686353) (lf 9371927874227233570870) (lf 16174686353) (lf 16174686353)) (node (lf 972895731106496662) (lf 140752723427366) (lf 972895731106496662) (lf 972895731106496662)) (lf 15638143161)) (node (node (lf 1253401) (lf 138547391594580) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 8265123242996786741326) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272225) (lf 6493929530858903093260) (lf 15101272225) (lf 15101272225)) (lf 3326221)) (node (node (lf 990895282450497676) (lf 1008905279020367916) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161584323) (lf 9371972930014716657754) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 8117396136133673811988) (lf 909387) (lf 909387)) (lf 3408193))) (node (node (node (lf 122887) (lf 98965106622508) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1135006070466052148) (lf 12416589993) (lf 12416589993)) (node (lf 1974479) (lf 1022438071759241238) (lf 1974479) (lf 1974479)) (node (lf 2023603) (lf 8117459201921619902512) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1144014369970962486) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8043708259921224646714) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 1022424879901212728) (lf 15101272217) (lf 15101272217)) (lf 2072701)) (node (node (lf 14563877013) (lf 1008926172358901850) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 9372081009808703979598) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280612) (lf 1153025967607234572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277079)) (node (node (lf 104464343285902) (lf 927843783054671916) (lf 104464343285902) (lf 104464343285902)) (node (lf 98530627489893313900199942) (lf 9372026978707803340900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 1153009475603660822) (lf 2056363) (lf 2056363)) (lf 3424597))) (node (node (node (lf 1106053) (lf 126452897726508) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 9372080995515052818484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 1022413883174158368) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 1153042463234687032) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422773267) (lf 1144016568860000314) (lf 3422773267) (lf 3422773267)) (node (lf 101716973625493) (lf 8412679170193105797178) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567320846489067610) (lf 1022425979815510078) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304358887615)) (node (node (lf 12550627475) (lf 1080987064797626464) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 1144037459110920276) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870068535266394310) (lf 1153012773601722382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227941)) (node (node (lf 12013854883) (lf 117653516222508) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 124807187365900) (lf 4899528773) (lf 4899528773)) (node (lf 7584211047) (lf 1153011675298037792) (lf 7584211047) (lf 7584211047)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 10847144912192706764806) (lf 1080987063388209196) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1695947) (lf 1022438071222370318) (lf 1695947) (lf 1695947)) (node (lf 1657386792662138928) (lf 1153042461624074272) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2885902347) (lf 1026919680013271092) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176731369614) (lf 1144014369366638646) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 17249001689) (lf 1153042464174211142) (lf 17249001689) (lf 17249001689))) (node (node (lf 1237015) (lf 117656670355540) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9372080998813587701818) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1576312652178309198) (lf 1044959922884509788) (lf 1576312652178309198) (lf 1576312652178309198)) (lf 3547567)) (node (node (lf 14832378005) (lf 1135039056419192944) (lf 14832378005) (lf 14832378005)) (node (lf 2089151) (lf 9298194958719975735382) (lf 2089151) (lf 2089151)) (node (lf 132506789388489) (lf 1153009475469443092) (lf 132506789388489) (lf 132506789388489)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 837768492375031860) (lf 3825541157) (lf 3825541157)) (node (lf 14832672909) (lf 140752723279892) (lf 14832672909) (lf 14832672909)) (node (lf 811091) (lf 1153042461892509732) (lf 811091) (lf 811091))) (node (node (lf 1215980696489771014) (lf 981884783251111990) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959857203) (lf 9298167919530025418806) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 1022421580829409328) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1108019664322756792)) (node (node (lf 5972893719) (lf 139647037456468) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 9371927887421373104206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 827491) (lf 6493974566855176880140) (lf 827491) (lf 827491)) (lf 3260687)) (node (node (lf 12819112091) (lf 1144013269854748716) (lf 12819112091) (lf 12819112091)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 972880883537870868) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 1171591) (lf 102263641554988) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 8486484157588052852788) (lf 1400875) (lf 1400875)) (node (lf 15101190289) (lf 1022405086678351898) (lf 15101190289) (lf 15101190289)) (node (lf 1859763) (lf 1153040263674527792) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 102263641767994) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 8855364999165921312826) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107521051) (lf 1044959920468590648) (lf 6107521051) (lf 6107521051)) (lf 1711436586065690716)) (node (node (lf 7969822190145161576596) (lf 1035947770123173978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576050203) (lf 1135024762163740756) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074085041039229092) (lf 1153049057351761932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195163)) (node (node (lf 6509830161) (lf 1026922976333217836) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497987) (lf 9372081028500401651824) (lf 118210990497987) (lf 118210990497987)) (node (lf 8389533805) (lf 140750106050582) (lf 8389533805) (lf 8389533805)) (lf 3227993))) (node (node (node (lf 1646727) (lf 139646432804869) (lf 1646727) (lf 1646727)) (node (lf 11879669927) (lf 8043618185729653817398) (lf 11879669927) (lf 11879669927)) (node (lf 14698569923) (lf 1022424878290599968) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 140750643232836) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 963883578881130574) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 9371909862027747311674) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810651) (lf 140754334236734) (lf 1810651) (lf 1810651)) (lf 1153061709118554302)) (node (node (lf 14698111123) (lf 1144037459580928096) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 1144040757645852756) (lf 16980091067) (lf 16980091067)) (node (lf 9076870067985174806694) (lf 1153022669206519822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227943)) (node (node (lf 55528894275619) (lf 131948912214060) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028805) (lf 1022435872064864268) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 7969786161343779700768) (lf 7449927759) (lf 7449927759)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 1080989262411497516) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893198019) (lf 1022399588717477908) (lf 13893198019) (lf 13893198019)) (node (lf 17248952553) (lf 7231916400593078714404) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624254603) (lf 1035926879402246196) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 8855401025763917086774) (lf 3288703017) (lf 3288703017)) (node (lf 5839052823) (lf 1022418281623388198) (lf 5839052823) (lf 5839052823)) (lf 17248985305)) (node (node (lf 10256777044238889312262) (lf 123154228576340) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015777091751) (lf 1135020364117213262) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288929) (lf 140754334580840) (lf 6510288929) (lf 6510288929)) (lf 3227913)) (node (node (lf 12684796045) (lf 1144046255204073479) (lf 12684796045) (lf 12684796045)) (node (lf 3825606689) (lf 9372081014206750490710) (lf 3825606689) (lf 3825606689)) (node (lf 16175145129) (lf 8117306064141126238228) (lf 16175145129) (lf 16175145129)) (lf 3359035))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 9371783757939645825076) (lf 7046897705) (lf 7046897705)) (node (lf 13893198023) (lf 1022407285433204758) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 1153030367398641702) (lf 2023669) (lf 2023669))) (node (node (lf 13892722831) (lf 1035927978779656246) (lf 13892722831) (lf 13892722831)) (node (lf 3959840787) (lf 9298185933928534933558) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 1022438073504071728) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1024123)) (node (node (lf 3825475609) (lf 1008923973335646294) (lf 3825475609) (lf 3825475609)) (node (lf 3825655861) (lf 9298167932724164952142) (lf 3825655861) (lf 3825655861)) (node (lf 1892579) (lf 7231916387398939181068) (lf 1892579) (lf 1892579)) (lf 3195157)) (node (node (lf 10403111055) (lf 963870381587218476) (lf 10403111055) (lf 10403111055)) (node (lf 11953940559313576148996) (lf 9371972933313251541088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941675) (lf 1153029266679037972) (lf 1941675) (lf 1941675)) (lf 3293509))) (node (node (node (lf 139271) (lf 117656804573228) (lf 139271) (lf 139271)) (node (lf 3959775243) (lf 8486511179185817124916) (lf 3959775243) (lf 3959775243)) (node (lf 1843345) (lf 124807187480602) (lf 1843345) (lf 1843345)) (node (lf 8389566549) (lf 8117423177522647384120) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879587985) (lf 1008908580172857402) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741415444) (lf 1008908577555513402) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1126020867820175514) (lf 124807724630084) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 9445872513900345131228)) (node (node (lf 1270046982567772170) (lf 1135026961925505114) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11585104751532957843482) (lf 1035947767908483156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 6493929531958414721038) (lf 1892455) (lf 1892455)) (lf 3178785)) (node (node (lf 1843361) (lf 113255335444524) (lf 1843361) (lf 1843361)) (node (lf 127007486173379) (lf 1022398488668962828) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389500973) (lf 1153049058022850582) (lf 8389500973) (lf 8389500973)) (lf 3391835))) (node (node (node (lf 1646725) (lf 819754097153851444) (lf 1646725) (lf 1646725)) (node (lf 11879637135) (lf 9297996782744185028662) (lf 11879637135) (lf 11879637135)) (node (lf 51132995625029) (lf 1044959918857977888) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 140752253845596) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1008919575154917454) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 8855419042361449857082) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980386013) (lf 1044959921273897028) (lf 16980386013) (lf 16980386013)) (lf 17249067233)) (node (node (lf 10805797013) (lf 1035953267681312868) (lf 10805797013) (lf 10805797013)) (node (lf 4228341815) (lf 8486484176279750525014) (lf 4228341815) (lf 4228341815)) (node (lf 62129454227529) (lf 1153029266276384782) (lf 62129454227529) (lf 62129454227529)) (lf 3375405)) (node (node (lf 88255274414891845003001860) (lf 1008923970718318636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 1022398488803180558) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 8560118000500578123808) (lf 16175194319) (lf 16175194319)) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 1144046255204073516) (lf 15503646887) (lf 15503646887)) (node (lf 14698504331) (lf 1022413882368851988) (lf 14698504331) (lf 14698504331)) (node (lf 9445818464107210014896) (lf 846777896021721124) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7453250302387237781643) (lf 1144013270325116980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 8412697182392592056374) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415255) (lf 1022425978204897318) (lf 135804250415255) (lf 135804250415255)) (lf 16443449529)) (node (node (lf 14429642899) (lf 125353386082388) (lf 14429642899) (lf 14429642899)) (node (lf 105015642841255) (lf 8412679181188222074958) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345474265) (lf 5903624713299868942348) (lf 141302345474265) (lf 141302345474265)) (lf 3178765)) (node (node (lf 846764701211852940) (lf 1144052852877934716) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 175925618933792) (lf 9298167939321234718810) (lf 175925618933792) (lf 175925618933792)) (node (lf 1007725) (lf 8117360107336654782484) (lf 1007725) (lf 1007725)) (lf 3506491))) (node (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 9371873829932193398836) (lf 15637749927) (lf 15637749927)) (node (lf 16040714383) (lf 124807187447830) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 1153025970023153712) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1135007170581987382) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 9372026953419035902006) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 140749300523056) (lf 15101272279) (lf 15101272279)) (lf 2072827)) (node (node (lf 10805780631) (lf 1135024762768031830) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974297) (lf 8855473096552094679118) (lf 101717107974297) (lf 101717107974297)) (node (lf 64328477483045) (lf 7010591487311040937996) (lf 64328477483045) (lf 64328477483045)) (lf 3326229)) (node (node (lf 855771900466610318) (lf 1035927976698888236) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15369576645) (lf 9298240000213807661152) (lf 15369576645) (lf 15369576645)) (node (lf 1958059) (lf 1153006177068728342) (lf 1958059) (lf 1958059)) (lf 3227975))) (node (node (node (lf 335889) (lf 123154362794028) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 9298185932829023305780) (lf 12550758563) (lf 12550758563)) (node (lf 1080987069697294480) (lf 1044959918455324698) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7852433461) (lf 8560172056890246201400) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 1080966174210916410) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 1135009369000935482) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332555817045) (lf 127558584074344) (lf 53332555817045) (lf 53332555817045)) (lf 9335178535360133824700)) (node (node (lf 1269907) (lf 1144034161180262490) (lf 1269907) (lf 1269907)) (node (lf 105015911211163) (lf 1026943867054456916) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563297027211302) (lf 6493974567954688507918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359011)) (node (node (lf 87650737709102135901454371) (lf 1026933971449659436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8486430125394151096454) (lf 1022407284762116108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 140750106083354) (lf 16980484325) (lf 16980484325)) (lf 3162463))) (node (node (node (lf 1384601) (lf 927840488210939956) (lf 1384601) (lf 1384601)) (node (lf 11476983951) (lf 8265069186607118663734) (lf 11476983951) (lf 11476983951)) (node (lf 51133264076821) (lf 1022413883442593828) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023639) (lf 8117540274411494113342) (lf 2023639) (lf 2023639))) (node (node (lf 46732801155093) (lf 1035941173053407310) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170178103) (lf 8486511182484352008250) (lf 65425170178103) (lf 65425170178103)) (node (lf 8523620443) (lf 1022438074980466758) (lf 8523620443) (lf 8523620443)) (lf 1157564759124345056)) (node (node (lf 10403094669) (lf 1144039658134208519) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 8486511197877514797142) (lf 12819325111) (lf 12819325111)) (node (lf 13282160193960214593576) (lf 1153049057485979662) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3522861)) (node (node (lf 1026913085091496068) (lf 1008926169741606956) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 1022407284896333838) (lf 15638012101) (lf 15638012101)) (node (lf 1958119) (lf 8117423164328507850784) (lf 1958119) (lf 1958119)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 10846928731713944436742) (lf 1144034160575987756) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107553867) (lf 1022424877082640398) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662171752) (lf 8117459193125526880288) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1006739467) (lf 981883683739484212) (lf 1006739467) (lf 1006739467)) (node (lf 855780697633505422) (lf 1008906378532257846) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632900) (lf 1022425978070679588) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 1153049061109858372) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925139) (lf 1144027563976278094) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 9371972912422530613306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523571287) (lf 1044959922616074328) (lf 8523571287) (lf 8523571287)) (lf 3326211)) (node (node (lf 14832607387) (lf 1144040758115811430) (lf 14832607387) (lf 14832607387)) (node (lf 1564855) (lf 9298185951520720978006) (lf 1564855) (lf 1564855)) (node (lf 15638257865) (lf 6493974571253223391252) (lf 15638257865) (lf 15638257865)) (lf 3424565))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 8486322028001467220020) (lf 3825541159) (lf 3825541159)) (node (lf 1941725) (lf 1022435872601735188) (lf 1941725) (lf 1941725)) (node (lf 974947) (lf 7969876235535350530084) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 927841587856785462) (lf 1155211) (lf 1155211)) (node (lf 131953274978448) (lf 8412724203990356328502) (lf 131953274978448) (lf 131953274978448)) (node (lf 1108004270019068054) (lf 140754334040102) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153056760913527000)) (node (node (lf 1677910037) (lf 138547525812308) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 8486484171881704013902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345441441) (lf 1153003977374351372) (lf 141302345441441) (lf 141302345441441)) (lf 3162383)) (node (node (lf 990895282853150860) (lf 1026919677798285356) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13624729795) (lf 8855473103149164445786) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 8560117993903508357140) (lf 909355) (lf 909355)) (lf 3440961))) (node (node (node (lf 188423) (lf 100064484048940) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1144013269855010868) (lf 15637815465) (lf 15637815465)) (node (lf 1695889) (lf 1044959918186889238) (lf 1695889) (lf 1695889)) (node (lf 2056419) (lf 8560181059691454447664) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 927843786745823290) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8265069188806141919290) (lf 12550824083) (lf 12550824083)) (node (lf 1008925627905540248) (lf 1022425979412856888) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 14020088513050675347548)) (node (node (lf 12416458905) (lf 1026940570734198874) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 981902372551442516) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076771388835266596) (lf 8117450174931155845132) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293463)) (node (node (lf 104463940632718) (lf 102260219002924) (lf 104463940632718) (lf 104463940632718)) (node (lf 98531217785703672605851654) (lf 9372081021903331885156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 8117360108436166410262) (lf 1663147) (lf 1663147)) (lf 3490133))) (node (node (node (lf 1187975) (lf 131950321729580) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 7600896327959819272246) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698602707) (lf 1022418281220735008) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 140750240579646) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 1144016568389681159) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8486466146488078221370) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305051) (lf 1022435875420307518) (lf 15101305051) (lf 15101305051)) (lf 1153061709118619886)) (node (node (lf 12550627467) (lf 1080987064931844192) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1035953265466703956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394278) (lf 8117360104038119899150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309861)) (node (node (lf 12013887651) (lf 119852807913516) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1022421578413490188) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 6789194540624220913696) (lf 8523751535) (lf 8523751535)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 11342766243) (lf 1135030259721961516) (lf 11342766243) (lf 11342766243)) (node (lf 1663171) (lf 1044959917650018318) (lf 1663171) (lf 1663171)) (node (lf 1657386792527921200) (lf 1153049058693939232) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9597722763) (lf 1026919677798285319) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731336846) (lf 8043744286519220420662) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5973401671) (lf 140752723410980) (lf 5973401671) (lf 5973401671)) (node (lf 17249001657) (lf 1153049061244076102) (lf 17249001657) (lf 17249001657))) (node (node (lf 10256632912558071889926) (lf 117656804573268) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091763) (lf 981897974504915022) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843297) (lf 140752723869788) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 12684894349) (lf 1135039056553410672) (lf 12684894349) (lf 12684894349)) (node (lf 4228325425) (lf 9371981935014948159574) (lf 4228325425) (lf 4228325425)) (node (lf 15638241481) (lf 6493992585651732906004) (lf 15638241481) (lf 15638241481)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 8043618184630142189620) (lf 7046766629) (lf 7046766629)) (node (lf 1062970471896088716) (lf 140754333892628) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 811059) (lf 1153018272770555942) (lf 811059) (lf 811059))) (node (node (lf 9961593089371192508422) (lf 981884783385329718) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 9371954895824997842998) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1022424879364341808) (lf 1777753) (lf 1777753)) (lf 1153056760108089528)) (node (node (lf 2214797333) (lf 981902375437156438) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 8412724217184495861838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843875) (lf 8117288045344570212364) (lf 843875) (lf 843875)) (lf 3293455)) (node (node (lf 10805764239) (lf 837769590141796396) (lf 10805764239) (lf 10805764239)) (node (lf 55531042021443) (lf 9372026973210245202010) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958125) (lf 990895282047385620) (lf 1958125) (lf 1958125)) (lf 3195205))) (node (node (node (lf 1237127) (lf 113258623778860) (lf 1237127) (lf 1237127)) (node (lf 3020251171) (lf 8855419039062914973748) (lf 3020251171) (lf 3020251171)) (node (lf 1843401) (lf 1022407285701640218) (lf 1843401) (lf 1843401)) (node (lf 1728691) (lf 1153042462697816112) (lf 1728691) (lf 1728691))) (node (node (lf 1187983) (lf 963872583899070522) (lf 1187983) (lf 1187983)) (node (lf 11363716797751741530148) (lf 9371873833230728282170) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584816600607743361050) (lf 140752723574840) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 1080983766262743130) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1144031961552699476) (lf 32439015923739) (lf 32439015923739)) (node (lf 8707908163813707907236) (lf 6493920524759159963662) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244315)) (node (node (lf 1297089471455625232) (lf 1080966172666970156) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 118211393167559) (lf 15235252347) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194605) (lf 8117423158830949711894) (lf 7584194605) (lf 7584194605)) (lf 3277145))) (node (node (node (lf 1187973) (lf 139646903238700) (lf 1187973) (lf 1187973)) (node (lf 12819243179) (lf 8264979114614571089974) (lf 12819243179) (lf 12819243179)) (node (lf 14698569875) (lf 1022425977802244128) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 140750777450566) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 963883579015348302) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 8265123232001670463546) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353243) (lf 1022425980218163268) (lf 16980353243) (lf 16980353243)) (lf 1148555360443678910)) (node (node (lf 12550627467) (lf 1144037459110920199) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 1144046255204073556) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 140750105985038) (lf 1908841) (lf 1908841)) (lf 3260711)) (node (node (lf 55528894341157) (lf 138546787287084) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 1044959917515800588) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 8117360113933724549152) (lf 8523735119) (lf 8523735119)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 1135032458745249836) (lf 12282290339) (lf 12282290339)) (node (lf 14698537163) (lf 1022405086275698708) (lf 14698537163) (lf 14698537163)) (node (lf 141303419314353) (lf 7969786163542802956324) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10403045515) (lf 1080962875541815348) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672361) (lf 9298122883533751631926) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 124807187578918) (lf 119311441748167) (lf 119311441748167)) (lf 17248985273)) (node (node (lf 12282175639) (lf 123154362794068) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 1144027563506171982) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555800609) (lf 5903597691702104670220) (lf 53332555800609) (lf 53332555800609)) (lf 3260681)) (node (node (lf 14832279693) (lf 1144046255808168048) (lf 14832279693) (lf 14832279693)) (node (lf 175926021652528) (lf 8412724223781565628506) (lf 175926021652528) (lf 175926021652528)) (node (lf 8855486620552901755048) (lf 1153011674492731412) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391803))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 7896134304032744914996) (lf 11342766245) (lf 11342766245)) (node (lf 13893197967) (lf 1022408384944848918) (lf 13893197967) (lf 13893197967)) (node (lf 2056437) (lf 1153042462026727462) (lf 2056437) (lf 2056437))) (node (node (lf 1171595) (lf 1035927978913873974) (lf 1171595) (lf 1171595)) (node (lf 12282405043) (lf 9371972910223507357750) (lf 12282405043) (lf 12282405043)) (node (lf 12691760790363645214744) (lf 1044959919931719728) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1040507)) (node (node (lf 5972959257) (lf 1026938371710943318) (lf 5972959257) (lf 5972959257)) (node (lf 3825639449) (lf 9371954909019137376334) (lf 3825639449) (lf 3825639449)) (node (lf 1859779) (lf 7305703363693911605260) (lf 1859779) (lf 1859779)) (lf 3227925)) (node (node (lf 12819062935) (lf 981884780365135916) (lf 12819062935) (lf 12819062935)) (node (lf 97926681115941660810297348) (lf 8855473106447699329120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 8560181044298291658772) (lf 1958115) (lf 1958115)) (lf 3342661))) (node (node (node (lf 204807) (lf 119855693643820) (lf 204807) (lf 204807)) (node (lf 1400995) (lf 8855446060660679245876) (lf 1400995) (lf 1400995)) (node (lf 1974417) (lf 1022424877887946778) (lf 1974417) (lf 1974417)) (node (lf 8389566517) (lf 1153025970560024632) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319057) (lf 1026922978548154426) (lf 1319057) (lf 1319057)) (node (lf 103916265447603) (lf 1026922976333430842) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224362949183415074970) (lf 124807858847814) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445872513900345131196)) (node (node (lf 1270064574753816586) (lf 1144034160575987717) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11585104749883086422042) (lf 1080983764853276756) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 65427989127207) (lf 1153003977508569102) (lf 65427989127207) (lf 65427989127207)) (lf 3211553)) (node (node (lf 15100813465) (lf 963883575726948396) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1022399588180606988) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177957) (lf 6493974574551758274586) (lf 16175177957) (lf 16175177957)) (lf 3490139))) (node (node (node (lf 1253521) (lf 819754097288069172) (lf 1253521) (lf 1253521)) (node (lf 12819243151) (lf 9371783759039157452854) (lf 12819243151) (lf 12819243151)) (node (lf 51132995624981) (lf 140752723378208) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 140753059151976) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1008919575289135182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9298140900131284402234) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 140752723673156) (lf 2072797) (lf 2072797)) (lf 17249050865)) (node (node (lf 10805797005) (lf 1080989263820882020) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 8855419057754612645974) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227497) (lf 1153030365788028942) (lf 62129454227497) (lf 62129454227497)) (lf 3391789)) (node (node (lf 125906229436579) (lf 1026938369496236076) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 1022399588314824718) (lf 15638012103) (lf 15638012103)) (node (lf 1974511) (lf 1153022670414479392) (lf 1974511) (lf 1974511)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1144052852273938476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1810635) (lf 1022418280415428628) (lf 1810635) (lf 1810635)) (node (lf 974965) (lf 7231952429390097743908) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 1144013270459334708) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 8486484158687564480566) (lf 7583703057) (lf 7583703057)) (node (lf 118211661586583) (lf 1022435873809694758) (lf 118211661586583) (lf 118211661586583)) (lf 17248887001)) (node (node (lf 118209782145171) (lf 126452763508820) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 8855401038958056620110) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821469) (lf 6493920523659648335884) (lf 17248821469) (lf 17248821469)) (lf 3195149)) (node (node (lf 990879889287708812) (lf 927840484519739436) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1597507) (lf 9371954915616207143002) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 1153018271562596372) (lf 893003) (lf 893003)) (lf 3522875))) (node (node (node (lf 1220741) (lf 3539327) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 981883680853753908) (lf 11879653541) (lf 11879653541)) (node (lf 1071970524325265550) (lf 1022424877619511318) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056439) (lf 7305793455477668479024) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 1135007170716205110) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 9372080996614564446262) (lf 12550856883) (lf 12550856883)) (node (lf 14564384969) (lf 140754334122032) (lf 14564384969) (lf 14564384969)) (lf 2089211)) (node (node (lf 12416393367) (lf 1135024762902249558) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 9371981930616901648462) (lf 12416639157) (lf 12416639157)) (node (lf 57731139018789) (lf 1153022669072302092) (lf 57731139018789) (lf 57731139018789)) (lf 3162391)) (node (node (lf 87971266216078) (lf 1080963973643681836) (lf 87971266216078) (lf 87971266216078)) (node (lf 1026930679425286276) (lf 9372026976508780085344) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859787) (lf 6493974572352735019030) (lf 1859787) (lf 1859787)) (lf 3260743))) (node (node (node (lf 598033) (lf 125353251864620) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 9371972909123995729972) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 140752723329050) (lf 1728595) (lf 1728595)) (node (lf 2072821) (lf 8117459206319666413624) (lf 2072821) (lf 2072821))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 1144016568389894202) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057755) (lf 17181728956) (lf 68725987057755) (lf 68725987057755)) (lf 2089087)) (node (node (lf 1269899) (lf 1026943869269082208) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029098) (lf 1035951066443415636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108608413863) (lf 8117288046444081840142) (lf 128108608413863) (lf 128108608413863)) (lf 3424547)) (node (node (lf 11208532131) (lf 1080977167783411756) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1022408384273760268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 1153030366593335322) (lf 1941733) (lf 1941733)) (lf 3318163))) (node (node (node (lf 1646745) (lf 98964972666932) (lf 1646745) (lf 1646745)) (node (lf 12819193999) (lf 8412643139197063512118) (lf 12819193999) (lf 12819193999)) (node (lf 64327403610181) (lf 1022418281489170468) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023607) (lf 1153042463637340222) (lf 2023607) (lf 2023607))) (node (node (lf 10182836929063844724740) (lf 1080977169192976462) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 8855446063959214129210) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272591) (lf 1044959921408114758) (lf 6510272591) (lf 6510272591)) (lf 3162371)) (node (node (lf 12684845205) (lf 1144039658738401380) (lf 12684845205) (lf 12684845205)) (node (lf 12819325111) (lf 8855446079352376918102) (lf 12819325111) (lf 12819325111)) (node (lf 15638257893) (lf 5903633724897170210836) (lf 15638257893) (lf 15638257893)) (lf 3244337)) (node (node (lf 8412526037914533249156) (lf 1026940568519524396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777865) (lf 1022408384407977998) (lf 1777865) (lf 1777865)) (node (lf 17114718415) (lf 1153025968949411872) (lf 17114718415) (lf 17114718415)) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 1026943867054456876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 1022425976594284558) (lf 5302214667) (lf 5302214667)) (node (lf 13577312605488510992432) (lf 8560181050895361425440) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812045835) (lf 1008905281503756340) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731369638) (lf 1026920777310175286) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762974726248130400632852) (lf 1022435873675477028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 8117540278809540624454) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957909) (lf 1144027563506122759) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 9371981919621785370682) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523571279) (lf 140752723837016) (lf 8523571279) (lf 8523571279)) (lf 3416479)) (node (node (lf 10805747853) (lf 1144040757645852679) (lf 10805747853) (lf 10805747853)) (node (lf 17114325175) (lf 9371972927815693402198) (lf 17114325175) (lf 17114325175)) (node (lf 15638257833) (lf 6789122476433113088020) (lf 15638257833) (lf 15638257833)) (lf 3473717))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 9297978767246163886132) (lf 7046766631) (lf 7046766631)) (node (lf 1810573) (lf 1022438071625023508) (lf 1810573) (lf 1810573)) (node (lf 974931) (lf 1153030367264423972) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 100064484294710) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 8486511180285328752694) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1022418282294476848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153056760913526968)) (node (node (lf 2214797335) (lf 139646903238740) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 8855419053356566134862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821409) (lf 6493947545257412608012) (lf 17248821409) (lf 17248821409)) (lf 3211535)) (node (node (lf 10805797015) (lf 1080962874132037676) (lf 10805797015) (lf 10805797015)) (node (lf 14161600707) (lf 9298194960918998990938) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 1153022669609173012) (lf 811051) (lf 811051)) (lf 3473729))) (node (node (node (lf 319495) (lf 100064618266668) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 9371909858729212428340) (lf 15637881001) (lf 15637881001)) (node (lf 15101190345) (lf 140752723296278) (lf 15101190345) (lf 15101190345)) (node (lf 2056403) (lf 1153030368069730352) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 927843786880041018) (lf 3288604689) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 8412643141396086767674) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 1022435875017654328) (lf 1794139) (lf 1794139)) (lf 1711436586065756268)) (node (node (lf 14563942553) (lf 1026940570868416602) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 1008923970718318676) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 128108474179749) (lf 1153030365653811212) (lf 128108474179749) (lf 128108474179749)) (lf 3326231)) (node (node (lf 1318945) (lf 981886979388424236) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 9372026979807314968678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 1153018271696814102) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3178841))) (node (node (node (lf 1253511) (lf 138547391594540) (lf 1253511) (lf 1253511)) (node (lf 11068532857727317475340) (lf 837769591886659638) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134467) (lf 124807187529760) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 972885284268736580) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 8855401027962940342330) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305051) (lf 1044959920871243838) (lf 15101305051) (lf 15101305051)) (lf 9445881521099734106302)) (node (node (lf 14698373275) (lf 1135030260326170720) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 1144039658134208596) (lf 12685107381) (lf 12685107381)) (node (lf 8781695141208057757862) (lf 1153018271159943182) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162407)) (node (node (lf 8338730055520019054755) (lf 123151745450028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022424876948422668) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 7231916398394055458848) (lf 7584211023) (lf 7584211023)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 12282306727) (lf 1144037459110920236) (lf 12282306727) (lf 12282306727)) (node (lf 1794251) (lf 140752723230734) (lf 1794251) (lf 1794251)) (node (lf 16175194289) (lf 1153012775078117412) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403029131) (lf 1026919680147488820) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176328683662) (lf 8265105215404137693238) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5973401623) (lf 140754334023716) (lf 5973401623) (lf 5973401623)) (node (lf 16577798361) (lf 1153042465382170712) (lf 16577798361) (lf 16577798361))) (node (node (lf 10256777027746147745798) (lf 119855693643860) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107957927) (lf 1008919572671791182) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321753) (lf 140754334482524) (lf 6510321753) (lf 6510321753)) (lf 3178761)) (node (node (lf 14832377997) (lf 1144046255204073477) (lf 14832377997) (lf 14832377997)) (node (lf 4228325409) (lf 9298239994716249522262) (lf 4228325409) (lf 4228325409)) (node (lf 15638241449) (lf 6789140490831622602772) (lf 15638241449) (lf 15638241449)) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 8264979113515059462196) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1022401787874983958) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 1153022670817132582) (lf 679987) (lf 679987))) (node (node (lf 1216014781417381894) (lf 1008906381149601846) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 3691405347) (lf 8486529194683838267446) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348821) (lf 1022425978875985968) (lf 53332287348821) (lf 53332287348821)) (lf 1153055660596461752)) (node (node (lf 3825410069) (lf 981902375571374166) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 8486511193479468286030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 811043) (lf 1153009474932572172) (lf 811043) (lf 811043)) (lf 3326223)) (node (node (lf 12819112087) (lf 927841584031383596) (lf 12819112087) (lf 12819112087)) (node (lf 55531042054213) (lf 9372081016405773746266) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 140750106034196) (lf 1941731) (lf 1941731)) (lf 3227973))) (node (node (node (lf 1368199) (lf 8926167084) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 9371927873127721943092) (lf 3959791659) (lf 3959791659)) (node (lf 1974473) (lf 1022413882771505178) (lf 1974473) (lf 1974473)) (node (lf 9224480056518695862450) (lf 1153049059767681072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 981886982274367546) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 963872580610719802) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126020867820241098) (lf 140754334187576) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 141304224653501)) (node (node (lf 50031738707987) (lf 1080983766396960858) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 1008926169741606996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003056068993060733092) (lf 1153002877996924942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083)) (node (node (lf 1319065) (lf 1135009369000722476) (lf 1319065) (lf 1319065)) (node (lf 127008023060679) (lf 124809066274904) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 1153030366324899862) (lf 8389501029) (lf 8389501029)) (lf 3342681))) (node (node (node (lf 1253509) (lf 139646432804871) (lf 1253509) (lf 1253509)) (node (lf 11879669903) (lf 8412553067204515938358) (lf 11879669903) (lf 11879669903)) (node (lf 981902380672499858) (lf 1022435873407041568) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800631) (lf 990910677894529112) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 981897977390645326) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 8412697184591615311930) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 1022435875822960708) (lf 16980386013) (lf 16980386013)) (lf 17249067261)) (node (node (lf 14698111115) (lf 1144037459715145824) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198964) (lf 1144052852273938516) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243941) (lf 8117423154432903200782) (lf 62129454243941) (lf 62129454243941)) (lf 3309863)) (node (node (lf 88253503491431971867082756) (lf 139646433132588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 140752723214348) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 8560081971703559094304) (lf 16175194343) (lf 16175194343)) (lf 3539301)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1144039658134208556) (lf 15503515811) (lf 15503515811)) (node (lf 13893197963) (lf 1022407285298987028) (lf 13893197963) (lf 13893197963)) (node (lf 16175145137) (lf 8117360116132747804708) (lf 16175145137) (lf 16175145137))) (node (node (lf 11476885643) (lf 1135006071070359604) (lf 11476885643) (lf 11476885643)) (node (lf 3288702993) (lf 9371909859828724056118) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748119) (lf 1022421580158320678) (lf 119311441748119) (lf 119311441748119)) (lf 16443580633)) (node (node (lf 14429659287) (lf 125353251864660) (lf 14429659287) (lf 14429659287)) (node (lf 101717107859607) (lf 8043744299713359953998) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401323098144) (lf 6493893502061884063756) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293449)) (node (node (lf 14832607381) (lf 1144052852273938437) (lf 14832607381) (lf 14832607381)) (node (lf 175926021652512) (lf 8486511200076538052698) (lf 175926021652512) (lf 175926021652512)) (node (lf 909421) (lf 6789194534027151147028) (lf 909421) (lf 909421)) (lf 3440955))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 8043708256622689763380) (lf 11879653543) (lf 11879653543)) (node (lf 16040714439) (lf 1022413882503069718) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1153022671488221232) (lf 2007267) (lf 2007267))) (node (node (lf 13892706443) (lf 1080963975053443126) (lf 13892706443) (lf 13892706443)) (node (lf 12550840499) (lf 8855473083357955145782) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 140749300326448) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1007707)) (node (node (lf 5973155865) (lf 1035945571099918422) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 9298185947122674466894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 8117360102938608271372) (lf 1859747) (lf 1859747)) (lf 3277077)) (node (node (lf 12819062927) (lf 1008906378532012076) (lf 12819062927) (lf 12819062927)) (node (lf 11953940565910847266820) (lf 9298194964217533874272) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 2056431) (lf 1153030366190682132) (lf 2056431) (lf 2056431)) (lf 3162439))) (node (node (node (lf 598023) (lf 119855827861548) (lf 598023) (lf 598023)) (node (lf 1532075) (lf 9298167918430513791028) (lf 1532075) (lf 1532075)) (node (lf 16175079625) (lf 1022435873004388378) (lf 16175079625) (lf 16175079625)) (node (lf 7852564565) (lf 7969876246530466807864) (lf 7852564565) (lf 7852564565))) (node (node (lf 1450129) (lf 1035930177802911802) (lf 1450129) (lf 1450129)) (node (lf 101716973740197) (lf 1035930175722389562) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020317460381850) (lf 124809066807384) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9445872513900345000124)) (node (node (lf 1270064576834265106) (lf 1144034161046044762) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105016045559963) (lf 1135026961187029076) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731273252903) (lf 8117261024846317568014) (lf 57731273252903) (lf 57731273252903)) (lf 3244321)) (node (node (lf 15100813457) (lf 981897974504865836) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 1022401787203895308) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 1153009475872096282) (lf 16980517101) (lf 16980517101)) (lf 3539291))) (node (node (node (lf 1384593) (lf 837768495663366196) (lf 1384593) (lf 1384593)) (node (lf 16040583345) (lf 7896134305132256542774) (lf 16040583345) (lf 16040583345)) (node (lf 46734814781461) (lf 140754333990944) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 1153029269497610302) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 1026933973664432206) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 9371927876426256826426) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510305367) (lf 140754334285892) (lf 6510305367) (lf 6510305367)) (lf 17249050849)) (node (node (lf 12684894363) (lf 1135032459349426276) (lf 12684894363) (lf 12684894363)) (node (lf 8523341879) (lf 9298140915524447191126) (lf 8523341879) (lf 8523341879)) (node (lf 13282128667113555558440) (lf 1153040261392826382) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440941)) (node (node (lf 125906229469349) (lf 1135024762163740716) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646789) (lf 1022401787338113038) (lf 1646789) (lf 1646789)) (node (lf 17114718439) (lf 140750106132512) (lf 17114718439) (lf 17114718439)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 819754093865517108) (lf 1384489) (lf 1384489)) (node (lf 1663117) (lf 124807187431444) (lf 1663117) (lf 1663117)) (node (lf 958563) (lf 1153022670682914852) (lf 958563) (lf 958563))) (node (node (lf 9887652990688889487364) (lf 837769595174993974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 8855419040162426601526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 1022438072832983078) (lf 135804116066455) (lf 135804116066455)) (lf 17248886969)) (node (node (lf 14429905047) (lf 131950321729620) (lf 14429905047) (lf 14429905047)) (node (lf 105015642742935) (lf 9298122896727891165262) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304993) (lf 7231790286609372577804) (lf 15101304993) (lf 15101304993)) (lf 3244301)) (node (node (lf 990895282853200020) (lf 98961684070444) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4765294659) (lf 8486529214475047567450) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 7231952420594004721684) (lf 892971) (lf 892971)) (lf 3350935))) (node (node (node (lf 1351813) (lf 8926167047) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 1008905279020630068) (lf 12416524453) (lf 12416524453)) (node (lf 1695945) (lf 1022425977131155478) (lf 1695945) (lf 1695945)) (node (lf 2023651) (lf 8560172052492199690288) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 1144014369836744758) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 927843783457488954) (lf 12282388643) (lf 12282388643)) (node (lf 14564384921) (lf 124807187726392) (lf 14564384921) (lf 14564384921)) (lf 2056411)) (node (node (lf 14563877015) (lf 1144031962022789206) (lf 14563877015) (lf 14563877015)) (node (lf 12416639145) (lf 9298239990318203011150) (lf 12416639145) (lf 12416639145)) (node (lf 64328208785445) (lf 140750105968652) (lf 64328208785445) (lf 64328208785445)) (lf 3211543)) (node (node (lf 104464343318678) (lf 1135007169977434156) (lf 104464343318678) (lf 104464343318678)) (node (lf 1630279) (lf 9372081019704308629600) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 6789122477532624715798) (lf 1859755) (lf 1859755)) (lf 3342663))) (node (node (node (lf 598041) (lf 125353386082348) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 9371981916323250487348) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1022407286104293408) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 8117540271112959230008) (lf 2007269) (lf 2007269))) (node (node (lf 3422724115) (lf 1135009369739460666) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 8043744288718243676218) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605909) (lf 17181925564) (lf 68725718605909) (lf 68725718605909)) (lf 8523800687)) (node (node (lf 1532059) (lf 1026943869403299936) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029082) (lf 1080987063388209236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143297191) (lf 1153009475066789902) (lf 131407143297191) (lf 131407143297191)) (lf 3178789)) (node (node (lf 11476967587) (lf 1135020364117164076) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 1022413881831981068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2072813) (lf 1153049058291286042) (lf 2072813) (lf 2072813)) (lf 3408225))) (node (node (node (lf 1646761) (lf 98961684070407) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 8855364996966898057270) (lf 12819161231) (lf 12819161231)) (node (lf 48933972254741) (lf 124807187562532) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 1153049060707205182) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981044251920580612) (lf 1135020364721520718) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 9298167921729048674362) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523620439) (lf 140752723689542) (lf 8523620439) (lf 8523620439)) (lf 3195139)) (node (node (lf 14832328853) (lf 1080990363466727526) (lf 14832328853) (lf 14832328853)) (node (lf 1564859) (lf 9298167937122211463254) (lf 1564859) (lf 1564859)) (node (lf 128108608659625) (lf 6789077440436839301140) (lf 128108608659625) (lf 128108608659625)) (lf 3309873)) (node (node (lf 1026919682161262724) (lf 1035947767908483116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1908937) (lf 1022413881966198798) (lf 1908937) (lf 1908937)) (node (lf 2089199) (lf 7305793446681575456800) (lf 2089199) (lf 2089199)) (lf 3359083))))) (node (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1035951066443415596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 1022435872199081998) (lf 6107521035) (lf 6107521035)) (node (lf 1657386792662171696) (lf 1153030366995988512) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812062219) (lf 1008905281637974068) (lf 1812062219) (lf 1812062219)) (node (lf 1071953479747289230) (lf 1135007169977679926) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762974726246480931749908) (lf 1022438072698765348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 8560280150977884684358) (lf 16577650871) (lf 16577650871))) (node (node (lf 810731505810817156) (lf 1144027564110495822) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 9372026955618059157562) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523538511) (lf 140754334449752) (lf 8523538511) (lf 8523538511)) (lf 3514795)) (node (node (lf 12684894357) (lf 1144040758250029158) (lf 12684894357) (lf 12684894357)) (node (lf 17114325175) (lf 8855473100950141190230) (lf 17114325175) (lf 17114325175)) (node (lf 16175145189) (lf 8117288049742616723476) (lf 16175145189) (lf 16175145189)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 9371765743541136310324) (lf 3288670245) (lf 3288670245)) (node (lf 1941645) (lf 1044959918052671508) (lf 1941645) (lf 1941645)) (node (lf 974899) (lf 8117540260117842952228) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 963870384741597238) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 8855446061760190873654) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270018969750) (lf 124807187660848) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1153056760913395896)) (node (node (lf 3825410071) (lf 139646433132551) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 9298140911126400680014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214430691488) (lf 1153006176397639692) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244303)) (node (node (lf 10805797007) (lf 1135006070465789996) (lf 10805797007) (lf 10805797007)) (node (lf 8338874188302428700867) (lf 9371981937213971415130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 882808890990297108) (lf 614443) (lf 614443)) (lf 3522881))) (node (node (node (lf 581639) (lf 102263507337260) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 8265123228703135580212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16175079631) (lf 140754333909014) (lf 16175079631) (lf 16175079631)) (node (lf 1859795) (lf 8117540266714912718896) (lf 1859795) (lf 1859795))) (node (node (lf 10805715087) (lf 102263507550266) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 8486430117691059191866) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 1022438074040942648) (lf 6241869851) (lf 6241869851)) (lf 1711436586065756252)) (node (node (lf 14564139161) (lf 1035947769988956250) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1026938369496236116) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229124) (lf 1153042460281896972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162395)) (node (node (lf 6509830169) (lf 1008908577555300396) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768226848774) (lf 9372081023002843512934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194661) (lf 8117396137233185439766) (lf 7584194661) (lf 7584194661)) (lf 3211609))) (node (node (node (lf 1384583) (lf 138547525812268) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786243596) (lf 7896044233139708969014) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14430134419) (lf 1022421579755667488) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 990899682778251332) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 113258623828046) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 9298122885732774887482) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353243) (lf 140750239850558) (lf 16980353243) (lf 16980353243)) (lf 1153061709118619838)) (node (node (lf 12550627475) (lf 1135030260460388448) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021045) (lf 1135033558256894036) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076843046387410583718) (lf 8117396132835138928654) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211559)) (node (node (lf 1351717) (lf 125351037141036) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 1022425976460066828) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 7305703374689027883040) (lf 8523735143) (lf 8523735143)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 1035953265466703916) (lf 15503532199) (lf 15503532199)) (node (lf 1663115) (lf 140754333843470) (lf 1663115) (lf 1663115)) (node (lf 16175177905) (lf 846773497975144484) (lf 16175177905) (lf 16175177905))) (node (node (lf 11476770955) (lf 1035926879268028468) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 8412679167994082541622) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1022413883576811558) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577667257) (lf 1153049062720471132) (lf 16577667257) (lf 16577667257))) (node (node (lf 84023517546404981246148614) (lf 119855827861588) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 1080977167783460942) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321697) (lf 140753059471464) (lf 6510321697) (lf 6510321697)) (lf 3211529)) (node (node (lf 14832607393) (lf 1144046255673950320) (lf 14832607393) (lf 14832607393)) (node (lf 4228259873) (lf 9372026971011221946454) (lf 4228259873) (lf 4228259873)) (node (lf 16175145161) (lf 7969732111551181389844) (lf 16175145161) (lf 16175145161)) (lf 3227961))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 8412553066105004310580) (lf 7046832169) (lf 7046832169)) (node (lf 5302181903) (lf 1022405086409916438) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 140750106181670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187983) (lf 1026920779524898870) (lf 1187983) (lf 1187983)) (node (lf 3959840803) (lf 8855464076158700388406) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332377) (lf 1022435874480783408) (lf 53332287332377) (lf 53332287332377)) (lf 2056315)) (node (node (lf 5972893717) (lf 1008923973201428566) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 8855446074954330406990) (lf 1515577) (lf 1515577)) (node (lf 1876195) (lf 1153012773467504652) (lf 1876195) (lf 1876195)) (lf 3178773)) (node (node (lf 12819112079) (lf 100061195714604) (lf 12819112079) (lf 12819112079)) (node (lf 11953868501719538221060) (lf 8855464099248444571744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941707) (lf 8117423157731438084116) (lf 1941707) (lf 1941707)) (lf 3260741))) (node (node (node (lf 1630343) (lf 117656670355500) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 8412724202890844700724) (lf 3959775267) (lf 3959775267)) (node (lf 1974497) (lf 1022418280818081818) (lf 1974497) (lf 1974497)) (node (lf 8389566565) (lf 140750106329144) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187981) (lf 981886982408585274) (lf 1187981) (lf 1187981)) (node (lf 11363716796102272647188) (lf 981886979388637242) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126020867820241050) (lf 124807321976894) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 141304224522429)) (node (node (lf 50031738707979) (lf 1135026961791287386) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751532957909018) (lf 1026940568519524436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074083391570215076) (lf 5903633721598635327502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293467)) (node (node (lf 1319057) (lf 1144016568389681196) (lf 1319057) (lf 1319057)) (node (lf 118211393151171) (lf 1022395190134030348) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693613) (lf 1153042460952985622) (lf 7315693613) (lf 7315693613)) (lf 3359067))) (node (node (node (lf 1384581) (lf 139647037456428) (lf 1384581) (lf 1384581)) (node (lf 12819243175) (lf 8855274924974350483510) (lf 12819243175) (lf 12819243175)) (node (lf 48933972369477) (lf 1022438072430329888) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 140751985410136) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 981897977524863054) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8486484160886587736122) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843421) (lf 1022438074846249028) (lf 1843421) (lf 1843421)) (lf 17249067249)) (node (node (lf 14698373275) (lf 1035953267547095140) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 8265123247394833252438) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 1153025967741452302) (lf 57731273498665) (lf 57731273498665)) (lf 3326247)) (node (node (lf 88255274378863047984037892) (lf 981902372551442476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646791) (lf 140754333827084) (lf 1646791) (lf 1646791)) (node (lf 17114734831) (lf 1153018272367902752) (lf 17114734831) (lf 17114734831)) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 1144040757645852716) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 1022408384810631188) (lf 14698504387) (lf 14698504387)) (node (lf 17248952497) (lf 1153018272636338212) (lf 17248952497) (lf 17248952497))) (node (node (lf 13624369291) (lf 1135006071204577332) (lf 13624369291) (lf 13624369291)) (node (lf 7583703085) (lf 8265123229802647207990) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 1022424878693253158) (lf 119311441649815) (lf 119311441649815)) (lf 16443580601)) (node (node (lf 12282159251) (lf 125351037140999) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 8265105228598277226574) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305049) (lf 1152999579327774732) (lf 15101305049) (lf 15101305049)) (lf 3326217)) (node (node (lf 14832607373) (lf 1144052852743716988) (lf 14832607373) (lf 14832607373)) (node (lf 175926021586976) (lf 8855446081551400173658) (lf 175926021586976) (lf 175926021586976)) (node (lf 893027) (lf 7305703368091958116372) (lf 893027) (lf 893027)) (lf 3473723))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 8265069185507607035956) (lf 12416524455) (lf 12416524455)) (node (lf 13893165199) (lf 1022418280549646358) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 140750106263600) (lf 2007251) (lf 2007251))) (node (node (lf 1695887) (lf 1080963975187660854) (lf 1695887) (lf 1695887)) (node (lf 12148170915) (lf 9371981917422762115126) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210304249880) (lf 140752723509296) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1007675)) (node (node (lf 10268893333) (lf 1080981567239487574) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974313) (lf 9371972923417646891086) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876069) (lf 1153018271025725452) (lf 1876069) (lf 1876069)) (lf 3293461)) (node (node (lf 12819030159) (lf 1026920777309929516) (lf 12819030159) (lf 12819030159)) (node (lf 15369543875) (lf 9371981940512506298464) (lf 15369543875) (lf 15369543875)) (node (lf 1958091) (lf 1153049057888632852) (lf 1958091) (lf 1958091)) (lf 3211591))) (node (node (node (lf 204817) (lf 123154228576300) (lf 204817) (lf 204817)) (node (lf 1400971) (lf 9371954894725486215220) (lf 1400971) (lf 1400971)) (node (lf 16175079569) (lf 1022438072027676698) (lf 16175079569) (lf 16175079569)) (node (lf 7852564533) (lf 8117450199120411656248) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 1035930177937129530) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1080966172667183162) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 124809335242844) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 1270064576834265098) (lf 1144034160575987719) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 103916399648923) (lf 1144034160575987796) (lf 103916399648923) (lf 103916399648923)) (node (lf 61029808136231) (lf 1153006176531857422) (lf 61029808136231) (lf 61029808136231)) (lf 3277089)) (node (node (lf 2617548835) (lf 1008919572671741996) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1022405085738827788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974509) (lf 1153018271965249562) (lf 1974509) (lf 1974509)) (lf 3195229))) (node (node (node (lf 1646737) (lf 837768495797583924) (lf 1646737) (lf 1646737)) (node (lf 16040468623) (lf 8043708257722201391158) (lf 16040468623) (lf 16040468623)) (node (lf 51133264076869) (lf 1022408385884373028) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023655) (lf 8117459209618201296958) (lf 2023655) (lf 2023655))) (node (node (lf 46732801122323) (lf 1035941172919189582) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930775) (lf 8412724206189379584058) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510305359) (lf 1022435875957178438) (lf 6510305359) (lf 6510305359)) (lf 17248952545)) (node (node (lf 14832378011) (lf 1144039658604183652) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705591) (lf 9371927891819419615318) (lf 69823216705591) (lf 69823216705591)) (node (lf 13282160193960348811304) (lf 1153042460416114702) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457325)) (node (node (lf 810740302977712260) (lf 1144031961552699436) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270277) (lf 1022405085873045518) (lf 14564270277) (lf 14564270277)) (node (lf 16040911055) (lf 7969849211738563002400) (lf 16040911055) (lf 16040911055)) (lf 3260777)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 8264961099116549947444) (lf 2751782949) (lf 2751782949)) (node (lf 1810629) (lf 1022424877485293588) (lf 1810629) (lf 1810629)) (node (lf 958547) (lf 140750106165284) (lf 958547) (lf 958547))) (node (node (lf 1206973497100812292) (lf 837769595309211702) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686377) (lf 9298140897932261146678) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270019068102) (lf 1044959919260631078) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17248755897)) (node (node (lf 7896026202252887867526) (lf 131950455947348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 9371909873022863589454) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821465) (lf 1153002877862707212) (lf 17248821465) (lf 17248821465)) (lf 3260685)) (node (node (lf 990895282853200012) (lf 981883680853491756) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13356277955) (lf 9298185953719744233562) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 7969822183543728963604) (lf 909411) (lf 909411)) (lf 3375425))) (node (node (node (lf 1613957) (lf 98964972404780) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 1026919677798547508) (lf 15637749925) (lf 15637749925)) (node (lf 1843407) (lf 1022435872735952918) (lf 1843407) (lf 1843407)) (node (lf 2023635) (lf 1153029268558086192) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 1144014369366392839) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 7896134307331279798330) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 1022421581366280248) (lf 15101272265) (lf 15101272265)) (lf 2056379)) (node (node (lf 12416393365) (lf 1144031962157006934) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 9372026966613175435342) (lf 12416639129) (lf 12416639129)) (node (lf 107598678076773038304280644) (lf 8117423153333391573004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227927)) (node (node (lf 104464343318670) (lf 1144014369366392876) (lf 104464343318670) (lf 104464343318670)) (node (lf 56630687948871) (lf 9371981942711529554020) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056395) (lf 8117288050842128351254) (lf 2056395) (lf 2056395)) (lf 3375445))) (node (node (node (lf 79791760605869320014184452) (lf 126452763508780) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068262641749675245580) (lf 9372026952319524274228) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 1022408385615937568) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 8560280143281303289912) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 1144016568389681157) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 8265105217603160948794) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057749) (lf 1022424880303865918) (lf 68725987057749) (lf 68725987057749)) (lf 14093884496544902529086)) (node (node (lf 1794203) (lf 1035951068658057312) (lf 1794203) (lf 1794203)) (node (lf 9224227824150619963546) (lf 1135030259721961556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135805189808295) (lf 1153011674090078222) (lf 135805189808295) (lf 135805189808295)) (lf 3195173)) (node (node (lf 12013838499) (lf 1144027563506122796) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1022418279878557708) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 6493992592248802672672) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 7379454317793767374980) (lf 98965106884660) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040386703) (lf 9371873831031705026614) (lf 16040386703) (lf 16040386703)) (node (lf 51132995510293) (lf 1022421580024102948) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783959) (lf 8560181070686570725444) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840614172431630340) (lf 1135020364855738446) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 9371954898024021098554) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620431) (lf 140754334302278) (lf 8523620431) (lf 8523620431)) (lf 3227907)) (node (node (lf 12684845197) (lf 1135033558861054054) (lf 12684845197) (lf 12684845197)) (node (lf 17114325179) (lf 9371954913417183887446) (lf 17114325179) (lf 17114325179)) (node (lf 16175145191) (lf 1153003977911222292) (lf 16175145191) (lf 16175145191)) (lf 3375413)) (node (node (lf 1026919682362613892) (lf 1080983764853276716) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638143177) (lf 1022418280012775438) (lf 15638143177) (lf 15638143177)) (node (lf 1958095) (lf 8560172043696106668064) (lf 1958095) (lf 1958095)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p31847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5258eccff163a2dd267fc5030a0e2c9a67ac37306ea29c2651c8210e352cd608e832891af05143afc0d100fd1abe3af8f8d0c8618ec2da86330c321a9459a824101aa1abc46b807f1dea013c2b18ca313011abe35788d7807a00fc6888c8d0a7633d2357c0d50c6618ec3528241051e2cd403f8ef50b6a190c31d8563009e193c2e686330d4a0cbc35d86af0d7e328c46b898706e60e4c3ef86c499473444651855519fd3e3631d86330b1e3e161fd86a296c7034c03f475f8ebe337259ac63b0c661a8c0a386a48ebf18ec319875f0d4e3e3459a814518e92cd67c686330c761d7c352858f0b223e1459a8c7516c6063c6864f8d8c6618ec3af86a51f1a33327c7c71b10421cf27c6c615072232ea5b1c6bd16c61af426e845312852d8e7c784db169d25161d48482928725144a1807e9633140c2828b1892bb256c4ae807e8f273b9c387475f8ebe1a84683857f1f0a2cd47c6879318ea2d8c0c78d0d1f22136c7c74f918d7a2d3a5b1cb631a1a11e40c38c2a8f27341c35e879316c6343428984dd089e2e4a5b1c195185611f420f8cf48f2732ec35d86af0d7e3e4426b8ad316ca2d8c1c787931e911c4e38980fd10061cd2787c4b700be3c3c3e54f919a0e34342898f8f889e2d627c6c6150ebf3e1459a863b0b6a18cc30c86a301aa0fec0a38d110d7609047c486bf06da0b1c16f82dd18563234115875f19d23e341b988d29f1b17042da8ef500fe3e2e024828c8ebf00cc35e827304de303c65181d71f1607c45f7875f0072065c0c5882100fe343463a8753128a136c05e812b03953e2e0208031010602ec05481f10e4e1d8640d87609f1325dc4bd807e9f0b1afc7c2836c973f032c03f4b35973e110459a4b9f8d762f0c35e8505173d3a8675083929f0f051c03f4b1d8a0a2c727c2c6430c76197c2c386a505ba15227c1c24d06a13e062f982889eff089c0f64f7d82ea060c6fc4f7b85860b0420546e58d7617f437247d58f361ea43ea4f79895a3a327bbc1470482035403f4f758f521e6a3f8c80d0fe13c7e35b83771e3d3dce1ea85609ee320c43c88f6f8d661b7c313834c9edb3b4c4114f6b8c0a0a3c1424f438d6e0dc478f45598a56156274dc5bb0c8e134a400c6bf10020d8474d82c105863d0a7b4c7510e8f207c3a34e999e1e017a400c6bf0b86096412d8e988f1f072c19a875510361e3a385c70b0ee116a640085a89ecf17bc3714f658cfe1b8a7a0c6bf0c960b041618f4109a9209635f84e502ca134426785c30c960d8a382c70510493d8e38588230d893d8612a85c49ebf102c2e24f5d82ba3d5a3e7c8330f9d3d6e1ea8e949eb317bc37447df904a209c3d047078e0e1f7a7abc6bf05760dec1ae4f558d7e0e043754f538d7e0df41b14f518d7e05bc7524f4f8d0e047419644a7900a181a105c20b05191286253863f09413d3620a841100591b0e35986c31e973c8c7a4c6b30cd2179c36f4f478a6217dc1ea86830ad11b961bf86e49e8b0e1437247fd8e161ff42d447d38e0e1f4a79ac6bf1e691f4641387d09e8710647a0c4170059102e207840b00593cfe14b86049e7b14cc29a802c9e77181479cc825104e201a79bce9f10093cd61b486d89e67178c798c6b30dbd3cbe14b86069e5b176c2e24f2b8d7e0df412a8f1a9e5314bc33085d90a913c9e05b825506fa0a22792c687023a0c9a791cf1710613c8632584a88fff1ffc2d44559877e156278fc2ab06993c762318687023a12a278dc15d06c53c663e78f179066208a78ac5f904353c4e07181069e2317e43da4f0f90061c4a786c2bf0c9a03bc1934f0b873e0f62784c03d0466076c0fd42f186260d12173c2e70c720bc2783c7311e0b20843a9415788c6133a0aac15700120552073c0e901ce1932781c2b506b53c0615983269d2b1a1474a4eff8c82192c24f4df19be2378c1188dec9be308b41178df09dfb00ec09f807e9de3156c1f98ef09df714c42ae85c49c0b076c0fc4dff8cbe0baa6fecdfd1c0a0f846ff4dfd87ca0fa46fe4ef98bee3bde20485c49de301347784ddf845e08ac6ef4ef5809a08dc03f4ef3881a1712778c21b00560f6a777c04f07e601fa776c5310d7619f43264eeb868a3ba632f82ee9dcf20843af47b5846601340ed821a80030034001800100be0f0438681d5903e1ed20e9c52703a60754772c44b00fd3b8e1fe807e9dc33b743658edf90461c2c3c88811069a16943174edd8b2e1674317834d1db7205440e87949db301cc2614ed78bfe10ea76ac16902da00b2753c4630d7a3a9c26a841707b13b4e41987909da304740e14e979d2e1352767c3cf00591e4e41888350e161c1441187930d8e188475c4eab8a52195c2e78eaa9d9b0cc41ca4ecb823a128a764c2b505dd3b1e35c84f30db13b1629785469d871cfc40d87269d831a1c3264ebf978a13e427f84fd17462ce45c38ebd8d7a057c75347a789e61ae42ee865b0db11c2638487a69d770fdc3514eb98d9216741a64eb7876e00b275ac6bd08c6104c2664eb38d7a3a9a758c6530ba21b12754c34f0c423aa2757c8351d5b209c3c94eab83d6150a754c3510b3a1b12753c4131d4b118c26a47ff904e1ffa751c39f07da19741dd4ea18f3e3a7e41988309d3b17443644e9b89a6192c1b04e9989a63a5e234846b00593a5629885f9043215a2749c6810dd53a4603980790545) (ReplayFast.packedGroup 6 0x158e29885628ac314c42b041f7807a07da0ffc03d03fd07ee01e81fa83fb00f40fe43bb807e0eea1adc6bf06b50d7635f835c86bf1afc1af43618d7e0d82758c6b11d61152e297854a8a9f14bc2a746d98d721b6236bc6b90dad1b4e35c86d28da31ae43684fd78d623f5a73ac03d1ce91abe2e986ae9d371af474d4ea3807e3a8a37dc6fb00253fee1ed8533074a19327fcc64d01e63fca7fbc46508ce00b27f9c5bd1fe53ebe09780371f5d3fce2dd80991e793fa66fa84319c9e0e4471b43a388620e8c1ec4fe78c6a18f43514fe38a6208647f14fe58cba161c3514fe18b9e07ac1304fd78d6a1acc5d64f738cf217c4298857f1ee53f4e7eb8efb809e12825c4c6690cd62e2275dc33f1df5151e32e8ebb0a8d1ab67e986ac9faf19e425084a3074a0f627e9c4ff1f9713e459346ad966214145cc46ab8d5618c43564fb7882a3dc605a80988ebf12fc3af4f638d461a940a383449e3712f42504efb867a01fa73ec67b0b220cf43524e7580ce007c0fd4e218096013419649658cf60cfc089832691ab09341bb8f1f0f371e6c3d48fd690eb1ac47b147918d6239f2385c70b0f2120c631b84950d4d1fa632785cd0a521ac43f1877f1046150c167847f0d951b9632785cd0d8b1ac436246df8a623f8a090c7e90be62594358803f0d5e04843728f1b1062234c444885b049a0dcc7e188af0cda3c7c3cd87a910763d2436f896f0bd614c42bf86770ac63c5c47a856104d210c477d483192ca3c6c37286b1007e1abc2e6864f0d8a208c41988311f86235443a837506e6227243ac6b10b9a193c362882310661e4401e803f1e96388443a857f1ce9235635886c5104620cc3c8803f0d5e0dbc7a588750a6219dc7f248759fd2217c7e488d4906320c43c88f1b0dca1fa443a883f06da093478f83731cc621c433d8f709e37259437287e9007e1abc0908fcb1f863edc358803f0d5e23844bb886b117a17343278f1a9f9717cc358888910ea20fc44c85cd0c9e19d47a288711e373d8c7e446e59fda25943f486e51fa600fc35788890b9a193c78d86770cf6223c7f388709e37259409087e90dca3f4c12a86b1007e1abc444864f0b9a1b14411883310623dc478d806d00de18e415d8871068a0dd43528f490afe223a7b8c36f1e92223c2988fe48dcb19d437247e9858e3dc43f4836d19b53dc64b282c700da01bc09087e906da3dc41a28ff69ee317cc01f86af0cf63d147e58f7112ee234c1b98e629ee300f47b88e1f1cc607ac1b988469fbf1e143bbc80d0eed3f2e329803f0d5e0dbc7f28fdf0ca600f42e68f711e96387c0f5885e9ee300f47b8886a8fd3048412a8fcb06fa1fa43208f1a9c3b0dd47f047e980da0b1c0378345007e1abc37287e912ee22bc19883751ca51fa6372806d058e01bc1a2825512ca00fc35781211fe61fa435286391e351fa62e686b10ca61b14415880d0fd214a42b5857f0a8238740f5837510853fce03682c700de0d147f94fdf92ee3f7c42d4fe58be615fc2b1826f1e2d387632985cd1e9600f442f8e1d1fc93fde01d803d1feb387c6d682c91c9d3fce01e88bd10d6387619881eb1c393f2e12a81211f953fc601d803d1fdf307463e82c919793fb61b28feb807600f432f8ec89fd322bc3278fe49fa700ec01e88990cbe3f4a7f3c3751e953f9645788b10b9a3d2a363c6b10d8d3f8e2bf86771f713f862e88f4a9fbf17447a5896e9ee307ac70f4f178afe17b430c4e7d8d8a3c5c7b84e759cfa14ec73a4f639ec61e427eec82f0e120e4a7a5c6b11e961b127d7c47d1f5d3f460f58fd09fb70b143264fc38cbe3f0a7ecc18f08553f5e41d8f489fab1dc41304fd3856a0d941774fd18b9e14a432b82a7066215047e7c2cb1f9b1fa440687849f970aec1bc8f1a9f9309347a14fc78fce20743ba4fc5854e0cc41814edb9db618ba7e1c03b007a0acc19d82ec9f8307ac63e4fbf843e327a7cecf9d00bd3ef6136827306c53eee02f8f9d01413ee62f6856292cb04844b289971f6f19d47b34fb59da61e7a4b2cfb5089e2592357c52f0d5d3ed622084ff11f91abe32e85870a8d04860908039007a1abc35e861508823edc6468fb49f6f00e401e86bb191a21aa7dac84b0a0a214a7d9c80d0fd1323665d8c8d04ba2fba056c04101591c4640d871100bd1e4e02f879303d93e3632785cd0a520bb40f385410d8a341e3f3881d1051333609d807e98eb125c0e047c98f9212d2623c33f00fd204e3e2873b903e1cea3afc4c100fd18ee0a1875e8b83209c409862e82431abc7c684530c7618cc66686a70c2a164468385c100fe3bf40908143027630ac63a8fb3188d1c4e389805e9f67010c65d80c5091a14447d38fb1839633fe67f873e9f5f3ea407e8fad8f8e1cc641087309f5713745cd4fa987ce12da7cecca30e1d333630a86a11f52034c6668f9d19753ea635086150b22333465d85c100fe05147cec39118e917062da80490b823e727d3c0d902192c5e58b84f509ee13e458f4b17962e2ccc2808b7e962f140c2828b169f4b2c842838b6e9f472ddc27d8b289e0b13f427f8b148e373c1438d4fa188ae01fa7cfc0491f3b01341434f9b81960a227ccc37115753e5e334867115753e5615482ab14493e4e18288370f1720743c54f918cae205640e88150c5d1e0641387809a231d44391c81f0e451f263e48cff9036)) (q (ReplayFast.packedGroup 6 0x43963ce8738a1c71e7c1ca50e180fa01d422c50df8ada0ec279dc5c91e7543761f28710a1b73b343ef90d98b92435e32986c4a1ab0acc84b4f218d0e04747908f4ea1a71a142fc82190ac5434633186d88657107421385c486470cac3208322a19f239c282890ca19b130c21f83d6a197036407e477b8e661dea864c1df03f5431e28b84c2a18b176c861c65d0a910c5e24484c2861f0c5c187864ca18315141dd50bf81b603f285ed0b3013942ee39e90b98e6203f285bc009013d42d606c876381fa1cbc39d87fa8e6f1d8c39b50af810642ba859cca30e4941d607d9075021942be05590af0e4942c606f8153021a1cfc3a550af9946027a7b7ce9f1da63dba856c7a10f3e3ab474f8f6ea157192431e8328a1531adc85385a90f2e20e47b750a78c4618ac852cf3121473abc1a650a188261352767cff72102127c08c8ecea13f08ec0fd4f3b9e761b2a84ec23d03f1426e153909986620b2a84bc67b0649425632884df0d8d424e393873f021942468488b5b09b62d42848c4df09ba2e52847c5951e614236683853ea117037c0855089810e02aa843ccf719361554681508588f203f2387c70f0fb215e2841c5d10ca21b12840cff7094541fe079802ca0fb075c0f646c38c9e1b0a835c2bb20d541ee10d8286a0f31174242507781f641d6398873ca0e70a9c820507184aa4142837c22b1d3141b633785589ffb19447fe506b86f209541b150698cb61a8a82dc67b20b50d6e15d837906b5419e10c832ca0cb0cc4153830486b709541ad505b8cbe416a831c5f70d060f542b0506183d6195c2a0505f8cf21a8a82ec2b31bfd202e32886c68d031a042fe880aa0b70cec353505985660cec17450578182028282ac1eb0595414e1b282b5205941461b28f0286bb0d941ae504f8d061932826c5db2097199476250498ca63ff21adc36303060d6a823c08b0059411633b8568a0870a9c32990418a5619c440a435d856a0d7281fc717104540f63888726a0770aac1a750398f0e18ba81bc56b0a9140d615a82eaa0671cc438650318b361b2a400c165100140be20684d4a05b09541b0502b8b9a193c3654eb9881a3ae2813c677204d40a62e886c4a04f15ec81150259e461b12811c5f90ac140860ef81f6a03f1f0c416501d873e0f5a80dc6c520333db41a744ed89da3e323dbc7b70f560ec280bc6a30cbe0d1280ac5d90cc21b422a3c58b0a8d0ee62ed83b91d89404e12a828ca023196c76e500f848a164a806ce91201709041a250098e1e401e3b68202a00b0a2414582530435400e1128710a0030aa41a74fff9e321b2a7fec5d10d953ef60878fbb8e761c0a7d3c4f10da93e362ee86d09f0717f47bfc6750dc53d962fe8f649e8b17743694ee18bf63d9236bc5dd0dad3b762ee84f30da13ae627284cc9d5308ec0ff4ea78cb61a9274ec2430b253a5e23184cc906719d4418c5fb0dc5209e0188fba90431ac47c641d389de074a40fc6b11dc120763588eb890371af474b45998b323b7240cc6b11d51151e2978546902f013c75348118d0e3b2a406c63f1061202e35d8f4490071afc7de47fb80863e9a31dc2410c751fe635b8f828fef00d47bf47ef8d623a72178c13b05e1082e129820a819b033415143518d6e0d4229fc5290a7d03ee01980fa83df00d40f741f1806a07c20f6c03503d90ec601b83b0875f00dc1d743b3806e0eca04ec0310139027e018809e814300c4050410f8086043a086c0430219044602181108217010c08540ff806603fa054c041015102ae02080aa840b01141024207808a081a101c045040504060198100876b00dc1da4209808a082207ec03301f90f0e02383c2878b011c1e243c1808e0f021e3c047078d1dce41387728fcb209c3f2471790661c5a38ac8330e291f8641987ee8e03200c38047af90061eba3b5c8030ed51c7e401871e8f77200c3fb472990061ca23dcc8030f751bfe40d86fe8f5b206c3d6476990361da239fc81b0e7d1cce40d87328f53206c3dc47878f521e1a3bcc7a90ef11f0e3f087c28b5320342d447e7901a202a0ecc81d03b11e0e40e87828f8320743e047b3903a1f9a3cec79d0f651f6e3ce87fa8f9b1e743e647bd8f3a1ef23ecc7db0ff11df63ed877c8edb1f6c3b647638fb61d8a37ec8210df91f5e41087d68f5720843d5474990421d2237dc81f0df51d9640f87d88eb7207c3b2462f903218ba3acc8170c5d1c5e408862e83b31d6c0ec47158eb2076202fc71700bd1c3e38a805e8e1b1c3c02f47038e1a017a009c70300251c0638080128dff1bfc00946fd8dfa004a1a6c6b706990d3e35b834e86a71adc1a946cb8d621b2a364c6b10d91132e35a84ca8a8314a42a045438a52150a1d1c04f07453ee62988fb89eb31aec7ac4f678d763d9a7b2c6bb1ec93c560268f149e2700ec7894f0b809e3c2a793c5ff1e4d3a9635e8ea482af1af40ab4f038d7e3c0a702c2331c093bc611c8ef08437013410d43db809e0f6a1ecc04f07b10f5e02783d687bb013c1ee46e78d761b9a374c6bb0dd11b8e35d86e28dd71aec3754e938d763a4a0fcc03d03f1134635e84d0899f1af426743638d7e0d8a26ac6bd09a9133635e84cc89a71af426946d58d721b520f2c53503c90e9e29983a68ad314c42b4411f8096047a083c03b020d152629785488a9b14bc2a645678a62159a2b2c5310ac9) (ReplayFast.packedGroup 6 0x9347b742778cda0dd41988ea11e6109b613682770b89471e247810c84cf036c16480fa84bf097c2ce82669f5b049406f8fb1021512c607e8fad09613b6603b8ed8a38b087c0eb81f0a16b048c85a51c387f610dc029849721a60f728e0c459237f175c21551bd83963c1c07e4ee381aa3b8a8ddc087015146e61c68ccea36f305c2aa8c20a36b0e3c65351b38a762d628d8cca7072232f28d7c5111a0546b60498f3ca3570cec60651a98096013485551a7809603ac8d2c15b1e79468e609812f18d94686091919f81b2042a8cec63d0c920cb471081171fe5466e31e8649035e06ac196519984e6300a8c8c53b18f93efe8c88fbf1911465e099812b184546560609193810a027284fc52f0a6a427a8c8c22b044a31da8c7c037006a32023c9c1d70f2546360198037183d0b861708c0ca317462c6598221193d462e1178225191d46263a0810ca30f18548074c119842123c608518581b63eba8c1c5a90f2e0d4a409c129091a043440984b08e371c6c0e54c0d8a5e14d460651819da61dfa8bfc53b18d145f6092810ca2f7011c0218c3ca2f304ec8ba517798c6144c66351758c7a191c251517388fe28fa8b8ccf308fa34128b7cc6908fa31b28b6c52f0a660eea8b5c52f0a62403c74e883ca2d3317c2aa8c6aa2cf0bec61751658c7a19241c18326a2c3322461382c9199145761fa83baa2b3017c3ce83b4a2a714bc2988b6516d615b45b450fd83560c9a872ccc9072232ca7dacc7b0a7633027d2cc6f198e0e446584f858c7a18d41fe8f8482db1d6c381416982da05a479e4c0d847a07ea445c6570a760b2a43ec6db162e3e9241ecc7319960e4465b47af8a5e14c403d80790b251a5e1fe86150d2b035422c455d8cc21b622adc5fb1d250ece1b88fc91f6a0e5a190c50309f22b7a18dcadd09fa2baa002c043000a354a02ac1e10589014e09e8497023d001618d865f008a358400283151ad20c6c0238d731e2635340298d751d46197434a8d711e120c846bc40539e2635340228d61000a0c546b4831b00aa11f40298d7080ab01146b0887d0592357c32e8f0880a70c6c0238ea31ae5001618d80471ae600147518d70800b1ebc6a6855d008e35cc2ad84971aea122418d80451ac211f441e800510fa014c1d985371e12357c29d82c91af21a5c6b44053809614446ae813901a601fc77a82331ad20b246af400588fa001c002805300aa0b1c87280fe8f5f0c6c32f8f128abf0e7c1dd455d808e0fbc6b943b3800e014c02a84b107661ebc3e5455b863601146b080471ae63bc46bc855b1aea157c03d807d023e009c071855d0435157e2ad8d75008e35cc0228d611de235e42af9161023d157e18d80471ae600a401380e307b615766a680471ae601146b0855d0c62197c751865d22a635c46af847d0a76245a2adc0471ae601146b08ef11af20c6c09e811f01c6197c75186990cba35346b88d691e120c866af82c90a76222a18dc0451ac2011c6b98c0f181a456409e849707e20c6c08f802921fa157c1ed431b80960c8418d83150d4a156c7fd5159a2ba35740228d61008e35cc8b29159008a35840238d73181e30348b48029004e03b410d916700fa0f6a8b4c139008a35840238d73181e303408f9167035a07846b7821b046a08dc6b2838b1ad145960228d61008e35cc0258c0f181a0c8418d916722ca0fbc7fd5165808a08646b0515d808e35cc6078c0d22ca459c8ae80471ae601148ac8d60a2cf126c24e864ca2cb01146b09165008e35cc18d81e122b2086a8b2c235046e458e6b283911ad1457e3a9873101f545760228d61008e35cc8af8ef122ba458609d86aaa2bf0c8418a86a6a2bb047c77880270d56456e11b821aa2b3156c2af86a29e2704dc789515783b607da8aac2350486159a8a9c1fb1e1208fc2b151518a9e08fc76246938bb60edc2a7468b8d161a4c326460d8c1e18342e2514f809601240e1514b82de3d048a5514d881a138c268514b82de206c1b14f418c963d0240dc5c304b2096c40d51498cda3cc28a3c40d099945162b58fd0a2873a6c2e25141a0523ce479f513f854e19cc38b513d852e32da3f0c7e110453d0626a84191e8144ee38286c4a27315ac30151379ea205bc2e183629df314c477c51359eea20ec798513382de4282898c3751e6144be2b685e11e7d44b608e84a0a2573cc42d1834ca2530a5c1304f3f8b963cfa81cd09b054e40e2893c23f03fd42a62f18373215144967da8392a2470acc3265121852e0e4a88fc24d069944762b5828f0c091f963f28806a2373a7c79851198572040c17551178bb610ac76280cf0b1a162c03f51158cf60cec7804e8f8aaa3a3a889c141098544460b28463205d443e26f910d8ca21b2a885cebf1765441e883910b13c6136c4f5510b89b2137c50051098b22048403f510793ca27e426e8a0aa20b11642bf83dca20703b4077868d8d2a1a3432641ed859207b2880c13b0d421a643478563062a43fe08f90fd81de03b4326472d87821ef439650fba08a164a87cc3e1073a03f4872d0e5075d43de2aa820480070304018812b02021cd438f8e990006027a3b7c555040a0f1c3de876e9def0eec2ed8ef6a1eb0b8408350f38f7a1d12878c5f50dd5405e1fe83fb00fa01ec80b50ef9c8a10bc6b250ed819e1162875c07d00f2130a874c10b001e080a873c71d013d))) (q (q (ReplayFast.packedGroup 6 0x434c55d47ed86621e0684d878107251de63f28bc703d60a5c2e387ed0f661de43c388091fc2426c12485a315760de47b5480187924a54940880117914a6e2bd8f578cee158a75bc5db1d8a3adc2a4480194360a5c4cc8997100205747eb8bad1eae117c94d8f039e06298294dc65925353c0e1be8f02a52b0d9494a529b95760cc415383930f461e0c820909b178e4a660f392978cba15ec8fe47818f021e8294ac3c906d22f2450d8a61052e172c0ae81d124d62aec19883930f4a0df493987e7168249fe2f2860687930dbc1e4927ea52705040835291809e0f4c01643c98de20f22947c5b709a94a367028285051a08ec93b43c986d22f241e4836514362f0c1b78a61251a2aec15d87e5178e0864869869d212d1f962e3856d225e1f94830528d978607ac14b85c70caa426c3c287770fce3f842d18606a24f090c15150678d0a419a72ec5f9042a079489385629caf39746d0847d1cad4a0e151828887934a0c1e4528b88be132a944c04b00920702943c501171d4a165d38b8b0a022cea941c369250313c42ae43c987920dbc93fc25524fb05741af527b8b96098a93cc6b508be170293bc0c9054549d60ae926887930dbc37889971332452c3788fd7175a49ac22f836f06ca29840ae81d10cb249cc5a0825506c60b0c160864b0c822aec4cc89970cba1afc0df81bd015e02cc016927509723bfc08a920b07a60f245e3807f0a563e5c2c6903903ce153293ac501172149ce05b81be9d6f07cc75b5271846a49be06a82a2a4db153c8a881f6a4d70574835526985760dec1b1526786ea4522932c2551ea5498e931837306e22a22931cadb06ea299288ec5f9050a44742b14f0384aa3c0a930c1d1033d497e3368e9f1da63cc42d18f42a037094c10981e48c4f1b944118ed31d3e193c2e6901b06a2189c2d18f30a4bb17343278540a4b71034268525989ca133a181c39506020c0c33991da899f495c76a84cf09a211ac20c802ca4af11a420b84cc9dcb114477251838d6e460a92ac5c724a21c2c88f52538bc60a5c13b525183d609348944f6b8bf2434c10c856b1ed5493e36288231da60dcc3368f430b463e8291fc8230b4648fa926ce9521a6492e1f983d690031394400524988c63ae2812c779105d3e868128f3088ab11547d0511f8552447a884c58f2211445e32e9116a473172491c521f8256487a882c3fb220912ce09784b285c704fc17151bd825646f2866c3ef21991dbe1f2876ea20314c48804ffb809e3fea89ac66d2269485e2e49216a3b7037c8ed52478a1e473a190c12503950c6e190831aa14f167c85342b985560ae28a4c5e3229148b609e922c96c7012c5b14267825a099a21cc3e90871471e09491c6a15f02ec85750f7844a43da0f6c22903d9076629681d88e2b14b438a5231827a48c20fdc23f03f548661b5921885ab08f416a507d843e41f287ac13f21e9435619d90d4a48b08ec0fc47fb82461fea2afc241019913b637a84ec800b010400243ed87da157a2adc3870ab5490e1fb916ca1e319f4878501d87da40721d1c3ef07453c2e1f68f0a9c0b00f470252418bfe02dc146513586ee44d478f42b9849a0ddc1a642b785720ada91cd02522913d9e91c8b5d0b962792258c12f0961073e33a8f66839b073c0e6807ea47f3b4c1a645898b120ee291ec40d09d2134291dca831fc62d6a91cc9e50ba22d7c37989e50b9e2d642e88b5f09e640523eac7d506a542962ca859d214948de34285689f0f09047c352358bf21592919c23b054548c624c811ea45f17043c48302a45b0c5424a811ea45747f41dd45678d06159a825c1f7209607e2914c2250a76489e0eb81eea44b19dc2b05223878200340554545897212820fdc54503f5421606d812f21090ebe01b87ad0e22001c1d752218b72170c21d510580e612f4882521f88fe46f290ec67909513b8e1218ee2812f025c04a85c4856f0adc016521b805607e25b1c13916c53d9e3778f668dc717f4371521989e643420b1c16302c3058479e5217852e40a479ccf390c0d13b632d84ec901b128433c880d093d485629985310c8e18f424f828b87de0f62141c28b0b720a0a909c52b0bc21ff2908cbc715762f0c907c57b21a515762ec855ca41b20d4756903aa4173cf4751839f0c9a0b0401652099f66150a903c1530e8e1cba85dc0d9217548160d484d0a197048c8655203994647725a3c53b168d480639391baa3ff0f5c85f83daa3bf020c8ef5007a00e1d0a8fec5db0a9147ee0eb8202a3f3123408651f78a22072a8fac01d002e05048f9c3fb00fd47c61f8807ea3df1a3c34c80e6a3db1c6c04f51eb87de10dc1eb51e99d321f2c25a51e79d321d5c0e551e5884a067285cd0f3078912ce25990b90f8d457e8af81caa3c70fe41dd51e1810602a28efc0bb013d4776042809ea39f04ac8e751db824a3ec4086519f848a01fa85dc1232176467a8ecc315046e0d128ebc083017602aa8eac5870ba618628e9c6ef1eb147461f883d6a39f03648de51cd847e3bba374c5fb0dd1437602390dca397005c00e807e8037077c1624015802a006c03f430b80e601d418582d306890b5616a81fa85c7041c16b82e30c9942fe2fb8562812304ac85f408f811e02442e250c187f243028abc23322ad1c4e019871288730e742aa83c2886710cc21c85c4a39317ec3754f6f86e6) (ReplayFast.packedGroup 6 0x20bc38488290f161e0c1988ecd07260b3414c829b01f21daa94cc6f113510c0e05883c90de219442e486c51056208c76992b325b6093450186f1079202c412689bf0ca2172436288230f9e20a435884dd08be132c1a5881f0cce4104058834b07921bc432f824d0b4619442e486c5105e1c244118ed310521e2c41587e70a164a6450b84b90bf20c0c89c86a886070cbc34e83930ac60a6c1008302a5b717243588f430b52179496cc43f14fd4b562fb8560a5a70adc32652cd8ca21ac4966426384c60e5c09891eca59b117433e5257a4ae4932959c5a50c560d3294cc6510d6226fc4fb82ab1e86117433985a510294a2e9599001144d453622e92cca05b1bec38c40b1a53a40b437880b115e9395e04d826281630f2432885c909ba1b2c41187cf205a02c41b786f103a2395c0a592731596273c2f292169caf13749408e56a05b40b4058511d842a4472890c67b0cbe0cec35450518a760ec2816c36f104a057483583c90ca21724378836f02ba0d7436288290d7e40b412a92650c9213bc0e881bd1e26066c19585df242d40b61b7815d06ba07440de8f130d7e19443588a03137e4b6c277845f054e066c8208a1704aa14c42fc832a9efb13749454e518b923df44ef49458c6e134a058c6f10162251494e8af4928b02c41e486510de2251496c9050928b02c41e486510de2453496947df89562512058c3c90ca2172496a86cb105e1c24378902d0162273c14b83970ca21724365845f10461f3c4158f7d0996052c72887df15953df63f391209ca3052c0e2929e8fbf140457481d1256102c681692d507921bc43ef82bb0cf619442e486cb08be208c3e7882b0fce132c94085a1080e0d6c8358f5d06f205d40bd817f1efa38846d78d3f0256030404f87190e4602ac6b68607052e0a6494c886b10da277c4138e5101620f7c75d529587ce47a286dc25506bf0df41af502d879219442e492d50d9620ac3f386f121b640b494a8606a05b436c22f83c90ca2172496a86cb105e1c2441187cf10561f9c3bb86f10a160e4c1cb8131205a0cc497189bea05b19442e486cb105e1c241c983970262117c41187cf10561f9c3bb850b205a4b8e30385a30b42098c8f684caa5bf28542b68a16a1b70f2432885c925aa1b2c3788297139e117c41187cf10521e0c32886b10d7e40b44df825509de0cc486d82a7059a071482080f5142e14c42fc843f0656277c0cd814b250140b696f815d205a0ad44d452e186fa49ca96fc36513514b7631c86410d514b6e1ae89a8a5ab0f24378865109ba4b5494e9050a5b30de441250518b922bd412a82bb06f241443628a0310560c143f3832f212e08648ab8ba70bc244bc79f8ba125af15ac86252d5a53a4b528a6c16522994b5657a92d39542280c182833125a3395452652cf9eda40a2966c673103d4b2e19882cc8ed70c0c0e582050ed61d5a963c56b21a54b0e026804f0ad14b063b58740a503117c9405121852e168430347df829641aa183c5fd0dd50c1681487df224105b61828307055a01140b68204a57302ac688cd11039547b604280c123d94a661c583911bf1484683b810aa2bf036c07d4f0781b604ac8af47f19e0e072a3c7c033006e121a1e4c6f70de21bd496083c925721adc3c78a610cb20aa43f88bad24922e4422e92c31436172c12692110f2e1e543bb867d24a209845e392991785484612682a906a6052c91e47f187921bc495c86f50f1e298432c92c109de117c9638a1b06da172c12692110f2e1ddc3f3925104c22f0c0f387f0a42309342e582a90d6e3f2488f835315760dbc0a581d124e64aac0cf8b411722026c2f2840324f61dd43b8867d0ffa14a490852c98972047440885450c961194225906707b14b1e37886f525864b023c7c6f10dea1e3c5d6906d82be48f23c7c6f125821bd496183c92572286c2e5824d258e1e5c3bb87e704c2079c3c7865517861fc62ed90c3087e15ac5a085e50c091e3e12685cb08be4b1c3cb877704c2079c769879f0fe21e5432f82c725920cec159905905da061c0bd878f06de425c88a8201043204749398bc717222d042f0906c8f1f0bcc126877724f6172c130850b07260e5c114813101821e3a964c24d0b961ddc13081e70fce1adc55d82ab06e241041c98bc7065e19dc94b8bc30a524aec5c884b90d5215ac30552c79332265c7e48abb06760acc1c1909712ca4b161068ee4a5870a5c50d467d8a5619f2960c6f51791406e15e901aa57f104c2684fdb805200ac7ed52bd84ae094c01652bb8d6e0aac7e486731db5416632f9058a5731bd458452b78706419a95ac0f509094ace1b8903aa5630e0c95552af88c61932956c5e90ff94aae08e81bc876f00ac1db926ca5530afc01652a78996169c1a852a58b4e0d4a90cc5dd24314a8e8698a16a543434c582529f870649ca94ec15f22994496892911ea52b179472bc43f159519f633788148beb17d433e85629b3f03940834d9d9b3e367472b52818806132a781c5fd1d270e147494ef38f420e4a75bc44b07750f2637b83c89cab0df48384da38bae3bca1e4c6f10791367e72b847908fe39526cecd9d08ee367a400c81b1e820d82332c6651d6d16e61b185b90b861bac31f84d48fdb11fc6d147798e2e1f8a1e4c8010dea2f241e492951786286c78182970b8e19543f281eb178e1de4830856b0fda)) (q (ReplayFast.packedGroup 6 0x173c830522d81de48b216ac1df05a9482e027920a9f9f173c83081eb1f9d4d862eb8618a6bf04ac3895335841e4cd22cbc59721ad4d761b584f10cc54d6e2ec9142a6b31c2c1a65357816e3b5a9aac5e50c054d4e2f08602a6a3021c858534f9da60d4a9a6c12320e94d2e0af81baa0eb036483a5019a0321b1a99dc68326754d265a984f916b94d1e5dc84f917514d162f18602a6873b9c3fa46d58b6e10aa331c6630da94d06025804903754cfe2ff933ea0670fac38840ffa06603fa99fc0b7050d4cf60ac802ca6770f54254524f849a4ce2239c2ab06ee493a238c47308e236c299cc5e322694cde2d785b70c314cd634185f90ac515962f68564a667056c05981be8a5b056408c81bc855b14b41568716a66304dc08f532fa14a3e8288dc45f2235413e298904ea64f00749934f6d869a3db4365511b89ba40c681885970b3e446c36552398bc648e2996c78305954a2e220928aa6574a442b453298b921b2a993c065020d3b1e2ee8ec6a07f14a481f902aa64b0f3c1d35323809601240dc5321807e00e4215504f88c6413a98fc24d22692dbe22f845d16dd4476129911ca63b057c95f531b8276047a98cc24d21063db41a652e984aa49f61b4927c9d2f10342738e9699cf339c974513782de3d0489b50318d62170440a8835105240c27e3cfc71fc14b5634292d4a62f0aa4167531583d641847e682cea3030aa412681eb06a6460416750d186d64342989ced30fc54c46331836b0da54c3e12b828ca61b17cc35e85d725314c2e97b8ffca61302dc0e053079d6a05dc759514789d2451a982c21306494c0e32592a9082e1352847c8290f821212818d08f0d951f463e8870520623df2980c6350a5e38141744ecb8d0e118c76552ff817e46ea954c2bd25514bf60af8156a5f702f40e552f99ede1dc297bcf6d0ff14bd62f592daa5e700fc01d8d9ca5673ab495987fea5e313340c184d485df00f401d82eea5df05d40e04ed187063b42976c45f0c5f1acc317524fa14a493a975c16f20d53cbe2e58f2ea5431adc75692a09f731a147dc511ba236208a780c3831e01429e152834c8c5f169431788151eea20dc89545a58b4a429a974d27910694b9e39180ac9ec317cc7b052e58a0a2b0a971ce6f1cd211f46d652db8ba23e8296cc15901e54b361f984a0a59318dc25452c58946128423283d8a55b14ac20192aca57b05941ae45b9870205bc2dc52a1a566170233fc67f1ea94a6620684e9205e3a6c234846b257a1712945c071007e00e403591c0a423036409192109f773eec086528787124722934c3871e49484e0e2819aa29b0da47ae5143807e00f42a750278ad6418a76fc67f1d6f17f41c486ea81631bdc0584e5790521f042414e518d7a059412a9142978b15ac9508a728f0f0594829476b8a5617a420185a888cf046c23380f28b3320a4814416b8d8e1e1c41741618c7a0aec1bd926902d638840b040b1a53a02c21e4ceb708550d2e3588371055619cc2cc8edf0d890c0e2dd864c84c70aac328914c83b705bc91e40b181620f2437886510d622eac26e845f04c6297c3638829087e076c1c18b3f25924a1a0edc1db1431098e05886f107922eac131833b05660c0c583834b06de3c945c78501087e2cfa1a5c65109ba1b1c41181d11da61f3c22f92a702960e0c955927306932e3c2808b3e8607098c1b28f5c84c702c437883c9175613743288ab91caa2c1c36388231da63f2450c41db8f062ae4153909b2082079c0f58bc5252e2f02089c3831ed502c694e81d1079219442e480b10d8a208c769882b0eee20a437881db04c60dbc08985a706060d2452682a906a6052c9558b77259a2e9c9078ba124a2280a1a4c3030226169c058826306de07441e486510b921b144118ed310561ddc1a386f10d82100c1a4814b24e613bc1b689df033e0a5c72b434986a60aa421f8a388607076c131836f0566259433d8e2121aa3f0c96241138162098c1e486510b921b1441187cf0de2044c12683491efa280a089c0b104c60dbc0ed81d1079219442e486c510463b4c3e786f10d62484c181834b02964aac9399285037a06fc8698e95249a044c057858500323bba1a5c3530c5a0aa43b5430383a20acc19d90d51e4a0c0c26e845f0996052c10c927325090c0e10c8ba684c7142c1e485c901621944362882b0606208c76985a706a2098c0a586f103b607445018403070649cc728430383b60f2432880b10de20d2c181476b8ed629321a5c24d0b4609240e886510b921b1441187cf10561f9c4148a0309ba117c265814b06960e0c9558f6b13ee4b3450b476b89ba132a181c5c90d8a208c76992b303a220ac358834d06a2484c2d482a902961794181929f14710c0e0e8830284c71724362882f0e1220ac3bb829704c60c12181c38324e6435410c8b3a83b707441e486510b9202c4362882310561bc418183711542076c20192d883b70dc4550845f09ba22f41b78ed30f9e172435884cb02960d2421f81bd037e484c96d8a7f01662adc29485010bf22acc54a9297204e4a6c08c81db25210c0e1e486510b9202c436288231da61bc418185a70b423d0c90b89be860702c41e486510b921b144118ed3256620ac37892db049a093c181928b0696280c1e486510de202c42e486c51052208c769928b0d62142c22f9299137e410432885c90d8a) (q (ReplayFast.packedGroup 6 0x45ac6438a5f18962c1c324863506ca0ba28b5d3c1190f0b1c6438c0d22d64c529acc1eb14314c562978bc1143207ac645516b858e321c606852f1782312c5838a1903d631f41b493c8990f312c5838c8727920b1c2978bc10a6a28640fe81eb06d231f2643cc4b160e18f432493cb276e0de41924c4b8c7a192431a93bb18964f2c9db86a7064a0ca41ff81ad22d5312e98a93bb27920b1c2978bc10b76191c29a8a1903fa07ac63d8c7d0d9e321c9ac8c5d02ea134c62584c717554d6612682a907220e349ac8fe0a62b4eec52f9315278a4f2c1b593c8a79b381485553cb8c7a18d435253c594be4c549dd86490c6a4f1417693cb07fe1a6c0c3916aa797297c98a836b0c7a4eec31a86a727931be49e3c0b116d54f16297853527254c569dd93150c6a4eec31e86a516d602c49e1cec70df14eee9dd93c18676297a9ddc52f17820cbc9dd828f14324efe1548657049a07ac7f08fdf05954ef6643853b19dd4db66348be518a60304095936ca7774eec197852f1782264c4c785b30c8e16f432485350a660cec8d58a5f0cae0aa450c824d03d631e4165877f1da6447c1a9836f071e052c142828918ba0c54059818720fd4eee19d852f1782303452f8fc114314ee635383ff1d3946b607591aca76f18f429785310c6a08e49dac6a707fe164a98ac56b0a5e2f0429a8a192726173c82c8a5f0cae3fbc15480f526294ece058915298cf32fc654839118cd4ec62d985bd041a0a1a9d7c0b10df14eb61fd8458a0d312e48344b9f87f62e7a6f0cde11a5a09746f753a7a74e392a9d5c4d91c294ea65218b6913da2dac3f28b64a74f39ec1c78e08a74b0b7c1a24ec1a5523b022c8c58f0b2201fa9d0c6310c6e2092462d3a111a210fc46293a51196140494e88cea74b4e8425c88d0a74717ec22c521d809e012c90e53a1809e012c9d088cf27464876231921ca747142c9cf53a1809e012427c84f711ca23142fdc5fb081210ea9cfc06900ca130a9cec8d109be23227c6c65b1f194c869cc9356a44b15fc91251cd807a473297bc3f100a6125c01483d695af2b5c27e8503172d2b5e5bd84f916e5258633683751f8924de27292be904b012c02784a890370a9c81847e188c619e4181463f8fc218fc40d837d2641206e3f0816f1036453c8a58961126e3acc47d84ff104925860b7914f229613f4412c82512c1206e1be87e18c7e2c1c3f08afb09fa13fc5728ebd15911f86272863f160e4c74564850724922b9231fc3890c7d1b9e0af8ea48c7f18fc33a92f68ab31f842ac463f8b721b6c31f84630dce47245728ad7159213ec0588afa8b7305bc2dc86410c96206a990cb071326263c8a552b981064ae28f8c38f1cc53de602791f09cdb170c2d893209ccf137c7bc4dab9cce36ac23e8e6ca7370dcc88f522f854e1964198922ea563052c95852e986fa4ba2981c817209e3a9420c9302a7330fbc1ed52d38c421b122acc66f0ab1135632f86bd0b76106496943038d7a0c0c26a50a388ba19ac317466386d6198a43ac415016a10ea40fc11d256d18ae051842a8c5321d41a946238c521874311862b103d1e4612683730c371e4430d86212145186e798861b0f214e5e1bb9148a72b1724362512b855244aa988c5d526214e4e11f81f8a65f0b0412c83628bd309745eb45598bd2156281bc6cd206e1812957c78321350236046802c8d87173436146258d7a4aba30fc62d0c4a187c947c373247f4294997923f0d89481620684e724093e8e32f803d00760bb2764c65f2232040c84e8ec89ccb2c5c7d14da99b5211fc7324793808a1e4a40dd28f0dd50d661ac881aa72338fc29d8e16a71f17dc1ea933b036210ea40bcecb1e3a0fc440b538d89ba40aa9c5c4ff15814bd61ba92f4a71309940618260a0f312b483c538786ea3d241e5538588ba4e1283bc0d9024641da9c2c4ad09053b6e35982ab1db63c7a313c3730c4d4df61559040a6f715b49a952f7a5ee1baa239c66d08e54bde0af928e9b4717cc6d151f38b92443a8ead2f721051f4626e87d09ec3175c7b0519f86e63cc47919094a25b19742f786750a8d42067258ea91c513f961f883da9eef19e435445478ba6161c8ea8fe50a8e3ddc3524b0581a20a8a57cc64f20512bbe1fe919e95c7104c9ab4ad58dda3e0a1e5c3cb15c62b5457c830709fa2c12183c3890cea0c1a56acaef15aa2bbc7c18b0495df0f2c571929d0a062bba1e5c3cb1dbe2c142828aef158f118c8a343cb958e0f2c75e8aee8b830a9c32c85c087974df49bd84f915f1025608e86870bfe02dc1c18ed10382034c9c28213041a47cc840912d094602541e5864b051218ec19351f3828a47ca9c2c3831e423d3c92083cf04ae4aa29c1c1e71e514e063369130a6ff0ff4807537d887e2b1a56ac0b115a94dee76f8b04a6f319d43754793843e1e4a874c73f0ed243a29bbc65b0da14dd634c84950c994dce7248d9b08fa38fa729c38f1ca503fe09780db01fd4dc6380874d02a10d7e12a815d06bd3dee2eb92650c923dec7b0532da09207ac9968828a6df4974683902aa6db3e748ca536b835e0a1a9b4c0d90e254b3e9678fc8a6cf11841a553659e52455c2b153639d5a1c147a1859d0d894c063249300a55b1ad49564f618d7e3d82828c3e920a10ede2ed83b69b471af46d1528b889e4a2a827c6bd209d05862de8160a0c3) (ReplayFast.packedGroup 6 0x45a417544cd8c7a18d435486110d4d0bae19e82d1099a18f431a82eb0d4a185c87244cd98e20bae30a861110790b4619e863d0b76191c29886350ad60bac16886a90d4a12ac37b93cd27ca1f6c4c28bb70dca20b4383851509ae133487d5169807a0fec8d4863d0c92034c0a2807f04664f7419249858c6a15ac31e86a90fb60fec31e86490a5e3814192832927c206b48b447db83ce18f42b586350d520fec19e86a50c2e193c2e686f70dca20ac7d98543006e0fa419e86010c7a192429785310a6a07e4702821d06524f8464789850aee2edc3ed81c9038e017a647d3eb072232b42aa8c8ea7d732442aa8cc2a7cb0cf431e86350ad60b443528617262a4f929f4ca0d1406136c7d253e5867a18f431a856b05a21a9430b93cd0d52490c7da917f07224f8e63c853b19554f862988533092e0f6a9edcc770a76325a9e6c2eb05a246a4297833d0c7a18d42b586a50dee2ec48b286a90956185c9ed93cd0a294f6e2978bb10b76191c8d892f1174213dc2208b36a2cb14bc4bb9164a79b1f74382909516c943f61b6816306c50b462b585ad067a16cc87e86190d3e0cec8d582eb27b6193c2e6832f0dca20ac4148fb30f064f3444c886b124a07ac642854308fa0b429e6d3e1067a43f49e685b30b7a3e7a9f0c44d06794f6e19e852f12ee25ec9ed844d1d754f6e229833ca79b114c75d53b187ea45b28bcc52f12f625dc06a82410c7a192432185310c6a0fbc7c48f8722f23fea87ec28f065e0bac19e85ad276243f430b8120a76318f4324852f12f638841b78fdd0dc943f619e8617188d42ae0b18360988f3e1406a8eba85d715ac19e863d0b6616b431a8999132e0bac30c8e7d0d4a3e1406a8c4685d70cf431a852f132e266431e85bb0b7a192437b93b114c20cec17590ab27c20bb49e68f3d21fa4f6c0ad8e05032e0c9419481b7013143f62dd85bd21fa062c0ba8098a79b298419d86490c6a0bb4297811727994f860c3819527b542ae4cc89970c6a4ec453082eb067619249da82ed064e038c0c893e0864f18f4324832704de42aa9f0c635276229844cc899705d60cec32493b505da05ec9efd3bb1fe545fe8bf8c5c85d70cec31a86490a5e14d417492450c9218d417593b721fa44649e9c18502e23fca9d8c52f0ad60b1c9e993b1181a46729d8c6350c7a1aa49d882c7213e14bc8ced19d18f94ec64cb899907f64edc0a290fd01a64ec403f53dd835a0ca29edcbbd132e26643af8fa5175a13645b653d3858e0db44cb8160a67b322412e8beaa33b2f0c0f58a1aa2cb135c26d875f174118ae2dd85ad0c5543ee5db84db174d312e11f91cd07fe43ea3afc5350a664f4a1fcc5e10bca2cea19ec52f0a624594625833d201e1a8434e833b07f23414679852f0a624ea423b84ef1a150cf68b2833b189618f431a833d0ebe1a8c058852f0a624ea23afc69f27b6343a19ec33d0c7a1924321852f0a6218d44bb897b177e2d940588fe7097e12e43af8ffb170a33f41df8449166d453615482ca9897459419d8c4b0a5e14c49ef916527ba1a7434f86f90b6616f429a8533229a01ac03180d3233a03241c1828d062a06e40ad933ca33b312c9f493e0a29b312c8b293dd0df21a7419e82a3067e0cec197852f0a6214d4299914d233a3e248e5801527ca4f8c01693eb0ada261a8cecc4b27ba1be48b2869f0d3a4f848ce93e9a7d64fa496f53ed983211f465553eb996631c41c7838319c94fa614b8c610a26329c3678cb0a33b312c9ee86f922ca1a7c34e93e127ce46729f0cd0327c232ba9f3c5ad0c6a062c0c686d8a7cb14bc2988f8927c6073444d886f0fca261a9f1c8e110d6226414b93bea33b45949ee869f06760cf4625807127c60c5417881a5035646729f1c63d0c8e14bc29883ef094a4ea425689f717162e143f28a44a7c30a5c96f53dda2ca14bc298937f27b94f7e5d88bb714ae1f9450653dda2ca312c687833d25be0a5c9378cb6a7b746ac645853b248633ca9eccc8b196e09745f653d78c7a191c32486430c6a06b40d48ff8a2cb4594298852f0c7a19249eb859304720e0c19253d787fa45929e8c52f0a6201dc03a8592a79f17848a0516b81622db28b2c63d0c6a1a94625916b190e46a431e852f0a6a14cc31a86a90dea4f3c8a9924325be0a5c8b281c527a231e465591b10a761b3c4bb8bb11f4a13645d093d39daa3a6a9e8c63d0c920e0c79283251db208d415151658c7a19248b2838324e20c928b2cc4b279e4b7c14b9164a5bf14bc29892dea2cb16cc2de916518c14f3e9e793d118e24f4c2d985bd07060a229eac25d104d4f4e31e864901a20a8c1c1820d06494f46664916b191208a4179863d0c9204c4872838d19ca09bc1948c9f03ae080c3ad878d066a0b1c7899160a79f4eec9e490fd8c7a19240d790fca79343946384c878c7a18d464386a4a78b2d2c589850116ad45ae297853522d607f29e0c6a50d5212e437c516b8a5e14d4922916aa77718f4324827304e20c928b5c52f0a6a07e4324916b0c7a08cc1928329035a4ede8d88c64a2d7312c297853122d64ed46878cb7052e4b7a9dac52f0a6a491298ac5b30b7a45961c1916503560a228b5c36b0c7a18d4643c6a90a3e1be2625cc4b160e321c52f916b262a4ed42de86490b5a18d49e4836706c240d40be86d8a76b18f429785310c6a4f2c11f93b4a62b))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc0fc4015802a03fc16e8c0c81ff005489e833d065e05842d9852f0b5a11ec4bd8ab301fe03d416f87f314b6090415386190de61bdc5e18bb122ca194c0b582cc81ff07c434f81f102c214bc23d8ab30a622efc4bc853d067a3efc8c7801501fe44f43008b6501622ec45e58c851a062f34611848108fe11d468086cf178642542bc88290fea410477382a70aed340e23e8477095e309438781c9031e304a642cbcb183e33b423c812f19de1c3c0e4818f18d12f2e1f483eb19d915de2bb8c85238a326c23e8c168aef32048e28c9688f707c407f81610a7a4f6c00a8bcb0fe611ec237855507ca44f430085768fe704fc9d245778a62058429e93db067a3efc5b4869f0aee45bc3f98c810eb6075c1024bcb86822f2c07f81610a7a4f6c23d846f0aaa14c419e85ad227a16cc120861916d202c45db8655156e0f940228fbf231e00541978a5d0de61a7c1538bc722de137c60f93bd265a065c0c1818f26d92f2e29880ff02c214f49ed847b08de155419e85ad227a16cc120861916d202c403a807d002a16ec0c881950882470229ec5310a6a456a23dd13d0a6214cc1f7844107b111be675853b190507c619e85ad227a16cc30c93b501aa09040b0863d202e14bc7f3814722f23e2200ac33d0c7a18d400a86a301fe14f417081f11a050ab66688c7d19260fa429d91c5268615e20f8d13d0de6005407f860102c214bc2988cd107d22f2c63e8cd5045614ec237847b08ee2efc5598bc30af21b1c33887f51052208c7739041055a0a9c0f8453d802a03fc29e90ab1a0545be29d8c85990a11f460a4d038a5e2d948c88cd08a7b14bc29a909c802b1a7c0a380ff227a0cf40b0863d0b6616b429885350a6618d430c86d3202e090406a821b23960054090802d1ef2261c1adcca10aaa33f207fc33d1a1e1a7c19e8cf102c219242978d0301fe4b7c1ad806900e201ec1a2916f274a0b746138c8908fa2d945448b6d0a7a27b49678adb18b3058c93240ff867a336419e8237193e01141208cb3047a322410e8cf11a060f9c01b852f2626309c23e8b6513da07ac14a825d01fe2fac0bf8c58a62708dc64f8045048232cc11e8c89043a0f9c16f8f13030e06446218c7117d604a406293d486b70cf40b0835b027e4e9466c435b867a14d429781f91912340c678913d184e11f45b28929124a27b40f58a43068601fc150835aa5bf0cf468786f32279454e31e86351ec544f629a852f213a18d489e915325be4ecc9e152dfa2a645be19e8cd8a2a744f419e91530d9e060c0ca86f90d3e142c9d98cf11a0631648c28c26a2a744f48a9833d22de1be434f93b30a5e14c46448cf11a06342423b8b6516d22db429e85e1228227b28b7d13d067a14bc298836b27521a7c8b78cf11a0611dc684516fa27a0dac34f852f0a624ea48a985bb0b5a4b7c14b916f0855461e120926ea2df157c0c88fd0a2d345bc6095153a27a0cf429791870df2454c64491690d2d454e8c38bbb0a5e2f044c9898f22a64c4c9de84d90ebe2eaa989d13d230e1be431a86cf1d8d461e9e3913ca2f3343c679853b191544f689e853102c214d4120821b067a14bc6878cf31916328429d8bbf0aaa45e467e5171a2fe31c289ec33d0a5e343c6798c8b196e14ec5e0829714290cf62978531067a4dfa855ccd519a211f460e4fd1a7da32ba73ecc29230a316a623d18518991a5e5e0935914bd163e2de864921550cf6227853102c214d4122821b0ad614bc19e896912da2ec4555858f0d2e16441a18a571fa2283234bc5b30b7a0a8406582868b1f0cf49e8824517761a7450682a322790cfe29785310b1d0cf629881610a6a091410d833d067d163e1fe9186867f16cc2de828524821a5a19ec6a10a62058429a8245043618f42d986470b7a192431a833f0b1e1854143933f036e06d47e9833c867f1a7429881610c7a14bc80b900e867b0c0c73242d1a0c24c4c88f416182c20cf431a86f30c7a0b4419f88e58c2a1a9219fc2d102c20cf431a86f30b5a1b4c1b4833f067a05843798f850a5e18d473e80d51f1245c419d832f051e239462388e1277e2262472c89b277e23928b8c33d02c21bcc435886f188d0b4629a852f02c20cf431a86f31cfa07e42d686d10da616cc30c858f22da0de40ca818f107a1a849ec82d113d945a61b58cd886f316b431a86d3032e1b421adccb30a5e14d403a80cf03f24cf2168d17118510586168816106b60cec1b68cd90d3a336a1adc63d0c920de4710835aa1f70cfc34e910898bb2f5c630825d18b9313e437886b02c50bae6268c4f072231220b0c2d105d643ec8b493b70c9218d419e91a9233a0bb40b093dd82fe41ac1b6416185d6192431a833d05a246a487d9169233a0bb49db836d02c226142f48c61071a0dec633416190d605828ced3b7007606540c8875f233a286c22793e8a33b20f44c285e90c2232ca2f4c3910bd231728b4c2d1067a46748b453cd8c26332a8cec2eb2352192431a919d06da3e8c176817b020606449ef519da3520d6e19e85bb20d60d6c9458162a1f70bac87d919ca62b192431a836d030e0bb28cec33d262a0b448b4ccd90c26336a87dc5bd0c9218d487d818702ea0bb41b1836ca1f7192431a818705da0de41b650e581a644224c2cca518f609745ef47db8a5e46742978eb1104631f476981eb223e2c0a175c33d099a) (ReplayFast.packedGroup 6 0x12ac55587db194a0e343af47db82c2005407285390ade0ab463d8aab0c7a18d435484ab0a5e2acc372882d0e0e0e3c3afc75f0a2915be664838b196514e6072836f02c216cc2de853905090ab600a80e506de058431e85b30b7a18d414285390d49039600a85ad0c6a0ab42b7883d19b603940c786d081cb058429780e515662aec2b782ad180215ac3278015107a14c455b88c10c7a18d4353814511ca2ae49e789be8adf0ab400a863d0c6a1a94156861519090ab60b0852f01ca2acc3ed8abb055a15ac2b786e510563ecc92e81e70c9e14c455b88c1002a192431a89bf0bd24f3c8308ab9144e0bb40c3919c8fb715bc0b082ad01ca14bc5598535137e4e4c2f487db1eda31e23edc0e502c226fc14b86f3157117a630987f28adf0ab40b080e50a5e2acc00a86490a6a18d44df939309030ba424042ad82c214c40728ab70a5e2acc662856d15721bdc3798aab157617a43af816101ca22f4460858f02c2039455d852f1566173432786cb105a1c1c31e80150c6a14c455b86a9095615b42b78515248646c463393b5137e1f6c15645e982c203942988ab70a5e2acc662856d15721bcc55d86f7155618f400a86350d5212ac45e88c10c8e192432185330dca20b4383875f0a2a17a40e287b5276a323c7d283f107b24f840ca8197030610dc7fc475f82c222f4460875e8bd305840728531156e14bc5598cc50ada2ae431e80150c6a1aa425586f715561bcc55d86e5105a1c1c28a81c50c2e3e949218197137e3ed42f493e2998b058407288bd0a5e2acc6678abb137e33646628c891edb07ac728c36b144d33162978535276a33140fe4ccf82c20394643c52f156617343278cd90dca20ac7d9925d0a7e079c64381610a5e2acc00a86490c6a45844108a26990f0ea47b6475f89ae136c3af8aa091cb16b487244819f82289a072c0e50902321400a863d0c6a2392642c0150c7a14bc298863527721a92633c5310a6a08d410d4c5998b2013463347f58fea318a633c5b30b7a0df47c58c58890303942408c670fe6321a633c6f701ca12041b0c6170df103962408361002a05842d986470b7a192429a85331f3e039483e8c67199e32147288287036a06bc05981b7107a4f2401680f31fe202c430886f89fe3040c5214e5182c2005429887b50a724c549e44c87802a321a642c0e50b7a16cc7cf8649002a41f462c4c67802a039464285b306c218f42dd852f0b5a18d42b58c011fe21aa42558c7b18ce0d9452d8a570dca20b4383851509ae136c7288a4c98b3192462c4c679fe20df46334ff186c212040728649002a3fc483ecfa311313fc67f8836d002a05843248635198a0bb27f8c63d0ad6005431a86a924863db62dd85ad032a3b9e0c8842a875f0ebc38e4c67838a00546334cc58b7a16cc7cf86470c9214c429a85331989321624080e514c2265c2de85b31f3e0d840b086470c9214c429a8533190a33163da82e5050e0a1405981b7036a41fa642c3610902039453089970b7a16cc7cf80150c9218d4176819102f6040c7f98bc381663cf2072c481002a14bc29a82c701ca2f0c0fe85771435039664280e5002a0cc46644c858c7a039400a8635198a1aa41538331197e321437288290f06222c9218cc0990b14bc6424c01802a4f2a072c1610ad6333c1be8c00812700ec29a8533012603940164ccf8b6616f4142853919c933161a38c0098f71bdc9d94c01858e12041b68360930b09347b6448186c20dac1b08015090232fc4c28c0118f61bcc2d686350da2063c41e4c7b8a5e28542988a17002a14d40fe8c7b02c216cc2de86970ada332429c828719960054367869b0dea331450681af22ed30062978a150a62285c00a853503fa31ec60086970ada1fcc6644c01802a4f3400a863d0de63a9a4c2c52f002a14d40fe8481180232fc1b085771dce26147f8828f199d3fc62d985ad1f571bcc30c49858a5e25ec4bb853503fa00540b085b30c8e16f432485330a723eac4c28287011606440bf802d036e03ca7d5c01527993b9e29780150a6a07f463d8697002a32fc14b852f199f4494642c37d16053006240801518021bcc6654c018a5e005452d89a90a62297452f856d052e332465287f3a7a2449a240c3610a6213cc240833114b912062d686350da214bc1988369090114e629885350472086a1b0c7f3199e14e41b08c850c6a16b436980150b6616f4324852f09020ba498093b526d64eda240ca311352296c7e486f30f2e297c3f3912e86c3005465e848106c20cc46004539802a32f424085391dce3fc42c74ee7802a0d8465e8481180322642c743618c9216f41b08cbd09023e8c0b14539990a14e461c80150a5e06cc0d681b718a24edc6328c01010e09bc05e8c9301521c9c3b08ee714b62984518909f0c9e31f4967907c9dcf1924681c52f0a6a18d492282e88a73321400a8cbd02c2192429785310a6a18d417d8c9304361ed411c82e918fa33644d48a5b14c228c429c92ce990b00541988cbc8903012c026848098bf17843024bcd89de1be24bccc331886155461e47f5a2ce317a3f9c531002a0584324852f0a6a18d465e8ccf0662297417487b519260bec61c81ad248a4eda2bbc33103d631ea240cc3905f6324a23dc07b00fa0d121add1b7184d0cf66358c5f0aaa31c200ad3b1002907c67d58b6082d70d6c68740ff8a6a)) (q (ReplayFast.packedGroup 6 0x58619a8cc1025a03d4324863506f2314c06d8161058e0bb407d93b50e5e32ac39184b725fe300a25bc33501ea192431a816105da4ed46558cc107220e2c63481af19bd058619a8cc102c231a43ed816118d20cd4660875f096e300a3afc38d04e6337a25bc16118d20de462980db066a330409684b701f61cbc391870f817a46ea0b0c37918a6036c19a8cc1025a12dc07d872f0e8e16cc2dd85310a661d7c0b08c9718ce0c9c38793bb18060474749808702a64c8458b475f8bd232041bc8c5301b60cd4660812d096e03ec39a871f195623945f2825d013917a6297853503f9027604280c3013912de19a8cc10a5e14d416481fd19010de61bc8c690b7616b43af837902e631a21bcc33519820e341c88cdf195609bc0b08c96866b33cc63d8cab0fe631a4062812b06f20cd4019869d19e208bc2f48c3b18023a643e5869f19da321c67784790a2612da643c18319a117a61bc85e90e62432c668818319de11e465247f386f216ec2d681730ebf05dc215470f8a4a33ca1bcc5e91946314c1bc8be50ebe32ac3f9833f0e1e33c23f9c5e91946314c1bc8be501b61cc43f980fa8e1f17a46518c5306f22f943af8cab0e1e1fce02b91dc8ebf030c3f991928e1f321c63482c7181a32043af814318a60de45f283350bd2328c0198241068a1c3c05d8c0304e2466a387c22b232607ac8c386010e1d1d7e6438c6901a6314c1bc8be50bd2328c02d91930fe632ac120875e990f314c1bc8be50bd2328c8ca87f318f632aa3afc2a30c2e33ca1bccc5301b60cd42f4873111ca31a409580fb058e3034640875f06f2089c1158cab067e33c23afc5310a660f7c02d875f0d4233c460083e5190e33ac3a083d90e5210b421b908918051d7e067803919da2f2c3af83e319e204ec67582451ddd0cd602283350a7a325a1bccc5301b617a43988c69025603ec1638cd1196632ac120833f0abe185c8a9837927b932ce0198c69025603143888755039614446798ca58d3e33b23f9c52f0a6a097484e8c808c27036c3f945e98e7a17a4309853c8f1b43dc2aa8011078917a62f48c3b0e7a1e343fd4c87987614c429983df0ebe1a8467883e519d60f6c642c4890ff51d7e1ef863d0c92190c298863519da0f8c8ba875e8bd3321466f8c87195617a45f28ca5233117a63928c8519be321c65585e900e2035409d804b192e1d9c2978535248a32040eb821f0abe08142c88cf10aaa0fbc6754ca58e4a323e05d91e08bd30354120813b009601fc0d681b7007231a46018be50bd24782643cc8519be16cc2de828f036e0a1a642c36f0b6616f41428c7b99e6313e30b918697870ddc1e5478d891214c4299848d092233b47f28cea8c270c5417991a118750cd60228043192e0c5461d4161866a184c098812718d230ec02580e303560582309cbc30f1a184c11193b5008a32048c781d720111e363098223008a14bc29a82fb05ea30ec66f8c87036e06cc6348c0318a6491409885e92376463c81e4613844614bc29883df19e6313c61d82fb0c26313c61d805d00b60f7c6788bcb07ca035430b851f19d611642168437180602b487487268bd302f48cc43358f1a31a419793b5066a0bec61d8c1f1902075c31a812d231a088c022863d178633cc62787030eb608142f48cf10aaa33ac63d83f10d5131ee298853307b64f842448ced0a2247a2627c52f0a620f7c600861319e130061ef8bcb07ca4f84675478da76a321c19acc1f025a088c64081d70592080c3ad878d06692f0e1118c4f1902075c6008cab18f62f0c634875b190e080a5e1cc7b18d2321460180bb1785321e17d82f5187606b466f4c8598f631a43c68c4f1902015c111827319be0bd419a8cd10592061c60f4c7b871a02f48cc8cde989f4ed46558c01818a030c6348bc397ca23960c58cd08c27090c30985928fe704ac07d47db872232aa3afcffb19d515de11182fb040515be32b86531425120605e80c517f90ab68dc8cbc82c300ec9e940e5986a038c60c4015855a03941b781610b6616f429880150f6a15ba00ac0150c9218d41768fa301ca0dbc0b085b30b7a15dc0268c6709020a222bbc0150c9218d41768fa301ca0dbc2d985bd051a0124240c10317850ab624080150c920ab483e8c5914610ab629a852f03fa12043af85bd0c9203941b78363055a00543ed8577189d1f6e297897718b11d7e15680150a5e2c0c2bb89ce8adf4ed4142453999920bd464f448181ca0dc4156c56f02c214e4072836f0b6616f41568c67051a14c455b88bd118214bc55980150c7a18d44df93b50d521d7c24087db071a4fac7da92411e1512060b0852f15660054324863509011f6e9da85bd0c9218d43ed82ed21f91f6e9da86490126490c401931522fd1d7e2b7853902c2321c55d456f82c214e4156856f0c261be40588a888adf058429c80e506de16cc2de82ad18ce0a34460852f156600543248635137e4ed46658c8b19b60e340f58c73144e4c54176809306c514e615680150a7217a466585ad0c6a1b4436980e5071a063c63945398a720ab49da8161137e14bc5598c8903d6394466c453982c214c455b852f1566005431e86350ad615b455c86f30d490ab60b08531156e14bc55980e5002a0ab429c856f0ada2ae43af86f315751d7e29c81610a5e2acc00a80e50ade0ab431e86350dca20b438386a918f6) (ReplayFast.packedGroup 6 0x36487c453988fa42ea19ec33d002a321c6278fe6867b321c00a8caa84e3327c17d8cc8802b14e407280c301760fec138801517fa0cfc0a28574802b039405d853904e21bac19f8c8718160fec02783790a6214cc1ec8bf3002a0c9c5ff8c6717f60bec19e848900ae18f432386490c8618d46598bf51ff202148588189098e302219ec1610a5e00f419e88ae802b12240a28057017205842d9852f04823e1c77e803d17e24c1c5fc90750a760b1c4ae8943068a13e474980148e0305841d4853b27b63ed417d8c308dd705141fd85758c7a191c25484c2867b14ec5fc427181ca030c05d801317ee318419f8013190e09c419e8c7118d630bc0b083a90c7a191c2978531095212445c093b522fd14e60098161075216ec2d6842b0a3a146c6394335a2ea0de2072c161075216ec2d6842b00262f5c0c78be080b305143af405182c20ea4600401380b6058406080bd01ca01645e78c8704e22fac5ed833f17ce0e742aa801317a601445ea80df066a0f14879917c866b0cfc2488be6811b0fec889405182c20cfc5f3839d01262f4424890b90ff5004e060805901ca321c5f580bd179e09c45ed833f17ce15540288049235a004a028c1610a5e14c401e896f0a762f62009c01300760cd402c80c1017a02cc5e74013818201645ea80e5017a2f3c1388bdb190e2fac19f8be70aaa01240b0863d0b6616f4324852f0a624ed45ec853b002625bc1398f3d17c60d8c1e581170dd63304556401380b2030407280bd179e09c45ed8bd903ae05846438beb17a2036c19f8be70aaa0e74028805b006e020400987010f7a1d3421c83c50a02054a02cc05901ca321c31e8635011732ac62786a280b302f4045808d180a05840728c87181614d4297924517f214ec01c80b90a620fec02c8bf308de2fec2aa89711f0e0c9c5ff82fb155901661fd8161017a022c0468c05073a03946438c0b0a6a14bc9228bf90a7600e405c804b027a01fc11a8bfb0aaa01643d8905080b3016c02c87d90ae911be0268c671f0e0c9a0aac05700b60552046c16101ca321c05e808b181614d4297924517f214ec1bc83ef0516109402781610a5e302475a808d183e4f845fa8c07098e11dc5a7408d838a02340dd433f886e0a2a045c33f009200e404581591e790ec60b083a908de15549ed433f809200e40458f3d01ca09c464385350a5e4914028863d0c9214c419f80b704e6200c29c828b0e720ec475b8c77190631fc00a855519d51ce606b81610b76191c3248531185a03cc6188c33187a25e40c981d7073a43dc1e584d3192a1d9a145c5310a660a2a1d8c1610a7214ec04580b701ca012401c8f3d04e218f432386490a5e14c431a833502320c0c75b8379002a0ec460b873918410ec631e8eb7002a192431a86470606058429d82710a5e14c41d88c9319a61ce658c855517390ec60b0853b009200e40458f3d01ae09c402b805b032e0ec43d8879d0eda1ce407e847f193a33e40eb90f6876305841da83b108fe0e7467c453981ca022c139833f009200e479e80d704e2321c29a852f248a015c02c8c43193e32246728335184e343c30b8c9901f61cbc3ad91fb230e14e264cc5350a5e49142af9160992b058401b852f0a62075c29d86fd029e2e72643c3fd190d05560aa810c97bb0e741e0433f81ca022c02480391e7a191c324810901e609cc19f80d701ca09c40248057017245f4085848906f22f7417e82fb19c232fc8e38241027e2e7c6714bdd81ae325464c82f7238e324464d824123e90cfe07282730322012413885350a5e491402c87430eda2f7464985350a5e491401c805901720bf417d8c7f197e075c120833f027e081403f8ce507de15546704bdd8eda324c8fd8c7c8903401c08541558e821ee41e040e5818a12045ee80e50212012401c808b1e7a191c3248155195206d40798191194d05568da8155032230620aac1090c8e192407a92d881cb012401c808b1e7a18f432386490c6a039461a8c1f189a0c0c7e080910e5e1d1c7f88cb1098e055408b81b715020dc46544ff1832e46d40db8ca89f83012401c808b1e7a03940b0847f084a32c263cc21d045e08ac63c4fa58c2211627cdc3e51d3131e6297853503f231e27c5c21d0a5e14d40fc8fbe9edb480c3864cef99de32048bd4f0581b61c4a761c601054533ce297853119e53a7622993d09ca3002c1014cf3899a164a188c5b30b7a14c429a823704363bd418880d51f350cd6025833482c34ec40b04bdd818a03045ee4cf18266049461f4cef808e011464c4c7b98f633e2676cd11237533ae1b983ca99bf091477e4ccf8a6a14cc024808b199d334621b8f0a999f00b4662c6470c9206ac0d380f299830ddc00a4cb382b2469238fc71f23bd32ae31e86350d51329609193688e571db43954c97898e12448584c878a5e14c430a8e9c99030c5429e4c7b9a02123c620408d82b20232634c5cd0c9e3d2a629cec30ff521f6782887c987730ec245848d187930ee67b8491187d307e02580eb0119300e1f893e0980316ec2d6842a8e371c6c8ef4be58c7a191c5d2c04b009e1292472d091176a2d9c26c8ba48fe7061421547db8092411a3afc3fb09850cd60718f3c82c316ec2d683350856058460f819119a112de28783208127012404943798a6214cc9cc433582c2307c0ca8cd0811b14d429980390119))) (q (q (ReplayFast.packedGroup 6 0x499a1b3c1a106ce2294435887b1242193c227891d109a178c90b487b83421bd49bb85d5109a24749ae925310f521ae435836709ae40ac278892087b319dc2bf86a286cf068445283d9114a21ac41b88350f063ab4426836715f224821b3cfc906ce07ac1538657213121ae0d088231d3e21ac45283d992220f6427f84fd11ce242420984631d6605bc9c788c712360ddc7a4486b90463a7c0d088a50cda44c40d085e30bd6247422388e69007218c36f885e86cf21ec46383671fd500e601c803f081a13a48df47f58cda3b6a3f4c5dd007200fc3f4436790f60d9c46347e9881a139c21547db80863ef23ecc1eb26dd1e763ce842a8ecf14a47c843d78b921b220d0c307034211bc4bb8767113224941eb895510d607ac3ec886b00d600f403786f50de60a8c4b4898f09e60a5c9d547d988de25dc44c806b007a01bc0f587b1131e0a8c14b8e168f63175427984e287af06843b38899007600e427583d702be066a1ebc46f12ee13ac43581eb124a01b401d803d007e01c40e889691d2e24f426184ad1b1e388c23f8e26834324943b388990cb200ec01c89970d6221ac3ed89770a5207ac1eb89550f6213943ec81a102ae24f41b6845d20d622f433990388fb307ac0a5816511c20aa4126934f0fd11ec60f585d1124a1964036806b007600e401e803f00e225a426f86cb10563ecc75584e9081a36448e0847d1d7a130c71343d790d607ac2e886b10cb2117c26e86cb10563ecc75590610ad60f5c4b484f7120611043d887d920c622f449e82a70ce640fa1ebc56b0076006401e807109de113c6c887b1087e11f42fc86770ac2389c25c83d68fb722644358659007a00fc357865d0a9a263c2b5857b279e260a3ecc56b21a61ec23b3cfc3117a249490c8767132d1e7620484588ecf194443592cf1fda238239cc3671fd51916469846f11b5134e457846f11710c5e2e8898484d3020c05d90bd23c10486781831700fe0484492826902420c5c03f864509a624342818908851302dc2ff838305120a0c2e182192641134e05b838300322b8c1ed90d30432134a322c269016e04841c1831700fe047476881c102be07441ecc90d09f22442134c121062e01fc32290cf062e01fc00c83830e7204743758f1d04d20f6239cc64502420c5c03f88e70a0e2422322c121062e01fc78189248c1b226444284f91105138e37993768243138c18b807f023a0e0c09085ff016e110476881c102ee39b49414121862e01fc27186eb0972048422c4269a1a60864350832282431bac343811d070600642f985d71fc60f642548f210c6e191432586471e4a1a8434f9361024209a4368841b0c191bae343811d09464b1432592b689c70c5c03f8f030e721d9c27184410a42240c27d844f12d1148622084fd0a0e113c47844e3862e01fc39c876700323c0c375924d07ae14842c9879d09c61ec428388f70ada23ea3d8c98f0ada260a271c03b007e1ec4481898312aa13ec1df89691b6639fc271847f1d0d1ec6283906d11d91e767c4850711e91bae1c1831700fe006405b84092642086437547678706006478189330ece434c10c924d0ad6490405b8fc304920a0c440884f051e1e6e7e390608ecf00643b3840926411d9e290906d12551d8e49e844111d213fc227892e8e730c5c2ba807e8a9f19742ed854e8aeb176c2ba46eb85460a0a290c5210a06140448145218a4224f22bac65d2285148628288e889a70a0c30a82a2894b1a1c32f82b30c4911be330935a877b1e6c88f435b9e623c8c405433d8176314c8f043179e0601240278317067a241c76b838306690cf60278f03062e0134024804b07060704790893f09f607444b64335809a01242e185b705190c5e024804b062e0cd41c181c1229e0cf4475850302be23ba19ec4ff0a0e07444984335809e013402586870952192c1c1832c862f013c02680490bfe48841c1828c85870e7402f87bd062e0f020b3c167058649920f6c1ed0e6e099a072c43719a24cd480e4015802600540728c2f031630e2072c01501ca004c0c2819118c9039600a80e502e605fc0098c6481cb039400a801302c20ea432386490a5e14d407984b1066a2fdc05f8c6107f649146439171067a065c632433d8172005401c846f0026304c0b0852f18de11fc48c90bb1f0e1fd219ac6470c9203cc07280150072015c05c85bb028a06340c593e709a60cd405f852107f6130c244833d190e11bc66b8161075214c4472862b1e7a013c1ad804f02c2036423f90f919a50cf60b08c4d1962306406f847f0ec50cd60c68161028a12c45f88c0908fe14841fd84c3091242d2072c01501ca0cf40c5818d19aa14d4297924502c245d41bc8c87066a309460a8c11184e11dc5a3433599a6036419a433d8026015c0b08c6d182611f406c80fd0e5e45d41bc873b238e31aa072c01301ca31846368c13017e03645fb833f18d60cd6247833c81cb00542dd86470c9206340b993e709a603cc25880e5077a301c2478334877b122405f8caf06f2123c65640e580b60ef419a80bf22ea039219ac33518090ef6323805b0c7a0ef425280e5017e2fc406c833d180d12c601c85350a661f6a19ec05b02c211f425940e582c20ea46578c191fa232c406c84b11692136c5a140158026015c0b083a901ca030c00a917506f20cf46568c61186a01440c48c191fa2) (ReplayFast.packedGroup 6 0x1ace5b282a905a209345b281eb0b9e15ac35986d30f0a1ddc1309251051e2dac2ea85f31f551b4e1548b650cae0b1c165909b065e2a2432d867b21a61a9437993a88d672d942e78b6d124e435c12682a903d6195c2e7882b1052208c7d987770f063b4c755826127124534167835307d208b40968f0485a3195c126879b1f9e0e2c1684645802e19ec25c9069012a047496686ea8c1b18346fd838b1be518361c88e528ba700d4837459b825204322bac2571ee1153e3cc8f750fa620bc265859b0d91148600b85208a9b005c06a85219dc63e1c35245198bf24a6c8ab929689c7174c2c390c289a7005c0258ccc87b7125c029802907b511d617b91a088e3194426e8fff1ef90096012840f22ba10aa237c05325ee10dc07581be86cf060c72542ef8cea1bc441841a18cae41520b6c65b0dea3e9a090c7c9039501c62ea865b0de61b4a037c47f1c2900ee2f6922480730a9c3b34019885e42ba00bc03b00723f0c1b381a1002e195432884d30032191439c82b511023e8c036c32f005d006601c81a11f86134c1ba865f00da01c498f925f0bc617ac2f388051102220c47a897312de1bcc2bf86771ee6111c26186a2802f00ec01c8019054a0ad400b9219007101863799310802f005c01c8fc306ce068445c88db19ea4c7c85185e30bd6179c49c898911fa3dcc4bf40198076005c01c865f06ce068417780190cda0dd47f6836b11b609342d2931f05563b6c2f390a308be25fc49c904f129d00be1ba82971d42499a00cc0391f860dac45c401780723f0c8148823105e1c2400c802f00c2005c3c3889c802f00e47d1832f1da63f0c32f81a100da005c1b987f91ede0e540a585eb038a1f84450811f00d702dc0dd406180723f0c1b381a1054a0ad444e8373263100be00c85d1007206843368375259e48e496d8f4b0c7e17ac0178061056a0f2c7b988c280c3118c33c865f05de18942dd92f0805f06841ba92cf2472006431f86db0a421d8a00cc02f0ba200e47e1865f0342005c00c88a90cda0dd4967923925b63d2c466894b0bd6251c35f82b511da14c433b864d1ee611b2017c5750ba200e47e181a10a06141401788af126623d41ba92391e9625cc7b9896e805f40a40d085050a0620ac3f380391f8600bc45388a100c222d489788bd204e22c2030c0391f8606842828441114100be1b384dd0342140c22f9029105e1c2441187cf10521e2c3e085d100720b1c017866d06ea3e8488d84f91e96168415284cb1f460cbc1c98395052a0a447838487090a0eb4099816d008647a201dc0391f860d9c0d0884306ea00ec4328651247221ec431806118d217cc429885f0a0a140c912884b07aa213a030c03903423f0c421803b10ca0d9c32884730f0e211a01dc1a100723f0c421866d06ce1b04237873910b6211c2948655055600ec23a886324ce20d493c87e910a500ee03581a109f213c442b403986ce0684359854d0a52195401c803b00c220fc4328885108619b41ba82a709d6214c22f9279245e20d410092671e92200a035c4eb10a501862a680390076135c81588290f16208c74f8061034201b4035806f00e2218c9338121108501860d08601107e2214421837512c231a41008802807700e4238854d007200ec2718061034220fc431856d21b2217c41190d31d3e499c42144e38b9a0d9c32a81a10d8a20ac3f38471268a218a238c441089e4a2c4258857081a13dc42940618b9a1b041b38655034201b403580610ad61b1441587e7268a218c30885d7221100fe2f18604807700e441f803910ca138c01c847510c6221401c83670a9a195429481a10d6601b401d803f00de0d14421866d06ea0a9c1988f3325e620dc34d881508e23982271c65b09c619dc01c847500da01ac037807121a60d147b186a90dea130c831845889c700e423a854d0a6e01bc038859310be00e441f803908ea15341b3806d007600fc0378885068a218c421856d0662397c3f68e5888eb219401ec5d509c500e6036806b00de01c4090854d0a9e14640f583670caa14a40d0806d00de0d1401e84410072228428288a8807b0d9c0d086b3007600f401f84748a33153c2a681eb0a320d9c32a852903421acc036806b007600f401f806f00e204841a288b508eb19b419890391b1a11d470d451986ce068436d806b007600f401f806f0c020a5c1518e171c22383c6c5847f08fa385470986cf0a321be22a7c1a10db6153c44a87e909da18322a7c54d0b9e0d9c32a81a10a9e224c44288710cda0dd47d085eb088221e22a7c3670caa40a44118e9f10561f9c0d085e3225e4504933888f0ad6434c438454d86ce068401e803f0a9e222423786af0cba153444a88930ad620fc32885e32281153e2a7857510b5153e0d0854f113211bc4409253110a22e244cc54f12ea01b4038806f00d61fa44a184ed1132256a441c1a1007a00fc237865d0a9a22042b588bc8a9f00f401f854f11060684036806b00de01c44b99253118d220e036806b007e01bc03886af1106231e09088ae917b178c79f48a5a092341c755489989f206821b3c367110b01bc036806b00e20482441c1a106ea1744758865310523d2c3c5896f12c2080436f4881807e25d4357898890f700fc42d86af10c521360218ca486cf0d9c0d0803d007e229448a86af0cba24742a6856b109a21ae2f18f3f1e6e)) (q (ReplayFast.packedGroup 6 0x1fa2d7c5af0b560124027843a93e7195432c8a5a93cf06847e68eaa93b314ec2b746b3948627b43598ada936f19e44db49c9836206624dbd2cd0d45268e33b857b26c9217658b885c916b13e428289d690fb13e44ea485d90fa22d45cd46dd94e60a9c518456f8dba27241be856e8dbb21745028307142a1b7427e89f31d2e2d8a42ec4ed0dbb284c4f38651060e285436e8473136d1b761c1856e8c8b194c239456f8ade21744e4456f8c8a284c4f3865113b215bc1838a1506e61b1c4118e9f1e92283c36e87d18432435236ec307142a0dcc3228a1313b2279c32886c710463a7c7a48a0f1da620ac3f383470fa215bc4d1836d055244ac731834d0dba1bdc124859d1ed628424ecc645142627644fd84dd13cd2f7686a8e0517b1276694e87d18fa2281242ed26b0add1f461838a1509fa27cc1838a1509f227ec27f8ebd13b119163d3836906d627244d187d105520c1c50a83730ade21744f3865921461bd432289f28fa30c1c50a8a050fa22d8e27c89fa8fa30c1c50a8a0509fa3a5c4f9456f936e1f445088b6313462f74509856f060e285423989c916c6268c42e8beb125627ea5f5c2a706620c1c50a83750cda22545f588370f061e2c166909b12c241940eb821f0e6f07bc39b90ca97d70c1c50a8f490a0a140c50789d91ee627ca5eec7d10f6228425b1d071060e28544e487b114262f7423947d1936e2d8c5098307142a19b41ba8f33106a1c1486c89a317d6272495e835d13f6052c3e889e697d72f749b14b6389da0c1c50a89b70cda0dd4799883b0e1220d475688370f16178c5028beb13922fc44d184fd16c60cc48328f1f072a094409284f921612fc650289c917e248645094bf1860e285433685e3233e279a5f5ca05060e28544db866d06ea3ccc41a870517d6486450991f313cd2fae1838a15136e19b41ba8f33106e1e2c4d18961040228141838a1517d613fc4ec4beb84aa49025f3c65f06761a925f1c2a90699135620b84d497bb19444f34bdba41a4e5a5ecc2b306760bb2168c2a905a12f562b6906097a70dd433682ab1106429441186c897a3196415490a2979f08fc12282ec973f0cbc1764b9d83ce0bb240dc66d06ea206a5c5c5e710391d9e1548766970313f42818b9896c70dcc7988eaf20012d1e16e81f695f31bb47704aef8a5e19743264481806604ac0628702801708848748727015200240058480932f037c8fc471b81761c6a4c7c6770af61974352457f8cb615fc78b92c31d4e1a8c1fd81470a990d3e316834e931309342f1829725f249ea3eac4dd080611c4940859d0fa916067818988842308442c08fb8931313dc27c84f51312263c144c6850bee4b0c8698e951eb60f443b18288931f13dc27c850b162e241c1c1811d1d2a08642fc906707a6249c059930e93132e2c4c3809516751cae387872b0405096e2ed86bf0b8a096c1db802c92e7194c4b94985847a0d1240ec3731e6220d475687050d8e188440e498389e200f24bfc3751e9125de3788f8292eb039c9494973806a00cc98b496f806a00dc32b85428f1f117c3c74969859e3f7c1324311818608847ce809c802f005c188495d802e32ca4adc017173d255600b8c5882c7005c0b1494f802e4f5a2c7c0170b1d252e00b8cce8b23005c2c844d5802e13520e6c0170399251e00b8f789287005c760493d802e4c0a1acc01706b124e600b912c812b005c04a4547802e151a499c0171ef524be00b932a9257005c8a54801802e2002493c0172551249600b91369247005c9864921802e4a6248ec0172521199600b86649237005c77244cf802e133a48cc01724b1115600b8454922b005c5b142b7802e0ada488c0171f0d243600b920a9213005c76a4903802e3b8a47ec017234d05a600b816891f7005c88b48f7802e3d0247ac0171d9d23c600b8ff691db005c7fc48e9802e3fca473c0171d75235e00b88d68c77005c31d48e1802e3d32205c0170815236e00b8f3c91a7005c77a48cd802e3bba0e9c01703a500b600b802c80ff005c03f48c787c20b0a461cd3d04ba387a45cc67926e912de06084b68f2700d43c948b58a163992458c0271d9122be329932c9153173c928479ba4861e6a453c3fd19e52286329914c8fa319443e84875824621d22bac3e117b9105620a857487b70fc41ed45b9870216e2232c4652649119e15f8466913b197c81a48998cbe4462174c65f05d118ce31986350c6e18c417148958ca2446a449c2531cb9223e8b68ef69043197c41048898cae4602442c5cb2251220e1ba925e91031304882487b873e43323b7c2250edd21e600b83ff0486235a43ac0d901f521c61d091e28fc3048c06c84910fc24622432cdf5071a393a431c7051d5a217e15490d70b3a0d3242dc66b251d215e2ee8ef890a7196c79a46d98cb61b62427c683258515761b4855c9097212c26d84d91245212e48784df12a1211e26c892883db075c0f642ed8cbe0bb2421c1330a26072a41fc0171e1a3d7a418c42b07ea032c22c4803802e2bba3f6c0311ed91fa605e8cec8fc31ca43dc92228f93089c8fd42d7846e04fc16b83448f3705041fb84c30d321a3c35091ef05c643d4232922a8f0f19ec3544763802e3b8c30a8e908ad302dc2ff837d2025085600b85ff0d060f542b4935710ea08547a68ff7023212a239cc0c123b91b4e01980311a31) (q (ReplayFast.packedGroup 6 0x5fc0ef83a102f610b424487d7036610b43068cd08faf138472c8e528ccb19e431b8ea3095116ae8778cd089c3158c6e28d371b3637bc5fb8cff096d10ce8b1839104d234ea1d0c60103be4eb406983a103660e8e3068c9c8743077c3008f8d275a034c0bd848907420d540e043a186da0b1c1d08d910b564d346e743a19b8a4d346cd431981964eb20eec3a111e2077421941df8c02077c0f1c0cb016e4eb20efc17502f6057c27083190c021a4434d86890cca019c1d183cf092610d40f186bb00ce05640ad895d005a19340f081df048d199618c860b897a110c20489471dad1386270831886af1afc1ab41e38df21ae41aa815902b62574721894303c61932270cc7507450d5e1ab81630c990e8e2048ed6867b13645d643198c020fec8768489074613840d983191b0e34ac6ad833d1b7d0c6630083fb21da0e8c9d6815902ba018c4ae84e103660e24244860107f643b42b1869b275a02e418c83910fc1158e69a8dc31ac60cf46cc44e198ea13847018e3c89c328146b343a38c024eb4031895d02b605740ac83fb21da43841d184e10366158c1c485ab8b560a5c2fa84ff10f917d650184d913d916ae14b8a0d116a27e22b1c69b1be21a449d680b900c60fec8768ce50ac63c2c1f68493063219942fa44e18d121a6c34884e08ac735646f3842f19990e8e30086890d361a441fd90ed21c20e8c270c1c118ea0474015c2832046401478a8f110b5600ac91543a38c024eb405c81b3190a0e8c1c486010df21b0428781cb0ea61f5c2708297116a283218cc6890d361a441fd90ed21c21be472186b90bba0c621d1c1b3275a018c4ae815d02b20e2464286890d361a441fd90ed21c2122437c8e430d72177418c860b0a1e32a43a887530e76328c5fb8d51199d0c66249864d0632408486183ed085616ac2b183a2940b281469c4d679a6a358c00c8e408fc3371c6b38da11cbe396c1f287e09cbb40441b64e59a2c60e448578d3a9ca735748578d2c9c870dac37c4e3d9ab642bc6954a05852e0e441348d6693df28144f78a0c91c317fc91088e103c20a1a71dc0d303163462716cd190b620262711ca0d136a4ce44e34e1b83223fa2709c3ff09853836060809e9aa3477c6a842298452088c7064ca58b923ce49ca47f18fe23292701ce03085e356a6bfc12b024a35fa707c3e907ca3a026d2c12b02623692702c147098537ee05e80c11a2d1b5636a8e4c9bdb18d4324864711d91fc606287f09bc70db40ce46d59c56155472245ab8b561b52005c0bf001536f66bb90af1a8d078e18c82c503c60a1a6ddc0670a4125d632d836b12e936ce7258d9b08fe38fa6cbd3911c9936367b481528dc719d46c686e2819303242904d919b120e446d24d8f85b219326c6c6891d6d103e14b91068133103c04c4d158c92191c68a4d8581c64cc21d0c3f7074248aa6bec13d18fd34e61c783911a71086e11a821a99c708ec8648f09212d32166428ce29af70fc41ee4d4f856e0bb26a5c5290a562efa690c24324ed0fe62f183f88beb17d48784d1d8e3a477a2ecc5d924d9346e019803700623472683c1f72192341a671cce31af6049c6c245f58bea3bb418cc1e106320b1268cc3fb0f3931768b88c5d0add33966728de29a2b03cc46d4cbf8a663f6a642c12b197d0ed61f4853b076a3212676c29704d133966948de51b7637b46728d590062049c1f48cec9a27344c71e83e11c85344e1f483e51c75341e29a864c99e700d429d83e922b133b6388808321cd288e2aa8a2299cb010c6724ceb809a08d403f43b58e3a1eb41da4ce58082353a671c12d0256048c6de4a1580922852670cdd719bf1ce469b4cd38df219d48e44cd19aca42bc69b42e7847609041734ccf9a4234cc2488bf691c3238476b4ccd9ab242bc6944ca5994a356405d8d288f1b0f943c64be78cf62f9a660c947274532fe09881251af932ce11d824105d932a60e58ca5818202f468a460b9a36352c00c8d9685ef0bdc90846098c1616543044c9d9c6a37bc1c68e3899371b94327908c993317e4961481381be204a64ac13b062a047a642c25d0141276612e89d88fe302fc0618d12821f0364087410182561fc40804c83808e3e6a63fc0eb023d316614b882691f7102c47d4c538cba3b12626c04300661c0c39d8c850985310e30086f8987b2bd41b88aa0986b0a7c46b431f863e48c216dc65f05b61932618c5bd050d30b671682211c693086189931a82ab0e740aa47e1885e1f8260bc2fd0015230e4618e368e1709347e4870b1109305620583a70059304612685d125a60d322a3c65d0a8d24e637789389817197c2988685224515fe33b857e9813149c0a1c14301a6200a602c24d0c35256e1c58fe08f5301244ad43c3873a1ea43d690df07852ffe0ee81f697fb08c4019812d21b90fce02783f319bd1e363ad81d50f192fee1fe8fa497f3032c024814710051c863de872097ef03648be44b3891e03642594bf5828a130a42dc2a90ca6216a5f9c5f925352b8e2098ae321420e94990421b83c2086a5f8c5ad0da1281636d89ef14092fae15482ab144d281650289f893df2fac27c84fd13dd2fae5018b6389ea27da58bcae909ea2bd250ac0c900fd284e025804d0645031e8a781c3037a031c03f4a1196a6278c9278a80934717dc4d14a0f809a08e403f4a058a0627c24fdc449088a) (ReplayFast.packedGroup 6 0x6600d8007084a063c00c81830912316c5f68c730bea311200cc0070032006c0c78161006e490c2448c03032a32dc6878c73185233f40628c791c1e04ac16a40198036060c00c40a38c7a191c32184a9032a065c19f8dec8033180400d80070f5e0ffc9e88a0f0a5e16cc62586a1032a065c6658ca11916316c61493d903d9001e00d818f0036065c0518497000e1a6c0ef81551c0e34b400c8d5c82ab077c0518497000e1a8434d81550b55028e00d81830145078e67f8bf682ab0a5c21940a38c02078c0dd40a1808e0c2a003c01b031e028c25e84bb0036055424b8007032a109420f80a11bfa34b47058e071c02357421783c31a3902863d4821d0c020c642168dfd0da634b46c48e0b1bde381c70080c307860a4c38e812d1be6028411e8de0871f04ac0988d9485ab011c386805f0f561ef416a42c3808e346c000870d0526328c04f8d308527011c46340078c0212ec00d84250146065420f8d1b02aa125c25e80071b3634dc7228e3f1a2604ac06080470b560c643d4842d043a0b0a003c195083e125c25e80071a9236dc7458e830256011c1f0838f043a0a4c3d482691af10e3e0628c58861704ac14c8562800f108c20f8c53032a060c00342d5873a437c1e240079a36125c003812b1b4a36046158d1f1b6236d445c8739073a0b5438e8d930f5a4142003c22f092e383c06284bd09761224003804721ba1c0c38e8391052e0e3c3c680a11a5e2fbc69d8d4111720c2c46940079c1e376c6a28e810e72158c38e8045000e00143d68e310f5241441198e2482ab006c0c1801b0146065424481551b82180421287d71a52374c6c187fb0e7a1d0465187b923ba02e43f893ad083e10b421b8de50aea379a3ebcdd51a5a030c69687d71b11055605186010036109424487e10172030406287f1275a348c692842d086e107c06f8d3302aa34c23f0c01b032a10943f047ed8ea21d4c39d8ca3216e04323f0c4bd097612243f68d231a6e349c092860101be45f43a087290532347c6a48c4d0e1e0f9468b87e11a891fb625e84bb09121fb441f85f51bad20fe244883f024a180414c82971bba3604626826907ca355c3f08dda907f037c8be873d19460a5c8ca47ed9b7235fc39c87190e461c7401886011ba2371411790dd1b9a323c6a987e1886e0c622fac12501be17d408647dd99461ce2051cedf01451f5e3fd8f8f23b91dae06f917c8dc30ea472b40a380361b3c62140258146009236ec1af129d138609584e08d7b1ad43b546bb8b9a326a2eacbeb0db915fe2ea857e8d1304cc4cb466586ca22c2087c123021d16fe10f922688cb08f45a34411882211922daca13107d16c633090368a9b0fec2a6456381821fb2270c0c12571103e35e8920879f1afc48642d98d0624ba074c4151a2900ae2dd85b30ac637b200dc02b00360b7c94980e91e261a3c30082d9063210dc25442d98056006c16f8f13030e05ec0dd402b8056077e30081e2805700ac00d869f0976062c0a38601116a034c7c68ac7085a36f4642807f1e4e0d0434f8f8d06d9077623f8cf28057006c30083fb0d1e1a64015841d21da05fc0df81bb092a125c08c82d9079d00ae00d83fb03be1a64350868f033605740ee81c118ea0474015834106d9077600d869f03ba066c0d9801b02be077c34f8489081e13820efc69f1f19006e00d818b0976006c30090ed016e180425d801b21da077c0dd8497083a4d5a2b1c49708750f3e02581b711c210ec2d9864c85cb18d45f842d98b6a16fc21d401b8036077c0ab85630cf20f3c2d8860105b2078c33242d99e26125432f82e505b219346868c8d220d19960ef801b030e06ea2d8c01b0c02077c2b186790d22061c0f185b08c171b24328908e8b631be435d81bb0096038c789849511d2363a2b1c6b90cf225d41e7d243180107766bb8e4b19da351a00dc01b03be18041fd81dd0ac6453c0cd814501a601fc33c860b035602d421b83cf0952346431b864b11e216c43528a0f047e0792305c1df03ba158c20481c3092e3b5a2b1c1df0ac606bc0cd45f59f1e1ce22b1c01b03be077421683fb02ae18040cd814501a606b47c684091b7a321403f83cf1a3238b423285b11da23c9c10a933f1cba1ed46a743cf8cf21994352858d10e21f5a0eec601116a066a00dca0510fa1a6c300869103be034c344801b009206bc0d580b5086e334c68a84a90d721b340ee87e0803721f40a283fb0d12034c3008a050d361a440ef801b0d7647243708f5515aa33042fd81ad00ce124c1e788ed0ac638b415b836c8ac70fb4915824783ea0db200dc87d07f61a240698a050d36180434881df0df21ae436687e122da091c8a781c3023a125408c801b0c99091e1fd86010df2214c06987e10d721a24204869b20c607140ab84ab09120dbc0d6860b00ce3b5c24983cf07da10d48fe88ed111e079c12482470ac63b4414b8e230a2a1f7475690a7139e13e44e2424786de091c2fa83970f421e7c7568e9f214e0f2c7a489ce8beb172c13087770f4a0e5a123c383052e388c2fa85e309f226cc89a89c483c3048c626401b8df2390c36688530976006c16281cd03c2091a642c84b1226259c26e8940940b21f430088b587f6034c22c487d83be066a1d0c6312591077e0ef80b703be180418c41df83be3e0c0af83a08fc30fec2ee879c8faf0fb425443a182ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc22088fe814302844948b6d15b62d5c26d89ed09ee1fbc58988231da603ea050c0dd0036185c25d84bd01ba006c1b686790142197c1508521009626644378651259e0b5446040a18cbe2314051401b8416001c00d8e97071d006e1058e970586082c16286cd0d7203741ab80b70812070c00d80a086af001c2d542c384163a5c003836b05850b16808820b8cf2001c1058b6b123e13e40788b528417082c149d21d0cf203c623180f106d9082e003820b175625345d48af10ca211cc54e809505d5082e003820b09f20b120e4d289014503c626a80f081bb3b7c06e41559016420c88340dd852619e406e86bf02aa118c0b78f51243a23dc233415581ba07240aa835706b6124e7938b0c86b713e47938b0a86af13fc2828b4c867b194c51e415581ba0da40e480dd05260cf4935844102aa0d5c5968a7916422cc42f3866906ea13741ad43579f9642544118e9f09f22c8c4bf8a76867b0a4c06e8155039249ac27f8505048f2e644fc8a97172a194470e41c983920374149815d0882241c49941558bae19e401d85ed109e3c5c0aa84930d220d5a0e4c0dd02ba0a4c0e4896d126507260ae868d126505562f6884f1265037614987b105260374563815503922b445af8f67169a091c2208b0d0bd61e44883424792262f4c2828a830423025458641c98392110427f8b0b09b62c42106cc1113c5072627f81c9041a2f4c27c890f16160254540420d88822af20e4c441162105565b08b5709ee110458940fb9f92025454440dd958e0a4c25e80dd01f607242208b3116422b0c32884dd10160dcc239882314f23a7c7a481551659072625e844109f22c9c5608651212a0dcc239882314ee3a7c7a48b2302ab00ec1088453128d03ee06e829301f617ac25e84bb0a0a2e644a08aeb0ca211cc54b81c9041a05545c9420d86e62e646348fe311c907262398a97103a19a47f18b9482ab138c123845300fd03ee27f80dd852608343d7820d052612f425d84ab067a11045948b4108be037432890950dc21aba06ec45f0882114c5a08901120a241c59b807f0ca242542e6821d02aa20b430583ad0e0e14540e481c70e1a1cc45a08acb06da277c163824d0c2603ec06e8628841b0a4c25e84bb095608345de896d15fe2e6c328845f09ba202c41588290f82120c1d486af17621734229807f141a093496786bd155608445db420d85261e3434f84bd0cf212ec3468453041a01fa19ec4df0679083627b8bad0ca217d41b68a03259e1eb4159820d16691ebe2208b328f1b1e3414984bd0882241c22985910fad1e3614984bd0f1a1ebc3ebc5f326c11ebe4b686d28f1b1e3414947ad89ee2a823c6c4bd0cf212ec1b6865f0d1a1e3435284530f570d0403f478d8d1a1b4e22985908d1b13dc4ac45f589ee2bd2233c6250d1a1a4499b4433a43a24921e2c11d05a90c2e28c910a858b0bac7eb8b6b1756117c219429386161a6c37c8e4306d23a5c003838f000e0b0c1498afb172e294c1b9845f0552196431786692216418c1624293800e13e457889ff14960dcc9cd8f7510763d2475f906305250b0e5dd8b071756286452f845f0586264c1e287951f92025455c43c58cb21adc1e2430b800e404418583652222082c1c7926b0ca2119c2fa8b9714a62a9c26e845f103517d679385ab89f20a4a233cbab1e4e0b12185cac72022001c105838f000e0c2c00382eb08ce2bc45d5894d17a6025454e4467800e0bac7eb845f086609d613a84f912c62f4c04a8aa6886719445dd8b07212a20a41e2c993042a025488583c3a6fa2ae21c7d34916d50c2e26e84df172d0bae162829285ab0e0c88a42c5858a13e42828b2e858b2eec161c4f7167d0a4e5d5802b172d09d657d816b160d082e9a38bc882d713e4578415589be117c24187c1105213dc8158b36805713fc592401989be4c2a003c601000e0fec34a802b15f20062015c00700564ed40aa860107f603540b083a90b5a1be4279926f0f3a18ac033817f0322236c08c8d1482ab321c0b083a922f2321c29785310c6a0554051804f02d625c20f6d1df2166323a064c0490191034674880d11b762c12078c46325e100ae300800707f61a5406a840900323a44675802b0bba07b432d86b909e60da41b58edd230e49bc13692330cf21a6c2ff828d0646019c1058f2904ae23c43268cbf058a0eec0788e3b037107b635c81c384d609d42e240a38cf212f42a640198c02001c1fd8695003200ac05b80a1a5de070a00cc601000e028474880188143180476f86f8803300ac300800707f61a542168019035e063c0c58dbd1d7a03541378c850cf2148432f85691cb90066300800707f61a5475e842d01aa0fec33c8019037605fc1aa81831b7a3214290865f1cb9006633c80d507f6012400c402b8c02001c1fd86950037102424b9356803310dc1d08520800f006c0c1801b000e18f43238019104a028a00cc01b003218040038195031e12ec21284bd0d3e490c34d8161006e1224601802b06321ea4216821d014231845eb8c71182637f46358c63018604b416a40a182c207b41f482eb05260e4460d8cc301422f7a149c013071e0b0c65641ed8026058401b8c2719f604ac149402b800e180400d84250b6618f402581950a6216f43218535005623a4870846720f5077e0258119036e23a20aac3fb0c7a18d425e80170d49) (ReplayFast.packedGroup 6 0x14d431a8c0d01e6066c278851b0d463e146438245201e111c22b828b09a633bc00a8c3b09ce012487d915b04424a5468240f38c7a16cc2de863511fe1bdc35480f306f20cfc8ba812999020a1a079c8ff0dee18f431a851b0d521a743238649025203cc6408975050b16cc2de81b7050925d647f869d0c8e192437b851b025203cc640863d0c6a1aa42d98c3082530374677850b02c20ea429a85330c5600b4025804d1f1604a247fc63d0a5e14c431a86a31f0a113c807484d91fe0582094c01502521f2a3c9cc6502663352370cc7d0f26324a115c01502c20ea466c8c1d18fa30e4370822b109925c66368c13230a31224aac16119aa3ebc60e494f82c239f4682422182c208846578c47183104a667881288f97058401b91e71d3231b463787cb08ee3ea24a2c36502c6019c032834486ab18f4324816306aa3882499d197234524be0db8d14925705841d49168924b229c65549218a4a1a8c60486a6825331b40948c2e923f01140218c328a7b462c11782270a7a46ac6444221844e088463b490fa2f24f642b7490d921a318c0938c2e921b04940988c36845b08b46164901928a1b4247fc3e107ce33da47bcbff1e5a07fa476c2251905238605f8c16919b0df412a8f80918f203446686aa8c6f08c41158e188c6318c431b84a2918305846128c57230a3402354c55f0d520332374c4bd097601fa2f8c57b18a517b61ba866d1f264e02209ccd30dd10d660f585cf04c905be20991330be205bc078864706b217122bfc6f30bda15fa2c5c4e317410ee632e858b077103c6024804f01e122d6519925314e922c645885050a062c6a458cb250a0e2dca1e8c6730071085e34292d5217e0f4410b45b781622c4a20bc37317a107ce2db85c3070607cc94683832036105a0f9c38303e6105a2c2ccf51f31083e10785851ead206609d90fe8a9f0dd4534434f8c3e0dcc2a788191e320d3a447c56b17cd0f761f783dc83e707cc80d487d8a062b02438c6510c9e2b4a1a7c34f254d213e2fb8f5688331904353433592aa0df47b083351265105e20c8417066a00b241fc36f02df05bc8a7892a904b39bc2468dc88fc30dd43f0481b88ba145219ec65106791fc61528b9c8a2b196428a47e18ca648e23d7cf75105e0f5a3d6c501165d139e0df82f103750c0e4328e628583139c92d41698c8e18f40b4425984b20b040f241698c9205a418147ab91060cc4871443b8b660de421d467f8c821a92286c50d0cfd08b6111822d1c55183e6fd80bb1ab9070e30781c2864708f41914791847a07da039c07b00e611623c6d26f230e1aa612186a88133095c04c47678cf617d2383d1f11c6d1b866d58da908ee11e46d346cd8ad6182235ec31b162d19fe72385111bd518a63298651148517d632f9122896711f425945ef8bde14442868df88bdf39e42878df68b5719443278653147d14866858d050a2631ca28ac2a92541119e35b8766889b19449ca438f8b92178c3c8435b8bce0d5e2e8879085d7094c6d142d59d5a1c1460842a186861eaa149c453089a01fa13ac0bd1a224222123d2fb25ce1d420efd2e515d507262ed926c82ab2bec1b98bba81e317c421d40dd82c20fa41f08cfa81a31a1c78040a18d4220f200dc01b0c8e19e4412801b01a212ec8b680a08193058401b80151882010c06440a192ba14d431582930141034625d801b22da065c0c1818f032a191c32486430c6a19e40688d15016623b2068c53503be4ccc14940c9824e037c7dd40a395822f4c53b40a1980218ac0c88d148037028474b801a8143006c90e8679222203c200dc0a106d2028c050801b01ba0a3c93580d106ca03245b08f6716be28f4541865306ea0cc47ee86c48193028406e801b01460d94935828f039203245238247152e3dcc13b85eb1641032605181c90142006c1b2926b0956117c13a84dd0ca2055428288290f821e0c24183a90d5e1104064429f8cda0dd41538894819329e44eb8a3701922caa13ac45f01ba028c0e480a100360d940688fd724d60a3c5548a550cda0dd419882770726167c2e087a08393006c05180a101a22e6c22f80d124d6006c2558bbd1556283426e86511ffa20a43e0878309060ea43578bb106ca295c064c1eb2135028e76f801b000e02849358aa716ba2ee43288b9709ba117c06e828f17761be4336837502aa40c441782a70e12294c1cb865f038a0df40e440a184ea028c01e818301ba063c25e86790976196c37980c9014206ea051c0dd04ea185c0514217842e00b2051c0dd04ea006c0e782a1053e3dcc051896712da23144af82c38cd22e2a150cc8501450a7e00d8275039e0a7c4b689410a0a23ca14fc0dd01470db432f80a284eb001c00d8b5d15f60374147827515aa0dac5dd8a5314120dcc126939b0f2e3dd43bb883b1fc23d241858bae84eb2e5c5dc84dd1dbe2eec13a82ea81a317bc33f401b81a2006c06e82a105860a7a162ce891d1e38ca161c15d0976453c61a429f8036057425d84bd01ba03441be81bf053e2852150c37d00350a4e0258495092e046460a40d180360da476f80dd0df2006c1be84bd0cf212ec0ae92650c72034406481be80373b7c00d40a180960a4a00dc01b0f620282149c2a10a41082e14f82a100fd028625d84bd01ba006c14980a106da0a7c150807f0096231464280fb17a613e416a88aa81f7)) (q (ReplayFast.packedGroup 6 0xe02085ad00061b6400b80ff011a024c06a8617275a18f494383608007000c078804102fa064c0098899002a23a200cc0190462089464840199992088c64f40158126010407882730205004e00180171e26024c078832718ce247c84f808d0d363efc4868041032631940be816119b22f8462883e90ac5000e00b808d0d3603c4049804102c20ea49da80031802067460f8015121a0c9c6338fbf123e058460e8c7d19b2077466b400389e603c40498017011a1a6c020842518ca185c07f858f0332052c0798013276a3fbc32482ed02c214bc9378c1d197a31f466c863717c208d41c683e90a76000c3708a59149e00645174103855a319207fc0170a3e0232078c0170082028634f8cda8127005c04680410d3e4eda046ccdb008302340208017003605841d4863d0c6a300406a8c8701261a9430b851f21d60a8a049c3fb1c0a113c2af408d8142005c00d80930119028600b804107f6024c00d939f098604f40b083a9180205fc3158d148127005c31e863501e2147c05086a503220b8404940a1802e147c05040f1802e147c020853302c20ea42dd852f0b5a342c1e4862b02fe142c299853501e2012c01680d718e60584009921f185103c62d985bd1f3e3452074c5070a0623ba020c1950081006e25c801a8083005c31e86350082145c1fd801b01e2321c3528617084a1a540c1939f098604f407440f1802e1b8c00b8517003603c487580fe81e3040c36780170a2e1be42dd864725e2060c00d80410b7a1924176836d06c62174078843b016a24ba081c041107903ce09581311835024e0b083a90a5e243a020c0170a2e0fec00d8e04802f03cc00b8cab114e13348708239190e16f499f401781e60104170801702f6040c08c8041027e005c6cf833b0a6214d48ad80930b6616f46438286820701040be8017802e05841d485bb0b5a10ac00b80410322040c079804105c21a7408cc1610a5e319466a8cd718fa336423b85132365040e00b85ad0082064436c80cf1d3604fc079863d0c6a1a8c7c28521048a200c1f984d317ca24c46428c7a802f01040ca819305c2005c34e8118802f01040c982e1032a04fc31e86350d463e1464380170205046662782dc8207058401b8cd518a21e4c5f08c7d194e324c1f3825d008a0c42020c1190082058c0d182850d3a040c0208119050a058c60f917506f2213434e822a850b046402081630232148402081a3183e0a2a0b1c5ad02c20ea42dd817f0855046614281190c7a18d40b1428582321a741428041030205841d4852f0206317216ecca702c214bc5f08c7d13b23362142c1190c7a18d40b18284851730744aa80d918710a16020811903061a740818181194e004c0b08cd5183a2f8463e8cd908fa0ed208cc0410306336a020c041033a046402085210d3a24cc0b083a90a5e14d414586f308ca461c1428c6d182631244958c7118c245c41f380db1bbe245c2b782950e250a2e08c80410a421a7474d80f302c20ea429a82dd051631b46098c4918e231bc63083e7210a14f439a910708ca1eec14b91710af10b7631e86350c2e1aa40cd428b82320104290869d0a6a1194142c50f002605841d4852f1a02309462b8cb11a120f9c23e80db0a7a4ef448b935e80830104045c4250331010631e86350082321c04541638c2e1e32020c197023224cc0b081630d3a0a140208c6d189224ac6388bd707ce477463c83ae80831a740b083a9235e2f2c63c851118aa2fa42b1804119de0cfc6034285802631840618bd6823324cc079828b05ba23040cd811905ca1bcc31a8161075218f42d985bd0d523e7c3158d1519020a141434119819e3a6c0098161075214c44728c850c56345446d813b1902200c7c582e902320de2174c161006e33bc426908708ee3c3a16ec42503320b74367894e85bb03cc0b18647205e18f475b86f90882485442e428b92e205820b1c0f30c7a16cc323852f0a6218d43518f85048a403c8178e9d0882134c8ba8f7f10b9040e0b083a90b5a14d411e904a81e7192407981031956229c03c823f02c6367c0bd82e882c7040c65588a700ce18d431e86a70a361bd40798649179e058c1458c1f06da068a145c1031956229c31a863d0d4e146c11c821d0a1600548ba891f06f2213414541038c7a18d40818c871fce1bdc3c64103820603cc2de80930b6614c429a813f1b3e0cec8ad8286820723fc37b918702050a2e49987ca820713bc47f869d0dea24cc0b083a901e6142c29785310a6a0a2c0d1810306da0cec16e915b18ba3efc47e8161006e00548ba837919de03748f3428b91fe1a74277893301e6142c0b080370c7a191c321852f0a6214d431a8c1f002a45d41bc8cef01ba30ec145823d1a0e46ac163915b1f161c348f48731184621d461f428b81e6307c8ba837901ba05fc115410386aa2512079c50b02c20ea431e85bb0b5a18d407981030d4e32ac453851b047e3b9c32482e90515040e0b083a90b7616b447f851b085623fc28d86f701e6142c8c385bd032216cc298853505160cec081915b09620a1a145c1611e2633546288c3919ae0f9c23b881284430b7c99340f38c7a16f4324863501e61a9c65588a70dea146c5e78f531bc503ce31e85b30b7a14bc298863504420d0c1a080f30336146c3518f85190e403c7cf8454844324cc0b0850b006e18f429785ad0a62) (ReplayFast.packedGroup 6 0x1540608d37019f05fc71b405587f605640ae8e4b038a32ec21d8dc5036606c46b2850f088e1d4439180551c5602a404180ad1a6e10bc0678e4509a611bc10e82f30679015664a831500aa07e2223c1cb02561c1c0bd8d9a8877051c0ac8107024a392c6cd850f248e072c6d987510e762fdc244849110f63912215c0bd08331ea46b243fd84fa38aa1f9c50f25f50f260e390b0870f006c7bb405b80b6072a19ec7230eb63944054425b81be0bf408542119ac20bec6a941f189de149a073c0e721ea1522030c5d120524094130403f80963bea01cc03916c2018451e803f15a209541be927d24ea27945af8a83067a19b41ba92db06c617ac14784928073018451e803f15a20954489837f0bfa16e476f8167169a2d1435a927d02ba49d423089e516be4cbc9328a83067a18e43399029105200e4205825b16b1018601f8e5515a100fe01f8a83060e2d840308b5d24ce20d47568fc913c900fe1088a3d007e15ac0f886e3224107c601f856b00c22d740f88b590ada0f220f8c061007e15ac1088a3d17ce1be45ae8b610bc63d9c79481e713ca093414b8f6f1fa900fe1088a3d05660cec01f83870ab649a419686ed16be41b40f88b4c807f2d840308b5d007e0a5c4f2403f80c22d742f18f67007e20147b789e480c301845b086ef00c23e0c5b0406180c227941ab85eb08822c32030c211147a01845af43c9a1a62d6a108c9e504220b1c1e48b6115aa2d7c19e92cf0d022a0a1e4c24d07922d741088f6706e6178c30d901116bd0f26108901116be0b1c19e860105523d9c86b8829104620bc3c18ed30e120fcc541837106624b3c766903b21360b341e4839287e73b4c108868116c24e6c4f24211858e3d9c1fe8b6107e608441b98b5f067a19147a5923a87e70ff437c82118de60ff45b083731ece244c5ae85e307e62f8c85491351eea2a0c41d8f330cd62d1474b8b4d080608421fecad516be41b433a8b4d250e07c21e4c227018a0a743bd809083e32c342828b6107120f248e98b5d13ca09340f843c987920fce12689e487930f245868f670d8a208c7698f43150614147818b6087933d9c1e488231da63d0c541855b16c20dcc7a5828916b50f267b386c483e318843278b5907922c340f887770fce176c4f28297110a079c36690c283e313147b3879710563d0c1a686c915060dcc2ad81f08793188430e86b71ece179420185a9230620ac26386c8876b172c14b83278eee1f9c19340cd9c6e49dc0668d6b076307b469e42dd8972074416e43af88c613547524217a5aa013c10b43798bc63cba0b6c36902d90d8e198865304ee0e4c2ca913b0f410d862f18355852e0d0e2e58f6f094d0cfe0af8936865b0acc82d8be712ca384a195c5e50ff90c9e442831183ce16c2187c43f1e150c361b8826285db34f42708dac85d7057497042e98a0e2b72172c3730a9d0b76408864b0d0e04741c1933305b90b8e9338a6885c304ac8f342dd91e2084c19642d38cf2197c35382d303f90b6e22f87f48007000c47b42d7800620620e1c00303850ad600182da855b000c3b3428b80060baa142c0031b4509c600185f484b7000c12d426d800616d212ec003061d08ae00184a4841f000c4a141fd800618920fcc0031171025e0018096811f000c04741dd800609b20b7c00305c505a600191ee82c7000c881416180060caa073c00301cd04a60018f0c8243000c2e2411980061932081ce9f01ff2f4c9c340f385660ca2078c003056a1a2c44e40dd81622d2a068c63908310326255850c81431afc0b740938136183a046c11d01a1005625d801480a30c3416b40418bf2083a00cc1330241005e2e88c04802b18c44db401381aa0fec488400382c20ea42dd85ad002610ac00985ad00821b6400a804d002e024c34f869b0032013c06e80030a46012c03481731d362fd4642848918ae03246634013802e0054027804d0096000c324852f0a620624009869f0d3646a40c78dff1cea3fbc446889110e60ec413889788027004c66d4017802a013c025800302c2213400b808d00a206140b993e71d3632146808cf9188212cc612405180a2023600a8067011a249200bc0170a4a000a00bc00302c20ea431e86350d4e0284600818b030a005a050c63d0c6a1a9c046c003031e062400bc649002a019c29a852f03f2019402581611dd60bcc66a8c1d0a7230e200ac017000616b40b083a90b761fcc04680930d36005c02080a10c9237fc0b0852f0bd2335c7f7801522e63072050c08d00820282046c0410b5a005c36c800301a605841d4808d01e203cc65584cd07fa2fec3ce862b030a05cc68a81ad19a503ce0788c4f0006005c4ae8161075216cc2de8c010c5606144a581291a2903c6001863d0c6a1a8c0a186a6811b005c001863d0c6a248200bc00301a618f42de86350a3a005c0a283fb03120634046854d19d6185c9d686dd2481023604680030312010429a86491bfe14bc0c681fd002e024c34d82dc8127010466d408d8082028400bc0030a3a16cc31a81770312063400b86dd242a4de40b4885c8083000c0b083a90b7616b40c58fd8802f18f42dd85bd0a6a3edc46d88f5198a10ea009c18f00071924020809301e2340c020809301e2005c046869b00064c9c009401582c231f429d8cd8802746a4026804b0c9214bc9da82ed1fde21cc446870119b1))) (q (q (ReplayFast.packedGroup 6 0x4fc71a80e505be38da09fc0271bde1c3c3918751026b04c471b819507e6392a072c13f00a60d1203ac7250e921c9c39980271bde32e465a8d9b0256036c048915f04ce05440a9845f0b820dc4779405d824a422a013c05300ba39240a2841900ba39240728dc500a6009c2488e45009e0fc40e6402780ba39241fd8053039a09ec0728dc51bae037c02e8e49001e013c722842f004e1d043fd82051b3638d403a8e04804f1ca43dc91d70aea009a03ac0e5009e0e8413d8dd7001e06247258157098e23bc4a085af0da2212a02ec31301ca371424680df0b36017439e4053867a080c0f18d9b00a608b4724813500ea375c0d481b3036a37bc6e28d65091a144405e8fb117ed078e11680751bae078c6f7817d019d078e03a81e2867b01d4189cdd704f705d471b407580ea08b600790eb003638da03ac053065e392409a822d1b8a039413d8d37084a392c03a87530e620c4a13dc0e51bde14448f6407581ca37bc7258075108508b60298e49065e08b46f7827b19461cc439c8d37084a392c189d0851c36366a13dc053045a37bc39e8688845b037c09a805d0e7a47e202ec7310e9208b402e8d36845b06340c28e4b210a366a02ec27b029601741164207810a325a102c0e51b8a049c248810c8407014c19783a280f3011c01b83e123cd01d60728def017a35940db83a280bb375c042843a80a738d4122805300fa003c02e87d721d9017671a823d048a014c2108d971c7e0174726807500fa01e44698e2b085a080c722839d0f6e10e2101ce35048a014c210823d00fa01d400782071bde109c2a584251c96365c02e8e17006a01e44698e2b008a087421b8d650a1e02f48f3906d02562e4c6cd84c703c305e46eb405d9c9a0fa419e40539c6a081c6f78d37018208f470b803500ea01f403c88d31c5601141228e4d043a0814724805307d20f9471f8e45073e091411e807d0d3248aa029c21d1c6a0914726807500fa01e44698e2b008a08f470b8035040e37bc69b80c1040a3924101805306de003c74c870d23ce1cd43a68ca30a1e392c02e8dd7036605f46e281e11b35017669b8085232a230c0ca8d9b01b6184c892815080a737bc02e8125026604ac6e28e491b3606cc18981b701c6375c6c280531aca122472286d519be10bc39083c6840b04cc1f5851123cd080e71c82071bde34dc060823d1c2e00d403a807d00f2234c71581d7008a0914726821d001e32ec1028dc5024a0bf4101875b0eda1c0c3a183eb07d246847248e3f0f36366a102c21d00ea01f403c88d3048a08f470b8e2b03ae00d41038def1a6e38e422a8d650362375c22b8133025639246cd80e319be1c743b48203040a0bcc02986d488af087403a807d00f2234c122823d1c2e38ac0eb8035040e37bc71c84551aca06c46eb80c11c9a115c38e873888af01143b4871121ba080c10283eb1c8a0bcc2a883db1c9111560608e2b008a393404180a90e4e1da4101820505e60bf42a886d51b8a0f6c72481332065081e11e8207034e05cc0ba8d651a6e230c134420784f603946e2807500fa01e44698e2b1bae38dc0c3818b031e366c69b8e4b0246021410384c71aca054c0d7874b1c721cfc12d427b81ca371406f80d904f6375a223c6790d4e3a8c406443b9bae09c62638152845b38dc0c78e4a81cb06ac6b280e51b36069471b82079bae021c06d818b031e34dc72584c702a61c7c3a640e5830e38da007c00f01ca392409981d11bdd039600780e51b8a32ec0e88def026204ac71a8d9b01c6081c00781d11bde04c471a80e51b8a04ac6cd80e318423c4c16f8706840f126402ac49502dd003e27780e51b8a142c65d843b1c9204f40e88def001e375c0d88d65017a4bec3a887230366081c63f80ad085a10bc7228d7b23a21a141d2827100aa0e8a103c0e51b8a003c6eb81b303a237bc21d8e490a1606c46b292fb0ea21c8c05e8c751c8a10bc0564027867a34da007c43f0a1607446f7843b1c92003c13a80271ac9003e216843b1c92003c013c4b901ca3714277843b1c92074472584c7040e06dc71c80cb07f604f4025822d023e009c2678f8302ce0e8c40188d30daa48d454d8bc3250908b60728dc50876392406581b707f6012c47381d10745081e0db849723a200a48e18bf90745003e21684ef1c9610ec72484c7029607446f780e51b8a142c6b281bf010e4bec21787511c8a1d1c3ad84971af64bdc0a9855105e60c74189800f1c5608b4103443b83a213bc2558526867b108471f430f8462320a140c1b70e0d03960e884ef01c909ee0b88d9a83c705c46eb40e59bde04940218e4b0a16149c13d82811aca032c0728e3f006e078c6cd814102f205ec3d48d37043a030425b91e70ea60fa41f08ca31c9a391482b91cd1185078e06c921f018234dc0bf81b50e0d03961408d65067a392c072830f03c6366a19ec489092239141cf91ea861f12dc19e40e5850235940928e4b028205e43d48d37018212dc0728e4509221fb2072c30f07da15f40724281824a392c1f9875319460a048ef8d368503392c05e81791b36491c2108db284f7375c06f8def1c96131c13d8d37096e02146c6427b821232ec0de81bb04f60a040b0433d884234da0acc0c10fda12da067c0cf1c96392428981331a6e03040e58753194605648ef8d6483f3407472241598362371424687ec80ab) (ReplayFast.packedGroup 6 0x1f9c826821f0ad64d4c4c3416192da080c4ac82071332136c3298211043e261c1108993083e4ca42e485e110561f9c301856b02c108861088221083e0582110c5870421087e20f84230be108464b6820312b2081c4cc84db12f61734815882b0fce13dc483844113264dec0fc4207840625644b6884709e6007c0338663202a21bc0fb889b12f607ac7144203840e11041018992841f12b426f939f1d19081e031806908b2175c20684e912da2b1c0af893f120224a49cf8e67133108160c789808407018c03382a310de0a5c00740f3809a012c0794191832223ca0fdc2bb1c41062e378818a83f3013c0268907130e078e2fb904483c33dbc40288bc838700ec4c041bf8092012c0e8934a832f013c0258544832313e427e88ef1d2e23aa0c7c6771931062e058892881e70cec07941878bd60d5a0b0c5db18a5054634185f72586418c1ff8f470472054499d813d02c1054683183ff1e8e08e434185f7258605440b0c44300fd054624a8f1a81930324723850f1bd1051e1b89124827f0ed43cb411185de044209dc65f056e046209ac049009e17ea08dc24d0f5e0d32088c3890825043e6fc81731a7d033e2f092ad094d029e3438ba5041d023e04784148127006c16940918bfa0dfc9bc4075870a1f4202ec6871ed6086474a85f9223a095c1e982d9124e046c833405ba1361e0c2cc405581c6047c91880548063013c6b98d6b0062062c68b81751aae012c6a981871a9a048c0c782071aed00c66b580311ad2303c6ae805d00b608846a6405d9bf603140bf800f0abe10740e1932280b7012c6a980d90066049402e82f32176484408582c700b61d0202ec033006235a40278d73009a35840258d5300ca019c1a282c710ea4d3439a848f11da35d43508d7880b7012c6a98123006235a40278d73009a358400f88ed1af2016c350821f1aea357c23e810e80b701346b0804f1ae6012c6a9812311da35e40188d69000a3a641f1805a806301340258d530422029c067803100ea3532018c1111a2e00c4053804f1ae6008409a809300ba0f941f08d791ae243048f18d5f0a6e024202ec0a7009a012c6b08d53024e017406f8d5702f635aa09ac1871ad504460c88d6a821f07ec6b840cf858e007c03393271a9a0b240fb8d5e814f013c6b9804b0922354a048c04d1ac2075c0258d53042202446a69327058e47143ae875b0aed02461648075a0ee043a02ec22305f61f6a02dc6a11ae9014e00d8ed880a3011480140278e5a422200cc7450e761f343a8805b0969003e0138def001e37140298e4900ba34dc06080511bae033c288848d083e38fc1f3801880a3009c6f7805d1a6e1f74028405d80ba014c724800f091a371202ec05d0e8a1f340298e49004e37bc0078dc5024a10842128e3f1c960f9c28984b480bb003c6e280271bde1fec3b581e11b35014639e80751c72003c6e2809105fa38ac02e80511aca32ec13c827f02c102460298e49004e37bc0078dc5024a1234088407580a639240078dc500a235940138def036a1a246eb405d804e37bc69b80c10ea6014c724800f1b8a04948fb405380ea009c0288d6500a61ea40a081470746003c6e280511aca009c6f781b51bae143c72584251a6e1ce402e871c80eb003c6e280511aca014c3d48141028e366c71a807508ea468471c82fb07f901d66cd80271bde1cf439d87310ea238dc03a80c11a6e10840bf8dd7014e024203ac00f1b8a009c1908dee801f01446b2805300ea366c09b87a91c92003c0288d65004e37bc28880751b3604dc0248053019601fc1ef83ef1c8a03962458018801f01446b280271bde144403a8d9b026e0124029800f0172030403f8d3707ea064c71f8e4b08ee00e203ac0271bde003c07a8075018234dc21080e51c924dcc288803881cb009c6f78053027a10aa03ac07500a235940138def025606dc02981cb0746144409d87a91c9101d60138def025603d40288d650362375c3a98731012201d472493730a224214725842923da34da03ac0511aca06c46eb80271bde1cc40488ca301ea003c09e80750036130c1fb8ce1014f065c6d94075804e37bc02882811ac9014603a80511bae009c6f780bd014e06cc6e28e37030605ec0bf8e4b1b3634dc287924709c236cc216842f003607e2053c0511bae009c6f780a702f61c1a053cd9b014e1d4439180511bae009c6f7870702fe323c69b40a7804e37bc09580511bae0fcc1b3870680eb009c6f78e49026614440288dd7019e060438d8d3680bb009c6f78d9b0256003c399873f0122457c3b5805d095a0b1c198848905e6392471a814708f6130a028c02700a2052c05381ba80a301d40138def0e1e1c8c3a88cbb01ca04fc09a8e3500a206fc724813302a106fe0718633245a0c7c08c41358e461d4401381351bdd054628892fa827f009c0a580a7037d039603a80271bde1c3c39387331b3604ac8af82c701ca0e8c09d91d881cb009c6f7870f1b3604ac393873322be0b1c03a8053063a0bc471a82671c2e3c244c787b480eb009c6f7870f0e4a1d243938733010e029c0298e2b05060e241c180e51b3604ac06d915f0fd2054c1638e3700ea37141788e3509ea144427c83311c92006c54a4075804e37bc6cd812b0e4e1ccc8af87250e92036c048865902a6117c39f8cb9196a468417f80752071039605382830706)) (q (ReplayFast.packedGroup 6 0x3ee005859081e7002c26a40e980160732064c00b1279025600580948143002c49c40838016200203fc00b124d01a6005892280cf002c20740658016246a031c00b1231013e0058908809b002c481404b801623d2024c00b11e100fe00588e68077002c46b4031801618ea016c00b0815008600581d2803f002c016401d80fe002e005803103a24d02005c01f09e600ec00f801d00164ba444f400b807e002a00ec01f00620074024800b10b213e401092bf10a90126005804f00924c7c02585df0bd60a3c7cf85c31dae064200ec04d003a0df4464401d809a007c90c801d06fa21da00ec01f25d20cc40268031003e00ec033806524320d1400e81070016234446284f91b3a233c210920503350136018914e807f00f445b8361108900ee1c1801f007e008603180690f62116200fc00b003e259c07d803b0706008201dc03b003e002c45d8083112e26042f380a111ba01340248277051e0df414140a1803e002c98f8866803f020c00580f30076007c09a86530c8a0aa408788b2803f00ec041806701e6002c00f80a1112221dc43980c901d20dd4361888d03ee138a050c00b010603cc0b080a1113e049c27f88a2824f01342b440e980c60134034856908b100ee031804f00d200ec07481268143194c005866d06ea48e41b1817502ca4e042ef85eb09f2049c47c894912fa0f2c2d780a082cb0cc41538653106e20d43c1878b0e0a426c16690651f8a3ac484a86e502c905d61ba836306620a9c33686530bce3d2463492db0bda20dc41a87830f161c1484d82cd1f8a42540b2c22703ae1cda0b0c04911a2221c456865306ea48e41b18963051e2332079c67b01e605840ba800b00620594468818306de453a0c1cf49106a1c1484a88c882eb0f2c0b2c37b03f5058607980830062002c09a816112be216c27c8935102e25220b0c00b010603cc09a82a90ca6043a09ac0c905862242087c669251d03ce031804f009a01a491b803b01d317dc22c40c9910e137c43f408381e6020c2f9806300d217fc22c408381d200c40058063009e01340338f9f051e0a8c30a85650106032409a88ba8193012c42c84f9050a2152025c04900960ecc0e281ba8107020c44f808311ba043c0058063009e013403388490546032430a88350aca03fa093c04f009a4112074c083001603a446e886711764c7c2f3820481d3020c005818f024e03a444f8135908a0d6c459412791a221641ad895e81d3170c12480830062002c07488351d5a032478f884881d30dd407f8f4909ae136c26889488193002c75687050572043c3f74083a0a600c6093813501d2020c46888c50062135c033803d0cb62364763926f109205d414b80c8826b049c01884d70bba214a093c03101d2049c0b28c84824f020c0748031021f4e7446e4083826a002c1b980e90296018c027804d00d2043c7ba883b010611647a481e312fa0d8443040838106049a09ad219024f002c1b980e90296049c09a885923aa00e209ac00b029600c40938373009e013426d8135002e177c2f3904502be252209ac15f10a9049e1b9804f10ce1fe41b08f75131620ec7a481c281d313b4018804f009603a409385451275049e09384dd032e242a093c04f009615140df892c81d306fc005843f01d1043e80087f91081020e01e818300e100fe2208020806300c40e2817102ee00fc0d4804f0092012c0878daf1b9639dc6b68083017603640918491085e424c055403f8016057c0ae836f009e01341ba8373113e233c790803e8063002c027804b02be057401888c5119e128401fc503119500c6944815f029600c4279800b009e012c09381350a2e128401f412792a22f4c1c188aa80634a241b7800b00623dd441d8127031604d40b0418b889e049c7ba882f0016013c025818b0a8a00fa0c5c95107ae253201fc503007d049e2768f751076002c093816192823d244a4804d09fe13f44778f471259049e7ba883b009a140c28284f9126223cc7a38f4912bd00c6944836f0016049c01881350016141427c88f30b5e40048688886826b0d3c27c8966824f1fe442a40318a16049c0058049009600c47048dcf017a14140928246824f002c027804b0a3e128428187f910a100fe1a7893a8017002c0c5803f026a25b4836884712b100fe09a81270882002c0b0803f2742006c9e14161826a41b44ac896d09ea24fa093c13502c225b448381f9243a13a409341f98d1a241a0b0c063009e01a44c381f9007610b422c413580161bc4377806300d204d422c400b9f06002a037ce2f05f6393a010c04d0092019c93782828017002c032801d004201a4494816109e24d7480a889b020e0eec4bd8e7510de07ac4c1886f00c6019c4c982a3052e38440378d8a81e719ec0794161933224a4005804f009200c40df895909ba10fc2778907085e3a22093c92912da013c49f939f077e12b4742400b8016018c0348833039e1162005c96d040e26640b089290016083c49f400b82c225b41018959040e266426d804d00ce01a4108800b09ee241c7a384410b25002e4b6820312b2081c4cc84db02c208442b589290ca2013c744804b1b9e013471980490062087c74684f70d4207e42c38e610aae264c09382fb00163cea10fc4ab007d0846027804d0ace0b144c341618442058444d8207133225b44c9841f0b9224a4887882b0422) (q (ReplayFast.packedGroup 6 0xa5c05891410c721904007856b201a1a92053c6b508060caa038c05b0a6e27cc2948221040e029c14b89a914360aa427984ed141a03344df81d90fc6201403841d98552117c35a8717227e13dc338820882ff059450b4071852e0aa42ee8a0d019a26fc1b8833109b21b64436886905360a642e3877f0f3e426c166839503d203dc038853f26aa0ea41d683ab13be120437d80b7088610f43ce817f0e46053c0568d5480e31dfc16680f90f7e283443685370ad615c42b6888b104e285c9c285f90cee15844fb83ed079a01c48768d42819b14a40ff8805019a15ac2b692a2819b171c9aa89df26f60a2450b40a780b608840538a61019a13b452b40cd814e076402d8221014e298410389a9019a2fac04a84f5148903362e3805b08be14dc4f985290d6a13b452b80cd144e3f2495d87970f2a29143f3904124fe29740b28a38819b117c29b89f30d6a03340ecc4f71471033604a8289148a297433e8809225d029e02d82070b8e088429b89f30a520aa40668a1b0d721774279802503b2079c1018331059226fc276865b141a136422f901b03fe1efc402848720f2121493f83a913ee12ac4ef84110092029a101c2a90b8e117c35a84ed141a080c4df837107261e943d187e707a241cc93f820993ee285c0b289de8407171c29481ff100a49fc4ef8289142e15b462f41ff88be1ad438b84f713be025414489f70cde285a0ecc05b0442033450d82a9040e171c1a3853713e607fc167909b03b226fc2768543141a1fac26c87c309ee4e144ef809513ed07fe2e387851f6615042b5856d142e434c10189be83b311fc23e820f09e608242ee86d900a607fa066c2a900b6081c2e3834708be14dc4f981eb11520b449df870b0eea15c42b6857306661ecc3e0878312de3aac167847f08fa083c06680b903b225ac2c088be841f13bc0589080819b14dc0ff80cd0f4e1be20ffc36d09e607fc104800721d508267238ea91c4d07fe0ff82a31c29081e110853713e6131452f8a190d2e2f244c8898d05a21774279856b040e4efc19784ed0cb61b645dd838703c1081e168824d0552117c29486b505220a5411689e703420eb41d587850efe07643bb8ed30e2e03e41ac8fc906a6083c103814d0e3a1da410486fe845b0a5414882d10b9e0e2c199911f03b21e5c1d69208844314dc4f985cd09ba1b2c41587770442297c50c869705520934457831704470e2c130422189ba0d1c360836d044213bc0588e70844313741a3853713e6173436588290f821b041b6845f0df239c40668297141a13dc4ef80b71ad607b42128d3c819b14dc00780cd1d52090c1208e1f1ce614ec24184ab0d55087e26e821f25020aa451c421fa54a11c202dc05b0a6e1aca02dca430cae4ba45b689ed03d649ac02d8a88842b057419a420d841a2db2108c23105521c3438186fd0eb60826104871483b3093415481eb0b9e117c32b87110e061c743ad820f01ee084413287750ee21ecc3c184671da60b2c1a9911f029e0be4104854303b20eac37d42098aa60822108c207013d083e12682a903d6173c32b888912d2053c04f4207810a101c10340718cb615ac33c9063142e15b450c80710de6006c351420da5d21aca105c893177d081e22f824d055222241a987970f323ecc3e98eab08fe132a102c4dd2219080e19883710f0107ee144809516e107e604a8ac483eb08cc19141e389d64c720f0c50b15ae2eac27a8b8e83a7057c0e141cf82be205a0a8c5e303c101861268060814316340fa90c280eb07e456781d316aa01d45ab89e3071e2d4c10181cf104501d60e9815103f20db40e98b5503f22b3c0508b5313c60a5c03a864f169e3c0c5408fc90e161e5c0f387e70d9a431203ac0a103a62d540fc8acf16a6278c371865f259e2a0419d878700ea15ac9e78b508143074c5aa81f9159e1bbc0508b4f0c9e278c96786811501074e0fc8acf15aa2d5c1b9815106d628ec4f1911f1eea20ec7a48b510afe2d4c56a8b5703f20d84567415193c605445aa81d303c62d5c37686d683c707e456781e306c22d4a0f1c15100e22d520a8c151089e2d4c0fc8acf13c60e3c5ab897702a305444f141cf83f620d40fc8acf06e63d244418b511fc62a020a8c1e316a600e40fc8acf0406208c7698fc91502073c0a88b56840707e456786e5169e02845ab818708822c2a0fdc1f9159e3ab438286e5169e02845ab83730419078e0fc8acf0b92078c4038ead0e0a1dcc86b8a3b13c609344428fc903ce416454041e383c607e45678373060e2d5a0f1c1e3052e278a0f1c5c90c021b0493f8b0b02222d5c37c81e283a713bc1838b5703a607ec0fc8acf06e6078e73181f9159e0e0c50841d3860e2d5c26b81f9159e01c45aa8bd303c62a04364882303a63dbc4f141fb860e13cc37c41f986be095493a836906ca28ec4f18a81054e0cc45aa8653205220a43c1909b0342079c5a784e3252e2d4c5a882970bc232920fbc5e51e5d078e5aa85d113c5074e2f385eb16a20a24585415189fa13fc5a18095161504ee1ea81508017002c09d405d801601720e6c00b05b9070e00583ae8027002c00941438016050a0dfc00b0dd106a600582a0832f002c14941918016082a0c7c00b0da5062e00588fa8307002c2a34175801627ea0b2c00b042905860058878826b002c2a6412780161d8a087c00b1005) (ReplayFast.packedGroup 6 0x446fa81b11ad602f40398e7102fa0604176403599ba00cc01a82071b5902fe00881f1002237d402c850b0a2e01cc73840ad884239a2039c489023a01cc054c13d002237d466e81310256393c02a8dac80e700ec0088df503961d4439187650a12131c6ec81b1015a35aa01dc03b00e602a405f84970a2e39ac2178d6b036202ea05fc01103e201ca054c0730a1600446fa803b1b5a04ac21680bf036235ac05e842f1cd6407497d8e690ea21c8c0f885171ce2487c00480a8817f01cc01d84ef017700440ce40738076004403991e5033101ce05d842d036603ac0af885d0d023d64039811e817700ec0088df5023a02ec28785111ce239bc2128211139235aa05dc11d022a00446fa803b1b5a04ac019842d007202ec24b82111cd635ac02c80cb0f520c640e5821d01f61d5c6418e72817736b47378087a5c611e420f8e7080b3337406280c1017a38dc69e81d71ad500ee09b80e3002237d466e8f130cbe00ec737905b1b0a19e435386a302de126c73580e50172043a01dcf13026e10b40088cdd007639ac2178d6b036e1ea4181833700a900ee24b91d125ee0e941564031a3be35aa013c1851a7900460d28dd9002239bc0d58d6b010e009c018803b1b5a036c737812f010e03f43978747041e34f405d8dad01b648047378dad025e1ccc07e803b883e4b8a018cdd91b5a036c7389085098e481a013c1ab1ad606141d8401183a20fec48a80d3043e06946ec80590932125c2448139035606b46b58e63042200446d681891ce2055c26380311cc639ac72781ff02c233ac8aa8e731c5e0bd42aa8a9a802335ac04380d307f639ac07a8027001e02fc05480110e4e0f943998e73028608fc72782671c3d009e735824102c20b9c675803b22aa393c7398e2f1fea0bd45114011806635ac043821d008e02ac013872700221c440968e4f048a08dc739876f1c5d087e08e8058842310b421792f71cd5083e0a984c7031a39c2104c3f10d421a3c16b831504ba0e948ff42079c3e0ad47894203883e39a20ffc38b001d00c611e803081cb14441f180e483af107421381dc834f37d4727813100661c3439887030e7604f46e480d910ea37246fa8e4f02620cc4085409d835e069c7318dd905fa096c96087c88063387c11b8e2f03ae01141228e7300fa00c4007803502e206146ec8d3d1186021404e871d0e321d843fb92290b7e0b1c73485371e26372406f86fb07360eea0ecc1891ce1071e0d38d6a807708ec01d417f87f6431a0a7c2350075009e2178026829b074402c40f999660a8a07bc5e30bca2d02053c333038e0e5203fc5f904323a5440f828d07a602cc03f4071907e3cc202dc6792781014e60590d31d2a207c14483a524950086010844f00a61104010405380421ec402d802100a601c40538a39168241244ef40a780b600840298071271a13dc5de407180e22ef427b8b4080e301c44ef84f7141901c62e6853713e620a43e0878f10463b4c3e7878310561ddc22f807109ee4a0452b896b029607ac3ec88a5066a0eb41d58aff08ce0aa4126911f029a22840a782cf27120be4096821080e3173429b89f310521f043c788231da61f3c3c1882b0eee117c51c8905166607ac3ec88a5075a0eac03880a701ee08545658467049a447c10f88a106b24e2417c80850421029e3c182cf05520a9c565926b14fd01c607c84af0909014e26b84dd09b200f45de402180424ba401086b900a601c429b805b13e62c1c4e780a7049213b457f87e50796215c06ec4f71595029e0f588850eea1ecc3c18bd520c2426c5e2402180a601c402d8021160e029c58484dd0b8e117c35a89cf20921f6423888290ad615b420183cb1596434c8318a7307a22ba2053cb0909ba2c1c2e388e311be117c29b89f30a521ad44e781eb20921f644528829104615ac2b683ab0f060f2c33b85f921a6158453985d507a20b3c57480f707aa2b2c053808904964dc2010c02102fe014c02d80dd029607fc50c81d913bd07fe0a584dd0b9a4124238882b0b4e100c3bb8fe103d30a5c59f40dd80b6008426e85cd02fe014c29b89f320d61b2c414878303d207ac06e909b14fd0376029805b02fe00840f484dd0a021f642b5926521b618e41528641115e0cbc352838701ba1be20f4c53713e6173426e86cb105241ac22f86b5137e277c83983d109ee285c4fb8a0d0972059c1be9265265e3bfc0e893331239076626e92810fa620b486c402182fe09540298bc9168249d455d805b08be14dc4f985290d6a07645e38041143607ac27b8bbd22d640e43398b91097200820eccabb054e117c29b89f30a521ad47cb856d0e2e1f8c8308a1a82ff014c02d845f0a6e27cc29486b524d605fc5e48a1b15760a9c0ec8bc717aa3e5c3bc41d9943645148318b91087e13d45de417f887e1ad429b805b13e6117c029926b02fe1374824882910563ecc0ec87d90ad607a45db8aab20c60f445bf41e98d6a14dc02d89f308be014c935817f09ba4124414882b1f6607643ec856b03d64abc55b906309ea2a520eccbd520e62ae20bfc45f0a6e27cc35a8a19137e436441483d120e603360bf89f680a701c451892e9019a295c0388a3104aa13dc51c85691e4e08d41af927502ba0a8c37c8e912016499402980d0819b01c4518805b0a6e27cc2768a6104aa297c21f8a3924ea05742f289a924ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee2b78021140501e606e8af480e329a453584f914e501be03c8ab300e22abc227806e80f301e476f8a8e80f301e483684f5153101e65518071089e2aba038c071060e2aca038c56f00e201e41b08a6c80e701c40398a2080e32a1490c8ab10ca201c441190290add01e603c806f80de2a8a03cca2102da01ce558856f1d62208c038c5e31d3e01cc1b7837314da01e454c843300e219ac547407980f2141453d40799d3e140c547807306e629b40b285691e4e086c79540738bc63d247988aad0cd62a3c0398a990a0a059453d40739d7a29ec27f9249154501be83684f91531017e25c804c804f009c40f8e9504a6095c15f891c80b30af49824057975600845e0405580aa2c9427a8b1a80ab13ec27b8b7280a719b479888390fce181a028c3d502761282026c1d103e1011e1b68000808711a41d3403b8c7219fa01bc66d25e900d635f80f080670ddc5ed4031868e1612014c0950dd5009e1c1807e80470acc0294019812e023a009c1d105d5004633c84bd00f60454962400d837e231a005c0d10c7219040b086a4801313e49c540038cf2006c3534001800639bc0048dad0016021c0008dc9001242d46d6400b8006000441240038006002c6fa80590a1600046e480091b5a036409181cb0ea21cec3fd8517091239c4248921f1cd639a421f901c80170744001c0090006003400581c50115002e00680011b9200246d680d9024637d40c68d3d029a1224086873d1946002c73181af006100360018009033a39c40018dd9000237240048dad0246002c73181af1ad6131c9a884890299002e1fd80d3028a00740008dc9001236b4091800b002600fc46981a9130a003c7178e1f11c202746b5400b800237240048dad1c9e0bdc7fa823b03fd000e00581731a7a000c24480011b9200246d680d90246043439e8ca323be071a005c003091200246d680011b9237d485a800b1a7a06042108e7108fe39a2005c0011b9200246d680d90246043439d87510e7a328c66e91df1ad612dc738841b084606d40ee87068007002c0c08d3d02ee0034735841f1cd2060469e8df501820fec0048dad0002372466e817f21d6381400c8e73002222049088409086a0b1c0018ff48033393c0048dad0002372402183e90462069a006cdf5018200046e483fb001236b406c8123006612448be87411c0a393c7f4830f024e39ca005c14d1ce200246d680011b9237d40d1850f001601648e7400b801236b423f80ac801300240058009030a34f404281891ce200340008dc901be006438c874704e100660008dc9013e015c061810b021a38dc4128009000237241fd8013029e01ba006c00903b21cf43a48009004e00046e480df010a09c2005c1711bb100266fa80011b920024285850f0a2239c473783fb02fa05042618dd909121dac0c9873d0fba34f2004cdf500b200046e4812503961d443a9873b1946002c7d680090215002e005800d091200046e484911cd600646fa812500b2072c3ab80430046479c0008dc9008633740088e730462174c7278e1f02d243d200cc141006e0062011c141002239cc1f4801990f639a2008c2f3000237243508ef100dd00360008dc91bea049402c81cb0ea6328c3a8873b23b645f4004cdd9001205e404f8d3c801700044128e6f1bea00046e4812500321dac6ec817d02f239c40ac8d3c8003000400881f1001a002c01c4001801a002c000803b002237d409e80231b0a35f408f8dad1bb2035c0958275237a35ac06281b71c6e398c0098864804700340058023097e00e2011c00d000200446fa8cdd00460c54350803f0d320cec7178e73017208247898045044a39ac6d683e500660b82011c67b001a002c0088df51c9e0e4471b80230cbe19747898dad00b204048de8ff501b6338c0d98dd8804704f409a400d800200440068df4801700040088df50016003628785111ce239bc09e817e801700040068e6f027a1d7c0068e6f008e003473780111bea016401a800b17ce3c4c6d6812b03961d44391811700460e7c734847f0a2e39c2011c001007647447f28217010202d40558d6a801704f400080111bea33746c28d7d023e4bdc1ed8dad1bb200a401180ed01de058c2fb8677109e3c1c577910100163c247fa40359cd600446fa8059001a39bc28b80471ce60f9401a812b015236b45f38f12808f04f400880471be900d60068e6f000200446fa81cb0eaa00d46c28d7d017500d609e80111bea011c7398be71e2636b40198bfd00a2393c18a8e2e801b12ac000800d010e36b2006cd8520b63c4a000ccdd00020034735849d093600d402692e31e26038c32f816f0d4d01360088df5000239bc28880bf007100d60068e6b09361274008800119ba108420f819f034603ac0b78446801b00446fa80011cde04cc288848900760f8c25a87c50f8e07546518575078239a40068df50842383469e4001892e39ac24a8499091200446fa803500f201cc2878e71023a016400083e10405000609e80111bea000473980478d420134218400187f6011c09e803b002237d466e805f1c9e01540098dad001e08bc24080010e461c1c05581b71ad5017e1188047007600446fa805f07221ef471b83c701aa33ac2aa8e2e80f304740544073802237d402c813d007600446fa80bd092e39ac6ec82751ad61ea410e807300f2080c73840bd8076) (ReplayFast.packedGroup 6 0x271400c808b09da27e490c899f005613fc4ea402b8032022c1b9802b24ce3d244d98f5b13f900ae00c84ed01160dcc4fc8059106e20d43c58ead20022f8c0448095136619b43d583c920c900a6012801900524864276802b0f622822015c4ed0072268422f802b013201242768039136a0dd43369267106a145497489c6805713b44d0865908be4ba415284ed138e0dcc31786690cda281c01389b4805313e4012c01900b227dc01283c5003201644fb80250cb6022c03d8ec7077200a2012c019137e00640458a0300b227dc4f6845f0d6a4ba44e78371004a285c29586710056277c2ff80b7243226a432c85c1066241cc91787a107261e547a18201051e0924143402b803213b4506808b09ee280a012c4ed141a022c501816509ee277a00cd219004a00ac56a80ad068e022c27686c10072083452186610f6202f45b580191d8d00ae012802b011613e403a402b804a13b401c4025a5d213b402c90110de64864012802b06c200b437680ab011602d2016c02524324ba41b0802d24a6022c27684f9016a29a2016c08b09da28b427c8a2a80570164808802525d2486437986ed09da00b401e824d06e6169401580b901862a9c32c82da8057022c27c8b73019e00aa01ec08b09da05ac57d402da0221bcc02c802525d213cc04584ed005a00f45788ae515f6025427b8ac8807b1bcc37684ed06e6027488590d3004e0e0c020869b0b062dec07485ee805b486480886f300b2009404584ed14a613e452540258cb63b1c97492190de61bb4045802514be2c1c02b8bab171e19641dc845f005a00a455c402d8d6e022c02b8a5f09da3f243ca9073061500a600d8028804b196c76392e924321bcc376808b09da00945bf8b7715d22914010802c804b4864376865b1d8e4ba427984ed003600940608aff14ae025c1dc8028804b4864376808b007a4864376865b1d8e4ba4379808b004213dc0128a39005a2b2a012c6ed0de613cc90c865b1d8e0094010845f0d6a0a5c2e592e90116268c04a808f0cb200b453983cb0a561784338907320722024188408f9462289c52e824d1f92178409f402580421774012808e8187022c2768b9717360d84575403d949a00f406580c2819f022c57c8bab012a059454e88d5174501261c18f4f042601240ad80b31da102fe0548f48811f008452d405980b202fc27a808b011e486401e8ad5149900f6279808b25d2404401e86ed1756280c5d08af50fca49541688ba7258e00fa047c0c3011e032e1a386610a6e022c7638edd0dda280c379802d1755023e330808b2432023c76e40c38cc2022c2798edd0aba1bb457a40bf89fa0162039c5710c050166276865b0072486456a8059018201cc3798edc80e701cc276808b25d202fa060c08b09da2e6c0108bb080b32b5490c84ed00721ec403992e901822bfc28c8058818313b401c808b017f105c2818aea80e713b452b92e900e5016632c848909da022c5b786b70552105c5068bb7049a14ac33787591776172c02c40b989da01cc52b40ab89da2bfc4e38a2d15f6494c535405989da283414b87770fce22149c1856b0af60164302409786c2025a04cc6b90cb619e408c402f805e15ba04bc4ed007a2eec14b80b91555022e0af82c080ff07a44ef4073945a26841b08a5280b7093435b85e5052e3cbc2e58807101e3ab43b992b30e121fe41a6927b080210141cb82b1055e40b439c40598bc22eda01fc2e5187900be017804b00dd00be01f802f0db618047ae836100021be483681cd087e2c64576403f8cb63b1c017c5e3005e00fc02c806f24a64c7c52c8369145d01662f1835500b200fc935836c80b313b41b48af700b213f4570405989da3a5c05a403f86d6016403f865f005e00fc14b85e30db61804935807316020544856856b00b60e4a03fc02f06e60d945804073805e178c0548f310cd60dac5c1402f8d8200bc1b6815d009641ac037402f8d821b6c300865f011601fc039886b005e15ac02dc32f00b5022e1b2838f15c2140c27e850715da2bdc19f8ac480ff0acc32f838f24d601fc576850503f100fe01f824d052e178c0458b0110e23292045c03f049249d402cc073009702a4933403f89da09342f1836915ee3cbc4028e9f09fa4e04570806f016a001c7654025804a4ba45814025852e172c16383470d6e0aa405c802d00de19ec0f18e97228e2cdc5c2845b0c9611ac23486b3004a49fc00f8659101219f4105402d852e02f405c8ad500322e8403784f7166e0a2456a85cb052e09345d082a90d6e352c5df85e10c0e201c75687ff09920d4a00cc2970172093415486b70b961b3c2ee86b9017e14ac2f080970f2e1e945f1835306de052c0168a891542196422f80cf0eb229fc333866f081217fc54a80190242006c129804a805b0ee4163865b076e177427686b90cf6022c01f80590bb204a400f8421005a20c404c403f8cf60ee4197869d007e039c05580a52425022e2ee865b0d72022a05fc3b9058e196c1db82970172177435c8519156e2e9c1c1808b09ee2cea045c67b088617fc01f808a817b196c1638e5d1e8902ee197800281730cc40a340b58636025400481de815b4ba456d40ab852e0e62054c5e3013f20e43f38f2e813b0dcc1de40978b960c9a047c6ed1499022e02c812904da095c00f408790661bb408840818cf2070a03fc68703f9)) (q (ReplayFast.packedGroup 6 0x1414281814d14fa2a4441181651d3e015a009c0cb003e2ae4282801314f9015e7a48ab4803f057402180cb09ba0df49328e55054a0354058805714be007c19884ef1cc103561ba866d1129032e021865117562a744ff804308e62bc401b80131649009e8368027010e3b7c0a2402781aa2bec0658043177605545e9880b154e208c74f8f491766483c5d78627029648f40138ad681ab010c06a8b9701b22eec095800106ca294c14f926b154d0366065804301aa2e5c4058829070249ac553845f008641c4529813f21e22eca06ac3470c7d032e02184dd20da2e5a059c8b1069101260e883830091010e06e80cb016604dc06c850509ee03540218118826f021c06a80dd087e04da06ecac7016702cc06a80dd02920464283843f01b1052605980d509fa0372059c97720da046406e84f50195007e93286410c7207440b3835d265e1afc02f879105ae06e40598693003d02be075837301dd0126159808d023a1a1c7a78049046e0ce40e084a9094602bc4a340e1822a06f2052c44f01c219444f485c902b2499c41a87050d92135c0ad80e10c9e15bc32881d102c2270c019814b0336052425f84c1014a176c050801c829307442e4815924ce20d438286c909ae056c070865102c2270c019814b0336193c2b780a50bb60ee421f81a90142274400e81490a0e04544f0415b81c2194c328899c81c305641ba844f2472058c4d2815b01c1058e227815906ea48e423989cb02c307440ae836509de06720adc78b0f06113c0ac8375247211cc4e5866d12c20a9c84d820103ce096403189ff112a27a20acc44f12ee01e44bb815903b6004c01489df00be14044fb415992ee113c50c85c903a2273c01589ed0ca2113441587e700be27dc22e834b007a19ec5f3833b05660e0c2b5860d064a181410c85e1142d050644e8341028101e609d89ec8013002403c415789be136c03a4151868e00aa0a6c4dd1015043627c84fd0219051e3f385a11e5d032634880c882870dd491c40e1905220dc3628595270102164e28505138100a601481590dee2e6c0678143149a01d4328909509be20a441187c11da6053455082b3067602141b78f2516ee4e1483c83a901ea1abc5ee40858286293403a80cf0052056437b8b9b09be055c57a909510463b4c0a68aa1067620a43e0865114064c64316808517421abc3ef8150810b055c57a80cf00ea00a40a18a4d14064c64157862d02b21bdc5cd909510463b4c3fc80e1049a174426f882b029a2a843bb8fb312a6255c04281e717b203d430584ab028d02162e8865104ca4e242a1808523ba0eac816414d82ae0bcc0a6402982ae2bd40148aa1055600fc0678a03263201d2014c1590286293406785f30cf62f9c0c1856b17421aec1d4802882b3033c0ab8af5175601d4328813b14064b3c14b8aa1001e05645d3812721a50566067815715ea050c5268bab00ea194409d8a03259e2a8444793ce82af4b440a1c1431405054632e85870f0d050e0678157105620a441187770f063b4c0a88af5223e05645d0814302b6079c271415b849a174411188a08287055c4118ed302a22bd415481430296093416380c310561ddc5d5829724f600ac04d812b003249820a8c0cf02ae20a43c1865324d62a841538331213606840f38ba102a2033c5d58a030ca60b1c28c8ba725ae4f3a0a8ca0302a249ac550415983d6093488f895b1141055e75880ce82a3033c32982a70662426c0d081e70b15053e15392ca828f2bd406780750ca2051c5d0814d22420acc19d856b031e0414410414d95ea2a847e48a02828f033c2c38a0322424b3c550414580aa2e5c3d68b7a828709341a941418c9611b490d8ee8827f1ac4821401980322f3207bc01901ed04ee00c93ae80630064018413980322e0209bc019268d04d600c9106826700645c4413180321ab2097c0191f2904b600c8b1c8257006437c412980322652092c01914e1048e00c8a9e82430064549411980322ee208bc0191731044600c8ae6821f0064579410d80322dd2085c01916d9040600c8aa881f7006452a40f180322ed2077c019177903b600c8aba81d7006457e40e980322df2073c0191661039600c8b9081c7006458440df80322f1a06ec0191719036600c8b3c81af00645a040d580322f22069c0191435034600c8b26819f00645d640cb80322ea2061c01906d9030600c8a24817b00644d340b980322802056c01913e902ae00c89dc81330064505409780322732047c019150d022e00c8b66811300645a4407b80322902033c01913d5016600c8ad880a30064588404f85521ac441b8835102a1c142cb404780a23d1c8318115047205d2021c6f11ec900f64d78019008600f44da89bd09ba4a744d94043803200f44da89bd008626fc02389bb0bc6013c4d68449088a01640b289b90cd220744d58f270ad23a446754059809e26b402189bf007a26d44d88503067e26ca027c043137e00f44da85050a0e26cc92489b0808f00f422789b4808700f44bb89b4807b0c1c4df906d09f226ca014c215005100b62f980fb03221862014c02d0d02113c2208fe307ba00a442e402d805602340158339066e065a015c019008d00a62f985d700ce10341458043009d009654a84f51541006656a8025003213b404589ee804b00640458029004a1ec44ff4025804a0064045802925d2) (ReplayFast.packedGroup 6 0x5140dc401792ee074494e8017006600c401f8361015a140c05c403f81a60a5c06240178056001400e8651002e00fc4e78af515d20a5c280800f15960244020403fa72a208c74f82e30a06499c533401789de005c01f84dd1c124e9c1c681371cc1005e3288e7b09ba00a42f18473002e00f2020d27318fe4c22019c0e3012e012c092401d8066007402089c2806701240198075003a2b6c2818acc80832b6c931805714c9007600e838f008200f4441882301410106024803313c2140c03a401d803a498c0248033087e4f12019c4e51d72057c268846b029900764f682d5100e07dc21f8b12800b00cc002838906de197c1be8383003a032c02080450cbe0004026865114ca270c0368002809b000491c809300e101164e78adb0002194405d830480830df41c4801d070600cc358800506de01044e78adb14e62ba457f8651210619cc22e84df060a20ac4118045065e1ddc07a804d0b46167c44287f10e2d01363289216808317242f1804d0ca229944e1829700a500761c4801d003201040af925a809b178c2e48fa1247219ac5334041871200141be8033009a007402d843f00821414174401da53a0072020cabf10fa2b2a00ec00506fa0e2421f8079052e003c1398389000a00cc026837d0896114421f807907060a5c0078137024e000427781d103e200740bd803b01f1007603c865f0376361409e819b003a109c210804122a20fe44389216809b10fc924837d0972013403c80630ca22b6c03a8505157901e604289ce80c7485c2f1805b82762b6a019c00507120dbc01985e306fa0e0c04b8125013e4522019c37d01c500161c4836f00c600cc065838300f2003c1378273000a016a032c1ed1311016e02d85e301b600f43369149055620e43f3806480b7034c09480ed00b6172c7e480d70f2e1f9c30386090bc215ac42780de81b7178c1a14079871200cc031906d052e034c04c84f9017100ce01982970066018c1c4836f00f2031694e843f0052029e07b80d7049a172c35b84032566201c303407986c200ce053836f00c60e2406980330cda0aac8a488390fce178c032d0a50c0d00ce03380d3070600f4019814b00ca48f405c4065870600f42f1836f226a0924019814b0b4a452441a88370f160aac33692790caa07442b78065040209f4184810903750196147933f17e602ac28380ad00220192031c38906de018c03c85e3002e0e0c01e9149106a1c1406280a1807a1b94052856f020a01962ed80a100c903161b7838900c601e42f18017070600f45e9803309ae04d40a5925a80f30dbc1c18079052e27b40ac84df141901e614b85c90d92208c769882b0fce197c4f6803d00f205647a182630002168c4fb8679000e44e4351406387120dbc32f80c500c627b403c8159089a0004506882f0706137c384803d0726098c197800313ed018e1c480c506de0b5412687a101b6003c000826b04de09cc1c180630fde046c4118621055e0aac769806106a2079c1cb839302aa08a40ca8e330e5635da031c0fd0ca24c6426f84dd00c20a941558aab0052079c0f2806281fb0b5440387a10b922a241c992cf065e193c5b2898f16d2178430340db86de0b5440380cb03ee10fc02140c58bc60dbc00b80a70bc6172402940a7870600f2039d31f0201011632891f3203e41e2013ced31e86093c12885a30b3a4d8c40387a10f120aac1b886b106623b34053814f213625cc1c980c501b6089c0a9874b0e9e1d3439987610efa03f40f7829d004e01cc8588e99008a0c020aac82f0e12208c769834d07260a945cf4013842a004a03cc60100f101fe300807e805b00b400940198c02006207cc60101f104ee300813a829b18040f9414987b2004a0a2c6011a4104fe2718012826f18048c3412b889e004a034c069002504662c4801282073f8c00940dd9ee6004a06cc6af0025035636f80128197180409540b38c22004a058c5d7002502463008e90810f114c00940818882004a02bc0a92291013e329804e80ab142c35e40438de216da009c0550086004c21f8b0e80870154009804300ae1bc45b540578086004c7c18b6a80871414021405580aa3b7c0218013007213e45b5405580aa015c0438013161e13dc021405780aa010c26281e080ab004c01c4043a0da004c03a401f82be0202009c01f0086004c26f850b0ca241b4183805517560dcc36388231d3e13fc7a48b25221605940f0405580260c1c83681e108be004c183801f0086137c32886b109f21b1c41484f7167e059404a83c31d7d009e22e913e803f18fc021801309be142c328801f15e21b1c4118e9f004e2eac56b84ff24d62c9454e816512fe3afa013c013010e3b7c02a401f8026007c27b84f901222cfc79392710ad1007e00984f515ca13e476f8b068027009c4bb80130086194400f80570162139419f92fd25d602cc2838ac906e6495c7a58b388167010c57283731e96495c5c340b18086074421f80b1016627fc592818724d62bc2059c04309ba141458d926b15924ac41a740b18a06141c5924057804e10fc013929d00861744013801f13fe010c2e8850513b5007e4bb801f253a2eaa00fc43f098a25dc058805f016600a2009d29d0086032c26e8013003e015c0588b07061a017c5c740578086137432885050a0611cc0a68ac915ca208c0238102803f010c5378ab906e6))) (q (q (ReplayFast.packedGroup 6 0x2bc07592ed022d00c60178001002600e43288ac7006214140198473010229e2019ca2d053e29aa018caeb08e62a5a017c3070002004c0778aff1556295c3148371005604fc0f3909b0efe1e0c769882910bd00ae1838bb100422b1c014402380022f4c1ad818714f20374552401d96f2216c5284019860e2e6c5bf850101022cca00bcac301ba0f2a007c0010101002e0008012800f01cc04c4005a53a118c37380fb0cf203ca001c0e7253a0342000c3070002032c94e801d0276178c00c800500063cbc4028e9f24ce001c00581230a060482005c005060e007409d85e301964a7479788051ede49ac00740078bc63cbc4028e9f24ce3dbc4038773000e0df41c18124800f0a5c0e8852d039a04940ae8053265e038406081070336026c210825f031607ac017400380020c1c065929d003a04ec00280b90a0a00c2000c001000a001c001834706e600ac0058ce9004600cc9338017020100ce0008005006602a404c4033868e005e02f801680470dcc2f18005004600fc024803302663cc494e8005015202e201fc001000a026405f80f080670dcc2f1804902663cc441c87e706f2140c0564031887e02aa001c00500020c1c00e8003005603ac019929d0092003e08785030221000e029926b06fa3cac02182a50006196404c803d253a499c336837519ce02e2003c005060e034c00380e300a6000a003c30700020014077929d0052034c14b8347005610fc05380310092011a000c307000a142c06580510002003c003804c801f0014183850b019601440698297007e003a028c00520da0144285813080a341b40288373068e0c1c28580cb001602dc6b78065026a09a473d84251a810146183800500a2038c28580cb012e00ac1bc88051d3e13f49338111024a08ac05a4051860e142c065800500a63cac325800301a613e48a380b8809703ec4b08100808f04b406b80e50a0200a2021c00301790076002804300a20074044804709f600e2023c051003a022494e807512ee015a00ec01d1dbe042a00ec01d09fe00e200ed29d0039010e002804300f60c1c085804b00b60224023808b00ce494c04e808f24d6016202dc04b253a01d4002830700af140c085404b860e032c02180050006019a021c00500a60164183810b0bc60d54033401d8a0a01d2002c0050086007400285e5060e41b401484f7242e0102021c01d272a208c74f926720da010c2f292170079010e282926b0a0e010c56e81cd0169010e9ca850710561f9c2f285c906e6186c7a584ff0492044c5ca81cd16e101060ac8a0c803b001418386510ca6010427b8043003a28a4521838f1339007600e80388087014c3298651060e290c4ce804b24d62872020c65120da01d2002d06d000a010c8368307000a00a49ca88231d3e499c02d805700820dcc02e926b016901761838057019641b4002802905ca3954001803c80834e544118e9f24ce17247998f4b0cd607ec02081651515016e02b906d060e001401485e30b92010c590939509fa20ac4118b150fce3a7c9338a7724d62b041b9838300ba3d2c5914057a0da0c1c00280290bc6172421f8043272a20ac41187e71d3e499c53b926b07062b041b9861b1e9609247b58b228087194403a40418b9248e47a58a9a800b010421f800500ae0104021800302b1015e183800500b6208c769804103a2172472a804316262b2c328845f09ba056403f8fc900c229fc0f381f10956015c305405b8b920814589400580b60104002814b087e1724035820509ba11c4415834f028e2702002c05b00820744002929f07064aac281806280d72af41c789d080c7274c1c78abe800b016c02081d1060e01ac002801d24e619440a1806280d7016c02081d1060e00ac0618019033a01b4789806a80db178c2e4806324ce19b41ba8fa10ca602a44cd4063807a0e3c531405b808207440ae8e5520d64b8402d800300da266a02dcf2b0c96190431c815d06fa4cbc02081d125c2059c8358e550bc6147c999805b01c2127c1e781c9020e16ac90b80a50079016e28188b513a501062e4806309b61b244118e9f060e0004065805b02ba0d948358f2b000600f493389df09ea3c9c2b4804113ed016e031805b060e41b427c8b17060e032c4e78297001e0004003803e80c7016c18380010196018c72a865f15fe00e44e385e30a0619448a08adf0ad6001c82f4063860e032c001806302ba41ac4d08a0d00db1f8401e4063860e01b202dc06300b501b6065802a80c7018c18380cb0b9201b426d84f90d9220a403789ed0ca2117c038803d012a2d8a038c6b126ce0aac82080cc80df172418380cb00c601b426d86c910463b4c41587e70eee13e4836824d1f9222140f38071151219440128165156e4f3c897856b218a01ba038c30701960014038406d800a00e4328806d141a4b3c5558071812a0cb2036c5c909ba19442818bd3071e0dcc7a5803d13e23d6c5034063860e018c599838f13ad018e18384f90b92136c36488231da6016c4ef824d1e8629fc836833b011a217202dc3070196054202bc0f517b1014e0029070809b034c14b90eb1db23b0c007404582be0a24571404182ca086a01fc137024e1aaa000c0cb000100ee96e83288037006c000400b800a00aa001c02b24d60a5c0078091201600ac1be816706be057493286390122000c01d800b023e) (ReplayFast.packedGroup 5 0xea406c801b02ba0d9433280350106050200dc001000e013c0014019800200440018019000e055a00cc01100321fbc00d4019803600044118ed3009a3f240098018805f003c0058003158e00a427b802e806f13dc001402f8022005c02280430ca24b3c017402d808200b47e4804a800b003c002401d800202ca00aca490796194c23984ff10b62a6c0fd8b22802341b4000812b000600dc27b80810071003601f802100390016000801500a2001408e8115002219e403b807d202e0032028d06d00a100a61838028804b0c1c0124055860e0152004c30700110086183802080a70c1c2ea4051860e2172027c307162d01361838a8880970c1c5744049860e2c7a023c307148901161838a7e80870c1c5654041860e2a5201fc307165100e618380d6806f0c1c0674033860e28e2018c307146100be18389de805b0c1c4fb402b860e2c0a011c307170900761838b3680370c1c4f64019860e2b6a00bc30716250056183801b20da2172008c0b1010e00b2002c0150c6205247e94003860e000400182c70022005c0778005022e141404080e6802f0c1c00880030002004c1e280390ca2006457f8a6b138e0dd42e880371e96005a00cc0390ca2004400183c5003211cc01e802309ae137497e8a9680330c1c01c86510022000c1e28aab00820dc4155831709ae137497e802880230c1c0018039000200740088383020600ac86a8201005e00c400c8bb7008201148418559166500c600e80010022040c015802f0a0600c45038b95030e01145964031803a00040088103005600bc281835b0a0e27e402289d6805f0c1c5bf8b7906b627c2008c307007200743288001002600445bf8adf08e62a32008c3070002004c0088039003a1944000802f08e6140c0038a96803b0c1c07480ef0a0e003c0734003860e00e400080130006007407780eb015e03ec07486590a0e19ac22e881b01ce1e240188045027100c618380ef00020404025820101aa03c429592bb0131007618380030002004c008801d00721944001802f08e62a3420b8a1e805f0004017401d80060004081802b003a00be0038018803b0dcc30f801d0cd20d6c7a4804f134100ae18380010026004657f8adf0a062bac003c15f00d1000e18380010026000c0818095039e004400381df15fd00461838a57148e141451b4007860e00e40008003020602540e780070ca204741c182a9005e00ac5998b9b002204fc32e87d503ea052c08c80c6805f0aa41b9923f0cd22e542828b2c800f0c1c07780e70a0a045a001c001002600bc01880eb020203ec0978033098a057c75980030bd6001a019c3070072196433680010026)) (q (ReplayFast.packedGroup 4 0x13e400380dd149219a42f3919f00e9004600080050006002427c8373000e218c32284ff106a3d2400880dd0029004600084f914ee040c5914009800600340078008801b2b1c003400b800a13e40014007a0da0014001810d0002002c83680050006055c27c80751016208c74f800d000e3d2456e8b7117a6040c545400da0da0014001837300a9001e27e8002800b00040038019002e0014014800f0002004401b8003212a20a43e0865109be012483c938501ea0ea406c838317ba0032002c0010042006c01480050032005c008800309be194484a88290f82007422f8023006e1e0c33d811d24d6009406c813f0752079c8ab8483095600ec197914d001e010a012c095001900860028019002e004400184df0ca2425441487c100360074014845f004600dc01040238cbe0cec890838709564ad482e4021812a00ca00dc00500323b2c0af80c8802f000c836802909ee003c00b4019805e000c00c906d004900660008019005e006c00980010022000c84a88290f061f04411865109be1ac40298021061a11749c2803107a20ea406c802a804300040088003008e012c84d83710c464b3c80c81e7004e04fc0108022803700440018019212a208c769802f0036002c016401b800200140088003212a20a43e0865109be0c3483c938501ea) (q (ReplayFast.packedGroup 2 0x40018007001e055c00580dd001a001400889c514d21fbc79180fe80232f4c54d835b0079002e0038009003e003400780050006055c00584ff0145003e0078009000e19e40e98010801b001c1e28009801e0034004801182620012004c007158e0024002800309f2004400a84ff1469005600080050006) (ReplayFast.packedGroup 0 0x10256000400980070012007c001800509f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31847 : (runProg 6 (evenMask 217) (s31847,get4 s31847 0) p31847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z5170 u86 86),Z917,Z917⟩,⟨(R u53 Z1883 53),(R Z6062 u30 30),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2859,(R Z7467 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z175,Z4278,Z175,Z175⟩,⟨(R u87 Z1175 87),(R Z5465 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2156,Z6370,Z2156,Z2156⟩,⟨(R u121 Z3038 121),(R Z7802 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4549,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1362,Z5575,Z1362,Z1362⟩,⟨(R u47 Z2412 47),Z6674,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3323⟩,⟨⟨(R u78 Z687 78),Z4704,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u79 Z1595 79),Z5802,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2699,(R Z7067 u64 64),Z2699,Z2699⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z5321,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6142,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u57 Z2918 57),(R Z7538 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4326,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u87 Z1218 87),Z5487,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2237 u111 111),(R Z6446 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u124 Z3098 124)⟩,⟨⟨Z546,(R Z4582 u106 106),Z546,Z546⟩,⟨Z1387,Z5725,Z1387,Z1387⟩,⟨(R u104 Z2498 104),Z6752,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3380⟩,⟨⟨(R u78 Z703 78),(R Z5081 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1694 65),Z5827,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),Z7124,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4128 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5380 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6218,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u121 Z2938 121),Z7669,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4368,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2287 124),Z6502,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3158⟩,⟨⟨(R u68 Z587 68),Z4624,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1435 124),Z5752,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2582,(R Z6855 u64 64),Z2582,Z2582⟩,Z3427⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z5104 u86 86),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1787,Z5859,Z1787,Z1787⟩,⟨(R u117 Z2750 117),(R Z7201 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4172 u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1098 u30 30),Z5417,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),Z6302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),(R Z7729 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4418,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1328,Z5553,Z1328,Z1328⟩,⟨(R (R Z2372 u14 14) u38 38),Z6574,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,Z3246⟩,⟨⟨(R u78 Z631 78),Z4658,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1498,(R Z5773 u106 106),Z1498,Z1498⟩,⟨Z2660,(R Z6970 u64 64),Z2660,Z2660⟩,Z3491⟩,⟨⟨(R u65 Z851 65),(R (R Z5148 u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z5990 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2807 53),(R Z7410 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u23 23),(R Z5174 u86 86),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6086,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7485 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z192 1),Z4290,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1179 87),(R Z5472 u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨(R u124 Z3084 124),(R Z7829 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z493,(R Z4554 u106 106),Z493,Z493⟩,⟨Z1367,Z5586,Z1367,Z1367⟩,⟨(R u47 (R Z2423 u15 15) 47),Z6694,(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,Z3339⟩,⟨⟨(R u78 Z691 78),Z4714,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5809,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2704,(R Z7081 u64 64),Z2704,Z2704⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z5330 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1968 102),(R Z6166 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2926 57),(R Z7563 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4338,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1242 57),Z5492,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u111 111),Z6458,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u4 Z555 4),(R Z4588 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1391,Z5731,Z1391,Z1391⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6781,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3386⟩,⟨⟨(R u79 Z734 79),(R Z5087 u86 86),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1712,Z5833,Z1712,Z1712⟩,⟨(R u53 Z2736 53),(R Z7132 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4136 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z5392,Z1023,Z1023⟩,⟨(R u104 Z2065 104),Z6234,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u121 Z2943 121),(R Z7681 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4384 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,Z5538,Z1302,Z1302⟩,⟨(R u47 Z2310 47),Z6526,(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z595,Z4632,Z595,Z595⟩,⟨Z1461,(R Z5759 u106 106),Z1461,Z1461⟩,⟨Z2608,(R Z6883 u64 64),Z2608,Z2608⟩,Z3443⟩,⟨⟨(R u32 Z778 32),(R Z5109 u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1793,Z5871,Z1793,Z1793⟩,⟨(R u53 Z2755 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4185 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1156 87),Z5423,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u121 Z2126 121),Z6318,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R (R Z7747 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4518,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z5558,Z1336,Z1336⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6600 u64 64),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u79 Z638 79),Z4670,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u78 Z1536 78),(R Z5782 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2665,(R Z6991 u64 64),Z2665,Z2665⟩,Z3501⟩,⟨⟨Z873,(R (R Z5153 u86 86) u106 106),Z873,Z873⟩,⟨(R u4 Z1834 4),Z6010,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z7429,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,(R Z5179 u86 86),Z952,Z952⟩,⟨(R u117 Z1909 117),Z6102,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u104 Z2902 104),Z7504,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z208 65),Z4296,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1193 32),Z5477,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u47 Z2207 47),Z6406,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z518 u15 15),(R Z4562 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1372,(R Z5715 u106 106),Z1372,Z1372⟩,⟨(R u47 Z2461 47),(R Z6712 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3353⟩,⟨⟨(R u78 Z695 78),Z4719,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1623 32),Z5816,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2710 124),Z7091,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z5339,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2004 104),Z6178,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u121 Z2930 121),(R Z7617 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u87 Z317 87),Z4350,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1254 57),Z5497,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,Z6478,Z2264,Z2264⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z563 4),Z4596,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1395 32),Z5736,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6821,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3413⟩,⟨⟨(R u79 Z742 79),(R Z5093 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),Z5842,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2741 117),(R Z7151 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4156 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),Z5398,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6254 u30 30),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z2952 57),Z7701,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4396,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1314 u30 30),(R Z5544 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2345 u111 111),(R Z6538 u30 30),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3205⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4644,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1471 u30 30),(R Z5763 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2613,Z6905,Z2613,Z2613⟩,Z3469⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5138 u86 86) u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1803,Z5958,Z1803,Z1803⟩,⟨(R u53 Z2762 53),(R Z7292 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4254,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1161 87),Z5429,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2141,Z6342,Z2141,Z2141⟩,⟨(R u57 Z3014 57),(R (R Z7765 u30 30) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4526,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,Z5562,Z1340,Z1340⟩,⟨(R u78 Z2390 78),Z6622,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 Z679 78),Z4676,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1554 32),Z5791,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2678,(R Z7015 u64 64),Z2678,Z2678⟩,Z3527⟩,⟨⟨Z888,(R Z5158 u86 86),Z888,Z888⟩,⟨(R u68 Z1853 68),Z6030,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2835 117),Z7442,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z961 87),(R Z5189 u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1917 117),Z6122,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2907,(R Z7512 u30 30),Z2907,Z2907⟩⟩,⟨⟨Z225,Z4310,Z225,Z225⟩,⟨(R u32 Z1200 32),Z5482,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2225,Z6422,Z2225,Z2225⟩,(R u124 Z3094 124)⟩,⟨⟨(R u79 Z532 79),(R Z4568 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1378,Z5719,Z1378,Z1378⟩,⟨Z2492,Z6733,Z2492,Z2492⟩,Z3372⟩,⟨⟨(R u78 Z699 78),Z4732,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5821,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2723 53),Z7114,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z5372,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 Z2013 104),(R Z6194 u30 30),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2934 121),(R Z7659 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,Z4362,Z334,Z334⟩,⟨(R u121 Z1271 121),Z5505,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2274 124),(R Z6491 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z577 68),Z4614,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1423,Z5743,Z1423,Z1423⟩,⟨Z2575,Z6830,Z2575,Z2575⟩,Z3420⟩,⟨⟨(R u79 Z752 79),(R Z5097 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1750 102),Z5848,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2745 117),(R Z7187 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4164 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z5406,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2081 104),Z6286,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2956 57),Z7710,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4408,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R Z5549 u106 106),Z1320,Z1320⟩,⟨Z2349,(R Z6562 u30 30),Z2349,Z2349⟩,Z3209⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4648,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1487,(R Z5768 u106 106),Z1487,Z1487⟩,⟨Z2639,Z6934,Z2639,Z2639⟩,Z3477⟩,⟨⟨Z833,(R Z5142 u86 86),Z833,Z833⟩,⟨Z1814,Z5974,Z1814,Z1814⟩,⟨(R u117 Z2784 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4270,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1167 87),Z5457,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2149,Z6354,Z2149,Z2149⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7787,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z456,Z4536,Z456,Z456⟩,⟨Z1348,Z5567,Z1348,Z1348⟩,⟨(R u47 Z2404 47),Z6638,(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u78 Z683 78),Z4691,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u87 Z1590 87),Z5797,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2692 u60 60),(R Z7036 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3534⟩,⟨⟨(R Z913 u86 86),(R Z5165 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1860 68),Z6046,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7457,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z938 u23 23),(R Z5171 u86 86),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1885 53),Z6070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7470,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4282,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1176 87),(R Z5466 u106 106),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2157,Z6374,Z2157,Z2157⟩,⟨(R u121 Z3039 121),(R Z7817 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4550,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1363,Z5576,Z1363,Z1363⟩,⟨(R u47 Z2413 47),Z6682,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3327⟩,⟨⟨(R u78 Z688 78),Z4706,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5805,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u124 Z2700 124),Z7070,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z5322,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6150,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u57 Z2920 57),Z7541,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4328,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5488,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2238 u111 111),(R Z6448 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u4 Z548 4),(R Z4584 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1388,Z5727,Z1388,Z1388⟩,⟨Z2499,(R Z6763 u64 64),Z2499,Z2499⟩,Z3382⟩,⟨⟨(R u78 Z704 78),(R Z5082 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1698 65),Z5828,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),Z7126,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4130 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5381 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6226,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u121 Z2939 121),Z7671,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4378,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),Z5535,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u106 106),Z6506,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u68 Z589 68),Z4626,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1436 124),(R Z5753 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2585,Z6859,Z2585,Z2585⟩,Z3428⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5105 u86 86) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1788,Z5862,Z1788,Z1788⟩,⟨(R u117 Z2751 117),Z7234,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4174 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),Z5420,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2121 121),Z6306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2979 121),(R (R Z7740 u30 30) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4419,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,Z5554,Z1330,Z1330⟩,⟨(R u102 Z2376 102),Z6582,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z633 78),Z4660,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,(R Z5774 u106 106),Z1499,Z1499⟩,⟨Z2661,Z6978,Z2661,Z2661⟩,Z3495⟩,⟨⟨(R u65 Z854 65),(R (R Z5149 u86 86) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z5994,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),Z7423,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z944 87),(R Z5176 u86 86),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6094,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7488 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4291,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1180 87),Z5473,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u47 Z2194 47),(R Z6398 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 Z3085 124),(R Z7832 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4556 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1368,(R Z5709 u106 106),Z1368,Z1368⟩,⟨Z2454,(R Z6698 u64 64),Z2454,Z2454⟩,Z3341⟩,⟨⟨(R u78 Z692 78),Z4716,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1611 32),Z5810,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2706 124),Z7083,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z5332,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1975 102),(R Z6168 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u57 Z2927 57),(R Z7577 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4340,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),Z5493,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6462,Z2242,Z2242⟩,(R u124 Z3103 124)⟩,⟨⟨(R u4 Z557 4),Z4590,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1392,Z5732,Z1392,Z1392⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6789,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3388⟩,⟨⟨(R u79 Z736 79),(R Z5088 u86 86),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1720,Z5834,Z1720,Z1720⟩,⟨(R u117 Z2737 117),(R Z7133 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4146 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),Z5393,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6238,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z2944 121),(R Z7684 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4388,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R Z1310 u30 30),Z5541,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2320,(R Z6530 u64 64),Z2320,Z2320⟩,(R Z3183 u30 30)⟩,⟨⟨Z599,Z4634,Z599,Z599⟩,⟨Z1464,(R Z5760 u106 106),Z1464,Z1464⟩,⟨Z2609,Z6889,Z2609,Z2609⟩,Z3445⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5111 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1796,(R Z5915 u30 30),Z1796,Z1796⟩,⟨(R u53 Z2757 53),Z7261,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4186 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1157 87),Z5424,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u121 Z2128 121),Z6322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R (R Z7753 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4520,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z5559,Z1337,Z1337⟩,⟨(R u78 Z2384 78),Z6602,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u79 Z639 79),Z4671,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u78 Z1545 78),(R Z5785 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2666,(R (R Z7000 u30 30) u64 64),Z2666,Z2666⟩,Z3503⟩,⟨⟨Z882,(R (R Z5155 u86 86) u106 106),Z882,Z882⟩,⟨(R u4 Z1838 4),Z6022,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),Z7430,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z954 87),(R Z5181 u86 86),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1911 117),Z6110,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2903,Z7507,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z212 65),Z4298,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1195,Z5479,Z1195,Z1195⟩,⟨Z2217,(R Z6410 u30 30),Z2217,Z2217⟩,(R u124 Z3091 124)⟩,⟨⟨(R u79 Z525 79),(R Z4564 u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1373,(R Z5716 u106 106),Z1373,Z1373⟩,⟨Z2467,Z6716,Z2467,Z2467⟩,Z3355⟩,⟨⟨(R u78 Z696 78),Z4720,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5817,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2715,(R Z7094 u64 64),Z2715,Z2715⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z5364,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z2007 104),Z6182,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u121 Z2931 121),(R Z7629 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4352,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1265 121),Z5498,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2266 u60 60),Z6486,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z564 4),Z4598,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),Z5737,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6822,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3415⟩,⟨⟨(R u79 Z743 79),(R Z5094 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,Z5843,Z1736,Z1736⟩,⟨(R u117 Z2742 117),Z7156,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4158 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5399,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6262,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z2953 57),(R Z7704 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4398,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1315,(R Z5545 u106 106),Z1315,Z1315⟩,⟨Z2346,(R Z6542 u30 30),Z2346,Z2346⟩,Z3206⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4645,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1472 u30 30),(R Z5764 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2622,(R Z6916 u64 64),Z2622,Z2622⟩,Z3470⟩,⟨⟨(R u78 Z797 78),(R Z5139 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1805,Z5962,Z1805,Z1805⟩,⟨(R u117 Z2780 117),Z7295,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4256,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1163 87),Z5430,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2143,(R Z6346 u64 64),Z2143,Z2143⟩,⟨(R u57 Z3015 57),(R (R Z7768 u30 30) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨Z1341,Z5564,Z1341,Z1341⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6626 u64 64),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z680 78),Z4678,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1557 32),Z5792,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2679,(R Z7021 u64 64),Z2679,Z2679⟩,Z3528⟩,⟨⟨Z899,(R Z5159 u86 86),Z899,Z899⟩,⟨(R u68 Z1854 68),Z6034,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7443 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R Z5192 u86 86),Z967,Z967⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6126,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u57 Z2914 57),Z7514,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,Z4312,Z228,Z228⟩,⟨(R u32 Z1202 32),Z5483,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2230,Z6430,Z2230,Z2230⟩,(R u124 Z3095 124)⟩,⟨⟨Z535,(R Z4570 u106 106),Z535,Z535⟩,⟨Z1381,Z5721,Z1381,Z1381⟩,⟨(R u104 Z2494 104),Z6736,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3373⟩,⟨⟨(R u78 Z700 78),(R Z5077 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1659,Z5822,Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z7117 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5374 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2029 u111 111),Z6202,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2935 121),Z7660,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4364,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),Z5508,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2276 124),(R Z6492 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z580 68),Z4616,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1424 124),Z5746,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2576,(R Z6838 u64 64),Z2576,Z2576⟩,Z3422⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z5098 u86 86),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1762 u106 106),Z5849,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2747 117),Z7190,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4166 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z5407,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,(R Z6290 u64 64),Z2083,Z2083⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7714,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z5550 u106 106),Z1322,Z1322⟩,⟨Z2351,(R (R Z6566 u30 30) u64 64),Z2351,Z2351⟩,Z3211⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4650,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1495,(R Z5769 u106 106),Z1495,Z1495⟩,⟨Z2649,Z6942,Z2649,Z2649⟩,Z3481⟩,⟨⟨(R u65 Z840 65),(R Z5144 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5978,Z1815,Z1815⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7382 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4274 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1169 87),Z5458,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2150,Z6358,Z2150,Z2150⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7793 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4538,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1349,Z5568,Z1349,Z1349⟩,⟨(R u47 Z2406 47),Z6646,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3317⟩,⟨⟨(R u78 Z684 78),Z4692,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u79 Z1591 79),Z5798,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u124 Z2694 124),Z7038,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3547⟩,⟨⟨Z914,(R Z5166 u86 86),Z914,Z914⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6050,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2846 117),(R Z7460 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u23 23),(R Z5172 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1887 53),Z6074,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2881 u64 64),Z7472,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4286,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1177 87),(R Z5467 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2159,Z6382,Z2159,Z2159⟩,⟨(R u121 Z3040 121),Z7823,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4551,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1364,Z5580,Z1364,Z1364⟩,⟨(R u47 Z2415 47),(R Z6686 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3331⟩,⟨⟨(R u78 Z689 78),Z4707,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1597 87),Z5806,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u124 Z2701 124),Z7071,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z5325,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6154,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u57 Z2921 57),(R Z7551 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4330 u106 106),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1235,Z5489,Z1235,Z1235⟩,⟨Z2239,Z6450,Z2239,Z2239⟩,(R u124 Z3100 124)⟩,⟨⟨(R u4 Z551 4),(R Z4586 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1389,Z5728,Z1389,Z1389⟩,⟨(R u104 Z2500 104),Z6767,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3384⟩,⟨⟨(R u79 Z732 79),(R Z5084 u86 86),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1700 65),Z5830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),(R Z7127 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4132 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z5389,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2061 104),(R Z6230 u64 64),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2940 121),(R Z7672 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4380,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1282,Z5536,Z1282,Z1282⟩,⟨Z2295,Z6514,Z2295,Z2295⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u68 Z590 68),Z4628,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1441 u96 96),(R Z5754 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2602,(R Z6868 u64 64),Z2602,Z2602⟩,Z3430⟩,⟨⟨Z758,(R Z5107 u86 86),Z758,Z758⟩,⟨Z1789,Z5865,Z1789,Z1789⟩,⟨(R u117 Z2752 117),(R Z7237 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4182 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R Z5421 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2123 121),(R Z6310 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R Z7743 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z5555,Z1331,Z1331⟩,⟨(R u78 Z2378 78),Z6594,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3259⟩,⟨⟨(R u78 Z635 78),Z4666,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1532 78),(R Z5778 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2662,(R Z6981 u64 64),Z2662,Z2662⟩,Z3498⟩,⟨⟨Z859,(R (R Z5150 u86 86) u106 106),Z859,Z859⟩,⟨(R u4 Z1828 4),Z5998,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z7426,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z948 87),(R Z5177 u86 86),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6098 u64 64),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u104 Z2895 104),(R Z7500 u64 64),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u65 Z206 65),Z4292,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1181 87),Z5474,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u47 Z2196 47),(R Z6400 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 Z3086 124),(R Z7845 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4558 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1369,(R Z5710 u106 106),Z1369,Z1369⟩,⟨(R u47 Z2455 47),(R Z6700 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3351⟩,⟨⟨(R u78 Z693 78),Z4717,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1612 32),Z5812,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2707 124),Z7084,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),Z5333,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,Z6170,Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R Z7587 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4344,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1250 57),Z5494,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2243,Z6466,Z2243,Z2243⟩,(R u124 Z3104 124)⟩,⟨⟨(R u4 Z560 4),Z4592,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1393,Z5733,Z1393,Z1393⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6792 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3390⟩,⟨⟨(R u79 Z737 79),(R Z5091 u86 86),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1726,Z5837,Z1726,Z1726⟩,⟨(R u117 Z2738 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4150 u86 86) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z5396,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6246,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z2945 121),(R Z7687 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4390,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),(R Z5542 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2342 u111 111),(R Z6532 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3199⟩,⟨⟨Z618,Z4636,Z618,Z618⟩,⟨(R Z1469 u30 30),(R Z5761 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2610,(R Z6900 u64 64),Z2610,Z2610⟩,Z3446⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5113 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1799,Z5935,Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R Z7277 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4187 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1158 87),Z5425,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2131 u106 106),Z6330,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3012 57),(R Z7759 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4522,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z5560,Z1338,Z1338⟩,⟨(R u102 Z2388 102),Z6610,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u79 Z640 79),Z4672,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5788 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2667,Z7005,Z2667,Z2667⟩,Z3505⟩,⟨⟨Z885,(R (R Z5156 u86 86) u106 106),Z885,Z885⟩,⟨(R u68 Z1848 68),(R Z6026 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2833 117),Z7432,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z956 87),(R Z5182 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1913 117),Z6114,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u104 Z2904 104),Z7508,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u65 Z218 65),Z4306,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1196 32),Z5480,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2219,Z6414,Z2219,Z2219⟩,(R u124 Z3092 124)⟩,⟨⟨(R u79 Z526 79),(R Z4566 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1375,Z5717,Z1375,Z1375⟩,⟨(R (R Z2480 u40 40) u64 64),Z6719,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3357⟩,⟨⟨(R u78 Z697 78),Z4729,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5818,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),Z7107,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z5365,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 Z2009 104),Z6186,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u121 Z2932 121),(R Z7642 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z322 79),Z4354,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1268 121),Z5499,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2267 u60 60),(R Z6489 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z566 4),Z4604,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1418 u60 60),Z5741,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6825,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3417⟩,⟨⟨(R u79 Z745 79),(R Z5095 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1738 u38 38),Z5845,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u117 Z2743 117),(R Z7157 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4160 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5401,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u104 Z2073 104),Z6274,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2954 57),Z7707,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4402,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1316,(R Z5546 u106 106),Z1316,Z1316⟩,⟨(R Z2347 u111 111),(R Z6550 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3207⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4646,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1476,(R Z5766 u106 106),Z1476,Z1476⟩,⟨Z2623,Z6928,Z2623,Z2623⟩,Z3471⟩,⟨⟨(R u78 Z799 78),(R Z5140 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1808,Z5966,Z1808,Z1808⟩,⟨(R u117 Z2781 117),(R Z7306 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4258,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1164 87),Z5455,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2145,(R Z6348 u64 64),Z2145,Z2145⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7775 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z440,Z4530,Z440,Z440⟩,⟨Z1346,Z5565,Z1346,Z1346⟩,⟨(R u47 Z2402 47),(R Z6628 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z681 78),Z4686,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1560 32),Z5794,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2690 u60 60),(R Z7030 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3530⟩,⟨⟨Z905,(R Z5163 u86 86),Z905,Z905⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6038,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2843 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5317 u106 106),Z970,Z970⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6130 u30 30),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u57 Z2916 57),(R Z7521 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4314,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1205 u23 23),Z5484,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2235,Z6434,Z2235,Z2235⟩,(R u124 Z3096 124)⟩,⟨⟨(R u79 Z538 79),(R Z4574 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1384,Z5723,Z1384,Z1384⟩,⟨(R u104 Z2495 104),Z6740,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3375⟩,⟨⟨(R u78 Z701 78),(R (R Z5078 u86 86) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1663 1),Z5823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z7120,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3935 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5375 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6206,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u121 Z2936 121),Z7665,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4366,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R Z5532 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2278 124),(R Z6494 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z581 68),Z4618,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1429 124),Z5748,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2580,(R (R Z6847 u30 30) u64 64),Z2580,Z2580⟩,Z3424⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z5100 u86 86),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7191,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4168 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,Z5411,Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6294,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7723,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u1 Z395 1),Z4416,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1325,Z5551,Z1325,Z1325⟩,⟨Z2354,(R (R Z6568 u30 30) u64 64),Z2354,Z2354⟩,(R u47 Z3228 47)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4652,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1496,(R Z5770 u106 106),Z1496,Z1496⟩,⟨Z2658,(R Z6945 u64 64),Z2658,Z2658⟩,Z3488⟩,⟨⟨(R u65 Z843 65),(R Z5146 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5982,Z1816,Z1816⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7397 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4275 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),Z5460,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2151,(R Z6362 u30 30),Z2151,Z2151⟩,⟨(R u121 Z3036 121),(R Z7796 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4546,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,Z5570,Z1358,Z1358⟩,⟨(R u47 Z2407 47),(R Z6650 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3319⟩,⟨⟨(R u78 Z685 78),Z4696,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5800,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2696,Z7042,Z2696,Z2696⟩,Z3550⟩,⟨⟨(R Z915 u86 86),(R Z5167 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6054,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7461,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R Z5173 u86 86),Z941,Z941⟩,⟨(R u53 Z1891 53),Z6082,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7473 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4288,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1178 87),(R Z5471 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2161,Z6386,Z2161,Z2161⟩,⟨(R u121 Z3041 121),Z7828,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4552,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1366,Z5583,Z1366,Z1366⟩,⟨(R u47 Z2418 47),(R Z6688 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3337⟩,⟨⟨(R u78 Z690 78),Z4708,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u79 Z1598 79),Z5807,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u124 Z2703 124),Z7078,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z5326,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6162,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u57 Z2922 57),Z7557,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,Z4334,Z281,Z281⟩,⟨(R u57 Z1239 57),Z5490,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u111 111),(R Z6454 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u4 Z554 4),(R Z4587 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1390,Z5730,Z1390,Z1390⟩,⟨(R Z2503 u111 111),(R Z6778 u64 64),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3385⟩,⟨⟨(R u79 Z733 79),(R Z5086 u86 86),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1706,Z5831,Z1706,Z1706⟩,⟨(R u53 Z2735 53),(R Z7129 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,Z5390,Z1018,Z1018⟩,⟨(R u104 Z2064 104),(R Z6232 u64 64),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2942 121),Z7678,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4382 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z5537,Z1288,Z1288⟩,⟨(R u47 Z2299 47),Z6518,(R u47 Z2299 47),(R u47 Z2299 47)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u68 Z592 68),Z4630,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z5755 u106 106),Z1447,Z1447⟩,⟨Z2607,(R Z6880 u64 64),Z2607,Z2607⟩,Z3441⟩,⟨⟨(R u32 Z777 32),(R Z5108 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1790,Z5868,Z1790,Z1790⟩,⟨(R u53 Z2754 53),Z7244,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4184 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1102 u30 30),Z5422,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2125 121),Z6314,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,(R Z7744 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z421 65),(R Z4514 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,Z5557,Z1335,Z1335⟩,⟨(R u102 Z2382 102),(R Z6597 u64 64),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u79 Z637 79),Z4668,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1533,(R Z5781 u106 106),Z1533,Z1533⟩,⟨Z2663,Z6988,Z2663,Z2663⟩,Z3500⟩,⟨⟨Z864,(R (R Z5151 u86 86) u106 106),Z864,Z864⟩,⟨(R u4 Z1833 4),Z6002,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z7427,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z950 87),(R Z5178 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6100 u64 64),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u104 Z2901 104),(R Z7502 u30 30),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u65 Z207 65),Z4294,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,Z5475,Z1182,Z1182⟩,⟨Z2198,Z6402,Z2198,Z2198⟩,⟨(R u124 Z3088 124),(R Z7851 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z517,(R Z4560 u106 106),Z517,Z517⟩,⟨Z1370,(R Z5713 u106 106),Z1370,Z1370⟩,⟨(R u47 Z2458 47),(R Z6710 u64 64),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3352⟩,⟨⟨(R u78 Z694 78),Z4718,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1614 32),Z5813,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2709 124),Z7090,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3583⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u4 Z989 4),Z5334,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1995 47),Z6174,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2929 57),(R (R Z7596 u30 30) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4346,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u57 Z1253 57),Z5495,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2255,Z6474,Z2255,Z2255⟩,Z3105⟩,⟨⟨(R u4 Z561 4),Z4594,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,Z5734,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6817 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3412⟩,⟨⟨(R u79 Z739 79),(R (R Z5092 u86 86) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1734 u38 38),Z5839,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2740 117),Z7141,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4154 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z5397,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6250,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u57 Z2951 57),(R (R Z7696 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4392,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1313 u30 30),(R Z5543 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2344 u111 111),(R Z6534 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3200⟩,⟨⟨Z619,Z4642,Z619,Z619⟩,⟨(R Z1470 u30 30),(R Z5762 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2611,Z6902,Z2611,Z2611⟩,Z3447⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5114 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1802,Z5954,Z1802,Z1802⟩,⟨(R u53 Z2760 53),(R Z7289 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4188 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1160 87),Z5427,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2138,Z6334,Z2138,Z2138⟩,⟨(R u57 Z3013 57),(R (R Z7762 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4524,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z5561,Z1339,Z1339⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6614,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u79 Z641 79),Z4674,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1553,Z5789,Z1553,Z1553⟩,⟨Z2670,(R Z7008 u64 64),Z2670,Z2670⟩,Z3506⟩,⟨⟨Z887,(R Z5157 u86 86),Z887,Z887⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6028 u64 64),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2834 117),(R Z7433 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5186 u86 86),Z958,Z958⟩,⟨(R u117 Z1914 117),Z6118,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u104 Z2905 104),(R Z7511 u64 64),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u65 Z219 65),Z4308,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1197 32),Z5481,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,(R u124 Z3093 124)⟩,⟨⟨(R u79 Z531 79),(R Z4567 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1377,Z5718,Z1377,Z1377⟩,⟨(R u104 Z2491 104),(R Z6730 u64 64),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3359⟩,⟨⟨(R u78 Z698 78),Z4730,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5819,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2722 53),Z7111,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z5366,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z2010 104),Z6190,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2933 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4356,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1270 121),Z5502,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u60 60),(R Z6490 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z574 68),Z4606,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1422,Z5742,Z1422,Z1422⟩,⟨Z2560,(R Z6828 u64 64),Z2560,Z2560⟩,Z3418⟩,⟨⟨(R u79 Z748 79),(R Z5096 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1744 102),Z5846,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2744 117),(R Z7172 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4162 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5402,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u104 Z2076 104),Z6278,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2955 57),Z7708,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,Z4404,Z387,Z387⟩,⟨Z1317,(R Z5547 u106 106),Z1317,Z1317⟩,⟨Z2348,(R Z6554 u30 30),Z2348,Z2348⟩,Z3208⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4647,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1479,(R Z5767 u106 106),Z1479,Z1479⟩,⟨Z2632,(R Z6931 u64 64),Z2632,Z2632⟩,Z3472⟩,⟨⟨(R u1 Z814 1),(R Z5141 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5970,Z1813,Z1813⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7342 u64 64),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4260,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1165 87),Z5456,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2147,Z6350,Z2147,Z2147⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7778,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z450,Z4534,Z450,Z450⟩,⟨Z1347,Z5566,Z1347,Z1347⟩,⟨(R u47 Z2403 47),Z6634,(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 Z682 78),Z4690,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1566,Z5795,Z1566,Z1566⟩,⟨(R Z2691 u60 60),(R Z7033 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3531⟩,⟨⟨(R Z911 u86 86),(R Z5164 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1859 68),Z6042,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2844 117),Z7456,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z5320,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6138,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u57 Z2917 57),(R (R Z7530 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4316,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1215 87),Z5486,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2236 u111 111),Z6442,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u124 Z3097 124)⟩,⟨⟨Z543,(R Z4576 u106 106),Z543,Z543⟩,⟨Z1386,Z5724,Z1386,Z1386⟩,⟨(R u104 Z2497 104),(R Z6747 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3376⟩,⟨⟨(R u78 Z702 78),(R Z5080 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1689 65),Z5826,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),Z7123,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4126 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5376 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6214,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u121 Z2937 121),(R Z7666 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4367,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),Z5533,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u124 Z2285 124),Z6498,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z586 68),Z4620,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1430 124),Z5749,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2581,Z6852,Z2581,Z2581⟩,Z3425⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z5101 u86 86),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1782,Z5856,Z1782,Z1782⟩,⟨(R u117 Z2749 117),Z7198,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4170 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1097 u30 30),Z5414,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),Z6298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7728,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4417,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z5552,Z1326,Z1326⟩,⟨Z2360,Z6570,Z2360,Z2360⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4656,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1497,(R Z5772 u106 106),Z1497,Z1497⟩,⟨Z2659,(R Z6958 u64 64),Z2659,Z2659⟩,Z3489⟩,⟨⟨(R u65 Z845 65),(R Z5147 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨Z2806,Z7399,Z2806,Z2806⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4276 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1174 87),Z5463,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2154,Z6366,Z2154,Z2154⟩,⟨(R u121 Z3037 121),Z7801,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z464,Z4548,Z464,Z464⟩,⟨Z1361,Z5571,Z1361,Z1361⟩,⟨(R u47 Z2409 47),(R Z6652 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3321⟩,⟨⟨(R u78 Z686 78),Z4702,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u87 Z1594 87),Z5801,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u124 Z2697 124),(R Z7052 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3563⟩,⟨⟨(R Z916 u86 86),(R Z5168 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1864 68),Z6058,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7466,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31847 ok31847)
