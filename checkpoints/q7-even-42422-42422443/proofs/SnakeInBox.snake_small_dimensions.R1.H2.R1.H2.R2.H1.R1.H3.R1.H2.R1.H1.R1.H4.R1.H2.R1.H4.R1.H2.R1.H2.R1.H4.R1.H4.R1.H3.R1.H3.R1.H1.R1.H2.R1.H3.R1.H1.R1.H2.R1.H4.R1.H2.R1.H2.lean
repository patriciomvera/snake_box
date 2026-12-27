import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s20654 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95663954509870) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 6936696425724523053070) (lf 15637749925) (lf 15637749925)) (lf 14295916739) (lf 3260741)) (node (node (lf 1155085) (lf 98964503003188) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 6936768487716607623190) (lf 3691421747) (lf 3691421747)) (lf 103972048137830297449857048) (lf 3449251)) (node (node (lf 84023517546404981246148614) (lf 981902372551442508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846779546229620890) (lf 990895282852429856) (lf 846779546229620890) (lf 846779546229620890)) (lf 614443) (lf 119855693693018)) (node (node (lf 14966841499) (lf 5682272791614206427148) (lf 14966841499) (lf 14966841499)) (node (lf 5436416071) (lf 999907981678657598) (lf 5436416071) (lf 5436416071)) (lf 3293443) (lf 126452293746716))) (node (node (node (lf 1597603) (lf 8043735274921919152174) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 990910674807488526) (lf 12550758539) (lf 12550758539)) (lf 12544308436063486509076) (lf 3391829)) (node (node (lf 1140973581) (lf 116554675683382) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 6936696432321592819738) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 121510733439131) (lf 5100503047)) (node (node (lf 5972959257) (lf 1035944469373648980) (lf 5972959257) (lf 5972959257)) (node (lf 12685058221) (lf 999902482375606308) (lf 12685058221) (lf 12685058221)) (lf 1657384043480219696) (lf 95661135872028)) (node (node (lf 10625756950164750401552) (lf 7010483400919983849484) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14564335817) (lf 3277077) (lf 837764092583657516))) (node (node (node (lf 1237127) (lf 95665968316462) (lf 1237127) (lf 1237127)) (node (lf 846773498580074636) (lf 999887088138846228) (lf 846773498580074636) (lf 846773498580074636)) (lf 122610110881991) (lf 3440993)) (node (node (lf 14026940557) (lf 8456699958) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 999900282681229338) (lf 34638441930791) (lf 34638441930791)) (lf 843875) (lf 98964502642693)) (node (node (lf 50031738707979) (lf 855760901658624012) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548473) (lf 6936804530807277813808) (lf 1548473) (lf 1548473)) (lf 8121131061) (lf 119852807667740)) (node (node (lf 99517413499043) (lf 999895883695128588) (lf 99517413499043) (lf 99517413499043)) (lf 100344827885064449117683724) (lf 3309861) (lf 963864884029259820))) (node (node (node (lf 1646745) (lf 98962489573428) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 999902481301864468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076798002144061472918) (lf 3408241)) (node (node (lf 1220629) (lf 963872583295090746) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 990882088712699936) (lf 12416622761) (lf 12416622761)) (lf 1108016365787996358) (lf 119855827861580)) (node (node (lf 33537319477261) (lf 122059750137936) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 7674692312553558081592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13872496543863466164280) (lf 126450682920988)) (node (node (lf 2751782949) (lf 990906276626694156) (lf 2751782949) (lf 2751782949)) (lf 14027391120) (lf 3424565) (lf 8486484153190006341676)))) (node (node (node (node (lf 286739) (lf 7822257252446690033710) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 999890386271125518) (lf 3154485291) (lf 3154485291)) (lf 14430134419) (lf 3342663)) (node (node (lf 42334217805837) (lf 981886979388424246) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840787) (lf 990893083158052886) (lf 3959840787) (lf 3959840787)) (lf 119311374647448) (lf 3416479)) (node (node (lf 118207768879251) (lf 119853210615884) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504349) (lf 990900780410650656) (lf 33539064504349) (lf 33539064504349)) (lf 1663147) (lf 119855828156506)) (node (node (lf 855771900466610318) (lf 7969669056758351577100) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973286981) (lf 999917877283455038) (lf 5973286981) (lf 5973286981)) (lf 3178761) (lf 8043564137036567134252))) (node (node (node (lf 303109) (lf 8043744282121173909550) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 5903651739295679725588) (lf 26941055082509) (lf 26941055082509)) (lf 121510599237829) (lf 3227993)) (node (node (lf 2214731789) (lf 117654187327542) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 990879889286758426) (lf 101716973740197) (lf 101716973740197)) (lf 990912328639266970) (lf 9060679708)) (node (node (lf 12416393367) (lf 116556689244244) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 999895885439959078) (lf 69823216705583) (lf 69823216705583)) (lf 974947) (lf 981880382318559260)) (node (node (lf 3422855203) (lf 999887087601975308) (lf 3422855203) (lf 3422855203)) (lf 630859) (lf 3211543) (lf 94564442882092))) (node (node (node (lf 335897) (lf 981883680853508148) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 7010510426915794632724) (lf 26941189316623) (lf 26941189316623)) (lf 119311441649815) (lf 3359079)) (node (node (lf 1543675923) (lf 102261024456762) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 990895282449776666) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1605796) (lf 5100716039)) (node (node (lf 14698111115) (lf 972858890016981012) (lf 14698111115) (lf 14698111115)) (node (lf 1515697) (lf 7305757426680649449520) (lf 1515697) (lf 1515697)) (lf 8121147495) (lf 102259682131996)) (node (node (lf 12148121765) (lf 7969822179145682452492) (lf 12148121765) (lf 12148121765)) (lf 5436399631) (lf 3309867) (lf 94566456328236))) (node (node (node (lf 1812045835) (lf 7896161325630509187124) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 990906277163565076) (lf 3288719405) (lf 3288719405)) (lf 66526426882133) (lf 3506545)) (node (node (lf 83417800140907063963435012) (lf 981886981804605498) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399003) (lf 990883188224344096) (lf 34638710399003) (lf 34638710399003)) (lf 1908841) (lf 8456339463)) (node (node (lf 10805797015) (lf 7010402336126691033100) (lf 10805797015) (lf 10805797015)) (node (lf 14295834821) (lf 999903583229427768) (lf 14295834821) (lf 14295834821)) (lf 1040507) (lf 116554675683356)) (node (node (lf 3288670245) (lf 6051198666989325418510) (lf 3288670245) (lf 3288670245)) (lf 14027391120) (lf 3309881) (lf 94566053838892)))) (node (node (node (node (lf 1138823) (lf 837765196658720814) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 7674674275065304383502) (lf 11745468587) (lf 11745468587)) (lf 48933972369477) (lf 3457357)) (node (node (lf 79174300680324) (lf 116553870311478) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824099) (lf 999902481436082198) (lf 12550824099) (lf 12550824099)) (lf 1794139) (lf 3441023)) (node (node (lf 1677910037) (lf 8053850188) (lf 1677910037) (lf 1677910037)) (node (lf 12685107373) (lf 990910676015448096) (lf 12685107373) (lf 12685107373)) (lf 7315497005) (lf 9060728928)) (node (node (lf 999903581619536014) (lf 6936669403027247153164) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7047159881) (lf 999917877820325958) (lf 7047159881) (lf 7047159881)) (lf 3293449) (lf 810742494550982700))) (node (node (node (lf 1351813) (lf 981880382721572910) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 990876590349172756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 990910679573217476) (lf 3391835)) (node (node (lf 5436088337) (lf 1035947767908483126) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 6936768489915630878746) (lf 101716973625493) (lf 101716973625493)) (lf 14967070935) (lf 94567060127788)) (node (node (lf 14563877013) (lf 1035945570495938646) (lf 14563877013) (lf 14563877013)) (node (lf 1564847) (lf 7674692302657953431590) (lf 1564847) (lf 1564847)) (lf 811059) (lf 98961147199516)) (node (node (lf 12013838499) (lf 6789149493632830849036) (lf 12013838499) (lf 12013838499)) (lf 745547) (lf 3326231) (lf 7822257251347178405932))) (node (node (node (lf 1187975) (lf 7822257255745224917044) (lf 1187975) (lf 1187975)) (node (lf 11142112670088899674150) (lf 6936804515414115024916) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 135804653068487) (lf 3359083)) (node (node (lf 10403094675) (lf 7896161328929044070458) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 7969930273233320935450) (lf 66524279136309) (lf 66524279136309)) (lf 135805726957799) (lf 6442893319)) (node (node (lf 18143888236565) (lf 846777891659677752) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 999902483180912688) (lf 1597507) (lf 1597507)) (lf 8523800663) (lf 102261024309276)) (node (node (lf 56628540203047) (lf 7674692288364302270476) (lf 56628540203047) (lf 56628540203047)) (lf 663629) (lf 3522861) (lf 8486457131592242069548))) (node (node (node (lf 10403029131) (lf 963869282746941492) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 5903651740395191353366) (lf 3288702993) (lf 3288702993)) (lf 66526963769429) (lf 3424627)) (node (node (lf 117110136316053) (lf 1035930176930496570) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 6936804522011184791584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638257865) (lf 116554675683335)) (node (node (lf 12819112087) (lf 5903624713299868942348) (lf 12819112087) (lf 12819112087)) (node (lf 98531217821732469624815622) (lf 7674701321951836094524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1802428) (lf 117656200593436)) (node (node (lf 7046832169) (lf 7010429358823966933006) (lf 7046832169) (lf 7046832169)) (lf 5704933443) (lf 3473723) (lf 6862999539014284247086)))) (node (node (node (node (lf 1335435) (lf 95663954690094) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 999902480899211278) (lf 11745452195) (lf 11745452195)) (lf 12544182333624451366932) (lf 3408207)) (node (node (lf 96216999387275) (lf 8053686326) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286629) (lf 990906277297782806) (lf 33538930286629) (lf 33538930286629)) (lf 1558312547386998810) (lf 9060139013)) (node (node (lf 2214797333) (lf 963886876543598676) (lf 2214797333) (lf 2214797333)) (node (lf 12685107373) (lf 999895885305741348) (lf 12685107373) (lf 12685107373)) (lf 202317388120144) (lf 94563100622876)) (node (node (lf 53328528777233) (lf 6125039685380314759180) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638012103) (lf 1044956073788506192) (lf 15638012103) (lf 15638012103)) (lf 3162383) (lf 8043591158634331406380))) (node (node (node (lf 188423) (lf 1035923578652721198) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 7010483405318030360596) (lf 103915460010125) (lf 103915460010125)) (lf 48934106488855) (lf 3539291)) (node (node (lf 11879456911) (lf 8053850166) (lf 11879456911) (lf 11879456911)) (node (lf 828761849185206420) (lf 999895884634652698) (lf 828761849185206420) (lf 828761849185206420)) (lf 193520556769312) (lf 94567060717612)) (node (node (lf 1269787) (lf 119855224127578) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 7969849215037097885734) (lf 1564857) (lf 1564857)) (lf 2023603) (lf 98964502642716)) (node (node (lf 29140078338083) (lf 6936768482219049484300) (lf 29140078338083) (lf 29140078338083)) (lf 44535388921869) (lf 3211553) (lf 8486340038001930223660))) (node (node (node (lf 1253521) (lf 837768495193604148) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 990893083023835156) (lf 105015105872015) (lf 105015105872015)) (lf 9076798002144061571270) (lf 3506539)) (node (node (lf 12013723795) (lf 954865383637680186) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 999917874867535898) (lf 66524279119897) (lf 66524279119897)) (lf 135805324288167) (lf 102263507648570)) (node (node (lf 33537051025429) (lf 936852083230507068) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624713411) (lf 990906279042613296) (lf 13624713411) (lf 13624713411)) (lf 16577773782) (lf 116553870311452)) (node (node (lf 1035920284480454790) (lf 7674701295563557027852) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5436448785) (lf 3211569) (lf 963864884700430380))) (node (node (node (lf 13624270987) (lf 981883682867068980) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 6936696430122569564182) (lf 11879702673) (lf 11879702673)) (lf 66526963769417) (lf 3252619)) (node (node (lf 954862087250813060) (lf 116554675683404) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916399648923) (lf 990893083829141536) (lf 103916399648923) (lf 103916399648923)) (lf 893003) (lf 117655797940229)) (node (node (lf 12819062935) (lf 7674512144379207122956) (lf 12819062935) (lf 12819062935)) (node (lf 1035937878814244998) (lf 990906279847919676) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 210015244730430) (lf 119855223881756)) (node (node (lf 12416524455) (lf 6125012664882062114830) (lf 12416524455) (lf 12416524455)) (lf 6107586627) (lf 3547567) (lf 810743598894448686))))) (node (node (node (node (node (lf 155655) (lf 95665565122606) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 7674566188674247294990) (lf 15637815465) (lf 15637815465)) (lf 14295916691) (lf 3342661)) (node (node (lf 24740957888523) (lf 1035926878798266420) (lf 24740957888523) (lf 24740957888523)) (node (lf 3959857203) (lf 7674638250666331865110) (lf 3959857203) (lf 3959857203)) (lf 119311441764553) (lf 3473785)) (node (node (lf 10256777044238889312262) (lf 117654187327564) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 855786745484361882) (lf 999902482107170848) (lf 855786745484361882) (lf 855786745484361882)) (lf 13355992207900459745322) (lf 119855827910746)) (node (node (lf 14966513807) (lf 5903633720499123699724) (lf 14966513807) (lf 14966513807)) (node (lf 5973286983) (lf 990906279982137406) (lf 5973286983) (lf 5973286983)) (lf 3416479) (lf 8456699932))) (node (node (node (lf 7158066364012550996100) (lf 954858784957300782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 999917874062229518) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 121510330785989) (lf 3424597)) (node (node (lf 2214731791) (lf 1035944469373550646) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 7010483408616565243930) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 121510733373595) (lf 116553869918215)) (node (node (lf 5973155865) (lf 116556286394452) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 999903581887250468) (lf 1564735) (lf 1564735)) (lf 974965) (lf 837765192095219740)) (node (node (lf 1319065) (lf 7674566187574735667212) (lf 1319065) (lf 1319065)) (lf 15638077641) (lf 3293461) (lf 94563100704812))) (node (node (node (lf 1368199) (lf 837768490630168628) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 7010501419716539875348) (lf 1433647) (lf 1433647)) (lf 135804653084887) (lf 3473761)) (node (node (lf 14027071633) (lf 954865381221695546) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 7010609509406131847194) (lf 34638441930775) (lf 34638441930775)) (lf 15637979301) (lf 98964502642695)) (node (node (lf 12550627475) (lf 846758100450377748) (lf 12550627475) (lf 12550627475)) (node (lf 1548465) (lf 7674674293757002055728) (lf 1548465) (lf 1548465)) (lf 7852433461) (lf 6442893340)) (node (node (lf 99517413531813) (lf 6936804511016068513804) (lf 99517413531813) (lf 99517413531813)) (lf 12249124497688531386380) (lf 3162407) (lf 981879282807177260))) (node (node (node (lf 1646761) (lf 1035926877187440692) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 7674701299961603538964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9076798001593970114710) (lf 3441009)) (node (node (lf 29139004465171) (lf 981886979791339578) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622745) (lf 6789149504627947126816) (lf 12416622745) (lf 12416622745)) (lf 1108016365787996326) (lf 8053686277)) (node (node (lf 33537050976269) (lf 120960775381080) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953868501719538221060) (lf 7969840217733447778360) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13872496543863466033208) (lf 8053686300)) (node (node (lf 3288670247) (lf 999913475881435148) (lf 3288670247) (lf 3288670247)) (lf 14027391120) (lf 3473717) (lf 981879284820557868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043618181331607306286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 6936768483318561112078) (lf 3959791659) (lf 3959791659)) (lf 14698569923) (lf 3375437)) (node (node (lf 80999653353768227677749252) (lf 102261024309302) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 7010609507207108591638) (lf 12550840499) (lf 12550840499)) (lf 977398781112287384) (lf 3359103)) (node (node (lf 14429659287) (lf 1035947767908483148) (lf 14429659287) (lf 14429659287)) (node (lf 33539064438813) (lf 7969930276531855818784) (lf 33539064438813) (lf 33539064438813)) (lf 15973564586) (lf 8926462048)) (node (node (lf 999887088542466190) (lf 5903651734897633214476) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028805) (lf 1044957172092174398) (lf 7047028805) (lf 7047028805)) (lf 3211529) (lf 783720899605282860))) (node (node (node (lf 565253) (lf 963865984212058158) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 6936669407425293664276) (lf 33538393350157) (lf 33538393350157)) (lf 121510599237781) (lf 3277145)) (node (node (lf 3288473613) (lf 1035945568885194806) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 999887088541499418) (lf 101716973740181) (lf 101716973740181)) (lf 999919527894007962) (lf 8455946245)) (node (node (lf 14563877015) (lf 981902374564741206) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672815) (lf 6936804525309719674918) (lf 69823216672815) (lf 69823216672815)) (lf 974931) (lf 95663954444316)) (node (node (lf 2886000675) (lf 6936714439023520940044) (lf 2886000675) (lf 2886000675)) (lf 5167996995) (lf 3227927) (lf 94566053494828))) (node (node (node (lf 598041) (lf 98962489393204) (lf 598041) (lf 598041)) (node (lf 34637904994319) (lf 6936768486617095995412) (lf 34637904994319) (lf 34637904994319)) (lf 135804250415255) (lf 3408231)) (node (node (lf 1812111379) (lf 1035930175722324026) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 999902481704517658) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892455) (lf 119855827861558)) (node (node (lf 14698373275) (lf 972865487086747680) (lf 14698373275) (lf 14698373275)) (node (lf 1515681) (lf 7674692308155511570480) (lf 1515681) (lf 1515681)) (lf 8121147479) (lf 954865381221548060)) (node (node (lf 6641602578041397330052) (lf 990893082486964236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 183623811153990) (lf 3375405) (lf 7896161321232462676012))) (node (node (node (lf 2885787659) (lf 954862083492184116) (lf 2885787659) (lf 2885787659)) (node (lf 3288719401) (lf 999913476418306068) (lf 3288719401) (lf 3288719401)) (lf 66526963769431) (lf 3539313)) (node (node (lf 83418980732527781374738436) (lf 1035930175722487866) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064422427) (lf 6936768493214165762080) (lf 33539064422427) (lf 33539064422427)) (lf 8121032807) (lf 9060728908)) (node (node (lf 10805797007) (lf 7674485122781442850828) (lf 10805797007) (lf 10805797007)) (node (lf 954873085387358340) (lf 990906279579484216) (lf 954873085387358340) (lf 954873085387358340)) (lf 1007707) (lf 116556688949276)) (node (node (lf 3825541157) (lf 6124985643284297842702) (lf 3825541157) (lf 3825541157)) (lf 1728595) (lf 3359035) (lf 94566456492076)))) (node (node (node (node (lf 1204359) (lf 954858784151928878) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 7010609502809062080526) (lf 11611234467) (lf 11611234467)) (lf 48933972369429) (lf 3490125)) (node (node (lf 94567463469188) (lf 117653516156982) (lf 94567463469188) (lf 94567463469188)) (node (lf 12550824083) (lf 7674701301061115166742) (lf 12550824083) (lf 12550824083)) (lf 50033349713947) (lf 3473791)) (node (node (lf 2214797335) (lf 8456503372) (lf 2214797335) (lf 2214797335)) (node (lf 1548475) (lf 122060555943968) (lf 1548475) (lf 1548475)) (lf 16040911023) (lf 810742494416699420)) (node (node (lf 999903581216882830) (lf 7674539165976971395084) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13490512069) (lf 990910679236673616) (lf 13490512069) (lf 13490512069)) (lf 3326217) (lf 6862999537914772619308))) (node (node (node (lf 1613957) (lf 8486484154289517969454) (lf 1613957) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 6051252713483388846100) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 990910679573217428) (lf 3440987)) (node (node (lf 5436219409) (lf 119854821228598) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 7010555466210603302938) (lf 103915996881045) (lf 103915996881045)) (lf 14967062742) (lf 837764097751072812)) (node (node (lf 12416458905) (lf 117656200872022) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 7969840207837843128358) (lf 12819325103) (lf 12819325103)) (lf 679987) (lf 981883680853491740)) (node (node (lf 12013854883) (lf 7010510422517748121612) (lf 12013854883) (lf 12013854883)) (lf 14698504387) (lf 3473693) (lf 7896044227642150830124))) (node (node (node (lf 1253511) (lf 7896044232040197341236) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 7010591491709087449108) (lf 97318524510351) (lf 97318524510351)) (lf 122609976533143) (lf 3391851)) (node (node (lf 12013707411) (lf 8043735281518988918842) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 990906277566218266) (lf 66524279136297) (lf 66524279136297)) (lf 131407277777095) (lf 9060483126)) (node (node (lf 18143888236557) (lf 936849884207251512) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 8560136023695180660784) (lf 4765294659) (lf 4765294659)) (lf 8523800631) (lf 1035930175722176540)) (node (node (lf 88858040197222780681601030) (lf 7969840193544191967244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 794705) (lf 3359023) (lf 954857687056285740))) (node (node (node (lf 11476770955) (lf 963869284357554228) (lf 11476770955) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 6936669408524805292054) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332287332377) (lf 3473779)) (node (node (lf 810731505810817156) (lf 1035930177333149754) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 7010591498306157215776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638257833) (lf 116557293027412)) (node (node (lf 14966595735) (lf 6789068428839538032652) (lf 14966595735) (lf 14966595735)) (node (lf 127008023060679) (lf 999903583497863228) (lf 127008023060679) (lf 127008023060679)) (lf 210015244730486) (lf 119853210615836)) (node (node (lf 7046897705) (lf 990873291411587086) (lf 7046897705) (lf 7046897705)) (lf 5704933395) (lf 3506491) (lf 7822230230848925761582)))) (node (node (node (node (lf 1597579) (lf 95665565302830) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 999903580410855438) (lf 12550791339) (lf 12550791339)) (lf 12544308436063486623764) (lf 3457359)) (node (node (lf 11745222795) (lf 8456339510) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 999913476552523798) (lf 33538930286613) (lf 33538930286613)) (lf 12765696388194831515674) (lf 9060139036)) (node (node (lf 3825410069) (lf 963886876946251860) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 7010591500505180471332) (lf 12685058221) (lf 12685058221)) (lf 202317388120112) (lf 94564442800156)) (node (node (lf 1297054836503805968) (lf 6493974566855176880140) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14027399365) (lf 122060556402776) (lf 14027399365) (lf 14027399365)) (lf 3244303) (lf 810742497369554988))) (node (node (node (lf 319495) (lf 95665565466670) (lf 319495) (lf 319495)) (node (lf 846773498580123812) (lf 7674566191972782178324) (lf 846773498580123812) (lf 846773498580123812)) (lf 12618104419557713788950) (lf 3318163)) (node (node (lf 14026940559) (lf 8456503350) (lf 14026940559) (lf 14026940559)) (node (lf 846776247694688404) (lf 6936804518712649908250) (lf 846776247694688404) (lf 846776247694688404)) (lf 193520556703776) (lf 95666571755566)) (node (node (lf 32437539397643) (lf 126451891093600) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564849) (lf 999903582021468198) (lf 1564849) (lf 1564849)) (lf 1728691) (lf 102258474139676)) (node (node (lf 29140078370853) (lf 7010555458514021908492) (lf 29140078370853) (lf 29140078370853)) (lf 44535388872717) (lf 3244321) (lf 837764096744439852))) (node (node (node (lf 1384593) (lf 954862082686812212) (lf 1384593) (lf 1384593)) (node (lf 131403384938639) (lf 7010609506107596963860) (lf 131403384938639) (lf 131403384938639)) (lf 8191327264458147414166) (lf 3539307)) (node (node (lf 14161207443) (lf 954865384040333370) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 122060555894810) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 128108608413863) (lf 102263641866298)) (node (node (lf 33537051025421) (lf 936852084841119804) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161584323) (lf 999913478297354288) (lf 14161584323) (lf 14161584323)) (lf 66528440164409) (lf 117653516156956)) (node (node (lf 1035923583082487942) (lf 999903580276637708) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6510223433) (lf 3309873) (lf 963864886311043116))) (node (node (node (lf 11476885643) (lf 981883683269722164) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 990879889018322966) (lf 11879686289) (lf 11879686289)) (lf 66526963769369) (lf 3375481)) (node (node (lf 1237015) (lf 1035944469373550668) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 7010609512704666730528) (lf 855787295844221098) (lf 855787295844221098)) (lf 892971) (lf 117655797940231)) (node (node (lf 14966546583) (lf 7969660049559096819724) (lf 14966546583) (lf 14966546583)) (node (lf 8486466154191170060422) (lf 999913479102660668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1720444884832141374) (lf 126450683084828)) (node (node (lf 15637749927) (lf 6789095451536813932558) (lf 15637749927) (lf 15637749927)) (lf 6107586579) (lf 3424579) (lf 837765192095285294))))) (node (node (node (node (node (lf 155659) (lf 95665967775790) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 990879888481452046) (lf 15637881001) (lf 15637881001)) (lf 14698602707) (lf 3162439)) (node (node (lf 24740957921293) (lf 98964503199796) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187619) (lf 6936804516513626652694) (lf 3557187619) (lf 3557187619)) (lf 119311374647496) (lf 3187075)) (node (node (lf 10256777044238822162438) (lf 117655797940300) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 7674701306558673305632) (lf 1548349) (lf 1548349)) (lf 1958091) (lf 1035947770123173978)) (node (node (lf 14966841495) (lf 6789077436038792790028) (lf 14966841495) (lf 14966841495)) (node (lf 7047028807) (lf 999913479236878398) (lf 7047028807) (lf 7047028807)) (lf 3514795) (lf 783720896786710572))) (node (node (node (lf 106501) (lf 954858786567913518) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 6936651393026784149524) (lf 1417261) (lf 1417261)) (lf 121510330785941) (lf 3424599)) (node (node (lf 3288473615) (lf 116556286296118) (lf 3288473615) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 7674566195271317061658) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 999920078253867210) (lf 119855827861532)) (node (node (lf 10268893333) (lf 116556689047636) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 990906278237306916) (lf 34638576148527) (lf 34638576148527)) (lf 958563) (lf 95662612267036)) (node (node (lf 1319057) (lf 7969714092754625363980) (lf 1319057) (lf 1319057)) (lf 15638143177) (lf 3326229) (lf 954857684640120876))) (node (node (node (lf 1630343) (lf 98961147215924) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 7674584206371291693076) (lf 26941189349391) (lf 26941189349391)) (lf 122610110881943) (lf 3490145)) (node (node (lf 14027202705) (lf 963872580610654266) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 7674692296060883664922) (lf 31339772698647) (lf 31339772698647)) (lf 1900740) (lf 98965107228724)) (node (node (lf 14698111123) (lf 846758102060990484) (lf 14698111123) (lf 14698111123)) (node (lf 1548449) (lf 7010609521500759752752) (lf 1548449) (lf 1548449)) (lf 2023543) (lf 8053506076)) (node (node (lf 11611218085) (lf 7010591487311040937996) (lf 11611218085) (lf 11611218085)) (lf 12249124496039062568972) (lf 3227943) (lf 94564443062316))) (node (node (node (lf 7379454317793767374980) (lf 98964100186164) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 999903580813508628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1777753) (lf 3457393)) (node (node (lf 46731190542357) (lf 8486484160886587736122) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716906541208) (lf 6936723457217891975200) (lf 101716906541208) (lf 101716906541208)) (lf 1108013067185733798) (lf 8053686279)) (node (node (lf 10478020865789331144716) (lf 5903597691702104670220) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953868503918762827780) (lf 999902483717783608) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 13872496543862660726840) (lf 8456339484)) (node (node (lf 3825541159) (lf 990910674673270796) (lf 3825541159) (lf 3825541159)) (lf 1712272) (lf 3424567) (lf 981879285223211052)))) (node (node (node (node (lf 1138821) (lf 837765194645454894) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 999895883829346318) (lf 3959808043) (lf 3959808043)) (lf 14698569875) (lf 3391821)) (node (node (lf 81000833945388945089052676) (lf 102262634922038) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 7674692293861860409366) (lf 12148170915) (lf 12148170915)) (lf 119311374549144) (lf 3383707)) (node (node (lf 14429642899) (lf 119854821228620) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 990906277968871456) (lf 33538661785629) (lf 33538661785629)) (lf 893005) (lf 9060679776)) (node (node (lf 999903581619568790) (lf 6493947545257412608012) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5973352521) (lf 7674737355146901635140) (lf 5973352521) (lf 5973352521)) (lf 3227913) (lf 783720901215895596))) (node (node (node (lf 1155205) (lf 963865985822670894) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 7010456383720266088468) (lf 33538124849165) (lf 33538124849165)) (lf 119311307415701) (lf 3342681)) (node (node (lf 5435957261) (lf 117655797940278) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 7010510430214329516058) (lf 103915996995749) (lf 103915996995749)) (lf 14832853205) (lf 8455946247)) (node (node (lf 10805780629) (lf 1035945568885276758) (lf 10805780629) (lf 10805780629)) (node (lf 12819325103) (lf 7674674288259443916838) (lf 12819325103) (lf 12819325103)) (lf 974899) (lf 95665565057052)) (node (node (lf 11208532131) (lf 7674584201973245181964) (lf 11208532131) (lf 11208532131)) (lf 6107537483) (lf 3277079) (lf 94566456148012))) (node (node (node (lf 598057) (lf 98964100005940) (lf 598057) (lf 598057)) (node (lf 34637770743847) (lf 7674638249566820237332) (lf 34637770743847) (lf 34637770743847)) (lf 122609976631495) (lf 3424615)) (node (node (lf 1812127763) (lf 102262635069498) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 7674701303260138422298) (lf 1515577) (lf 1515577)) (lf 57731273252903) (lf 6442893317)) (node (node (lf 120409073868947) (lf 936839988602601510) (lf 120409073868947) (lf 120409073868947)) (node (lf 1450145) (lf 7969840213335401267248) (lf 1450145) (lf 1450145)) (lf 8121147447) (lf 963872580610506780)) (node (node (lf 56628540153895) (lf 7010609501709550452748) (lf 56628540153895) (lf 56628540153895)) (lf 183623811153934) (lf 3391789) (lf 8043735273822407524396))) (node (node (node (lf 1812062219) (lf 954862085102796852) (lf 1812062219) (lf 1812062219)) (node (lf 3288719377) (lf 990910675210141716) (lf 3288719377) (lf 3288719377)) (lf 53332287348761) (lf 3359091)) (node (node (lf 83418980840614172431630340) (lf 102262635233338) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576050203) (lf 7674638256163890004000) (lf 34638576050203) (lf 34638576050203)) (lf 8121032777) (lf 963886877550231636)) (node (node (lf 14966595739) (lf 990869992742436876) (lf 14966595739) (lf 14966595739)) (node (lf 1630279) (lf 999913478834225208) (lf 1630279) (lf 1630279)) (lf 1007675) (lf 981902372551442460)) (node (node (lf 7046766629) (lf 6789068429939049660430) (lf 7046766629) (lf 7046766629)) (lf 5839167571) (lf 3391803) (lf 1035922480751755308)))) (node (node (node (node (lf 1335431) (lf 963865983540887598) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 7674692289463813898254) (lf 12550774955) (lf 12550774955)) (lf 48933972254741) (lf 3539277)) (node (node (lf 94567664820356) (lf 119852807847990) (lf 94567664820356) (lf 94567664820356)) (node (lf 837768498751226002) (lf 7674737329858134196246) (lf 837768498751226002) (lf 837768498751226002)) (lf 1558312547387064394) (lf 3506559)) (node (node (lf 3825410071) (lf 126452293746764) (lf 3825410071) (lf 3825410071)) (node (lf 103916399665325) (lf 1044956070567280672) (lf 103916399665325) (lf 103916399665325)) (lf 16040902830) (lf 94561624227868)) (node (node (lf 1318945) (lf 7969687071156861091852) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 999917878491414608) (lf 14027399367) (lf 14027399367)) (lf 3195149) (lf 810742496027377708))) (node (node (node (lf 1105927) (lf 981880384332185646) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 6789122476433113088020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 972894631594852500) (lf 3473755)) (node (node (lf 9731956877) (lf 119855223881782) (lf 9731956877) (lf 9731956877)) (node (lf 846777897163571364) (lf 7674638252865355120666) (lf 846777897163571364) (lf 846777897163571364)) (lf 53332287299617) (lf 94567060471852)) (node (node (lf 14563942553) (lf 119854821277786) (lf 14563942553) (lf 14563942553)) (node (lf 1564861) (lf 999902482509824038) (lf 1564861) (lf 1564861)) (lf 111830139851395718072385586) (lf 98962489376796)) (node (node (lf 12013887651) (lf 7674593209172499939340) (lf 12013887651) (lf 12013887651)) (lf 14698504331) (lf 3522845) (lf 8043618180232095678508))) (node (node (node (lf 1384583) (lf 8043618184630142189620) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 7674674278363839266836) (lf 97318524477583) (lf 97318524477583)) (lf 135804653068439) (lf 3441003)) (node (node (lf 14161191059) (lf 954865382027067450) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 999913476820959258) (lf 66524279136281) (lf 66524279136281)) (lf 131407277777063) (lf 9060728886)) (node (node (lf 33537319477275) (lf 972878681226281016) (lf 33537319477275) (lf 33537319477275)) (node (lf 97322144410151951708749891) (lf 7674701315354766327856) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 7986798647) (lf 102262634922012)) (node (node (lf 127005338427555) (lf 990895281510252556) (lf 127005338427555) (lf 127005338427555)) (lf 663569) (lf 3457327) (lf 954857687458938924))) (node (node (node (lf 13624254603) (lf 963869284760207412) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 7010456384819777716246) (lf 11879702701) (lf 11879702701)) (lf 66526426865737) (lf 3506547)) (node (node (lf 954846693886673028) (lf 102263038083130) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178115550791936065562) (lf 7674674284960909033504) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 128108541313192) (lf 116557293224020)) (node (node (lf 14966595727) (lf 6936642381429482881036) (lf 14966595727) (lf 14966595727)) (node (lf 127008023044291) (lf 7674728343549600366652) (lf 127008023044291) (lf 127008023044291)) (lf 1720444884832141374) (lf 1035947767908483100)) (node (node (lf 11342766245) (lf 7305586271203111387150) (lf 11342766245) (lf 11342766245)) (lf 6107619411) (lf 3522875) (lf 8043591159733843034158)))) (node (node (node (node (lf 1335443) (lf 95665967956014) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 990906276760911886) (lf 11745452171) (lf 11745452171)) (lf 102762974708232082422267924) (lf 3490127)) (node (node (lf 783705509597364358) (lf 963886874261880886) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 6493974574551758274586) (lf 31339638464533) (lf 31339638464533)) (lf 122610379350219) (lf 102263641554972)) (node (node (lf 5972893717) (lf 981901275053113428) (lf 5972893717) (lf 5972893717)) (node (lf 1548469) (lf 7674674287159932289060) (lf 1548469) (lf 1548469)) (lf 202317387923504) (lf 94566053412892)) (node (node (lf 10625756950164750401552) (lf 6789122472035066576908) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 1044956074325377112) (lf 14564270277) (lf 14564270277)) (lf 3178773) (lf 810742498980167724))) (node (node (node (lf 581639) (lf 95665968119854) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 7969714097152671875092) (lf 846773498580123788) (lf 846773498580123788)) (lf 12618104419557713690646) (lf 3375457)) (node (node (lf 10805715085) (lf 126451891093558) (lf 10805715085) (lf 10805715085)) (node (lf 846777897163456660) (lf 7010591495007622332442) (lf 846777897163456660) (lf 846777897163456660)) (lf 1585320401054597152) (lf 981880385338818606)) (node (node (lf 50031738724379) (lf 126452293746784) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 990906278371524646) (lf 1564833) (lf 1564833)) (lf 16510501042) (lf 5100716060)) (node (node (lf 88253503491431971867082756) (lf 7674638245168773726220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12249124497688531386436) (lf 3277089) (lf 837764097147093036))) (node (node (node (lf 1646737) (lf 963869282075770932) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 7674692292762348781588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9076798002144061571222) (lf 3285391)) (node (node (lf 12013756563) (lf 963872581281824826) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 6789140497428692369440) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 131407143297191) (lf 102263642112058)) (node (node (lf 18143888187405) (lf 972880880249536572) (lf 18143888187405) (lf 18143888187405)) (node (lf 945866985711370435) (lf 990910677089189936) (lf 945866985711370435) (lf 945866985711370435)) (lf 66527500640313) (lf 119852807847964)) (node (node (lf 1035923583015338118) (lf 990900779068473356) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6510223377) (lf 3375413) (lf 963864886713696300))) (node (node (node (lf 13624369291) (lf 1035926877187604532) (lf 13624369291) (lf 13624369291)) (node (lf 797232803100295312) (lf 6936723451720333836310) (lf 797232803100295312) (lf 797232803100295312)) (lf 103971162662587912732344344) (lf 3408249)) (node (node (lf 10256632912558071889926) (lf 116556286296140) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844221082) (lf 7674692299359418548256) (lf 855787295844221082) (lf 855787295844221082)) (lf 811083) (lf 117656804851798)) (node (node (lf 12819062927) (lf 990873291277369356) (lf 12819062927) (lf 12819062927)) (node (lf 1646665) (lf 999917877149237308) (lf 1646665) (lf 1646665)) (lf 3162371) (lf 8053850140)) (node (node (lf 11879653541) (lf 7010456380421731205134) (lf 11879653541) (lf 11879653541)) (lf 14430150867) (lf 3178821) (lf 95662612332590))))) (node (node (node (node (node (lf 286731) (lf 837765193303277614) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 6936723447322287325198) (lf 1400875) (lf 1400875)) (lf 14430134467) (lf 3260743)) (node (node (lf 42334217707533) (lf 102259682132022) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959873587) (lf 7674674279463350894614) (lf 3959873587) (lf 3959873587)) (lf 977398781112287384) (lf 3219847)) (node (node (lf 10268893331) (lf 117656200593484) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504365) (lf 990896382364074016) (lf 33539064504365) (lf 33539064504365)) (lf 1958059) (lf 119855828107354)) (node (node (lf 14966841487) (lf 7010438364923710062604) (lf 14966841487) (lf 14966841487)) (node (lf 5436416069) (lf 990910678028714046) (lf 5436416069) (lf 5436416069)) (lf 3383707) (lf 6862972516317008347180))) (node (node (node (lf 172037) (lf 954858786970566702) (lf 172037) (lf 172037)) (node (lf 33538393350181) (lf 7674521155976508391444) (lf 33538393350181) (lf 33538393350181)) (lf 117112149942421) (lf 3211609)) (node (node (lf 5435957263) (lf 116556688949302) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 7969714100451206758426) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 999920078253867162) (lf 9060483100)) (node (node (lf 10805780631) (lf 1035944470984310868) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 6936768496512700645414) (lf 69823216705591) (lf 69823216705591)) (lf 958547) (lf 954858784151683100)) (node (node (lf 2617548835) (lf 990879888347234316) (lf 2617548835) (lf 2617548835)) (lf 1663051) (lf 3162391) (lf 981879282806997036))) (node (node (node (lf 335889) (lf 963869282075590708) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 6936723450620822208532) (lf 34637904994343) (lf 34637904994343)) (lf 135804250415303) (lf 3514795)) (node (node (lf 1204243) (lf 981886979388571706) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 7969840201240773361690) (lf 34638307581975) (lf 34638307581975)) (lf 1900708) (lf 5100716037)) (node (node (lf 12550627467) (lf 936830092997951508) (lf 12550627467) (lf 12550627467)) (node (lf 12416589985) (lf 7231970450385677025328) (lf 12416589985) (lf 12416589985)) (lf 8523817079) (lf 8456159260)) (node (node (lf 12148088997) (lf 7674674273965792755724) (lf 12148088997) (lf 12148088997)) (lf 12249124497688531337228) (lf 3260711) (lf 94566053675052))) (node (node (node (lf 1006739467) (lf 98964502839348) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 990900779605344276) (lf 1450033) (lf 1450033)) (lf 53332287348821) (lf 3482023)) (node (node (lf 46732801187861) (lf 981886981401952314) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 7674593220167616217120) (lf 1531963) (lf 1531963)) (lf 1108016365720617126) (lf 8926511180)) (node (node (lf 10478020867438799912972) (lf 6124958620587021942796) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295802051) (lf 7674701319752812838968) (lf 14295802051) (lf 14295802051)) (lf 13872496542763149099064) (lf 981901273039798300)) (node (node (lf 7046766631) (lf 122060555780108) (lf 7046766631) (lf 7046766631)) (lf 14027391120) (lf 3277113) (lf 1035922479141093420)))) (node (node (node (node (lf 1204357) (lf 837765196256067630) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 6936804512115580141582) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1744981) (lf 3440973)) (node (node (lf 774698310208405636) (lf 102263037575222) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 7969840199041750106134) (lf 12148170899) (lf 12148170899)) (lf 119311240331416) (lf 3408255)) (node (node (lf 963853893275631750) (lf 119855223881804) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107381) (lf 8560226086891635212320) (lf 12685107381) (lf 12685107381)) (lf 892973) (lf 8926511200)) (node (node (lf 999903581619568782) (lf 6789095450437302304780) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 7047094345) (lf 999913479773749318) (lf 7047094345) (lf 7047094345)) (lf 3260681) (lf 783720901618548780))) (node (node (node (lf 1220741) (lf 963865986225324078) (lf 1220741) (lf 1220741)) (node (lf 59926403915789) (lf 7674539170375017906196) (lf 59926403915789) (lf 59926403915789)) (lf 121510330671253) (lf 3359067)) (node (node (lf 3288604689) (lf 119853210615862) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 999890387076431898) (lf 99517816152213) (lf 99517816152213)) (lf 14832845012) (lf 9060728860)) (node (node (lf 12416393365) (lf 117656200675414) (lf 12416393365) (lf 12416393365)) (node (lf 1564859) (lf 7010609516003201613862) (lf 1564859) (lf 1564859)) (lf 811091) (lf 95665967710236)) (node (node (lf 11476967587) (lf 999889286625263628) (lf 11476967587) (lf 11476967587)) (lf 5167996939) (lf 3293463) (lf 837764093791649836))) (node (node (node (lf 79791760605869320014184452) (lf 98964502659124) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 990888684977258516) (lf 34637770711055) (lf 34637770711055)) (lf 122609976631447) (lf 3457383)) (node (node (lf 10134659219) (lf 102263037722682) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 999903581216161818) (lf 31339772813353) (lf 31339772813353)) (lf 13208400238713586335782) (lf 8926265398)) (node (node (lf 981886983751221386) (lf 846773493613166640) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 855787295642878112) (lf 990895283926171696) (lf 855787295642878112) (lf 855787295642878112)) (lf 8523800679) (lf 981886979388424220)) (node (node (lf 30239724199971) (lf 7231970430594467725324) (lf 30239724199971) (lf 30239724199971)) (lf 6510223437) (lf 3457325) (lf 954857685445673004))) (node (node (node (lf 9597722763) (lf 954862085505450036) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 122060555845652) (lf 3288703017) (lf 3288703017)) (lf 53332287332425) (lf 3391859)) (node (node (lf 117110136283283) (lf 102263037886522) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 990888685782564896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121032745) (lf 116554675683333)) (node (node (lf 10805764239) (lf 5682263784414951669772) (lf 10805764239) (lf 10805764239)) (node (lf 5839069255) (lf 990910677626060856) (lf 5839069255) (lf 5839069255)) (lf 1810621) (lf 117654187327516)) (node (node (lf 3825606697) (lf 6936642382528994508814) (lf 3825606697) (lf 3825606697)) (lf 6107603027) (lf 3440955) (lf 94566456688684)))) (node (node (node (node (lf 1204363) (lf 981880382318805038) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 7969840194643703595022) (lf 11611234443) (lf 11611234443)) (lf 12544308436063486623812) (lf 3359055)) (node (node (lf 9961448974183116652550) (lf 6443073590) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 999907978994302998) (lf 1482805) (lf 1482805)) (lf 1558312547387064346) (lf 3539327)) (node (node (lf 5972893719) (lf 8456699980) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 6936768495413189017636) (lf 12685107381) (lf 12685107381)) (lf 7047094321) (lf 837764092583575580)) (node (node (lf 53328528777241) (lf 990876589812301836) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564270279) (lf 122060556337232) (lf 14564270279) (lf 14564270279)) (lf 3260685) (lf 7822230229749414133804))) (node (node (node (lf 122887) (lf 981880384734838830) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 6936696429023057936404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1761367) (lf 3490139)) (node (node (lf 10805715087) (lf 126450683084854) (lf 10805715087) (lf 10805715087)) (node (lf 846777897163571348) (lf 990888685379911706) (lf 846777897163571348) (lf 846777897163571348)) (lf 193520556769360) (lf 94567060668460)) (node (node (lf 14564139161) (lf 119855223930970) (lf 14564139161) (lf 14564139161)) (node (lf 12819308705) (lf 7674701309857208188966) (lf 12819308705) (lf 12819308705)) (lf 2023635) (lf 98964099989532)) (node (node (lf 1351717) (lf 7969741114352389636108) (lf 1351717) (lf 1351717)) (lf 119860392116362) (lf 3178785) (lf 837764095133827116))) (node (node (node (lf 1646727) (lf 837768493180338228) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 7969822183543728963604) (lf 131403519221903) (lf 131403519221903)) (lf 135804116066455) (lf 3457387)) (node (node (lf 10403111059) (lf 8486457139288823463994) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 990910675612794906) (lf 66524279119913) (lf 66524279119913)) (lf 135805324288199) (lf 981886982408585274)) (node (node (lf 15944730714125) (lf 120958627897400) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 999903582692556848) (lf 13356277955) (lf 13356277955)) (lf 16577781975) (lf 102263037575196)) (node (node (lf 783718705347707014) (lf 999902480764993548) (lf 783718705347707014) (lf 783718705347707014)) (lf 6510223437) (lf 3178801) (lf 8043744281021662281772))) (node (node (node (lf 10403045515) (lf 981883681256456244) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 6789122477532624715798) (lf 11879702697) (lf 11879702697)) (lf 66526426865689) (lf 3539315)) (node (node (lf 954862087049461892) (lf 963886874261880908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 7969822190140798730272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 893027) (lf 981902375571374166)) (node (node (lf 14966841505) (lf 7010429357724455305228) (lf 14966841505) (lf 14966841505)) (node (lf 963880284776317062) (lf 7969930291925018607676) (lf 963880284776317062) (lf 963880284776317062)) (lf 1720444884832141374) (lf 119854821228572)) (node (node (lf 11879653543) (lf 999881590177972238) (lf 11879653543) (lf 11879653543)) (lf 5839151171) (lf 3350935) (lf 810743596881182766)))) (node (node (node (node (lf 1597587) (lf 7896161322331974303790) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 999913476015652878) (lf 12550758563) (lf 12550758563)) (lf 12544308434414017740820) (lf 3375445)) (node (node (lf 1187857) (lf 981901273039798326) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 6789122479731647971354) (lf 33538661720085) (lf 33538661720085)) (lf 122610379350171) (lf 5100503045)) (node (node (lf 3825475609) (lf 981901275455766612) (lf 3825475609) (lf 3825475609)) (node (lf 1548461) (lf 7674692301558441803812) (lf 1548461) (lf 1548461)) (lf 202317119488048) (lf 94566456066076)) (node (node (lf 1297089471455625232) (lf 6936696424625011425292) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 15638012101) (lf 3195157) (lf 810742499382820908))) (node (node (node (lf 1171591) (lf 1035923580263383086) (lf 1171591) (lf 1171591)) (node (lf 846771849111306380) (lf 990879888884105236) (lf 846771849111306380) (lf 846771849111306380)) (lf 122610110882003) (lf 3408225)) (node (node (lf 11879456909) (lf 126452293746742) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796967) (lf 990893083426488346) (lf 31339772796967) (lf 31339772796967)) (lf 1585320401054597152) (lf 95666572345390)) (node (node (lf 50031738707987) (lf 8456700000) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090977) (lf 999913477626265638) (lf 12685090977) (lf 12685090977)) (lf 8121131093) (lf 116553870131228)) (node (node (lf 10773132748219717271556) (lf 990888684440387596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 12248998395249496195084) (lf 3260709) (lf 954857684640301100))) (node (node (node (lf 1384601) (lf 981883680853688372) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 990895282047123476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076770979996205891734) (lf 3375473)) (node (node (lf 14161240211) (lf 963872582892437562) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 6936714450018637217824) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 135805189808295) (lf 117656804573260)) (node (node (lf 33537319477269) (lf 972881979761164350) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 7010609525898806263864) (lf 1613893) (lf 1613893)) (lf 13872496543863466164312) (lf 6443073564)) (node (node (lf 1384489) (lf 7969930265536739541004) (lf 1384489) (lf 1384489)) (lf 1712328) (lf 3391797) (lf 981879283209945132))) (node (node (node (lf 7453250302387237781643) (lf 98964100350004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 7674593214670058078230) (lf 1466419) (lf 1466419)) (lf 103972048106303450790821912) (lf 3424633)) (node (node (lf 10256777027746147745798) (lf 116556688949324) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855787295844155546) (lf 7969840204539308245024) (lf 855787295844155546) (lf 855787295844155546)) (lf 811051) (lf 117656804900950)) (node (node (lf 14966546575) (lf 999880490532110348) (lf 14966546575) (lf 14966546575)) (node (lf 4899528773) (lf 122060556173372) (lf 4899528773) (lf 4899528773)) (lf 3260675) (lf 8456503324)) (node (node (lf 12416524453) (lf 999883789201260558) (lf 12416524453) (lf 12416524453)) (lf 14698586323) (lf 3195205) (lf 981880382318624814))))))
set_option maxRecDepth 524288 in
private def p20654 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9dc032468d88e212da344c3f50d0f0eb424a468587621252340c53f08e2157a252c405094919fe10682f68cf3080c27a464b8ca6192a33bc4690abd19d62b58bfa8ce70eb45ed45d384d2174a336c03117cd199e1938bc68ccb057c627465d8ada2eba32dc039188d195e2b48c508c930c945ff45778ad215da1a3c12f068d0bce2b682f281d3009c07441bf805206fa0dec02903790d86015836086c700ac1b1408b804a022a046c0250119040601c810081ff00e407f410580720412081c039020503f601c80fc81db009c0764097806e025a0e9c03b03a50d96015836481d7009c07546478ada2e821b8c03d06e1133e26084ce8b9b1a242e6460d8d121832310c6890c41164e34685928c0f1a34324400b8cba002a300c65d0c01171e32e85c68b7f19742df45978cba165a2fcc65d0c0d171633c85c48b5719e42d545d18bf217422dac5f90b69184e32386128cab199c32b463b8cce19921aac68106a9188e340867e8bc31a042f046038d02188a2fbc5f70c0518b62fb862c8c1317dc304420f8c76083a2edc63b0bb5170631d85c08bff1a1c2ff457d8d0a15f22e1c6850b8514d633b85348bf719d429a45c98ce614d22c9c66d0a69140e32d85028b23195428143558bf60d52107c5c9041d013e2c9804e8b17164402745898b16013a2bfc589009d002e2bf800a8b03160400545f58bea17e434bc697180d0bbe2b682ee85ef15b417b42f18ada0bc217ac56d05e912662b58498892b15ac24a44978ad6125a24dc56b09352fce0fa8bf297eb010c5fa4bf1808a2fc260ac21518292f860178be097cb00bc5f241d78086075a0ecc04303b1077602181dc86f701141bd4379808a0de21bbc04506ed076e02181da812700b40494091805a024207bc02f01ed03d601780f481e700bc079409d807e02725e7c02f179d043e020810e812b00b404a40f9805e03e20e5c03103950dae019836a8afb15f4005407980f2142a30ec221043e14f4203c4070812008a2bdcb2716820b14540440d8ad20f342bd840d0c393156022845a98a70ea41e783cc970305440ae899693cf29bc0ae89e68bd7286c5c283c917011556260855503a2133a2c3c5870bd5173e33385ce973f0ec45cf4baf841a2eba628c3f5092d186e333861a933f313c4cf81571541313e0a8815d132131362b6820d064a0bba5eacbd50a6918be317868d0c7a12da2c6c6790b1a013a2d3c6850b4d19be344866f0a69310e0ce8c430b55312e313859f8d0e167a624c5bb0341311e06480fe8bcb1a042f246718d0219c429a45df8d12177a622c5b70b331a142cc46298c52310e33c85ba8b2b1a1c2ca4c418daa1b7419286be987f030c0324c3d86be105a61dc61f0835163e027858f0c5530e62fa85f90c7130de2b683270aed30d625d85838b0618ba312c6810c492f6e2b6813d17b5193e2fc85f48aeb199c32744fb8ada0c9c27d452d8ad215d429682ee986718f425d46178d1a185a618c54f0ae52f0e2888089178530be1cf8064985b16f4615c58f009d17a631d85e88b0f161c2e546578cae140a60cc53b05220a4c60c84aa98530f4428e4c2784360cb417f4c2588ca10ca322c68d0c5d15e62b485788aef154c2bb45858b0a1912244c5530ae512161668267069d100e2428061091110062008403004511860a58c0e88b7118429b845a984715a42a9832b0ae930862b4854f0ae9307e0fd8c1d83ea131a328c5870ca2140a31bc5850c6d148e1d885690a46149c2b983e5092918c6344863098370ed460cc3b30045305e1e883c287cb0f943184c15863208ea609c64d0d2130462958572981f101425884aa981b15442b946118cce1842605c50f07a20ea404483c298131a2c32f45d38a1e094428d85d30d1a197a603c5690ae9301610d82628c9b1a043264251841209a41284c038a0e0c4c17d46538ca6140a600c5030c6a199c32b44fb850e0bba122c4fb0a02147412283cc97ff083414382f68ae715a42b94bfd898e2eac2644bfb892a0f0c5fcc62f0d1a182a5fbc12305b9175633385d497eb075c28981d897e7010c0eb8513067d0b7616e804f0bce163e32e858e97e30d5c1bc4bef8b3e1a1c2dc44a7880a129a5f6c0d501a614f25f5c28b05f52fa629c853b08b110fe21f84430a792c3e1c8838d161d2f9e0d682b703952f9606880f297c707bc16d4be181a204bc079444d88a2113429e4bdf872a0f9a5eec045073201921a3c0d1056203ca047c02d011d0cfe0fa8bdc866f0cdc1a3833f16892f7602181ad03b11816342860497b70bd4299849a97b30e8c0324bd78a6a0bbc5eac6710d0217ba5e9c14b17a30cbc5d34bcf819e03da5e6c059090d196630985030b0a19625e5c1450292008a5e4c68d0bd52f1e2b482870aa60bdc5d98574978b2ed425b45838d1a18f21f2c5830d1d0f7e1ef805d07c92f0e1e78bc187520f0a205c40b09552efe1e784ba974f085418882fe8bdb15a45d385ec846f144411b4bbd863e08f25ddc28b05752ee62d586790b352ede2b483b10ae614ac24a4bb58d1618f25d9c68f17631a242f64237811208da5d7c28305dd2eb61e784b697570e7c27a4ba98ad218c45d3c5830d1e15ca5d2c569041215d45d1c5030d1e194e344865297430a1c17a4b9f8ad60fbc24a468b8d1a1a2a206c5850d29102e205840d00451e36106820b0f19) (ReplayFast.packedGroup 6 0x2d426d7c1f316a6077c00e81e5164e076426c8ce681b303641724d919b22282a6d5cb5303ce369206cc297019e292c06b8ab101b2031c15b8dab1b5b0d2c5754dab8092011c0a880e90b3e16e40cd4da98776369e04889b89b4b07645934da3881e10546d0c36b168d367e1ab839306d5121e1ce84869b3b02b41dd808c9b3715746ccc34b1681310e0898c4301fd365e1ff84a89b2b0eec5a78429168d364e2f485ae9b2309645a24d8f80de363605a80909b1707940f08b4105622c5a6c4c0d11979361e007801300c936160d88294801b003400880649b072fb407a42a9855214f26c0c039185935fe1d080c307c135f61d08d7b88820dda6bcc42906d52ffe01e835317fd35de1d183e899bb046466e41a180e601d42854003804e06842dc85bb0b3e163400180ea9aeb093c04b4d3783ea34da6b1c0271ac535ce013811d071a358a6b8c0b5011d35be1fe8462805b00b405e806486430e841f04257864215c2129c25304ae142a6b6c05d012135ae21c80fe8197032c14e80e88c5318a423e458b8b1617a416d4d3d83d60b0c16d4cbd826232f25e6c05d179932c60f08cb0840b08140ff84c698a302bc69e4bef833a2fbc0754bd987263142062c0c517b135a601583891855359e1cd842f06d525be03680968ccb19944b7815512e9359621581248193044406480fc9ac730ac2d080ea9ac300c4016823e8bcf30ac2ae85e705bd357e098842b091d049609280cf01e9357600880510121356e037809c9ab304b407c4d5781a203da6a1c1251a8535562d380fc9aa7005c0484d51822603fa6a7c6010b593536280849a9a970fd424b4d49825e03e26a3c04f0bee0d92178c68f17620bc269ec58d1a79176e2ed8272850b10ac1424d45876212622c7c58f08f918ae1c18353082a0dc423f85f90c55350e06780f29a83137c0ec4d3f8b72167c0744d3d8b76067a69dc1f903b134e60678125021d34de0d681ca9a6b093c5934d338522087c17d4d31825a03ca697c4e7189e1382696c4c904021312230c461021d2c860988be48453275c590822916a134ae2388cef8a8e33bc25c4d29808200fc0c9440b829630640a5840b0605306629d8c188817142410f82210815349e631867a9a4b155c30e4d238aae0ff429e4d1b8cf6158a346c6370d2a30322c1c5830d1934066868518989318ec28c4c1989560ed460c47298b1a3122393c4610296142418145958e5a1cac189872f0a8e15cc34986950c22161468084e9098a15c42ca835f0e4a0f5c3948727096d34063958d1b0e4a34042cac50f0b29348603882fe9a3f052c17e4d1d895a15c268cc3b1079532fe1098217197d1c9e23887268b2b1cac397872507ae143468d85190a3a13a427784c506be16542eccd190c1516561de83c7075e02ac139808b0b2a176268dc65f1a331a2c67e4d178abe34561af8d1389d21312688c5df0cf9104e2f086230ce20a8c20985629a1f1584686c6230cc5342e32885ca9a130d6c1b5835708b1341e14085929a0b0d7c1de4729895a0ef41d687289a071434680c3d70a3133fe10582ee99fb151c2b94cfb847608fc13d809099f314e415a4cf785162eec15a812f01e933d6261843499e7072411d4caf995e1a42678c42f057919ae2e8866a99df2ed42b94ced981215ca675c01d002e04246544ce9821e339e06d80d90a7933960ea851304bd338e20a80c901d93386148821f0601337e01280ad0afd0dee26b844706f516260548025007203242c4859f02ba03aa66ec0cb02a203aa66dc0590121336602f848c99af03141f44cd581820f9a004c0fd0012074a3e5ccd508e211ac3e54cd58fa6119c3ed4cd3826a1232668c06300b60f9a170c2e1069d333e08e80c90872040217cc0dd00e20be40a74ccd851e0b92665c0dd0a79332600f8376998f07d40eb4cc581a203d2661c45306ed33060388090997f0a3c0114cbd885603d265dc059091932e62b68cb70a5b19542f886930a5932de2948531196b301c5d982ee996703040484cb1834e06fa617c033185d32be3118560995b15ac2b489389957164c33d4b5d95de2d7425a8b589953101c22e4ca78c461a420dec1a703790a1609880f883730a140dc82a6994b0a4c1804ca388ce039c1f6841a994302f404a420f8112083c2c046178c2e182a64fc547180d32760db835f0991326e02c80f498e70a043384311862231ca64cc5490ce1325e1088262992b0fbc24b4c9383920aea30ec28b0c3a2faa648c3e50931323e2ab853c991b13f424a4c87865a321a21dc4690875304e0e484c68aab304c2aa4c8b85160bf2644c22105fd321e10d8c66985b30b40cd4c8580c6017c2474c8384fe0bea21ec36d08793206284823c98ff13a42634c7d80b20fa263dc28b056d31e60e484c898ef01642474c758aa2119c6038bb5097131ce10a82fa98e30a2c29e4c6f8c6e1a546034c6d842a319a635c21f04421002634c073011d319e1878bea86b70d6c1b54c65865a2f6a631c68b0ae5318600c829498bf13a41b684e098bb18dc24b4c5789c213942898c1f18ae075a62dc3ff0861316628984e098af06b42634c5186ae0dda04cc21d0132098a627c1fb03ad311e318849497ff0d842fb804e97f7181c33d45db8bb6162a5f3c12f01e52f6e10d82fa978f0c2432e4baf97da03ca5d0c10104f3169c2bf427784f2)) (q (ReplayFast.packedGroup 6 0x2d04673844b1b6d00ee00e803a81b303640278a810026003c26f84db16960e8c0838064807700f401d8b491b562c9a26dc04f1502035c5588a4b016216245a6812b074a136a2c4c0b102a204640638415096a2fba26fca4b009e2a0406b8ab102a204640ef8047018e007c02e8059013e136c5a684151ac600f45a48cc316a1136e525804f1502035c55881510232077c02380c709b6103c6b1848d007a11245a444db809e2a04245c48b09ab11145a841e1882a123c5a641df809e2a0400f837d03c22d242618b4707122d342248376809f007c0ef8b4909862d1c0278389070e2d34240cb4b077735f45a84361826a030c6c3404f83be2d2402782cf873207ae00f8d7b16a1013e0ef8b4909862d1c1cc8a4b169a10540f582cf1682013c20a83990222031c00f836106ca17f42ff85f70b4e189c2d28ce306ee10dc08082d108fd0d8600b809113720eec6bb8b4a809f10540888039004e011c0638013013e15fc0278c2b1ac6169c31685f70b420d94671836115d605744dc80c1169603f425a82d109010b3e16783e780b20b921b0c059005a030c4dc83bb16950b3e0888047002e003c5ee8091026626e42c48aea83d7292c0ef8b4909862d1c0888039004e011c00b800f052e0a3c0e48ce3056e1684615809f17ba023c09989b901522baa0efca4b03c2077c5a680d90222031c1a9841506c637042fe41e5818e37042ce41df83c2077c52583a509862d1c0f280fb81f6004c007801d013e019409b8135168215ec57582c303ae028c6c841e586a60e940888039004e011c00e804f0bee0d8c207848f074a03ec02c8137168215ec16181d7168a096450583c907cd07861bf80d883bf292c0888039004e011c0ef8b4d074a130c5a3835303ca078402785f706c6103c20141e18026003c0f041e5874a00e402380c70026003c21b81010b5a30ac0f0c09f00ca04d457580a9016226e466a8b4a83bf078406cc4c3168d01360888039008e005c1d18b4b19be01266b689b8808f013406c8a81008e2d040f98b5300920e641d2839f16922d345a381df1496371c16781e083bf011c5a081f316a6079459381df003a07aa024c047168207cc5a981e5164e077c00e804903d736e45f64049808e2d040f28b2703be007402481d883c310541a98ccf1a9e0d8a024c047168207ac58b81f316a6130c5a38a4b03ca2c9c06c8a810092132c26d8b4903c22d346e3843905ae18aa0f0c047168207ac58b81f316a607842618b4703ca2c9c26d8b4906a6132c20180d91502013402480c7086e0dc430485b101fd07b609a802c83c3004c007801d002e10045258047168207cc5a981eb162e079459381df098610d40ec8047168207ac58b81f316a6130c5a38013001e007400b8401081e0794593804d0996136c26c8b490a7a0d4c06e8363156217f42fb86050b4a0dc466e843719a62baa0e6c4d509e9011e0238b5303da2c5c00e81df03c2072c0f38b2703ae084411e81cd002e2fd4262836919b6361c05a8339192d07860ef801d008e2d4c0f38b2703b207b458b8013001e005c0e68401081e013402480c7052e0a3c07782a91a46292c26f80ed169216742d0860103c22d3409b848d00ba0e741d08b4716960d4c1b08d951b4d07862d380d9150201240638d6a808f004c007801d002e073420081df003e16e4525804716920e646d58b2703c22c5c31482a906f633d2314cdbd19e916e60778dc4808f004c007801d002e073420080d91502077c07085b9052e36f45a68439086a077c0e6840f009a0124023839f1b7a2d34172805902662bac6df86288b7303840e6840f01b22a0402481df018e03b42ce85a70b722d1c6668d6b1699333609b8dbd199a130c15d45b9818e01240e6840f01da1684300804d06a60d8a0e6c0d9150216e45a481cd052e0a3c69f8d8b14960aec2618b471b8e2d346db843f16a1371e1a9804d0092338c20a85a10c020d8a6c5cd3f039a0a3c0ef801d01aa362c29e8b271b7313640ec4d3f803a16e46dc81df16a6079c59381d90aae132c0e680d903da2c5c1588a4b16922a0469f8b471b8e100c5a64dc7809210e4277862a9a7f2d4c0f68b17039a07241588a4b052e031c00b8dc300ba0e6c1ce8b4b169a023c4dc8dad0092011c25a815d1a7d370e00f836a839b077c00f81cd098a0b94030836a839b16e45a480d9150201340ef801d1b7a2d3421c8dc303b22c9c0f08b1709862d1c1a98dc5149610541b185fd0c0a169c1b881cd199d371609782e49b8703645408b4903be36f45a68049008e031c27882e500b204cc5758dbf033e16dc6e0c5a71ad536fe25a83e787ce2d2a6dec13705c936e60ef8b5303ce2c9c0ec8bf509c136ae26d81d89a7f34fc0ce4d41886e0dda2dccd41149616e46d64d4183be00740978bed05ca362c6a08b268b7336e45a681df003a007c2dc8dab1b7a2c9c0ec84db06d613126decdb9169a16e421b804d0092011c0ef81e703c22d4c58b84c3168e105431484b516962d442268bdf00b23332314c629033d36ae0ef839906e636aa2dcc0d91502012402381df003e36ec0cf85b90b3e3324030839305ca2d1c14b8ce29b7712d45a5839506ed36e609b8397091611045a84db7826e36d61d2848c9b5f055c094cdb3137103660ef8daf168204a406c4c3f8026003c1cd8c3e9b6702f40484db182e6) (q (ReplayFast.packedGroup 6 0x4ce0248a8100762d4c0458b4d009e292c06381df02662bac117817d81d605f42ce422f872206f401c8027008e0e6c5a580b1096a1ca20efc01f086e10e45a4839306ed04ce1178b4907260124540803900762d4c0458b4d0722013c5258047018e007c12c8b410266077c6c3425996920e4c1c880c7003e15746d180eb189611fa117c049150200e401d8b5301162d341c8804f1496011c0638017003e08bc12c8ccf0b52169c2cf80eb012226e466f8b4b0736368a12cca4b00762d4c027808b169a2a0401c8049045e09646a989b884b3007401d8b531502022c5a6804f14960b7c0eb8361015a02845a58a0b187e09640998b4505862d021b0c0390722009c023835582fa15fa16fca81164e15ec1638336859f132c2668da4845f0e4402380c7003e01740efc09f026f368c6b14049950200e401d808b169a013c5258137169210e40248aeb045e2d1c0ef80b70186282c1e48b4a845f022c5a6843900762d4c1c8804f149610541a983630bfe189c6cd847e83bf077c5a581eb87360f820efc03b16a6022c5a6804f149600e41c88047002e02444dc8cdf02fb169c32d404996a62d341c8801702ba01240be41379502005c09b805d072a0e4c5a58b471b522d440ef81e58162069c57541df81162d345258415007200ec5a98391009e009c0238d46834f029c0ba8a0a826f2a0401c803b16a6022c5a68391009e292c664843702fa04dc575417d804e011c00b801f02a205740838ab113722d2c2238da3096a163a09bccc9086e2a0401c803b16a6022c5a68391009e292c0138047018e004c00780ff0b5e16b42d885e9185618b404f806502662d042ae847f01ce0b7a07dc57f0b4e03a66a080fe8117022c5a4839703d5022e0748b4b0116027c190408b81162bac0748b4b002e292c07d810782ba32cc4dc40e99496022c57580b116a203ec0a88ab102fe03a207dc03d008e00ec5a98385009e292c013808b185a2baa045c0691696022c5a480ed96a205d4074c3c91415022e5a88397026a1104246406987420d82027ca4b02362d0408c8dac809b0f245a88183141500ee525801300d200ec08c811d15d603b45a6403b80d201340278b171496031c009800f020e2d341d2803b00ca123405a80c1086e282c5a580e90cb6022c54040e98b52167c075840f091d00ee1d2803b004e011c063812b026e2a045a0829d01d216742d085a7059e2d240be80fb18560dbc32d417d818e03a46aa859c820f292c026803b00d2007c0838d53008e031c04f80c11ae62d2a083c40f03bd02361bb8b4881171124042c3c9169101a652580690222047408d8107150101a64dc8085009a292c0638013001e007c0758069013e02a405680a115d62d2c50583a306c201945a68127011a2d2423e808a811b0794540408b8026003c00f837702ea33aa034c9b9010a01340638a4b01d616842cb859d0b4e00ec0278b17004e011c00b8013001e007400f894f1ac60df4046817d1ae60e241c18b4716920dac200847d19ce14f454080dd156236ac0348b270116069c117800b07560ef4307835507ee03fa0beca4b009a26e4042803b018e011c6b1837d003e2d340be8b4706d610a45a7417d803e0dfc1c384811691023601d80c7008e358c1be80eb0b4617a42d085970026003c00f808d00d2019c5588a0b01ae037c06e8a810a7a122c5a6837b16920e045a580bb00ca04dc5a0829d1a7a05f45a2448b818e011c6b1837d01d6007c0f28b4908fb135c1bc40859496007c2078085169a077e20a8b4701cb0e7c1b54085881e01340278b1714960e940428a810256122a042c111074a009c06381ed15d602a404280e9053a2d0409b848e810b00e41d28047003e168461582cf16920dfc6d0404d9496021420780e50b4a26e40ab8ab101ae2a0402681df169a07b609a848e83bf01340dec01f1b4503b61d281ec81cb03942078027008e031c00b801f15d605440ae8ab113722d3c06b8447150200e40268da3169a35e45a38cb316960e1c61585ad1aa210dc20140859496009c02380c7002e077c26f8a8102220214575815102ba2ac44dc8b4f01da2d340de8b49088e11f41c68cb3169511f60888039004e011c063801f185616f42d68d51086e36ec0cf4447813e33020dec039070610e46b585ad0b6230ac316819908f903b657581110072009c02380c7002e007c6bc8b47059e2d241bf809100b2027c61585ad091a10dc6a840859496077c26f8a810222013c58b8027008e162455880df01ba16944dc8b4f010a361c04f80c3169603b45a6848f091a3654214853d168e111c1c38bff169103b60618b4b013e044401c8027008e031c1c68c2b0b4203b414e8d98810b292c02781df09be2a042d289b9022200e458b8027008e031c00e813502662d345a082bd053a03b42d085bf010a06f459381e51b562d22042c047010a0224615886108f221922d2c0171b65162600b8dae89bf004c06b8ab102a2055c57589b9024e00b20efc05d009a077c540404d874a2d3408e839916920df40638dc10099077e00b80d7156203660ab8da6809f292c00b804f1502035c55880d915d6137c6d781de89bf049c20784c3168e10545a684db874a123a0efca4b009e2a0426d803b01b22bac09381df008e031c00b8013001e358c04f806507462d2c0568da689b7047408d8107969a) (ReplayFast.packedGroup 6 0x7f40e540e98896043a06fc0c10129036e213853c81b310e4066810081af155c27240d5843a096c03c40cf817e012a065c0c11981031e283823a818b080c06240bb80fa01ec285408d983e0762045c28d004502160d68cc680db0ea41de406980ba32ea027c2650a0e0972026c4c10ca1012e038808e8093085c03f4047841a199a007ca23172a0f245c8400389621292000c001001e2d240018a8108a62d42000c01f0002018c046800f80062a04000805f00c6003c1c18b4d091a112c673400f80062a040678a4b01ae2ac400b800f02ae26e4659804d1695003e5a880031502033c5258027008e00f4007800100922c9c0fa8b1703f22d0406b8ab1019616840be8c2a80930124505800303062a02024c003150201240518db115d501260018a8101ae2ac4036803d001e033c5258027008e16342cd8d75168a06145a8400f80062a040678a4b0002017c031811d169a1354246400380060004031843700be003c2468b4c8077037c665400f800610dc0008063003e10e40464003801e000c5758001018e2d2c01d804b0222045408b8a4b16822d340fc8b2700920cdc1638104809300040ff8b1703f22c9c02d8063002e007c2d785a90b8217fc0248b471b520d94658840f052e3562024c42d06d500ee01c800100b6011c0638017003e00ec52580d301aa01a407f85a7009100ee0018aeb007600e432d85ad004e011c615800100c6007c1c7838116a62d242798378800700e4023801f0226000c55880df01ba03445258027009e2d2c058806906a9013e0018ab101a2292c08980c7002e041c6a885a90b3e03ac2078085009e2d1a042c40f0002017c03181e0809f00040318dc28007000c5a5800f99a20002001c0390226031c6a885ad000600040318047003e02c462184b5169a2d3c0078d79168d003e01583871855000e000805b002e054c6d34001808e031c00f8001019e2a0401c800315d6044c0278b4b0176282c051808b169a003c06089b9004a03645a480db1aa216b4615837f010a2d1a06dc437179a10ac5a740d9809e2d2c0458b4d003e0eea045c0d900062bac05d8a0b0146013c5a58001019e2a040898039008e031c00f808b16922d3c6b38b471ad216b4074408b80062bac05d8a0b014600040678a81022600e402380c71ad616b46b4808b168d03660018aeb0176282c051804f169600040678a81022600e402380c7072a0e841cd8b49169a2d1c6b58d690b5902ee0278b4b017603646c789b881b300040278b4b001e2d340458b47019e2a040018aeb022603445588039008e031c00f80a902a603640ce8d690b5a03fc6b584371b762d22007c013001e04c41d0806481b3022c5a3802b0002033c540800315d6044c01c80470b7616f42c68d6906fa2d340988d868117013c5a58001003e02166b38b4e809f000c5758001019e2a040688ab101aa034c0238017003e01a402789b91b1a282c042808b00562d1c000801f07260dac2178b4e8117007c00080d301aa01a40018aeb0162033c54081130072011c063857f1856169c2de80ff086e022c5a48377072e2d3425a819e816f0e5c032408b8002033c54080c700062bac08985a701fe10dc07e8d6b169a2d4409883c91416061c5a282c316820b94077840280d30df4045404f82a60094058802d82263602001c00101aa034c009801f025a000c5a5804f1b0e00b44dc806901170e3c1c6838116a62d345a4837b0a7901a605b8a0b013e02140678a81004a00e402380c7003e01a45a6811701f501a66af8b4e809f013c5a683971692000c0768b4a809f0df40018b4b0002033c540803901a22ac4023801d003e045c0278b4907262d1c0158069086e2d440ef857f0b3205d40bb8a0b168a25bc12181d700da35d459340698056033c54081170072011c06380ff0b5a00ec615404f8002033c540811700062d2c0638dc1019e2a0408b837d00ba00e402380170093337c6d3403b834e2d42001c001025a033c54080c70026003c00e8069018630fc5a68065168e045c1be83a3072a2d4c5a4843906a635ac2d685f9045d000602380c7002e004c0078a4b00762d4c027808b169a0e4402480d715620794001812700022d2c0618c3f00ca2d1c1ca8415169200f406c8d628003292c0458b4d0002007c06d805d1b45036e52580490006022c5a68001082a2d1c0938013001e01941c98b49079204ca000c0030092035c5588a4b002e36bc0248003024e079401d8b5301162d341c8804f1496011c06380170026003c6b180eb007a00dc00085a11692282c2cb80b700ca0e4c5a38d9d0251000e0f2804901ae2ac401d8b5301162d341c8804f1496011c575815101b62d2c25a8109168e1054001410981ae2ac40a88391008e031c0848d63007a2d245a8845317b1042625a80d7156205441c88027008e06f41c98b49007a1ca206dca4b0092035c5588aeb02a2079401d8b5301162d341c8804f008e031c00f80db073604dc009800f003e00f401b8b49141602ec1bb810900c9036e0f2804901b600ec5a9808b169a0e440278a4b008e031c5a384151ac610d4351418383062d42117c2cf06e107960248b5102fb060c50580a302e62baa099c16f1415012601d8b5301162d341c8804f1496011c063801f150200e40248133168e10546b1817d086e10e45a88b4903bf0ddc1ca81e51695)))) (q (q (ReplayFast.packedGroup 6 0x82c09441ad8a7e06b40d888eb11162324275850d057e198c23f42bf89d615343268623099e0b042b041b18362238c4778abf19f906c644588ef035a06c446e83ed19fa10ec34841b1911623bc0d6832b101a144c36c86db0a7e103c2ab84e1080a12c41ba8d9f184214f426284c90cc613a40d8862303be2f2c12e8856835b23bc64f86930c7606b447584eb1192143423f41ad993e1a3c31886a30ad2327c34881ad0d2618ec61c41ad8c46222c2a6853f081e100c46e83ed08d20e7c39385a712be0b3415f827f09d2137c59c831d1826131c20e80e1035930e620784050962155c29e8c2118ae2fa4231812b09b53086464850d1b3e306e2fe84c498330ea428c8c5f07952ffe5ff84c10ef510ee3128623073e0b0c21d44e18aae12c4202846308b2138408584da980317d417b4bff8ede1dec275860897f717bc0c347278a7e1c9a5cfc56d107a08345cf4bf3842233ca5f7c13d1a9a0bda540cd5701ee0a4c17e44cd8ada082c1d484cc8e4f0fb4234895f0ce11a360e884ce8cf7052c2588c190e4d195e34686568c3b0c5c30e455b827a22041848c95027a0fbc2b580e70ab5196e05d814e8c2b15ac2b9869115021a3a27dc30b0416143c27d46098a7e0fb432d460787da18222e8c0711b6516d631186030a7e345c21045358b26187c33d8606895704e4255447786120c2c3cd41bb88d22f742b7896282cf022407385110a7e11d423b81670c2a14d420883c682cf02242da85d102ce08dc26c81bb18a1107623483ed0a7e180c3118bef08392fc6194820d19692fbe68a85a697bb14fc1f684690b2630ea5ebc2690a352f561f28496979b345420f4ba38a1e14343e24b9f875219425cac95f17ad2e461f780e70a7e0a0c09e83090ab6126c28084fd17aa0bd25a9c507047924b629f847705b2158a2fdc53f10fa24b4073857a8ab70a0c29f86330c7218dc30185e10c9e106c15182f50ab613fc2fd436f83960d941b74b4f83ee09f25a4c3d110c12d1e0488240968314241d983b51ac2008a254c093066e01d42544b278296129e25884a68c03103c20189130efe24bc044846913a500c6258840508ba05e4300402f806200bc15d4b178112273255fc3e5173d2a7642b8877050e0fbc4c54a818ce218c4646498b8ad2262a511c3e50d09262e4a7867112df1a44603494f89fe32da394c191031a01dc04e4723873a123a26fc85709be222a351cb9f11c519de0db8c7e8ceb0f4c24045a181761682339c163131519b61cd8d2e8b070f4c2c18b9e8cd71534683465b8a9632ac2d340ff96ee15bc5c9400b801603fa324c63b0c8500ce0198031099118b63ec80d70fcd18ae19083a118ed0fde27483f68acf14fc30186230ace158c274852b187a13122bdc3ed0af518a61d886548c4f130464c460988d2181e2d384179a2a105a2d4c1c9099216a464946058342024a300c25d0a7913ee27d82f484bb0a3412e45ff811614f22fec4e908fd17e628b8b8a8bef055c4d345e9827a3252273c043008a139a2e3c1d30b8e16b2209c54d082517061d683c288270a0420944cf89d6152426745bf97da03da2dec3d100d916ee026865e8017002c2d645b992ae104a2d8ccab073d169e29f85a685e718c45d8849b0a020bca1cfc53f073d16be038814e8b530d7c070841e8b4f152c33b45a58cd614722d1c67d06be188420b45a18076053a23fc3d10a3103ee07d847e8b3f17bc24d84fd0ce10e1e0e480e5003633ea1c2c211070e0e1409b823a8b3b367c697459786ea139a2c0c5c10b0116262748c128af711a420d45038ada18cc31c86710c9e13fc17b44138a7e104a1dcc3b90a3910ee2a5843a81cb31e40728c1289f714c432a44df8a9a31ca26cc0890a2208d226aca5f13aa057458044cd8a221952265c16316010d661ac83b6825f04bc66244a5842a0a2c18a830086c707441b1448b84360bfa240c63b0a3911fe1f7844a88fb2afc57c81531395112e1d6849a888f0684048423f99f601c411f4427817e025220ac67d0bbe0a8a1d1c3a315d50fde68284c487c30ccc13243bb953a056c4cd43a39372054c558439f8a9611a42b1439b808a0dd401143959802126a1c7c6070cbd0e1e11e8d8f009d0e1611e8d8f192d0e06697850506b90dfe020803f03210dee6cf8377898a0e641b54371811a34dc26c84c686df13d4263436b9a5a13d426241a79a6e069c263436586aa018c1cf81cb098d0d8e2a484eb099e2fec2b043618ad60fbc337422f89d608ba1aac4c91a5a072a1a9c3ad0a06195432786350ce50d1e60683f5188e1a3a19bc07101250b7e328865e859f0b342b0426584362faa12ec53b051e306c255425b995e327a12cc569041a0ca432a85f10c6a0bdc299849a848709a41048d0b046908be687851a83ff00641098cfa83fb024c0398d2083cb0cac0ef8ca7193d0786141830719fd077e168854d0ac104262b48108839b0dfc5ff41bd875a19d2094c553025106b60fa866c824f0a1c09340d9822e03620d3c1fb039903a609580e8833f0c5c2b8419d873a35e20c3c56d0c910616017834683071654391406f80de35c20bec12d198902d605a8d5a826f06b45f9413387262fc2094c3270bea13ea093c20b064e0bba084c4c117463082045c28f0115041e0ae8a50820b04f424c41018a1a23e207dcc3905e903b6637849881d7) (ReplayFast.packedGroup 6 0x594184815902aa105423088710aae0f7c5a485bf1475059629f87350ebe11d40ef403181ae0cec19c8335030a0c8c1988c9f0d22137c311864d0c06153406b853f081e1a3c5d8843b02ca169c2af846500621f640e48c790e4e031c0ff8cf90b3900c601984b1006207246098c790e4e33e42788d0880631ad43c580310d1a155c3f341658d1e2ec421d82870a9a103c2748c13098e13143c580851b3e13ac5f8818702ca18b226fc0d706461d7c64f84cd8a1a11fe34986110c7611fa255c55705ad11fe23f84758a1a13a426283d105770d7c036418581ae0c8c64f8185157e238a0c2c0d70646327c34886230c061a4c31d85750a7e0cc4406868d11d630e430388dc82fb0c2c26c416582b2118209dc80d0e5604ec3fb414d85a2039c18482a281af059406b88bb0a8e0c4c29f840f029a22bc1f7874302fa212c0738185062208be13f8614830b2a0423a884a82fb22ec2a383130da61b3c6438c6d051620043d482fd04d2143c09c82bb0cae071c454817d0c3a31ec2ab82cd045e22da0a6c16501ae22ec2a385690626103c0a687430956100c4548469030a212c07b80e708ea2524188827f17b9061618981848957059406b86cf0da619ea23ac8970e861ea40fe830d011225d2230c53f0af5105643e868d0fed06161458d1e82cb035c0b28415110206145d381390efe11845e9893688c3039c140854d0a7e0fbc2558c950cfa18cc0ef8603179906160b2841511020a0416887110e1e035c189853f081e1fac3bf8a8101ce0c344a282a31286177433583ef07da24dc33d892e82fb03440be818501ea0d3c209c05904f90aee14582bb01a233da0b2c0d70626103c0b28413174d059606b8415081e0c4c2b48d330a9a15c41b2835508ea133417f82fd0a0e142413f85390a760a4c2578d9f1a5e0dbc2b9805f0d261a44230848f0aea180c22f8bff02ca1a342fd44cd81ae0c4c2078413882615c2255c63107de126c27e836088eb0c4c2b88413184d105606b8313033e103c06b828b05fa104e0a584ae8773143413483b904650f662ba868c86c70d2415b42f3811216520a6c293029a0bf212dc041007e06220b2c82b10720fb426081ac81af035c0b288ba835b11a429f853482cb035c12d81ad07de0a1c2a6856d0a7e1dfc09e855b063a059427e849b0c6a18e4281864f064a13ec41e87eb059f09d45f9416587de0a1c2b6816484b7035c49b80d704b624bc23483ed081e100c3bf81ad050e15342b6853f059e0d8c1c282f3107a2204106832506122e521b1c92f08d2103c201877f0ada1fac185860112ba109c06f8609169a145c5bb42f388d206b414380d70ada0e14609883d09d20c944af8608859f11a41f6854d0a7e0c741a0888105a225542d8425b81ae06b429f840f04b615bc179893d059e0e14393883d11020b441b142cf89d61304489850d080a1dfc2b687eb04160c2c04482cf057e17bc2c884b10c8e0e9c25542f3835a035c12d856f0efe0a1c29f840f0aae0b5c27482f311020b4418480e7082a077a179c55705ae13cc274828912261dfc3888033051a0bcc3f5820b061602241678325107a12c41d742cf850e153417789cd0bde109c650834f0c460b3a179c557070a0e1c07281d70a0e165a16bc4c51b3e315a12dc2870a9a15b42b88305063e0c741a087eb1102082c16885b90bde191c09c84a682cb19c431985e90efd035e0d6856d081e151c06b8165115e1d0c5c8884b03770c740dcc4af0ae1059e2b685471722212c09e83ef0a7e327c348868f0c0618c45d882f317de0c2c13f85a90f51059606b8547035a14fc1938165060a0c742098a9c82cb035c2b8840f095d04ee184841281af151c0d6856d081e035c12d831f063a1d0c3d4884b04160a0c0738897027622dc0b28403037622a20b2c8970a1e1d0c2ab83df0b7e0ea41e88c0b128e196209dc0e705060224185820b0d9a1b442b6853f098213ac26685b30bc61a0c2e48165054606e42af892d07e60fc409d82d70afa11d40b383d90afd096e06b8743035a096c1948801070a1ea444b8307860e33f21d7c51307570a24270839f851a09741ba8bca860f1a4c3088c0a85131014647425b912e14343a186cd0da2327c349868f0b9e2ec40d487a9070a200411b8bc7109508de64f86930c76225c28681bf8bfa304a0d4c20b0616078465c823709b20bbc1d583af035207a40df82890b01035e0d683270a8e14fc20784df05a2104c1828309060e1c6c64f825b070a1a4427484eb0c461314263877b073e367c04280d70edd104e16883270a8e15b44b7894f0825137e0d68327050e151c26f8c9f0d261a4434787350c222ec421d879b063e21841c2850d0fee2fc40c3815b02b204e420e8871181e0e9c60b44df881e0c7435184df0e4f31e40728c1303922eac00d805b04062d1a26fc1ad064e327c349863b09be1f9c3e284eb174611fa351c31d081e1a8c63c80e503920e141c386d99b3e007c01085071a5e14e467c8c9305c603d2351c31d0ae200cc0d68327050e151c2b6840f09be327c348868f17621b6435184030e4e1f62351c557080a1a8c29e46d98f8a0a1c17b8187040e1e2c28983df0a160f442518acc8d471ad409c84b104b9137e0d6820b064e327c5d181290d260c2c308863b0ebe30a41d483d104560f0a21dc30b024d0e1613a83848363)) (q (ReplayFast.packedGroup 6 0x12c40e7854d001600c4238840f063a0ebc28683d702760dd4085830b01120f7419b806f1942063a1eec9d10c56274a1d7c31d01060c9407d84b10a9a002c018840f0dd61b9c40e84df0f92143c1d783d302762452041c1cf0a9a002c0188471029a103c04183d590ce14341eb813b1106155c16b84e907a9020e07d81cf0a9a002c018840f063a020c28683d702760dd41ef810b061602244e88165866e024c1da8c0e821700cc25884050d721fb42ab816702ca0b5c26d84d30216118a041c31d01f6073c0058031081e1ba41ef83d306ea1f24185808316e20cc440e4375870e0394393850706ea1382128c31d0ae1073e005840f0a9a00c43b2850d07ae04ec3c084ab09d21a04341863b07b504ee27583d481f7002c07d8779081e00c4238814d037621ea041c30b0a1e082c238814d0a9a0c9417b82690be217bc2e785d505ca08d4118825107e60fc404181cf0275053629f854d05a20534688856287b70f4c28c4361864a1fe207dc40f006212bc005854d050e15b42b8830506820c7c18e836112ae0b4439c88670f3e04f410580fa85cb11c429f86030c460b921b0c47107de14fc1b082f087ab340434042f7850e3132178c5930cfa187c172c4170d0108462868c2883ff07246098c79070e1c9c0ff84e91b3e141c10885611a5e0b3467c42cb8a5e1a1a0efc3d30a3907061eb850d0a39059e2588166827f0f541e5413b80521604658410187a203b628c8d15078100b610282e4801704040e0813b064e327c34a85850d1e2ec434886230bca1a4c31d861105e2153414380ed028204fc0ef82cb0e321a8434f802d09be11e423587250a460ec428183d3081a0fe425d80a30926002a165c50d075a0b261eb82bb87ee14620efc2870a9a0c9c64f868f176203b434984110a05070609d875f0a1a0c9c23f8c9e837f15040ef41a9838207fa09dc2bb02030c9c64f86930c76184409d81010ee606fc3ae410185920c9c64f868f176210ec349863b0c220404178813b0ae200cc23482cb0f86217c37081a885970c9c143850d07ae146427484c506be0f1c1de85010252056c17b42c9864e327c3478bb10876040409d87df05e215c409d87010e0611a443b81a998f20b241b3842f069206a464942c98ae2079e0e48cf118f1002e2a682c90596158c0e78117001500b62a684b9096e0f741ed849305920b2c2b281e70059124e16a82d31859104629784930ada082c287865485770c9c2a68287027a17b4076413b85e23474080c327193e1a4c31d86110822040409d8759037f14341eb851909d20aec262413b85e20c9c64f868f17621a4c31d86110a9a11a409d857b064e327c3478bb108761a542c286930c76184414387bf0a1a0f5c28c84e909d613143e8835f05ae0ef42ab85010f960eac094413b88760a1c3cb885b09be14341eb87f30a322fc40c384e902b604ec2624101864e327c3478bb10d2618ec3b488f9020210ec23487cf037e21aa234c3270a9a0a1c1688541061225bc2f0862308d115ee393838701ca072463c84df0db10eae28683d70af612fc28083aa8af70f5c25f81610785156e34a8585175914d627482b70a720b5a281ca23180d03b617b850101d913ce1d8810489e318c424c44df86620e1223ac46b096d1186044851117810fae099843485e30c14208831f063a0fac2a0846109e20bc21f5c31d063e0c1419382870a9a25bc31185e107d611d4178c327050e06c43cc8713027a0bc464f43eb860a1534193828713160fac4b786230bc2137c25684f105a20a8c2b180e1184913c6256831d063e0c1419383350252082c3cd83d307be2e0a26fc305063a0c7c2088461060a0c9c143854d12de188c2f0847585a211a60ef8677054111860d88796883f14bc24d441d8a06126a20ac13d089510460188471064e327c1f3c6950b0a0f4c25b414d8a7e0a1c0a643c593862bc40a98aba8773016c1f343ab82aa0bda1cfc55706e6116211bc18b031a0cc405a41a9997e33ca0c2c55708b9059e202855705120e7c22c40d781ae0cd40188743006222ec0c288af01ae0c8c0b3832f1115061601888bb00621b3436880d70646327c34986910d1e173c301862317621d0c44b850d075622a40c2888b03521ea411b884b061219741988800875714fc30341858062035c19688010646327c44b87430d221a4c2e786110676151c0c2884b01ce16d40d687a9042a2ef404083b908220eaa1dcc8970a1a0f141d488968757143406b8323193e1a4430186930c7614fc20f835f183506b6186820904d213620c2c03101ae0cb44008323193e225c28686930c76173c19c828b046e0ad414487a9036e22dc10483b9021104ee1af83c6806304ec29f80d7064615340c2803111de1dfc49b856d050e0fbc09e85030b3e2fba0c2c0d7065e00c42a680d7081e23bc3bf856d050e0cd419e8185080624bc1f68469035a0cc44ae894b107a057c0aa841d17f5061601888ef050e1dfc06b853f081e0cd419c89130a1a0cc441e818511020b440738309054625445cf85dc830b12c4202871100660c8c0c282890aae059412e82d702f2134c2314185927a1c9c27581d10ba61faa0b2c4b1075500c6018813b865e035a018c03101ae103c19a81b880630614143854d01ae0c8c207833d00620cc464f813b0d261a441068bf10c2215d430186230cce) (q (ReplayFast.packedGroup 6 0x9e2243c4bb02a61702004cc5d0d35001e31a86390c9e13ea002c1e30012166c04b8005000e16e2216c131085a121a081c2c302051a6e34a857888831104259468793b608b459146838246162a33dc4b70c92146233bcd59194225ea338c1a503460192167c56b059d19be1b380ef004519b6079801d039519ae0498095002e326a252c02500560f5c1df43158a660bd2148c215062a12940e4823e81fb045416180fd1b262f8a019c03305210f1e01983c6816f00cc05b465d806619b20b3c03302cd102e019840a8cb300cc33d439b80660e6a12ec03304b9022e019808a818b00cc062462d806631aa303c0331951101e019840684ef00cc13b440180661002011c0330045019601980648b8b078c0f78b2c89bf137c1958329111903f608a80fc86c70d0c1b14273814a09ca296c0d70a59134e2b584d28a930f44303425584aa1712033c0a100cd13ee2b684fa8487143c121413b8a9204ea1c0c021070107962a081e4839b00ac0e645bd8a1a16f2315c543194518a62ab84e6887310e4007461f952e0f2454d461d8516348a307c05d00b613d2304c63b0c360f4460c460787520f2a2c3cd93020513661eb86890c8a18f423a442184ea325c0278137018d006e00d801f029d045e08b811516dd106621085270831032616180c885ef082418584d90b0e0bda300c56f15f10d4e2b583528bff0a7c14e89c28bfb0a0c5f845fb8946053a2fbc30f177517d662486928bdf00e45d045ed976a33f22f4cc110d0d17961158b188bab2b7414f8af08ba728fc2fb8aa88b9325d451b81531455171e08f8a568b8b02e45a74273849209ca2dfc59d0ed116e62e380fc83a7001c0e945b38d3a1aa4005869a8b631f6404489028b570b443dd45a9896a14621b0c36110b1169e44d88ff122e00c446742dd83320b722cfc59f018116963c084eb0f05168e054811902ba066a2cfc0d712490c0e181868e8b3b035c06045978a8e14fc2918c631a3513e61fe843288ff088404e818887cf0f9c67e4469851611a205bc045016d118e1dc834e86330a2c23143038c623512132c15d139908e628682690b4a13620e8c57317660bd2060c9110a1a1df4132861303a223b423f87e901820c0c184887f063216f2060c239126a0c7c68e892303a223b4103820d107609d411e83d101810c0e49f81d1060623b223fc93f0efa0744476820b06160c0a1e3c3b50bfd0d5e134821084730744476877d027a099431b8d44818309943098081077e0d7c060857104ca184c04083bf06be2f0428887e904721322060c40f098a15bc26480c106ae07241e340c1818235da1e3c77d10fe039c0e888ed0612103c1ab847f0122016407c8a5c877f0f1c27c83be88ff103c3be81d111da006c00b80e501ee21fc18480e714b90d5e3be81d111da1fa404a8ca101be024c19b830b00b22bf400b8ac501ea054452e431986be31e2181c1291171099649f81d111da11fc49f86950b3907462cb831303a20a2c19782fc83a30c0c197887f0b2e0c4c613883b117224ec0e88ce103ba099418c87e9165e0c343be43038b2e0c4c61383190e1a1c2c19782fd05160a4667082fd05fe14e4149850704420d5469783570045087e148821f0605165e2cb814b1269165e49f82650b3a1a3c31885968b3b15dc45c459782723512132c93f04ca20ec19588b884cb0c8c1898d3306321fa4386870b04ca2f6c613887f0526051c0a5877d00460c3448881fd01122754257859386ce0d5218cc3190b260c8c45c893f06560e1441d4593917224fc2a98c070d2618ec4888593127e22e42a98c07042a2ef404086930c22244431d81018a1a04022c9c2670421163607b8d57194904061d481008b0314cc29583290bea19fa2bfc523127e119c499457d831a01dc0c8402f851600bc692457b835e088a2b0c031116914d61fb8031117d14b646a800b1141148e23880d68a070eb41a344ff986e1d1227ec20b0c8d13de194857889c318d424c44df90060c9c40744d3841a18a2265c6210c7d12e62b483a90a59128619388b288ff0c9c45c4469861e11a21eccc2307b21a4a234c32f1a3d118e18782fc882f151c6578cfc854f178415344118ab633f2206c58d0b36019a0dec511011206f21fbc8eb11e623c420688e51196151c1d883f6881b23c42a385730d2a1614349861111961d4c1e78bc3096e1ee423888d707f30c7c68e43f78a1a0f5c2b986930d1e1a5430886310b0a0f0c24c84bb02a61d4a1f9c019003a053a004c5ab0b8a0022033c067012d0fc629e803b0942053a1eec3190ae10f560968be4875f155c2df43ab81260cdc110830086eb005c02c80f285e30fd434242cf875a1952164c15d099507fe18d82ce839f14341eb86110c7617041158520829b0c24185879e8217279c58940838c6618e4338864f09fe0bd2018c10b07da020c005803108e21dc40a688750a9a241c28683d7027624c42078403063a073c31185670b6a1a0416680e10a69073e18e890707ae073c1ef8b76839f190430785ef050e0c2c1d587dd064a0b3c417410b821600c42388083081e100c005854d09ee13f44b1856f12ba0b94307866305921d9418587c9039e053443341cf8a7e103c0ff85a318f1042e018854d0ada0a1c238853f0cde0bc207dc05d18ed020e0e7854d001600c4238814d081e0f54041832301f6) (ReplayFast.packedGroup 6 0x147433086310596194a08ec11d0242048c51a441380be104a2adc467178a3032270c4670ab63032179c01909c10b7e16f82f2836706cc0ec45918e7a1d9419387488b1b0c943a3457d8aa6153c2a888aa85e70bcc3de44fb815602bc05289a302ea25aa278c57d029d138600b829489a30a042a9861483f7010c0fd8064899f18ec68144978c2218c42c2820e890f00ec29e8c61029d107e0b1816114810da65328b7313b6058c1b442298452089e20f8227045a270220fc5e5135d0da65328b7316461a1c1b442f784d20bda10ac21513422bec0b18a38842b08540af85de88330f443af43c78e860ece19581828733275c530815d16050e063bc874f064e1d021b4c29f0e250d861b0884286a70f441e988c885f70c2c17d42f38f0e0cac3d042df85be0bca1a8c35111de22ec192883c86a30d44406832b11150d46194832710010c5609e8656862304f4004400d801a361c0a742fb841614441a942f38f5a0c943c742df86520c9c3c242a7976218c409e8105092e140418a42658d2a09362c28bbe842b099452d420f875a14341eb8487093106ae0da850a81870ecc1e3406b861a1ef2016c06b083222d4197806b005a321c402828b06260c4417e87ad0272226c12684fa805b01ac016884e80d700b420c8313065e0a9c06182df10f622041d683d7035614e439c806b037106ae632831105fa1fe43cf8139083d01ae26c887507fa0f5c28683ad0ad61b0436186c5028634cc173821505fe04e40a3802306a201ac441839b03560d9c1c041ab8a1a0eb4289860909c101ae28683ad0ad6130427585190cc6198432686310c1a194c34684cf08960f0c03581ab07f6083a10ac2070a0e085410d82210f3e1fe432e8269110616ec28e42df854e030c189832f0832321c0cf8beb063231b42578139040e143416f88370f1e20f42ca856b075a0f5c26c8089105e170430e860b009a20fa16fc50d040e0b7c3f587e509b215ac1d687dd0c3a1fb4260864b0d190b7e286826905be24dc3bc83d70a3a19843068c0a85bf0eb41e8841e81870cbc20c82df190e0c6463681390fde24e406184fb10810b7e0168884854f0a9c016886682870a4c0a182fc854f0c4c1978d330832067c5f583190286088428486eb095e008c3168c7106ce1314696835d09ae0e6427a402d865e00b211fc2a102be0a920d3c3d107a6244a061c0c107ae245a03bc215177900b61898297083234cc33e8369005a099c1a4834d00ee2e9c188838504f608fc09c827f0c0633040db80c501860fa412682d1034e270c5958b5f15e20574163858d1a862a12126c89b07ae22ea0d3c29705a2069c12689c5133a0b1c0af89851a8625ca126c16302c228d45798d43058e29da0d3c9b102c22b8a061c5410186069c3bc87470eca16542b583ad05a214345968b6712a6147412682de834f069c16888b5113620142b583ad0a1a147433086310c1a112c2e0852f02c2194c582824d15cd069e4e3816115e9031666b80570189030e4ad8b7112b22744598869d15fa22d444d8747100a0eb4286815d049a0a9c2c8407786260a5c01683491a660d9466b80c300861abc35c86d500ee069a061c3131a660a5c33e835506ce15c421180c30a7a0a4c0fec0230442051c17f40c3862634cc14b83650cfa00b407584c70cf20d541b3853909a20bf405d82fa805b0c4c33e8d33052e10640168215043608841aa836506ce030c0fe82fd0526008c35786eb0d7201dc35f830d047107f614b8d3306aa0d7c30181fd02720bcc699807705f7050c011402d862619f4699829708320bec17f829309e22ef41aa836506ce030c01680770a850fa63bf83d70ec901de37583d70e2100b6699829700ee008c02180530d5e1ae436a802d034f0c3434e4077852e34cc1aa835f06ca04e403b80bb034e013c179c2f307d20c343bc87650b2a13ee1d6841e87d31f943e4850d075a16e41de42f396962dc459889d1048e1e3c179881c818713ec1f4802d01860d3a1b4c313052e030448b878307ae16d417f836909e22ef43f7830d0d6b022420d44f19982174423143698626245c06083d70f0616d417f8139083224e41d6850d04ce14742788660818b13ec0628cd706d2131234ecb6116e20b04598467d862615c420c84ae8bbf28e40b089768b1b296c52882c1148d150e0a380228a4314341eb8520847f305410a8313047e0cec5d343958ad60e5220fc50f0ad60824134851d0cc218c420f865288330c4c2b884ad08321a741898bd3124a23fc1eb876b0faa02241868239104e0cb40fe841b87be274211cc2090471106634e86b501ce106c48b85231136150c14082d10a9a106220dc69d095a1ad420d80e7052e0c4c2cf83d70b6a16342ef830d17a61fba310c32d0709180e60f81d68bbf0f7c52e45b5840e085410d87ef0b6a210220dc41b0d6910662b1867d0c42177c20c8c9d054916d6186823888371a742a180e70a46106c3208bad01ad106e30185b50a56106a35ac7650efe1e0c1eb85230f061a743a384b705a2159c320469d8d3e1a74234886e8d3b1a7423488848d3b1a7423487388d3b2f4c34e869f0b3e0f5c29184690f3e1a8e25b86430c222f0a34fc3131a391a7623488668b732fe424c448189021a4a2cdc4ad04ad13ee0308c7c86c30d84193832b0fe109e601280ab1855036601c80d90706))))) (q (q (q (ReplayFast.packedGroup 6 0x13a413384c500ee0d7c04083be837f031403683130ae212b4016821b045e13ac11688170ffe340c68681be845b13ac2aa822c845f1504485883311620f5c168828103ca308c27486930d22131c26286110bc206dc1af82a1054a058c1df421b818a0c4c2b884ad005a086c26284e9045e0794116c22d112908be40b822d99fa3024681421b805a33f401683130ae212b4062835f0a82151c34986910c4608b410d846b0ac610441688894845b0c4c2b8842306ce0d7c06284ad039e155c29e8293045a1b84011832f028e00ca116c6110b79086e30885bd1201083e1b380550a8504fe6488cfc81e3086c117403385fa0bfc01985390a0e139a019cc27174e00ca062c02d01e2151c03680c5027e149c299822d041e21841688573082e1a4434784e90bc218c42638d45036e0a840ac82a4841f00b40788547041d08be1898571095a073c19686210916144c1aa850b01760d62116c0c5005a03c42a38897041f0eb42b983d10ad504fe062802d01e2151c189806d027e212c44b8541075a0d1c45483fd041e20041178c64841f0cbc1d68347115215042a38569041e22dc2ab822f0a79083e28683ad0a8213041078139174e1ea4044830d0485083e260849b072a18cc1038c830c4d073e1978d32827f031409f8b49005a073c078413f805a03c409f81cf8a82134209fc0c5005a0c4c43083ad057618d4349844b184604e461387f6818b00b40788cfd0d1e18c4342806d062600b40788cfd0d2a16141e984bb032a11d409f86910c461784349863b0c36031429381cf10ba0cbc1078417090a147a107c4e909d6218c2ab8c5706da34620e7c5330a4e06fc16884e9098e06dc11f413f805a03c41898cfd0d2a16143478631018a01b42b483d309760cbc1d88495093214bc09c815502a6309c5d387fd04861e8a078c02d018203c444c83ad07ae049e15d86350d2617a2078c02d01820c4c03684890d261a3c34a86110c62161410783b10aa6125424c852f0272309c40d832f06562e9c3e3850f174901b61898571095a00b403680f10e8a03043b183d7075a15ac24440f1862615c4256806d005a03c439880c50e6903c60168547062615c4256806d081e150407886a10e7a1d7c14082d119fa134420b86930d220fd41fd84e909d613b4277861b0bc2188c3ad84c70ec2158c0db855718ae11ec152836d1ac60ec409f40f1805a0c4c2b884ad00da0eb406280f1193e1a4c20c82ba81e30c4c353802d05ce0c8c69983c70c42319424583550526051c1b38022818b0eb42ca8cfc80db1ddc3bc874105ce1dcc1898cfd0d261a442ba862300da1ccc64381830d1a1dd4062876d08d610443ae40c58d4a0cbc017406d8ee606fc27484c506be1d741eb850d0bb201b2045c15902b625c2043c99f0b910016124800480ff11ac31782f0809b072403f804d04fe0314349868f0c2218ec5d8808b0e2a082c28782ef0e86021c39e408b80fe022c00580c50d1e2ec4349863b0c22072438e850f024e03043b1808787ae340c28e84e90456021c26240c5811601fc0268c9f09fd022e3a3878300fe00c415782ad009a14ec13f877f0ed634743b283e90ef214341d681c90e3e022c062843508ca03c432f83da81e3082c3bf8bc905de073c32184b6818b14341af83bd0c2619a41ed408b875a143429c84e90b4a131462b835f06da0ef430b8548810f0d7c1df407f85161d5439d831d0ea2013429c87570aee021c2748c130e2e143c262835f0ae213ac1fb86930c221d2416b83d7077a12b41d6874e809b0a2c026873b00fe060c195875680ff0a2c026875500fe1d34045853f0e960c7468e87510e9213641c0408b809a0a2c3a8804d051601fc3a6873b0eaa153429c846b0eae303434880870c4a188c15f84e90ac60fdc161843d18b101fe045828b009a1d543a8828b009a1d5c146828f0a7233f434980870c3613ac1fb851318b20e6c1b6809b043a068405d83d300fe0e9c1e5408b89d20a2c02687550eae1d4467e80878d2618ec6818748809b0c742da8327064a1cbc02681ff0e3d01362da8327051616443c180310ed6143c1058087032a0c94397856d009a34741c0404d87d21dfc29c83ad0976190c31e804d0f02144c30440878b6a0c9c192872f0646021c1c2871e810f0a2c2c885b5064e1e0c018876b0a9a0c94397877f0ada0894105851107d2022c21380c505d20f7c1a4854d051608c428882250d561ab404380f1045908c6133847909da148433186610c4618c42af85710a4e12b42258380845b08b457a8a0313460b4c16a840c845b124c50889c700ce08b42cc8b1d0b6e0abc2d18a5481e3099c12a82110752197c328895305822532043c225010e271c4d182c1014626d412a896a818b08941f4878300621dac3bf86ab0d5a1abc29d853901e213a427685a518fe144c27182a9018a095457e82ab01462852078c2670a22082c29086610b9a08d41188087036e0d2415e80f104ee0df41ef82ab95fa124c5b0408b8f060c8c357853b0a720d3c17082cd05560aa41718c7f0b72198c311856508ca10d42638bfd06ce30bc2898099011516e61ed877e8b6b1d0c3a2831d0e8e0a2c67e869307ce148c39f873d07ae15c42568381075a0aea132c26519f916561eb856b8d260aee286863b0c220aea2aac55518450b2e1fe8483086904862b583d7075a) (ReplayFast.packedGroup 6 0x2d242a3820b050607422fdc31d1642042a281c4ad0ee6140c3af45f9865e0c622facb0d0bd30e5456945e7818a15bc04345e58a7233a220bc8dd11921a2447143978122363c00b8417072d17865bf8d890731177e085841f8ade0e661cc841f1352057c4bf439d94322d945488b51166a0dbe052836e849f092c1278b2881332fd404c4135826a36d4669839d098917664e18a5102ae2aea2e4c937027a23ba14ec505088d08fe57c8a3f053a2b82101c2030481009e013802512e907160e2823e88e3172423845d592ea17fc4d545d391b211ac468447191ee11c448245c58b8a11c423388728b8b21a4235886c83d307a40f785c51a6e2c722e7c24703c6176a2e4c46b08ce23f212ec25d056d0e9e03883a68b8f0f443e245bb9192244c00588968b73158c06045b78a9624ba2daca21143a12d450245b387de14f22d2c717064e1c522d1c5f50af108c61188b148b3f27244c482c5136d02b609180ac84c30984238846710590986412846b103d07560ea82608b3b2e1c5c184b5160d16563ef87d90a061f122bfc4710821132e26584b6881b15fc48d846b08ce24a208bc40d022e29ea2bec57d1625164610980228afb2e5c25a8b9a8aef29945b4829d164514b6296878286670ccc32c456b959e29940ab89da87f7042c02583fa845f287c5ad8b6d167e08bc54d42bf857e28122b4c8c7001622522b2c91301121faa2b1c77f0a9b1d0c00587508a87278c535815715a913462a184d1048e092c4b344d189a225a22a1c0fd02ae14fe29f8247049627e229fc9fd04922ab207ec0fd149209244f8452d8ed61d5c018874689731a2c5db41e18a22082c0f084b90c9e14a434b40679772019a293c00b1001147e1cd8d6e89f710a4391411984d21ef2089cbc50ae502a608c80a8816702cc27d407d80fa17ea081c1130205146e2878bd684e7078c13940ed8a1a03b227fc5570cb9139e18f809489bf0cd418f806f09bd138e38e871700161c5226fc189088a063a26ac0c10a5a167a268c24913650c9626f84d111ea0c9446044d189be2102170c2e114cd13062d986ae8927301c604851a890b0c7419a8d43031910f65c285f916ad108e3e18269102d07160e284c6883334e40c5441781d2062a1acc41706b228fc0aa8a3086b3105c0af8358882f297c58081511591103608f811315110fee56d8a6f02a22c4a026c2bd009a0ada1f7cd85052a06d411d40cf819e0b221f4cced0a390f1e0a1831901e50ef600c809087572e9c63482fe874f03440a7439799d2062a1c8c3911609058e0b1899287032d641c080a514390e061c08b58872b054c4f040c5818a174a1c9cb0d14d205744f0439193b20574531438195322dac59e8a1d06df045411742ef85160eaa174c2e905de27540a98ac885df0554177436586ca2bba1b6c22101390afe15f89f286cb26fc0ae8a4e80db34cc0a1806c86b72c345bc816113c10d660ac8aa8868f0cfc0d982b4857334cc011422f858a001201cc039045d0a3614682b8818b2e04518815312f9022e51d81631345021e0628087011619cc514432d82be05844bc42fd80c63362177c161132d0ba658089a702b62aa2171ca4d02b22ad2170c15d13b907de0fb81b285b7268c0ad8aa485af29740a88ac485930b5c1648a3e85af13540b0815f12f90b2616489a6858f2c341638ad285ab085c04e42d387a61062163c15114d10afe0ae896c84ef09dc54142ad950a2d7c1638b2a85570bcc29e42a987a60302152c02308020d72150c6490a3908b61168a33146a0a6451b429f85420a7c52e829d163d0a8614f829b0532291214fcb1d14aa0a7c5b04293898a02ae1d28200814f029c055422f807a08ba140c03d00722a52057c3d31691029e05780a68157029c05980ab134509fe13f8b6715260b1459b427f84fe2a1c1608a7e84ff0b0c1638b2c840313d410084c8845b175414d829d15bd07ce0e3823e81e303c422f40ad83e608b2054c11d0b8d028604f80a1007e0192053c0a7015202c44de40a7933602b457640a184fe028405680a712c902864d180a1140509fe05480b1014625aa13bcb4305862d5212ac50906b901e610e807904c1033652a80cd144d090e1e983d1103108fe022839300c908d62ab833e84632e6425a8b9c845f00dc4fa40cd945e0334531422d8722179a07ec247049627aa066c0cd01f9086e1cb844902561232107c22905bd08164d2815b154d080e157853c83370a6c14f8b1a8223066c6228096816f02dc1d28c5881e305ec22c40c982220b0c0648d9305b501b66448022806701b4189857100662f4c2574033865e00ca004c3ef0011031604381610cc900ce03683131a660d541b28d9f06b6031401982fd06de14e402f80f1091e080c22f817317d1080e1898d33018a00cc1b780f100da0d541af802d0afa06542b986930c22080c2ce85bd11f1080e2be81bf8ae61a542c283d3097506b62ab845e81e308141a780eb0406131a062c14b062606e4036c313039e01b4196862118ca122c078835506de0a4c107406d818a0c4c2b884ad005a01b40608877121222bc4188c2303ca1a4c2748611098a0d7c2de406d805a03141898571095a01b4424885f0fea308c1eb869300ef0ea415d406d805a031403683130ae212b40df88b3121a20d4611850d07ae1a4c30885cf0c7606b4681851d0fc6)) (q (ReplayFast.packedGroup 6 0x292c4dc8157156106be11e8241035e100467a41b18afa15bc581414d961a15bc57e40ff8c022bc2073c3d3097618fc31e8631097101fe15084ba807b0a9c347400780d201fc003803d07be24141e9892b096624cc5cb84190ade2edc5bd864501ce30ca03fc007007a0f4c25983df172e15bc5bd807f01ce17b425d40e782aa05840af8ad513c629ac660805917c901fe01688750612238201ec069007a001c4998069007a001c439807f1232039c1e9840307be24141d4850d01fe05340d8803311bd06c6184831516f229745bd8261179e35246ac8d57093a0cc41a782530311053648c847308de100c37c86fb060a0c7c2b78313068a0d041a187cb11be2c345b58b5d036209bc16e40ff83e203fc3ed830917a6237a03fc4ad07fe01a401e800707f224143ed84a907be0f4c242403d800e00f403f85c510d20f9c016846280ff0f4c01e83df00fe103423884cd19f901fe0038403172615bc5bb8309061a01fc5e988c50822238203fc2710f66052c568403d87a60f7c25683f907fe12a40038d1d04320d141a08343066a084423c847b0b3a0e4c5ae8c5b1a8607a45ec8281029a2c345b58a9904f216b4081400780fe001c01e887905e218dc34a8c0d110900f6034807f000e00f44368493110900f6034807f07a6001c1fc8d1d0f3a21941828885047200f203fc069000e09141e9849b00fe21ea122c069000e11ac12283d308ea152c320863d0d1633f443783ed05c909c60ad815902aa19dc585424580d20fe41ff84ad09520f7c1e98219895a34745c98211895a0d141c98b210be9001e034800704320f4c108892911fa15442668572843301a4003840308d6129401683df07a608445c988db0ade0e2a003c06904e212cc10c83d3048a00b447a8309000e0c7c1ef8b7a848b01a410c8271195a12cc2a885730d1e18c417886930c76186c1e983df121a25841d4803d0a1a091210cc06904e212cc1ef849b005a112c1848219079e2e5c2b78b7a84e31a7c1ff84ad07f201a425483df085a0f4c1388917090a1fba138c5510ae61a4c3088271119a302c3dd42718aa215cc34a85850d1e2ec4349863b06120a0c2fe803d0dc61f1c37281b10416143c17a83db0a3a15c409c839509d209c41378345068211f425e8b0f17ed10b61ff84ad07f201a425483df08d60f4c2b8834507262e4c098842d1b6a1312252c069093711ac1f344979186002c448449387a6156a242c08913c111b65368b1102ba27921c5c30916ed08462338484827f0ec409f41f1879e1a8a01ecc0d0d2a1614349863b0c3618442528d030b7a15246298211175a2f0c1c5803d03e2029423685da890b132c31541d18a8e0742231c8530062211a0a6c56f13c101ae0a6806a83a30c341058283027a0742225c8e9119e136447a44198d261a3c24b8694872f0cbc1cb437581260dd404a441795de2adc0a989be882b296457c815d13950eee1dd815502c22632083c9c3020e2bc2205c18d1a86179a1facd4317ca016439442fb84f6118a041c3ad05f60c2c04143dd861606c2122c2450ca90f063e3800b0f450e3e2b0893882032474005889e800f24e449987ef027a0ec40038100862b08341948cb88107149404142198a96243c18a886683ab08640ea40838a5e14a4298808286c724140058892862b0fd409e831505e10bbe633862d18e104ae1c7851880d304ac034877f0ede0d8c177819e86c700cc09542ef8a0616fa041c083093504ae2dc8069825600b4034412b87ba01a41e08469062e0f8419780c1063204ac0a38317063204e40cf81cf095e2e8c177859506c6195c41589030b620eb4454832b12822e921b1cba305161c0c418890904d20224457832b1376124c1b184e90cde13121eec06905fb0cbc17e43c1806601a21cbc14b1a52102a076c50d0c1101a626a80ed11de01a40608cfd0d1e18c420b406981da23bc03484ad18b60d7c1fc80c10f6e33f428786930c2223241a983a901120f021accc79085e324a18ac2830a82020a076c0ed018204ac18a892f0b9224dc1fa835911020c74489844b0c72193c45d8187107a0cc41c287eb061613f21acc3090506150404184151225020e2b68082862b03b4060800b115e0c544544101827a352a076c069095a0ffc21980e107f204043f5830b11760a1c0768251110103b645d80c10a820b4415185e30c2218ec2dd81a70aca0ea4076410187f2030400580c111521ea460686930c2218ec2dd8089020104ae2a385b680d3100c034877f02560c4c06080690ac504ae3b785030ae101a60958069026b0c4c2b8406986b204ac2018069026a10ac2f3856f065e0eaa1acc13500d204ac1ac83dd00960c4c0cf8b2105910d660348403198210ac095814b06b10bf66368032825701a409a82fd060a1064095839705d104ae20182fd060a106468e8069026a12cc095441985fa0c142b88403095a10ac0348cc106b304d425985de85fb171c17e84b306b10e5e273857086b304d4034840302560d6420c8d8f090a0ba21acc35909ce179a095c42b0ade021c6c783970256062a17ec40300d20bf409a84ad1a3a365c18f831d053a179c21681310cda13222e3c5c7096617fc0348135198217ec2f045ff80d204d42b78cc10bc1171e0348403064212b4060813507f2012c09c85c704a22c822e3c2c907260c741a981a70b8e) (q (ReplayFast.packedGroup 6 0x33603e8106815f001c0048033000202a66c7808d8322063c08685ae80f733041d5407581520474066407188b601142ab8071046d01b61fe84868057155c1bc401795fe0b5c563400980120d1419e8007095e0ff46d98ca10ba2006400b807300ea2e9c14a802a801300cc00440238aae147a004c02302d20f540d28001000e0024036807b074207b203dcbdf08b501b61fe832103d610d2004c02302d20f541a2834d034a068c000800700122ef45a9807b0b42196c29b8557002612bc003806d09f60a4a03ec027015d01b622d8435035e0712004c4af000e0cf4011816b00120d3402783f307fa0dc4243400980460fcc0d1800909f60d52033c3d3053d002601183f302d205ac09c8345069a0d2c000800708b6023403e839d01c6019c036830b10a22154004885880fb07742ab84dd00f90236003800106960cf4011816907e605ac1ea8345069a0ff421a848706e20e7407180e1011a130c21e40e1817211dc18687b6811b038c2bb8227170a0f5c3ca4023804612ba036c7930f2e1e74018879080cf0c3403383090b560b72011c08d067a00046948007021a350c1a2834d07fa008c0748d7f0852086c29e80e105fe095403640e187de0382011c033034a0d140468d43000e0ff421a81eb067a0004011838501c103ae11680ae80470d140468d43000e0ff421a816f067a0004694834d03e203ac5de8c8104260d9c01140eb81c615aa046c08d095d038e16f830b061a0d82046c001067a064c1a281a5011a309c1b682fe811b0cf40008345034a0d340c9808d177a0e1416a408d811a00041a28d7f050a03862a180af045a07c2046c00700020ff422d845d0aae02342178376811b001c1fe845d0aae0fac22d407180e20232066caf70236047c51e40bb87060e245c640b3810a04dc602409b85b62d32046c3f30c0e04340a7404995f62b0c0a88a5a807306c425a8b7c8047064c0868049004500060008039030205b4057856f07be02340458004811b001c25783fd07be15bc00080af007205ec0b68181050a2f845f280d1069e017c04d82fd039e051c2098c650a7203c41cd81f704fe0234425409b87be02bc1f980b9011a09fc5fa865a811b21244228419013500e60008007011a12bc057856f07be0ff401c833d06620cbc19d80b2807302346c7800707be15bc00080af007206246a18106807315bc01c408d8002001c057856f07be040c0ca817302ee068c1a5834d004234c41e3801d017202342ab812c811b12ec31e868b0136023413f40b981822204425800b10ad026e4278cfd109900860a682e3019a05640b140018ade00040c0816d0042022e66082fb066d0086257856f000200845f2842f00c200cc00383fd090e155c1b5406786120c343d04021830205b40bf817b00420f7c10a80050066069c15485470692001c21b83f306a6009c18485fd04ea03ac033402187be0d3c5f08005000e0ff401983f3090e009c2ab8d3b009d001605d832d0115000600384af07fa15bc000833b069a00146c780bf031202441d5845505550016000834d067612bc1ef856f010e040c6a18189017206ac01382750136094c1db80210b2500060008d8f000e12bc1fe83df0ade001401c834f06620cbc01380b3820e10bc1ba82a10aae1454223860f098901ae5b08a8d169609c450a40278552069c0138352807312bc1fe8177034a36cc65083ab00e60bcc03a802b870a142c29e85570a29001619c834b03350006003856f000211942228285010e05d40bb834b0066021c0ca83df00560c240028353070a09040ab82e280570f7c0f4814d0552069c2a085470a2e349c2af4001806615bc07083df0002040c1a782a9034e0d4c19880278a8e0c242fe82428003001c2b784af07fa03841ef819502ea05cc0bb8027085e00041848353000a0e141508241010a155c13f83f71116221c447824511110016186830900d61ed407387b68003068c07980d3003a05dc0b9817507be0004059844d007206b41aa8225070a077416d84c504020df4002828103de048c13c802b004a273a002cb5f055a0014192847b06a1036616180d8804f001c1ef8437004e0c241a9829f05c603f41c2815c804f0f7c2ec802703d2053405981ef05520d4c16c82d101c604f41e8889481c30f7c16683390696021c08180e117ce0aa40d381430a82151c1a9830905060a8c63185dc85bb0c34184806b0f62165c3dd42db96c62a3c50b836f16650b5e0a989d285432fb42d9422d86120c3411640b580de09d405a424b954212d4563419b8312113c22a83b90a7a0eac179809081fb0c2404280fd04fe1fea07ec19b010a14fc0ac80fc83370a84125819b14860a6452942a185420a6c14c89e8854327ec0ac89ec8503284c545836f165d09e62ed85cf04c3092c503422d87a61eda0aecd37009d055e042827f09a21fea0a6cac514ba055c4e840e3945629cc56380e3071a17ba05dca5d01760532083c26104f1040e08182db02aa05844c9410393a22b140a9814c80cf041c11685d502ba28944f78067020509e616b814c84e30dbc598426184c205540af8a2e84c32a940ac8a3a848b106461841ab984e11fc17f40bb82ba274203ec0bb00760fc427f807d035508f66a1828508b908661c6858e842334d450541f1959629840ab89d6800b283c5428005165504b60968bae83d3) (ReplayFast.packedGroup 6 0x35e06080d7005d02c60208c54805f2494058806901d6208c450832b0aa6301c349857501d2235418b88a101d6208c379832f005e0304346892081d702c40748c8711a903a617384d481c7030404cc4b1013224dc1d882e70efe244c0d385c909320aec31a4099801612c407188af013233f2071c2e70a9902c600087688147028c05883cc818710140618c0e815f241448385470ae61a4c31d80e30f821d6c36f8001063a03a44628c87065e050c2348815033e02bc257851b09d20d9c26240e986c6241a071c90705fa0d8c46240e1994e1a0206ec0ed0ebd036e39c82d10e8d036615d864281a71cbc0c1872100161cb201cc53b084a0ada00ec0d301b2056c5598a7513fa0dbc55640098086002401c86ba801300741a5800881b326ec4c3896906de26ca069c9c502b62af2068c2170b210316062872f0b1a1d5a062c0c50e760ca439040cf9a720ada066c10111a50326064874881970f043d7403180621eb2064c73d00161d8a062c327076502fe2a385530e89020e09e8082817b0c3c63d40af9a6607f204cc3e509e500ee19785f9061e051c01d40938eaa0c9c3a24019812a109c02d8d8f0126025402780190131018603080ae8177144c0ea40b98a1a048205bc32f078d02d60518110815f018c05b40ab893e0032054c3a51abd029e25a81610b3d027e009805301e902762918808811b148c2e9408b874a117a03ec38d017501ee2bd828d044501d62c38be280e30c74000406f87760e8a012c0250789005e00b820502c205544ca401d803a0842036c38f11d100e601c82ad15160b1459740678fc609a441a405f8232204201dc2b9029d00e615682c3058229f2015c02b02c205544c0402b9306056c5384027867a0cd4174401b8a8e154c00d4025804e00944ce402782aa05844c7402582b62a7a00ec24704c100265af82811689001e1de8c4e80072bac572802714f1000600380010012000c253801d069a0d0c0128d1d1aad009606782c904f60a7200ec009004a00040038009003a15c400380010012129c59084b1080a0c7c254810a803b000c1da850909620f7c59384a7080a15f426a8d1d08660cd46a183f518b6116c00e81328013001c00084b1001200e4015833b069a0d0c0c68d43010d00ae00080070072303c004802b068a320419e834b09620e5c282850907be12b46ac84d503e203ac2b580e304c6097c0b78d3700ce0082015c039001200ac14285e68057001c00084b1072e00e41ef8009095a15bc081802b09a900e601c8001034612b401d84db009713ec262403b800212b4003803902d212c4202845d08b6155c1bd40398002001c00484b1095a355c20f40098002001c01c80bd0012174401cc007000212c42568d8f007600e407d8cc1001100ee6a18d57031500e600080071b1e15bc25883970072063c1ef8331019900e6000800709620e5c0b28d8f0ade05140658cc10116016c04f827b077205e419883ef00ea0a240ed807d045d002614e8c0e800300040048025868a15c200ec45b008a155c67286068037153c45e400987be0024000857080130d0c000803900120b241ad82e917c20d3c198832f00f9002601c80070012006c590813101e60cd4069843f0815006e0048d430072029c000800706820cd418f831300360ff4218801d081611f420b818903de012c228847d022e00ec2ce805f004a12d42f440259552269c5848a7b004a036202fcad713ca054c588404b87fa350c06d8bed08be2ebc1798295026601640da8ce5013900ee06080b905a21ea445788bb03a2222a00ecbe507e6017c0e5806d0aae2ff200dc00701ee03e400e805f0396131c07c805f00c20ebc27a40098072000400380c50726006c1a08335063e0c4c00483fd0216110c243400986ca10540f780c507e603ec64281cb07f605fc0bd8441057e00241e482e08037000400384f9063e0cd41a0803900020d9420a81ef00ea0e4c06280a7000e10dc236803b0afa12d40bf817b001234dc00d403b8182035c37786f1043100e600085710072001c26f80390002001c19a8135063e01bc0c7818908a6113c6a1843309aa0b1c2da803b096a29b40a88ad680770f245844039800215c400382f906820cd418f831300de012c2d783a7011a017402d843f0002001c204843309aa2d7408683f30076155c27a81d90462145c1c0402786de280200dca0515d229ec57c836f15dd002653d823f15f228fc0648b0680030f7c00480710002006c19d840b0ade009c1cc8d4301a213c2013c00900e2000400d833b08160dfc2b78007039e051c203841f17ca08f417e853917b6104a00dc0710ade0024000807b0036179c2058103050a0cc40158027017100ae01c80af1556056c4d4401b80e20024000801b17c2177a00dc0710012000400d82850bbd006e004856f069e05e4003807b0002116c00d80710732355c5f283fd00c200ac11e407b80e215bc0048001065e050c1a78be70bbd01c62b780090002001c038833b00f602d4046407b817e01ea038c0090002001c0198071067202a2038c071001215bc0198001069e038411b8071000e00cc00d85af033a0374204853d0aae02ac03880330036067426240e186620a142b7800901c102be01c84b502aa2b62038c0090002001c057845b006601c40998376815f02bc19880090ade00cc6a180e182f2)))) (q (q (ReplayFast.packedGroup 6 0x92450d4045808a0122038c31f0709018602e806080df0ff42418373035901ae05b814b001101a6165848303e62fa2032c0390191015e044899080ab0a3c15a4045808a05540af8a2c80a70724120401784b20ca400b404189ee16045ea403987a200e43c183a905761a4c05f8572807300e41d483d107be037415d86350c861a4c67e86ab0d5a00b43ab856d0a5a34743bc8685093212dc25d852f028211ec020820d05d60bb4069833116e101061d4850d0082194c05a8052807315bc01c40538c32042a01cc31d063e0c4c18280390eaa1c7407e87830126078201cc0dd07be0c741e8834116d6036c67e84110d2615742674023865209a4090401d84d20fa200bc52f0a4a14a4298841c8013002418981b880130c4c01685710066073c0298023003a15142ac801702722ea40044017862615c4019801d00ca321c14582fd19160c0419c8509044202f403d84c309ae03bc00b401d851614f400e83390071008e019861d07fa0c4c197814318ce008c284836706ee0d72029c3130ae200cc03281b7190e0bf4016805500ae20c402980dd01f6082428782330b961a2c61188ae80cb132421785f680af01540198c8705fa143c02b883500ce24343bb820903820f5c04486610c1a17341df8c9d0465015e02a850f05fa00cc643802d0a8e33f402b8693084619d202bc3d70a1e33f420883e90d2611ac134863b1052340c30e84eb106501560198c8705fa00b402b87890656015202bc2fd0fbe00cc17e87e30f86104428683d708d6168c3eb84eb0c3a1f8202ac2fd0f4d014e41882690fbd0146408880f101a33f434980511016014c256809d07cd014e2b8831d01f10146406803b100d012e00a83f6808b2a8c0ac8a38808700a4056404187ae02e425b84bb04da09ac23d8479185900fe1e98c3509e500be47f802f102623f401f8c87092d00be02184e911fa010401784ab08e20f9a021c8910086230c00588fc8087010c4488c230d2618ec28d82910f7d010e42d889103ca23f2020c8fb11fa13ac2aa8890807f00043ac403b875a0f5c15d40358f4a002c3e9402b923e0334015891d006a208444f891f0656327c349863b005e1f34287826903bd00d63b38c87000100ae14880010ecd000e00180d0804f000c061402580060972011c003007500860018670803b000c177401780060a9200ac00302cd004e0018b408023000c32c400f8006101a006c00300c900266a58499075a02ba001c117001a0024000813100061bfc034831d0dfa003c67e8d1d0dbe106437b4009801a014c02b8069091a000c0988045007e01041e9811b01e1000e0048003022e000419e816d06310026001832f0006003412d814b0965000e08b8051002200840478001052e0034034813100a6011402180130082015402b802304fa002419e818106720cd401380a100de005401280f5197a10bc0f7801700fa00d4001802b02060b1408f80a704562662001c00900a2008419a8339067a0154011827d0005002608b8071001a12cc010805500a2008c13e81170022023c006806900a6010c01f804100ae15c40558189032a0d2c004801d095a0c9416f811919de0c2c36e4023822e01440088021011e0034034813100a6010c01f805500ae0cc4027834d0686096c05583d306b5000e0988043008200fc035800d00d2014c02b848d013612d400180fe8043045c000831b00420cec08b800100a200440e48b468043008408b80010636014c028805500ae096c05585708043045c000831b00820cf4028834b069a05b414b800d00d204c400880230b36024404f83d30041008e00684b2802b045c01f804103120cd4043400d802a0034011832f0162012c04c40b19a3a04aa04cc1230e11012e006801500460cbc09881170026004401f80410922053c0c5804b07a63574081404b81320302011c1170002004c008825b06fe04e4258814f07c200b41458c030c52006c2b9868f0c62351436587050e0e0f6435e401580e2045a006c11700a2000418e800d02da17e42588177007e0654021801100820d341a5804f025a024400e8351023a039c620400d8162045c02980010026004400a804100aa015c18e848f1a3a008c27a811100a6045c028800100aa015c006804b033d04c6028805707c504b6020803f069a0022095c053008a010402b84b1091e116a08fc6b9023e1ac2091c6cb0e0e002c36b41218902327a08fc6b300161ada04cc0990db5047638486d706521af2070ccfd0a8e038201ac0350d321a0a08dc439171d003e022804100a6015c247845b007e003c08cc1190dea11ac37641198a46119c37e41178982045c0a586a502721aa409f802c822f17e40194111867a34a203dcc7b00f503460688c7882170ea41e883cc820318d43498c11092903f6000873681a30d9c06840bd898a00cc21780bc81bb16fc07e8d1d0ebe1dfc08080dd01a61d4419487730af21a4c34786310d0a14bc28684d282031dfc06e80d30e86308c349863b0ebe0d5c17e871a81bb01a43bf80fd0d4e03743bd854f0b72309c19981390ee60c0c2b940dd80d2144c2ab877f018233f406e869281fb0c4c2dc40fb921202243ef40f98002034a07bc297000103ce271871e81e3187c4fb40ed89d604ac34640eb827a0c4434d852b0a6618dc0828501180103a61938898812f16642e181d3012d) (q (ReplayFast.packedGroup 6 0xdc2838386806f030445284e1115a143427f88bd07520422009c0fd08d200dc01f400d896200346078013031900fe4668899005e206c2a98287008e2fc409c815518ea02bc258800d031a0494022402581ee03f400d859b08d20064008831d01820cc419e8339067600fc4668899005e206c2a98287008e2fc409c815518ea02bc2588c0f004a08dc640403f866203dc07e801b08d20044060803f009f22340288035184500fe060850d01ee03f418e801b06720cc412b859b0032004401b88a51006138410688ad0752042445e81c91826005405482bc806f30dc01ac6930c761624681401b81ee03f423480190022030401a833100360f5c01b878d007e1eac61b866702521a540aa824c807f0c2c11c8129100500de44687bb00a2154c1348c071812070201ac0f701fa11a400c80110182006c1eb8035111a154c60386930c22021a01ac0c1002203dc07e846900360f5c00c831d00561eac61b86930c76070413383df170612b401a84e10fb605940068391020604bc1a7402b81120c2c4e680df16e1006e466889907ba032a00cc02b01ee03f4008846900360c8c01580f701fa030418e801108d20c94038801907ae00dc68e84b1001a0f7c1ad80050206049409784a30322094c1a74037806e237c19388ac806f030460684e10d1e2ec42b884ad0fa6236421d88a48057002400880c10056006c28683d7075a106408085730912184431d852b0a5217040e081bd059e02041338207177a1eaa015c0110942003a00dc0e91199004601688f501ee03f418e80c1122e0f5c0088139027a24e468e801b0fde0c2c04482391082008619880190835006e48b83d70a1a0e1c609850909d2303c206867a8023004448b802d11ea03dc07e831d0182230400d8841066201c43f780190616015a00dc3d70a1a0bdc00d81868023030448b83d7005a23d407b80fd063a0044191832500e20cdc3f7830b0d69004601688f511820a1c060891707ae143407b80fd0022210417b867f00371fbc2f8863b0b121462008c917005a23d407b80fd063a0cc403883370fde0c2c58b400f8012239a006c00700020cf402180110011001e14b834b067a10dc0038195006e035c024800d09620f7c00d802100560aa444c850d001e01fa015c2651a5600ba010c8c10b4e0f4c45383a90a46036425f401b806e035c00683df09620a5c1a5833d086e001c1a683d304ee003e5b68a9b001e2e12006c195006e012400680d70036008469580e700550086296806d0b0600fc46d401b80361e0c47a803f1271006e00d81be801b00dc1a58345000e068c0d285571b060af415b853b00420214006855706e6022c27240218aae001c0e3802106e6018422f404988d2002201bc3451a3a002401b8345067a001c1a681a5070a01240488073088e08ec0e1851500de0082024c345069a014a01bc049068a0d2c0d181a5032a00dc02782bd056e01a4006c1c70019013e0ca8345009200dc1fe80070ae210ac217845b030a0dda01bc4b1006e013c02a80e70b76030202ac5691219013e258802907ae12ec31e868b091215cc67e852b0f5606f4459402981820c1c01440378962069c02680370976190c31f86110c62302c1d487e5020a1ef2026c8cf121e00fc4894049868a0d2c0d1804d00d6010e032808e806f038c477402981821ea400587b6801f0b0c08a8074800f05bc0b8834d001e001c0b48173068a0d2c04c804f01a600042fc809900a2034c0008025013200a41938837027a2abc1608ac080531ffc09e802913fd00960128d1d024900a65578ab91596078c014400f868a003c042800702e205a40b9834d0346069401b81dd03ae07e402480c50002024c15e853b0086026c02a8cf90406031c0d084fe8087021402182de80930bfc0a18507044213fc0874037810a0ef410f8241041d003e0d181a5001e00340fd8c1c801f05c40b78421069a05a4245800702e6068c1a5800f000200dc69b8043994208a201bc5a50e3d003e031809b068e144c05d855706e601e4030800f08b1001e1a58006804f0144293883c800f001c00083450346009c04d4029814a025c18585d704e5009e0b78171069a00a40b4800702e600dc56780010bf2009c027804900a204f43ff8837001620d201bc45702e205bc0b983df0bd500a60038001068a00a401b823519f100de014800700020d140b98037024a0adc15e853b00f500de0148345000e00040b983fd00f600dc0218d650579010e1288000806f068c0d2817300520d14003800107fa01ec15a809d03f60d340b78171052e286c5ab8b6916462e2c5c48037014a010a04ec3fd00c6120c1cf81b280f707d4042833f004201841cf4007800e0d2c014c34502e205cc0d18b6916e600a403d809b8bca033a014c2970536350c532400781360d2c1a2817102de05cc1a681a514362d5c5b48b73006e029404e8421010a2c8c12080c700520a641de800700f607745c58cf9015a34bc2248b88813b06940d1834d02e605a40b78171068a026c04e8b57013e02544ed409f96e608ac079409d8bf22f4405b80b307560da204dc17102de05cc1a6804f0092034a04cc24f1412091c506409383f207d415a408f80721d92009c10d002501ee000807a80f3087403c80d504c501b6036802a810f233423087ba80fb03243b2407b80721cc2024cb3b16ae) (ReplayFast.packedGroup 5 0x15fc0708cfd1a561b1c36484ef09da1a440cc81970b16159a008c0d7005e00440058cfd08221a4c232846b0c76227468184eb002a228a008c0d719fa10443498465011a18ec68184eb00950036185803d19f9001e01c8007001a1c62003c50f0012001400380d30a8e0b4c00e400d80720bf403e4007807200140648033190e010a002c08f000a035c01688ef001a000418e8d1d126e006404187ea800b0044112800d01120f5c00d800507be27845928ca1012a0cdc02d8059058e19b41598570800b0f7c2b7800d07ae0044112802d004a007c25780051942025419b860500ba041c21780071a26004a003c22504d200ac0418007106d00ae02f80078a260daa002c01b001a0f5c0088089044a00b400489d1135a26f4185830d00be23a442c84d911c20cc4003834f0562001200fc0250ade006c00683d7002202242888225005a0024256801f13a226b44de830b00be236c00085230276277c1fb84030512155c157806103da0012012c56f001a0f5c0088089044a00b40048267069a0d2421380050206271c4e88d890616277c291855d11b63474009401f99420cdc06f866b020d006e0db800d07ae0044044851118fe13241af83bf0c2619a428c401387ae022428885210cc218342e685c1078623a4280817c802300040088013063a0066001825680270034000831d002206a41eb850d005a00240098019114e0e1c07281ff0a0e085c00f882709fe03b4493401982760e1c07281ff0a0e085c00f84ff0a69004e006800100220f5c286840d182613a433d4011805a00243de801100621f52008c02d0f7a000418e800d1a3a1f941d68105007618d2001c35903ce0a3c1a4800319e5003e1988070801b00b42d3800f063a09440088349001a0d64679828f00050036007889b001a1d9418e8d1d121e04f43e4820b0616191c2f9863709e500463b2800f063a3474128802d03ce00440ca804c8023003c18e800d0eca347448789130f920c2c287801100260604153834f0cc2099c0ef4013801e0c7468e8011066e1d94489800d121e1f24185850f04a20a9c58185df0cc210bc21584c516fa13a42d440118eca244c007831d1a3a0034487813d0f920c2c153863f0022092c1ef8ac4802311940d384b6801f00043b2400d805a233a004c00900721d8a004c0c101ee03f40088019001a0024009800f006a15e2009c90d01d62332007c019002203042bc84190182004400c800d0af21a4c31d81c107ae03dc07e831d001e1f8c03383310055003600c801101ee03f418e80c108d2006c2cd802500e200fc02780fd03520304234803f0026229440184e1041a22b400681450292))) (q (ReplayFast.packedGroup 3 0x140038015063a34740094015883233f2009c00b0a1a0f5c3d3830b0112008c01087fe801f002400280030022001c2dd850d001e0fe4014400f800a00242dd800b000e22bc1d6813d0106005c3d4800f004d000e00280130006232447183ad06a6049a009c31d1a3a0042001c005063a00440038013081e00242a38cfd0d261a3c34a84190c3618c42c2835307be00541d884bb08f6351405183cb032a04e40aa8571020e040c001842f084e1ebc5ba8b4b04de0732009c009000a231c1eb80770d2633f2008c009000a035c0038547037600442918013002b0d4c08940138012001400580110a46035c0048005052e) (q (ReplayFast.packedGroup 1 0x1418e8009000e0044001800b001e004c00a87a3001a347402a401580120014005831d000e0fe444a813d01d6010419183850ff9004e18e80190012) (ReplayFast.packedGroup 0 0x6000400340038092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20654 : (runProg 6 (evenMask 217) (s20654,get4 s20654 0) p20654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h39 h46 h47 h56 h64 h78 h79 h91 h96 h102 h103 h114 h124 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u114 Z2784 114) 117) 126)
  have u55 := (R u56 (R u53 (R u39 Z2809 39) 53) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u114 Z2977 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s20654 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5215 u91 91) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),Z6936,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u121 Z2117 121),Z3637⟩,⟨⟨Z228,(R (R Z5402 u112 112) u127 127),Z228,Z228⟩,⟨(R u57 Z1239 57),Z7228,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2268,Z3861⟩,⟨⟨Z517,(R Z5672 u102 102),Z517,Z517⟩,⟨(R Z1498 u125 125),(R Z7449 u46 46),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u53 Z2735 53),(R Z4622 u112 112)⟩,⟨⟨(R u79 Z747 79),Z6748,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1825 4),(R Z7779 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3325,(R (R Z4897 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5269,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z7027 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2162 u46 46),Z3708⟩,⟨⟨(R u4 Z335 4),(R (R Z5466 u91 91) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,Z7297,Z1310,Z1310⟩,Z2328,(R (R Z4003 u78 78) u102 102)⟩,⟨⟨(R u4 Z564 4),(R Z5769 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u126 Z1544 126),(R Z7528 u47 47),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R u56 Z2885 56) u64 64),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R Z784 u32 32),Z6784,(R Z784 u32 32),(R Z784 u32 32)⟩,(R u68 Z1862 68),Z3417,(R Z5088 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5311 u124 124) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1128 u118 118),(R Z7079 u47 47),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2220,Z3760⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R Z7350 u47 47),Z1346,Z1346⟩,(R u57 (R u53 Z2518 53) 57),(R Z4309 u127 127)⟩,⟨⟨Z619,Z5993,Z619,Z619⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7633,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u57 Z2950 57),(R (R Z4805 u78 78) u91 91)⟩,⟨⟨Z895,(R Z6826 u47 47),Z895,Z895⟩,Z1947,Z3495,(R Z5129 u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5356 u102 102) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z7134 u47 47),Z1178,Z1178⟩,Z2240,Z3827⟩,⟨⟨Z440,(R Z5558 u127 127),Z440,Z440⟩,⟨(R u96 Z1431 96),(R Z7407 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R Z2660 u113 113),(R Z4484 u102 102)⟩,⟨⟨Z666,(R Z6661 u47 47),Z666,Z666⟩,⟨Z1734,Z7691,Z1734,Z1734⟩,(R Z3074 u64 64),(R (R Z4844 u78 78) u102 102)⟩,⟨⟨(R u4 Z973 4),(R Z6870 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R (R Z2078 u102 102) u103 103) u112 112),Z3566,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5225,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z6968 u47 47),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u121 Z2125 121),Z3651⟩,⟨⟨Z248,(R Z5423 u91 91),Z248,Z248⟩,⟨(R u57 Z1254 57),(R Z7244 u46 46),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2291 u112 112) u124 124),Z3875⟩,⟨⟨Z523,(R (R Z5680 u102 102) u112 112),Z523,Z523⟩,⟨Z1506,(R Z7470 u46 46),Z1506,Z1506⟩,(R u117 Z2751 117),(R Z4648 u127 127)⟩,⟨⟨(R u79 Z752 79),Z6759,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1833 4),(R Z7788 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3351,Z5065⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5277,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,Z7053,Z1088,Z1088⟩,Z2173,Z3727⟩,⟨⟨(R u4 Z345 4),(R (R Z5474 u91 91) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1316,(R Z7303 u46 46),Z1316,Z1316⟩,(R Z2346 u125 125),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨(R u68 Z580 68),(R (R Z5787 u124 124) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,(R Z7575 u47 47),Z1568,Z1568⟩,(R u57 Z2920 57),(R Z4776 u78 78)⟩,⟨⟨(R u1 Z819 1),(R Z6790 u47 47),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u53 (R u39 Z1874 39) 53),Z3424,(R (R Z5095 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5319 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,Z7098,Z1135,Z1135⟩,Z2224,Z3784⟩,⟨⟨(R u1 Z389 1),(R (R Z5525 u102 102) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R Z7358 u46 46),Z1363,Z1363⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z4323 u91 91) u102 102)⟩,⟨⟨(R u79 Z640 79),Z6149,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7645,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u57 Z3001 57),(R (R Z4814 u78 78) u102 102)⟩,⟨⟨(R u114 Z908 114),Z6834,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u39 Z1984 39),Z3524,(R (R Z5137 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5373,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u56 Z1186 56),(R Z7159 u46 46),(R u56 Z1186 56),(R u56 Z1186 56)⟩,Z2245,Z3831⟩,⟨⟨Z461,(R Z5565 u127 127),Z461,Z461⟩,⟨Z1450,(R Z7419 u46 46),Z1450,Z1450⟩,Z2666,(R (R Z4511 u102 102) u127 127)⟩,⟨⟨(R u79 Z732 79),Z6722,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u114 Z1752 114),(R Z7702 u47 47),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4861 u78 78) u112 112)⟩,⟨⟨(R u4 Z982 4),Z6887,(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R Z2082 u102 102) u112 112) u120 120),Z3586,(R (R Z5175 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5234 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),Z6986,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2138,Z3675⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z5444 u91 91) u102 102),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u121 Z1279 121),(R Z7254 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2295,Z3883⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5690 u102 102) u112 112) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1528 96),(R Z7479 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u53 Z2763 53),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u79 Z756 79),Z6769,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1838 4),(R Z7824 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3357,(R Z5073 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5285 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,(R Z7064 u46 46),Z1098,Z1098⟩,(R Z2183 u122 122),Z3735⟩,⟨⟨(R u4 Z352 4),(R Z5483 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,Z7333,Z1328,Z1328⟩,(R u79 Z2440 79),(R Z4132 u91 91)⟩,⟨⟨(R u68 Z587 68),(R Z5810 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z7591,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,(R u57 Z2927 57),(R (R Z4787 u78 78) u102 102)⟩,⟨⟨(R u65 Z845 65),Z6807,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u53 (R u39 Z1885 39) 53),Z3430,Z5105⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5330,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1151 u55 55),Z7118,(R Z1151 u55 55),(R Z1151 u55 55)⟩,Z2232,Z3801⟩,⟨⟨(R u65 Z418 65),Z5542,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,Z7383,Z1398,Z1398⟩,Z2644,(R (R Z4343 u91 91) u112 112)⟩,⟨⟨Z653,Z6493,Z653,Z653⟩,⟨Z1659,(R Z7649 u47 47),Z1659,Z1659⟩,(R u57 Z3011 57),(R (R Z4819 u78 78) u112 112)⟩,⟨⟨Z935,Z6842,Z935,Z935⟩,(R u56 (R u39 Z2033 39) 56),Z3534,Z5152⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5383 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u56 Z1198 56),Z7173,(R u56 Z1198 56),(R u56 Z1198 56)⟩,Z2254,Z3837⟩,⟨⟨Z482,(R Z5578 u124 124),Z482,Z482⟩,⟨Z1470,Z7434,Z1470,Z1470⟩,(R u114 Z2695 114),(R Z4563 u112 112)⟩,⟨⟨(R u79 Z737 79),Z6733,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1789,Z7735,Z1789,Z1789⟩,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R u4 Z989 4),Z6892,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u57 Z2091 57),Z3594,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5251 u102 102) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z6998 u47 47),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2158 u46 46),Z3682⟩,⟨⟨Z310,(R (R (R Z5451 u91 91) u102 102) u124 124),Z310,Z310⟩,⟨Z1299,(R Z7279 u46 46),Z1299,Z1299⟩,(R (R Z2319 u46 46) u47 47),(R Z3914 u91 91)⟩,⟨⟨(R u4 Z557 4),(R Z5758 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u126 Z1535 126),(R Z7509 u47 47),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z4756 u78 78) u102 102)⟩,⟨⟨Z773,Z6780,Z773,Z773⟩,⟨(R u68 Z1854 68),(R Z7838 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3382,Z5080⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5293 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,Z7073,Z1119,Z1119⟩,Z2198,Z3741⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1338 u122 122),(R Z7340 u47 47),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z4188 u127 127)⟩,⟨⟨Z599,(R (R Z5836 u124 124) u127 127),Z599,Z599⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7600,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u121 Z2938 121),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z869,Z6819,Z869,Z869⟩,Z1928,Z3470,Z5110⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5339 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z7124 u46 46),Z1172,Z1172⟩,Z2236,Z3808⟩,⟨⟨(R u65 Z427 65),(R Z5548 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1410,(R Z7389 u47 47),Z1410,Z1410⟩,Z2648,(R Z4394 u112 112)⟩,⟨⟨Z658,Z6545,Z658,Z658⟩,⟨(R u65 Z1692 65),(R Z7674 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z4839 u78 78) u102 102)⟩,⟨⟨(R Z967 u91 91),Z6850,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u56 Z2046 56),Z3546,(R Z5158 u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5394 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),Z7192,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2259,Z3854⟩,⟨⟨(R Z492 u78 78),(R (R Z5665 u102 102) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1479,(R Z7440 u46 46),Z1479,Z1479⟩,(R u53 Z2724 53),(R Z4609 u124 124)⟩,⟨⟨(R u79 Z743 79),Z6742,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u103 103),(R Z7755 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R (R Z3235 u47 47) u55 55) u64 64),(R (R Z4882 u78 78) u127 127)⟩,⟨⟨(R u68 Z1004 68),Z6919,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u57 Z2100 57),Z3620,(R Z5207 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5219 u91 91) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),Z6940,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u121 Z2119 121),Z3641⟩,⟨⟨Z236,(R Z5411 u127 127),Z236,Z236⟩,⟨(R u57 Z1242 57),Z7232,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2270,Z3862⟩,⟨⟨(R Z518 u15 15),(R (R Z5673 u102 102) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1499 u125 125),(R Z7450 u47 47),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R u53 Z2736 53) u55 55),(R Z4624 u112 112)⟩,⟨⟨(R u79 Z749 79),Z6749,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1827 4),(R Z7783 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3331,(R (R (R Z4902 u78 78) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5270 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z7028 u47 47),Z1070,Z1070⟩,Z2167,Z3710⟩,⟨⟨(R u4 Z339 4),(R Z5468 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1311,Z7298,Z1311,Z1311⟩,Z2330,(R Z4011 u78 78)⟩,⟨⟨(R u4 Z566 4),(R (R Z5771 u112 112) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R Z7536 u47 47),Z1553,Z1553⟩,(R u57 Z2914 57),(R Z4770 u78 78)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6787,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u68 Z1863 68),Z3418,(R (R Z5090 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5313 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z7086,Z1129,Z1129⟩,Z2221,Z3761⟩,⟨⟨(R u68 Z378 68),(R Z5522 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,Z7353,Z1347,Z1347⟩,(R u114 Z2602 114),(R Z4311 u127 127)⟩,⟨⟨(R u79 Z637 79),Z6129,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z7637,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u57 Z2956 57),(R (R (R Z4806 u78 78) u91 91) u112 112)⟩,⟨⟨Z901,Z6829,Z901,Z901⟩,(R Z1948 u46 46),Z3498,(R Z5130 u102 102)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5358 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,Z7139,Z1179,Z1179⟩,Z2241,Z3828⟩,⟨⟨Z446,(R Z5559 u112 112),Z446,Z446⟩,⟨(R u96 Z1432 96),Z7412,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R Z2661 u113 113),(R (R Z4501 u102 102) u124 124)⟩,⟨⟨Z669,(R Z6673 u46 46),Z669,Z669⟩,⟨(R Z1736 u50 50),Z7692,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R Z3075 u64 64),(R (R (R Z4846 u78 78) u102 102) u124 124)⟩,⟨⟨(R u4 Z976 4),(R Z6871 u47 47),(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3568,(R Z5169 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5227,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),Z6972,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 Z2126 121),Z3671⟩,⟨⟨Z249,(R (R Z5424 u91 91) u112 112),Z249,Z249⟩,⟨(R u121 Z1268 121),Z7248,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2292 u124 124),Z3880⟩,⟨⟨(R u79 Z526 79),(R Z5682 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1508,Z7474,Z1508,Z1508⟩,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R (R Z4662 u112 112) u124 124)⟩,⟨⟨(R u79 Z753 79),Z6764,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1834 4),(R Z7794 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3352,(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5278 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,Z7058,Z1090,Z1090⟩,Z2175,Z3729⟩,⟨⟨(R u4 Z346 4),(R Z5476 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R Z7304 u47 47),Z1317,Z1317⟩,(R Z2347 u125 125),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R u68 Z581 68),(R Z5793 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1571,Z7578,Z1571,Z1571⟩,(R u57 Z2921 57),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u1 Z823 1),Z6796,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u53 Z1877 53),Z3425,(R (R Z5099 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5320 u91 91) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1137,Z7108,Z1137,Z1137⟩,Z2225,Z3786⟩,⟨⟨(R u1 Z392 1),(R Z5527 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z7359 u47 47),Z1364,Z1364⟩,Z2613,(R Z4340 u91 91)⟩,⟨⟨(R u79 Z641 79),Z6329,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7646,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u57 Z3002 57),(R Z4816 u78 78)⟩,⟨⟨Z911,(R Z6835 u46 46),Z911,Z911⟩,(R (R (R u39 Z1998 39) u47 47) u55 55),Z3527,Z5148⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5375 u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u56 Z1189 56),(R Z7160 u47 47),(R u56 Z1189 56),(R u56 Z1189 56)⟩,Z2248,Z3832⟩,⟨⟨Z462,(R Z5567 u112 112),Z462,Z462⟩,⟨Z1455,Z7424,Z1455,Z1455⟩,(R u56 Z2671 56),(R (R Z4512 u102 102) u127 127)⟩,⟨⟨(R u79 Z733 79),Z6725,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1760 u102 102),(R Z7719 u46 46),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4867 u78 78) u127 127)⟩,⟨⟨(R u4 Z984 4),Z6888,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2083,Z3589,(R (R Z5177 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5248 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),Z6992,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2140,Z3677⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z5445 u91 91) u102 102),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u121 Z1280 121),Z7259,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2313,Z3884⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5692 u102 102) u112 112) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z7483 u46 46) u47 47),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u117 Z2845 117),(R Z4752 u78 78)⟩,⟨⟨(R u79 Z757 79),Z6773,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1848 68),(R Z7833 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3359,Z5074⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5287,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,Z7068,Z1099,Z1099⟩,(R Z2185 u122 122),Z3737⟩,⟨⟨(R u4 Z353 4),(R (R Z5485 u91 91) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,Z7334,Z1331,Z1331⟩,(R (R (R Z2448 u103 103) u112 112) u127 127),Z4136⟩,⟨⟨(R u68 Z589 68),(R (R Z5815 u124 124) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u79 Z1593 79),Z7592,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u57 Z2928 57),(R Z4791 u78 78)⟩,⟨⟨(R u65 Z851 65),Z6809,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1914 117),Z3455,Z5106⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5331,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,Z7119,Z1158,Z1158⟩,Z2233,Z3803⟩,⟨⟨(R u65 Z421 65),Z5543,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,(R Z7384 u46 46),Z1403,Z1403⟩,Z2645,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨Z654,Z6509,Z654,Z654⟩,⟨(R u1 Z1663 1),Z7650,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3012 57),(R Z4821 u78 78)⟩,⟨⟨Z938,Z6843,Z938,Z938⟩,(R u56 (R u39 Z2038 39) 56),Z3536,(R Z5154 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5387 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),Z7178,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2255,Z3839⟩,⟨⟨(R Z487 u78 78),(R Z5580 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,Z7435,Z1471,Z1471⟩,(R u114 Z2696 114),(R Z4564 u112 112)⟩,⟨⟨(R u79 Z738 79),Z6737,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1799,(R Z7738 u47 47),Z1799,Z1799⟩,(R (R (R Z3232 u47 47) u55 55) u64 64),(R (R Z4876 u78 78) u112 112)⟩,⟨⟨(R u4 Z990 4),(R Z6897 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u57 Z2093 57),Z3595,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5255 u102 102) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z7006 u47 47),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2159 u46 46),Z3684⟩,⟨⟨(R u79 Z321 79),(R (R (R Z5453 u91 91) u102 102) u127 127),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1300,(R Z7280 u47 47),Z1300,Z1300⟩,(R Z2320 u46 46),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u4 Z560 4),(R Z5760 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1537 96),Z7513,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z6781,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),(R (R Z7843 u46 46) u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3385,(R Z5081 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5295 u112 112) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1124 u118 118),Z7076,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2212 u47 47),Z3756⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1339 u122 122),Z7343,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z4196 u91 91)⟩,⟨⟨Z607,(R (R Z5844 u112 112) u124 124),Z607,Z607⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7602 u47 47),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u121 Z2944 121),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z875,Z6820,Z875,Z875⟩,Z1937,Z3471,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5353 u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1174,Z7128,Z1174,Z1174⟩,Z2237,Z3809⟩,⟨⟨(R u65 Z428 65),(R Z5550 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R (R Z7392 u46 46) u47 47),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2649,(R Z4396 u112 112)⟩,⟨⟨Z660,Z6547,Z660,Z660⟩,⟨(R u65 Z1694 65),(R Z7675 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3062,(R (R Z4840 u78 78) u102 102)⟩,⟨⟨(R Z968 u91 91),(R Z6853 u47 47),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u56 Z2047 56),Z3550,(R Z5162 u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5396 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),(R Z7198 u46 46),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2261,Z3858⟩,⟨⟨Z493,(R Z5667 u102 102),Z493,Z493⟩,⟨(R Z1495 u125 125),Z7444,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u53 Z2725 53),(R Z4611 u124 124)⟩,⟨⟨(R u79 Z744 79),Z6743,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z7756 u47 47),Z1815,Z1815⟩,(R (R Z3237 u47 47) u55 55),(R (R Z4884 u78 78) u112 112)⟩,⟨⟨(R u68 Z1006 68),Z6921,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u57 Z2102 57),Z3625,(R Z5208 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5221 u91 91) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z6942 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u121 Z2121 121),Z3642⟩,⟨⟨Z242,(R (R Z5416 u124 124) u127 127),Z242,Z242⟩,⟨(R u57 Z1244 57),Z7238,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2289 u112 112) u124 124),Z3866⟩,⟨⟨(R Z519 u15 15),(R (R Z5677 u102 102) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1500,Z7455,Z1500,Z1500⟩,(R u117 Z2744 117),Z4632⟩,⟨⟨(R u79 Z750 79),Z6753,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1828 4),(R Z7784 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3337,(R Z5058 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5274 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z7043,Z1076,Z1076⟩,Z2169,Z3719⟩,⟨⟨(R u4 Z340 4),(R (R Z5470 u91 91) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1312,Z7301,Z1312,Z1312⟩,(R Z2342 u125 125),(R Z4020 u78 78)⟩,⟨⟨(R u68 Z574 68),(R (R Z5773 u112 112) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1564,(R Z7553 u46 46),Z1564,Z1564⟩,(R u57 Z2916 57),(R (R Z4772 u78 78) u102 102)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6788,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u68 Z1864 68),Z3420,(R Z5092 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5315 u91 91) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,Z7089,Z1132,Z1132⟩,Z2222,Z3762⟩,⟨⟨(R u68 Z379 68),(R Z5523 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,Z7356,Z1349,Z1349⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z4312 u127 127)⟩,⟨⟨(R u79 Z638 79),Z6131,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z7643,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,Z2999,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨(R u114 Z903 114),Z6830,(R u114 Z903 114),(R u114 Z903 114)⟩,(R Z1949 u46 46),Z3501,(R (R Z5131 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5360 u102 102) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R Z7142 u47 47),Z1180,Z1180⟩,Z2242,Z3829⟩,⟨⟨Z453,Z5561,Z453,Z453⟩,⟨(R (R Z1444 u91 91) u124 124),Z7413,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R Z2663 u113 113),(R (R Z4503 u102 102) u124 124)⟩,⟨⟨(R Z677 u46 46),Z6716,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1738 u50 50),(R Z7694 u47 47),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R Z3077 u64 64),(R (R (R Z4848 u78 78) u102 102) u127 127)⟩,⟨⟨(R u4 Z978 4),(R Z6874 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),Z3575,(R Z5171 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5228 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R Z6979 u47 47),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u121 Z2128 121),Z3672⟩,⟨⟨Z250,(R (R Z5428 u91 91) u124 124),Z250,Z250⟩,⟨(R u121 Z1270 121),Z7251,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2293 u112 112) u124 124),Z3881⟩,⟨⟨(R u79 Z532 79),(R (R Z5684 u102 102) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1517,(R Z7475 u46 46),Z1517,Z1517⟩,(R u56 (R u53 Z2756 53) 56),(R (R Z4664 u112 112) u124 124)⟩,⟨⟨(R u79 Z754 79),Z6767,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1836 4),Z7797,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3353,(R Z5070 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5282 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z7059,Z1093,Z1093⟩,Z2177,Z3732⟩,⟨⟨(R u4 Z347 4),(R (R Z5478 u91 91) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,Z7323,Z1319,Z1319⟩,(R u126 Z2380 126),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R u68 Z583 68),(R Z5797 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1581 96),Z7582,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2922 57),(R (R Z4781 u78 78) u124 124)⟩,⟨⟨(R u65 Z840 65),Z6800,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u53 Z1879 53),Z3427,(R (R Z5101 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5324 u91 91) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1140,Z7112,Z1140,Z1140⟩,Z2226,Z3787⟩,⟨⟨(R u1 Z398 1),(R (R Z5529 u102 102) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z7364,Z1394,Z1394⟩,Z2623,(R (R Z4341 u91 91) u112 112)⟩,⟨⟨Z644,Z6425,Z644,Z644⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7647,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u57 Z3003 57),(R Z4817 u78 78)⟩,⟨⟨Z926,Z6839,Z926,Z926⟩,(R (R (R u39 Z2001 39) u47 47) u55 55),Z3528,Z5149⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5379 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u56 Z1192 56),(R Z7163 u46 46),(R u56 Z1192 56),(R u56 Z1192 56)⟩,Z2249,Z3833⟩,⟨⟨Z464,(R (R Z5569 u112 112) u124 124),Z464,Z464⟩,⟨Z1461,Z7428,Z1461,Z1461⟩,(R u56 Z2683 56),Z4556⟩,⟨⟨(R u79 Z735 79),(R Z6727 u46 46),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1765,(R Z7720 u47 47),Z1765,Z1765⟩,(R u57 (R u53 Z3123 53) 57),(R Z4868 u78 78)⟩,⟨⟨(R u4 Z986 4),Z6890,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u57 Z2086 57),Z3591,(R Z5186 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5249 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),Z6995,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2151,Z3679⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z5446 u91 91) u102 102),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R Z1282 u91 91),Z7272,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R Z2316 u46 46) u47 47),Z3885⟩,⟨⟨(R u4 Z554 4),(R (R Z5701 u102 102) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1531,(R Z7484 u46 46),Z1531,Z1531⟩,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨Z758,Z6774,Z758,Z758⟩,⟨(R u68 Z1851 68),(R Z7834 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3373,(R Z5076 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5289 u124 124),Z88,Z88⟩,⟨Z1100,Z7071,Z1100,Z1100⟩,(R Z2186 u122 122),Z3738⟩,⟨⟨(R u68 Z361 68),(R (R Z5487 u91 91) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1336 u122 122),Z7337,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2472,(R Z4164 u112 112)⟩,⟨⟨(R u68 Z590 68),(R (R Z5820 u112 112) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z7594 u47 47),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u57 Z2929 57),(R (R Z4792 u78 78) u112 112)⟩,⟨⟨(R u65 Z854 65),Z6812,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u117 Z1917 117),Z3458,Z5107⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5332,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,Z7122,Z1161,Z1161⟩,Z2234,Z3805⟩,⟨⟨(R u65 Z422 65),(R Z5544 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,(R Z7385 u47 47),Z1404,Z1404⟩,Z2646,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨Z655,Z6513,Z655,Z655⟩,⟨Z1680,Z7654,Z1680,Z1680⟩,(R u57 Z3014 57),(R (R Z4823 u78 78) u124 124)⟩,⟨⟨Z956,(R Z6844 u46 46),Z956,Z956⟩,(R u56 (R u39 Z2040 39) 56),Z3540,(R Z5156 u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5389 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1210 96),Z7179,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2256,Z3840⟩,⟨⟨(R Z488 u78 78),(R (R Z5585 u124 124) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1472,Z7438,Z1472,Z1472⟩,(R (R Z2717 u120 120) u124 124),(R Z4580 u124 124)⟩,⟨⟨(R u79 Z740 79),Z6738,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1805,Z7742,Z1805,Z1805⟩,(R (R Z3233 u55 55) u64 64),(R Z4878 u78 78)⟩,⟨⟨(R u68 Z999 68),Z6910,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u57 Z2095 57),Z3596,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5257 u102 102) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z7023 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2160,Z3686⟩,⟨⟨(R Z330 u103 103),(R Z5464 u91 91),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1302,Z7295,Z1302,Z1302⟩,Z2323,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z561 4),(R Z5765 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z7516,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R Z780 u15 15),Z6782,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1859 68),(R Z7844 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3412,(R Z5085 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5297 u112 112) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1126 u118 118),Z7077,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R Z2214 u47 47),Z3758⟩,⟨⟨(R u68 Z371 68),(R (R Z5500 u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1340 u122 122),Z7344,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R Z2479 u47 47) u64 64),Z4224⟩,⟨⟨Z609,(R (R Z5846 u112 112) u127 127),Z609,Z609⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7619 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R (R (R Z4801 u78 78) u91 91) u102 102)⟩,⟨⟨Z885,Z6823,Z885,Z885⟩,(R Z1945 u46 46),Z3472,(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5354 u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,Z7131,Z1176,Z1176⟩,Z2238,Z3823⟩,⟨⟨(R u65 Z430 65),(R Z5552 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),Z7400,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2658,(R Z4420 u127 127)⟩,⟨⟨Z663,Z6549,Z663,Z663⟩,⟨(R Z1706 u113 113),(R Z7678 u46 46),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z3072,(R (R Z4841 u78 78) u102 102)⟩,⟨⟨(R Z969 u91 91),(R Z6865 u46 46),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u56 Z2050 56),Z3563,(R Z5164 u127 127)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5398 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1231 u120 120),Z7217,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2264,Z3859⟩,⟨⟨(R Z514 u15 15),(R (R Z5669 u102 102) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1496 u125 125),Z7447,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u53 Z2731 53),(R Z4612 u124 124)⟩,⟨⟨(R u79 Z745 79),(R Z6744 u46 46),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R Z7760 u47 47),Z1818,Z1818⟩,Z3317,(R (R (R Z4886 u78 78) u112 112) u124 124)⟩,⟨⟨(R u68 Z1008 68),Z6923,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 Z2112 121),Z3632,(R (R Z5210 u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5223 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z6961,Z1023,Z1023⟩,(R u121 Z2123 121),Z3647⟩,⟨⟨Z244,(R (R Z5419 u91 91) u102 102),Z244,Z244⟩,⟨(R u57 Z1248 57),Z7242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2290 u112 112),Z3868⟩,⟨⟨(R u79 Z520 79),(R (R Z5679 u102 102) u127 127),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1505,(R Z7457 u46 46),Z1505,Z1505⟩,(R u117 Z2745 117),(R Z4640 u124 124)⟩,⟨⟨(R u79 Z751 79),Z6755,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1831 4),(R Z7787 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3341,Z5059⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5276 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,Z7047,Z1087,Z1087⟩,Z2171,Z3726⟩,⟨⟨(R u4 Z341 4),(R (R Z5472 u91 91) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,Z7302,Z1313,Z1313⟩,(R Z2344 u125 125),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u68 Z577 68),(R Z5782 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1566,Z7568,Z1566,Z1566⟩,(R u57 Z2917 57),(R Z4774 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z6789 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1871,Z3422,(R Z5094 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5318 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,Z7097,Z1134,Z1134⟩,Z2223,Z3763⟩,⟨⟨Z387,(R Z5524 u102 102),Z387,Z387⟩,⟨Z1358,Z7357,Z1358,Z1358⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z4321 u91 91) u102 102)⟩,⟨⟨(R u79 Z639 79),Z6145,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1649 96),Z7644,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 Z3000 57),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R u114 Z905 114),Z6833,(R u114 Z905 114),(R u114 Z905 114)⟩,(R Z1950 u46 46),Z3503,(R (R Z5135 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5362 u102 102) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R Z7154 u46 46),Z1182,Z1182⟩,Z2243,Z3830⟩,⟨⟨Z459,(R Z5563 u124 124),Z459,Z459⟩,⟨Z1447,Z7417,Z1447,Z1447⟩,(R Z2665 u113 113),(R (R Z4510 u102 102) u127 127)⟩,⟨⟨(R Z678 u46 46),Z6718,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u114 Z1746 114),Z7699,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z3078 u64 64),(R Z4860 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z6878 u46 46) u47 47),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),Z3585,(R Z5173 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5232 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z6982,Z1044,Z1044⟩,Z2136,Z3674⟩,⟨⟨(R Z275 u78 78),(R (R Z5430 u91 91) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),Z7252,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2294 u112 112) u124 124),Z3882⟩,⟨⟨(R Z543 u91 91),(R (R Z5686 u102 102) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1527 96),Z7477,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u56 (R u53 Z2757 53) 56),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u79 Z755 79),Z6768,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1837 4),(R Z7820 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3355,(R Z5072 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5284 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,Z7062,Z1095,Z1095⟩,Z2180,Z3733⟩,⟨⟨(R u4 Z351 4),(R (R Z5481 u91 91) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,(R Z7329 u47 47),Z1322,Z1322⟩,(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u68 Z586 68),(R (R Z5801 u112 112) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z7588,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,(R u57 Z2926 57),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z6803 u47 47),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u53 Z1881 53),Z3428,(R Z5103 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5326 u91 91) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R Z7114 u46 46),Z1146,Z1146⟩,Z2228,Z3789⟩,⟨⟨(R u65 Z415 65),(R (R Z5531 u102 102) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,(R Z7367 u47 47),Z1396,Z1396⟩,(R Z2635 u55 55),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R Z650 u78 78),Z6453,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1653 96),(R Z7648 u46 46),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u57 Z3010 57),(R Z4818 u78 78)⟩,⟨⟨Z928,Z6840,Z928,Z928⟩,(R u39 Z2032 39),Z3531,(R Z5150 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5381 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u56 Z1195 56),(R (R Z7167 u46 46) u47 47),(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2253,Z3835⟩,⟨⟨Z476,(R (R Z5571 u112 112) u127 127),Z476,Z476⟩,⟨Z1469,(R Z7430 u46 46),Z1469,Z1469⟩,(R u56 Z2684 56),(R Z4561 u112 112)⟩,⟨⟨(R u79 Z736 79),Z6732,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u39 Z1770 39),(R Z7723 u46 46),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u128 (R u126 Z3200 126) 128),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨(R u4 Z987 4),Z6891,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u57 Z2089 57),Z3593,(R (R Z5191 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5250 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),Z6996,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2157 u46 46),Z3680⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5447 u91 91) u102 102) u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1288,(R Z7275 u47 47),Z1288,Z1288⟩,(R (R Z2318 u46 46) u47 47),Z3886⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5706 u102 102) u124 124) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u126 Z1533 126),Z7502,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u56 Z2878 56),(R Z4754 u78 78)⟩,⟨⟨Z771,(R Z6775 u46 46),Z771,Z771⟩,⟨(R u68 Z1853 68),(R (R Z7837 u46 46) u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3376,Z5078⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5291 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,Z7072,Z1101,Z1101⟩,Z2189,Z3739⟩,⟨⟨(R u68 Z365 68),(R (R Z5489 u91 91) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1337 u122 122),(R Z7339 u46 46),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z4180 u124 124)⟩,⟨⟨(R u68 Z592 68),(R (R Z5822 u112 112) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),Z7599,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u121 Z2937 121),(R (R Z4796 u78 78) u124 124)⟩,⟨⟨Z864,Z6813,Z864,Z864⟩,(R (R Z1919 u102 102) u103 103),Z3469,(R Z5108 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5333 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,Z7123,Z1165,Z1165⟩,Z2235,Z3806⟩,⟨⟨(R u65 Z424 65),Z5546,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,(R Z7388 u46 46),Z1409,Z1409⟩,Z2647,Z4392⟩,⟨⟨Z657,(R Z6517 u46 46),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z7657 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3039 121),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R Z964 u91 91),(R Z6845 u47 47),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u56 Z2044 56),Z3545,Z5157⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5390 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),Z7191,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2258,Z3841⟩,⟨⟨(R Z491 u78 78),(R Z5663 u102 102),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1473,Z7439,Z1473,Z1473⟩,(R u53 Z2722 53),Z4592⟩,⟨⟨(R u79 Z741 79),Z6739,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R Z1813 u103 103),Z7754,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4880 u78 78) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z6914 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u57 Z2097 57),Z3613,(R Z5201 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5268,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z7024 u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2161 u46 46),Z3707⟩,⟨⟨Z334,(R Z5465 u91 91),Z334,Z334⟩,⟨Z1305,Z7296,Z1305,Z1305⟩,Z2325,(R (R Z4001 u78 78) u102 102)⟩,⟨⟨(R u4 Z563 4),(R Z5767 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z7525,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6783,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u68 Z1860 68),Z3413,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5306 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1127 u118 118),(R Z7078 u46 46),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2216,Z3759⟩,⟨⟨(R u68 Z372 68),(R (R Z5502 u91 91) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1343,(R Z7349 u46 46),Z1343,Z1343⟩,(R (R Z2480 u46 46) u64 64),(R Z4252 u127 127)⟩,⟨⟨Z618,(R (R (R Z5851 u112 112) u124 124) u127 127),Z618,Z618⟩,⟨(R u96 Z1644 96),(R Z7620 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u57 Z2949 57),(R (R Z4803 u78 78) u91 91)⟩,⟨⟨(R Z888 u50 50),(R Z6825 u46 46),(R Z888 u50 50),(R Z888 u50 50)⟩,(R Z1946 u46 46),Z3493,(R Z5128 u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5355 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z7133 u46 46),Z1177,Z1177⟩,Z2239,Z3826⟩,⟨⟨(R u65 Z431 65),(R Z5556 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),Z7401,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2659,(R Z4480 u102 102)⟩,⟨⟨Z664,Z6581,Z664,Z664⟩,⟨Z1712,Z7688,Z1712,Z1712⟩,(R Z3073 u64 64),(R (R (R Z4842 u78 78) u102 102) u112 112)⟩,⟨⟨Z970,Z6869,Z970,Z970⟩,(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),Z3564,(R Z5165 u112 112)⟩⟩,⟨⟨⟨Z225,(R (R Z5400 u112 112) u124 124),Z225,Z225⟩,⟨Z1235,Z7221,Z1235,Z1235⟩,Z2266,Z3860⟩,⟨⟨(R Z515 u15 15),(R (R Z5671 u102 102) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1497 u125 125),Z7448,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u53 Z2732 53),(R Z4620 u127 127)⟩,⟨⟨(R u79 Z746 79),(R Z6745 u47 47),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1822 4),(R (R Z7763 u46 46) u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3323,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨(R u68 Z1010 68),(R Z6929 u47 47),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u121 Z2115 121),Z3633,(R Z5214 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20654 ok20654)
