import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s35919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244349) (lf 14899724348) (lf 90117)) (node (lf 127005875364007) (lf 1026943869269082208) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286983) (lf 9298239989218691383372) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 792710504258076684) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812045835) (lf 3391851) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 95665967972398) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523155985) (lf 1035953267077333092) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927759) (lf 7969714097152671875092) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 95665967710215) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 8855464075059188760628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 1022424877619511318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 6789122479731647971354) (lf 2007221) (lf 2007221))) (node (node (lf 10403094669) (lf 1135009369739460666) (lf 10403094669) (lf 10403094669)) (node (lf 8389107765) (lf 918836587021303866) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 124806918275128) (lf 15101321433) (lf 15101321433)) (node (lf 3514795) (lf 7231952429390097743908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3391821) (lf 120960776126552) (lf 1204363)) (node (lf 11342766245) (lf 1135032459349426276) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 123153758814286) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 6789077437138304417806) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887797105876965343236) (lf 3473779) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 9298194936729743179822) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353741) (lf 124807321583628) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 122058542579732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5838921751) (lf 1026919680147488820) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 7896125297933001785398) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1022435873004388378) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 122060555894810) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127759) (lf 1080976069681348684) (lf 1812127759) (lf 1812127759)) (node (lf 175925618933792) (lf 8265123232001670463546) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859683) (lf 127558583386172) (lf 1859683) (lf 1859683)) (node (lf 3211535) (lf 990899681301659686) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3359063) (lf 999917877820325958) (lf 1105927)) (node (lf 1433771) (lf 131950321844336) (lf 1433771) (lf 1433771)) (node (lf 44535388872717) (lf 9298167937122211463254) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 855771899660337166) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 3408255) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959840787) (lf 8412553066105004310580) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 104463134908430) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 7674566193072293806102) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 100064484245558) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 8265105215404137693238) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675210) (lf 1022408385884373028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 15638143161) (lf 990893083829141536) (lf 15638143161) (lf 15638143161))) (node (node (lf 11208532131) (lf 126452897726542) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 1035930177333149754) (lf 112713432342723) (lf 112713432342723)) (node (lf 134705812644005) (lf 1022431477910601798) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195173) (lf 122057602334768) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3473761) (lf 1253511) (lf 1253511)) (node (lf 96768433094796) (lf 8264979110216524578862) (lf 96768433094796) (lf 96768433094796)) (node (lf 121509793800333) (lf 1026940570264436826) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 120959030902798) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715087) (lf 837765197128482862) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 1135006070466002996) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 124804502355988) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 122055857504278) (lf 2023603) (lf 2023603))) (node (node (lf 3959644179) (lf 918836583665713157) (lf 3959644179) (lf 3959644179)) (node (lf 33539064422427) (lf 9298185933928534933558) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269373654) (lf 1022424878693253158) (lf 123160269373654) (lf 123160269373654)) (node (lf 1139548161054703836) (lf 8560172043696106668064) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15369281699) (lf 117656804900950) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 963882478899740748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 7305550241306580729868) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391797) (lf 936853188446388280) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 120959567183932) (lf 155659)) (node (lf 8486322024707362447494) (lf 1080987064931844192) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028805) (lf 1135024762163740750) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 120955674787852) (lf 15638257893) (lf 15638257893))) (node (node (lf 9597722763) (lf 3539307) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 8265123225404600696878) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434513) (lf 9298240003512342544486) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 7674584206371291693076) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 837768490630152197) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 9298194940028278063156) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 124809334931478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7674566195271317061658) (lf 2023543) (lf 2023543))) (node (node (lf 14832378005) (lf 102263642112058) (lf 14832378005) (lf 14832378005)) (node (lf 105015844192430) (lf 1026922976333381690) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101321377) (lf 1022435875017654328) (lf 15101321377) (lf 15101321377)) (node (lf 3211529) (lf 936853187104210980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3539277) (lf 127558248546408) (lf 1597587)) (node (lf 11879653541) (lf 1080990361923141637) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1135033558256894030) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 7674521152677973508110) (lf 892971) (lf 892971))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 11879702697) (lf 1135002772065714222) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353681) (lf 1022435872064864268) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 6493947550754970746902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 819738705199775878) (lf 1080962875676033076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 8486421108292781178934) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 1022408385615937568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577798361) (lf 7231871362397781671968) (lf 16577798361) (lf 16577798361))) (node (node (lf 1318945) (lf 1135019264605519879) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 9298140900131284402234) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 124809066823768) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 122060555993126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3277145) (lf 8560262142076933308496) (lf 581639)) (node (lf 11745452195) (lf 138546921832455) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 1026938371241181270) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 7969714093854136991758) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 837768495193604148) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1022431474152505358) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 8560009908611962896406) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 1008906381149601846) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 9298122883533751631926) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956382669815962) (lf 124807321780260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 936836688792485920) (lf 1007707) (lf 1007707))) (node (node (lf 12013854883) (lf 138547525812302) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 963882476215320652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229092) (lf 1022435876628267088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 122058542809136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3391845) (lf 1253509) (lf 1253509)) (node (lf 129753781928076) (lf 837765196658720814) (lf 129753781928076) (lf 129753781928076)) (node (lf 8707854109071898132620) (lf 9298239996915272777818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 999907978457432078) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 95666437734446) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 963869284760207412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 1022431474555158548) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 990899680227917846) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 963872580610506757) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 1035927978309894198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967062742) (lf 124809335062566) (lf 14967062742) (lf 14967062742)) (node (lf 210015244730478) (lf 8560181050895361425440) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 15369412773) (lf 1026940570868416602) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497987) (lf 9298140910026889052236) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 990899682509619256) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 14899970108) (lf 548899)) (node (lf 3288670247) (lf 123154228822112) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1035947767908483150) (lf 13490512069) (lf 13490512069)) (node (lf 15638257833) (lf 7969930265536739541004) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 8412724199592309817390) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 1022395190134030348) (lf 62127843418129) (lf 62127843418129)) (node (lf 131957436235950) (lf 7231952420594004721684) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10182836929063844724740) (lf 98965106835508) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 7527109351664846848054) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288921) (lf 1022407285701640218) (lf 6510288921) (lf 6510288921)) (node (lf 7986798679) (lf 999895884634652698) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889287708812) (lf 963882479503720524) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015844192430) (lf 102263037739066) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101305041) (lf 1044959920468590648) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 792724797909237798) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3490127) (lf 990906280384790596) (lf 106501)) (node (lf 15637815465) (lf 1135033558861054054) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 138546921832526) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 6789095451536813932558) (lf 811083) (lf 811083))) (node (node (lf 13758505101) (lf 3391869) (lf 13758505101) (lf 13758505101)) (node (lf 16174686353) (lf 8412535051706494795828) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898653840) (lf 1022398488803180558) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057660081) (lf 7674539171474529533974) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 98964502642693) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 963870381587415094) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 124807321747488) (lf 122610379350171) (lf 122610379350171)) (node (lf 2007257) (lf 792721499374354464) (lf 2007257) (lf 2007257))) (node (node (lf 6509830169) (lf 112158642372615) (lf 6509830169) (lf 6509830169)) (node (lf 14161633475) (lf 8855446063959214129210) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 16846143678) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227927) (lf 990893084902883376) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3391835) (lf 127558248792168) (lf 1630343)) (node (lf 12550758539) (lf 9297969756748374245422) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 1135024762298269782) (lf 114912724082885) (lf 114912724082885)) (node (lf 1663147) (lf 7305658328797149446158) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 126452897726469) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 8265060178308352278580) (lf 12550824099) (lf 12550824099)) (node (lf 5570600981) (lf 1044959917650018318) (lf 5570600981) (lf 5570600981)) (node (lf 2023669) (lf 7674638250666331865110) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 1080963975053443126) (lf 10805780629) (lf 10805780629)) (node (lf 12416639157) (lf 8855419040162426601526) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 1022435873675477028) (lf 14832853197) (lf 14832853197)) (node (lf 2056379) (lf 936853186835775520) (lf 2056379) (lf 2056379))) (node (node (lf 55528894275619) (lf 981902372551442437) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878649892996) (lf 1135019264605536332) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 124809335472216) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 990910677089189936) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384593) (lf 3408231) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 8265060175009817395246) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 9298185957018279116896) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 122060555796494) (lf 2072813) (lf 2072813))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 8855419039062914973748) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1044959918052671508) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 990906277297782806) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 1026922978682372154) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078634) (lf 918836583800078394) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556769312) (lf 124806381404208) (lf 193520556769312) (lf 193520556769312)) (node (lf 1974497) (lf 990910676015448096) (lf 1974497) (lf 1974497))) (node (node (lf 88858040197222780681601030) (lf 1080983766396960858) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 9298167931624653324364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 990874390789013516) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 990910677626060856) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 122058945577028) (lf 1138823)) (node (lf 7046766629) (lf 1080989262411497477) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1026943867054456910) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 999880490666328078) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624369291) (lf 3539313) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 1008901982499110958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461298454544) (lf 1022408384273760268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992464) (lf 104463537242132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 981883683739484212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 8855274924974350483510) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384921) (lf 124807321698330) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 882809990904578074) (lf 2023639) (lf 2023639))) (node (node (lf 120957017686156) (lf 1026932874287022156) (lf 120957017686156) (lf 120957017686156)) (node (lf 3825606689) (lf 8486466146488078221370) (lf 3825606689) (lf 3825606689)) (node (lf 123709622460577) (lf 124808529051708) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260685) (lf 104464745201702) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3375445) (lf 8560262135479863541828) (lf 1155205)) (node (lf 3154468899) (lf 1135039055815114757) (lf 3154468899) (lf 3154468899)) (node (lf 981896882577490058) (lf 9298140915524447191126) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958125) (lf 999883789201260558) (lf 1958125) (lf 1958125))) (node (node (lf 5301739535) (lf 3506557) (lf 5301739535) (lf 5301739535)) (node (lf 3959857203) (lf 837768491972378676) (lf 3959857203) (lf 3959857203)) (node (lf 712787) (lf 1022407284896333838) (lf 712787) (lf 712787)) (node (lf 16174948529) (lf 6789122477532624715798) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825410071) (lf 837769595174993974) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 1080963973643878454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1022435873407041568) (lf 122610245066955) (lf 122610245066955)) (node (lf 16443449529) (lf 999895885037305888) (lf 16443449529) (lf 16443449529))) (node (node (lf 123156108083344) (lf 119855827861582) (lf 123156108083344) (lf 123156108083344)) (node (lf 55530505150531) (lf 9298185936127558189114) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598382910851810972958756) (lf 1022435875822960708) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408159) (lf 891809487940714544) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335897) (lf 3539291) (lf 335897) (lf 335897)) (node (lf 11879620749) (lf 9297978763947629002798) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 9298167939321234718810) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389533805) (lf 999895883829346318) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288604689) (lf 8926511111) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579237) (lf 981883680853704756) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886631444) (lf 1022407285298987028) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2007219) (lf 990893083158052886) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 1135007169977434119) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 8855446061760190873654) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 1022413883576811558) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756220) (lf 7305793446681575456800) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10773348927599102173188) (lf 1035945571099918422) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 56630687899719) (lf 8412679180088710447180) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 127558113624163) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211569) (lf 936849882932019256) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646761) (lf 3260777) (lf 1646761) (lf 1646761)) (node (lf 11142328842871013425166) (lf 981880382318821422) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12322920480632667160590) (lf 9298240000213807661152) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 7969669061156398088212) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 1135002771930857477) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 8486511179185817124916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 1022408384944848918) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 1044956069896192022) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983751221386) (lf 1080966174210916410) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 8412634134196832010298) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212121) (lf 1022431476434206768) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227907) (lf 1044956070567280672) (lf 3227907) (lf 3227907))) (node (node (lf 100616656707747) (lf 119855223881733) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575395639430) (lf 1026932873683042380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243913) (lf 990879888347234316) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440955) (lf 108864402407484) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 127556100358204) (lf 90119)) (node (lf 6715398561535624495238) (lf 1026943869403299936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 1080976069211586636) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 990888684440387596) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885787659) (lf 3441003) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 8043744282121173909550) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434569) (lf 9298240002412830916708) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 990879888884105236) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 95666572345390) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 9298185932829023305780) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571222) (lf 1022425977131155478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 720660606801412122) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832328853) (lf 102263037575173) (lf 14832328853) (lf 14832328853)) (node (lf 1423205656064114740) (lf 963872580610670650) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123710025179297) (lf 124807321944120) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3440973) (lf 122060287754328) (lf 1335435)) (node (lf 11879653543) (lf 1135032459483644004) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1135032458745249870) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 675618013457858574) (lf 909421) (lf 909421))) (node (node (lf 1207006482449645572) (lf 3506547) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7583703081) (lf 1035923580263383086) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556881) (lf 1022424876948422668) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194345) (lf 999907978860085268) (lf 16175194345) (lf 16175194345))) (node (node (lf 84023517546404981246148614) (lf 1035926877187244037) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 8043699250522946633782) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558312547387064394) (lf 124809334964250) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2023657) (lf 1044957169676255258) (lf 2023657) (lf 2023657))) (node (node (lf 157232310468630) (lf 1080976069815566412) (lf 157232310468630) (lf 157232310468630)) (node (lf 1441184869865881632) (lf 8412697184591615311930) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 827491) (lf 124807724646468) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 999907980068044838) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3424599) (lf 122060556255302) (lf 122887)) (node (lf 1400995) (lf 131950456062064) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 1008923972731666518) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958115) (lf 7231844330904412749838) (lf 1958115) (lf 1958115))) (node (node (lf 79174434898054) (lf 3441023) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282405043) (lf 8486340042399976734772) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 124807321600014) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7969714098252183502870) (lf 974947) (lf 974947))) (node (node (lf 3825475609) (lf 100064618463286) (lf 3825475609) (lf 3825475609)) (node (lf 3825655849) (lf 8412679167994082541622) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675162) (lf 1022413883442593828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1108019664322756792) (lf 999900283083882528) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 11476967587) (lf 131950321729614) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 9298239979323086733370) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474179749) (lf 1022435875957178438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 1044931877553012784) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3490145) (lf 1384583) (lf 1384583)) (node (lf 129754184630436) (lf 8412553062806469427246) (lf 129754184630436) (lf 129754184630436)) (node (lf 8707854109071898132676) (lf 8855473103149164445786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 122058542530574) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 837765197262700590) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 98964502855732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 124807321649172) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056419) (lf 936853186164686870) (lf 2056419) (lf 2056419))) (node (node (lf 6107127827) (lf 918836587491065914) (lf 6107127827) (lf 6107127827)) (node (lf 11585104750433446281258) (lf 1026920779055136822) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123160269373654) (lf 1022425978204897318) (lf 123160269373654) (lf 123160269373654)) (node (lf 1720444884832141422) (lf 7969885240535582031904) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 125906229436579) (lf 1008926172224684122) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 8265123241897275113548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 7674485122781442850828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 972881985465417784) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 120960238354492) (lf 286731)) (node (lf 8486322024707295297670) (lf 1135030259721961477) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352521) (lf 117656200593486) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 122055186415628) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 8855419035764380090414) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 1080990362862747750) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 855775198597922836) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 837768495797583924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 9298239976024551850036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 124809469149206) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 999887088541499418) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832377997) (lf 112159246368844) (lf 14832377997) (lf 14832377997)) (node (lf 12819316918) (lf 1035930175722340410) (lf 12819316918) (lf 12819316918)) (node (lf 123709890961617) (lf 124809335210040) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227913) (lf 120959031083044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3359055) (lf 990900782826569796) (lf 1597603)) (node (lf 12416524453) (lf 1080990363332509798) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 126452293746766) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 990874390923231246) (lf 909411) (lf 909411))) (node (node (lf 13758472331) (lf 3187075) (lf 13758472331) (lf 13758472331)) (node (lf 11879702673) (lf 7527091336166825705524) (lf 11879702673) (lf 11879702673)) (node (lf 1080987069898653896) (lf 124809334849548) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177961) (lf 6789095455934860443670) (lf 16175177961) (lf 16175177961))) (node (node (lf 963853893275631750) (lf 1135006070465789957) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642742935) (lf 8855355989767643299894) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388194831515674) (lf 1022413883174158368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577798329) (lf 7969741125347505913888) (lf 16577798329) (lf 16577798329))) (node (node (lf 270361) (lf 1135019265344110668) (lf 270361) (lf 270361)) (node (lf 14161584323) (lf 981886981804605498) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 16846127294) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 828759092486406192) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3293529) (lf 122060556337232) (lf 1171591)) (node (lf 12550791339) (lf 138547525828732) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 9298194958719975735382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 990879888481452046) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 98965106622469) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 918833285265195060) (lf 12550856883) (lf 12550856883)) (node (lf 981902380672499858) (lf 124809334865934) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 990882088041611286) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1026920779524898870) (lf 10805780631) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 963870384271835190) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709890977997) (lf 1022424878559035428) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007675) (lf 120957016965152) (lf 1007675) (lf 1007675))) (node (node (lf 12013887651) (lf 8926511182) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 981896874993238092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 124809335406672) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 990899681972748336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384581) (lf 3424613) (lf 1384581) (lf 1384581)) (node (lf 129754184581260) (lf 918829986730311726) (lf 129754184581260) (lf 129754184581260)) (node (lf 8707854107422429315212) (lf 1080983765792981082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 990906276760911886) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 95666571952174) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 8265123228703135580212) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1022435872601735188) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 999906879482658838) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 981886979388424197) (lf 12550627475) (lf 12550627475)) (node (lf 11585104749883086422042) (lf 9298239977124063477814) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 1044959919260631078) (lf 1843297) (lf 1843297)) (node (lf 1720444884832141422) (lf 990906277968871456) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412526037914533249156) (lf 1035947767908483077) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520195) (lf 981896877409255500) (lf 127007083520195) (lf 127007083520195)) (node (lf 8781695141208057757862) (lf 990873291277369356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424567) (lf 999906881764360248) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 127558113624124) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 123154363039840) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1080983764853276750) (lf 14027399367) (lf 14027399367)) (node (lf 16175145189) (lf 999913475881435148) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 8486511175887282241582) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192777) (lf 1022398488668962828) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 7674674278363839266836) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 963869282075574277) (lf 10268876947) (lf 10268876947)) (node (lf 11437512781245968695334) (lf 8043618185729653817398) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12691792317210438467608) (lf 1022408385213284378) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798647) (lf 990893083426488346) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017735316) (lf 981896874993221637) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094107697) (lf 8043744288718243676218) (lf 4094107697) (lf 4094107697)) (node (lf 123709890896033) (lf 15235268668) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 855780697364103206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3211601) (lf 999913479639531588) (lf 172037)) (node (lf 15637881001) (lf 1135033558995271782) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 8412697199984778100822) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 855768601125404686) (lf 811051) (lf 811051))) (node (node (lf 1679501) (lf 3416479) (lf 1679501) (lf 1679501)) (node (lf 1080961229026295952) (lf 8855256909476329340980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1080987069898621072) (lf 1022399588314824718) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175145169) (lf 999883789738131478) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253401) (lf 98964973010996) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 981884780365332534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 1022424878290599968) (lf 121510733439179) (lf 121510733439179)) (node (lf 2007225) (lf 855780696961450016) (lf 2007225) (lf 2007225))) (node (node (lf 6509830161) (lf 112159246762060) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 9298167921729048674362) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 127558584090728) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 999900284157624368) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3440987) (lf 204817) (lf 204817)) (node (lf 11879669925) (lf 810743598894448686) (lf 11879669925) (lf 11879669925)) (node (lf 121510062301387) (lf 8412724223781565628506) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 999890386271125518) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731789) (lf 131950455947269) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8855355988668131672116) (lf 12550824083) (lf 12550824083)) (node (lf 5973254165) (lf 1022399588717477908) (lf 5973254165) (lf 5973254165)) (node (lf 2056437) (lf 990888685111476246) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 1080963975187660854) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 9298140897932261146678) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 124809335046180) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 972881983854805024) (lf 2072701) (lf 2072701))) (node (node (lf 55528894308389) (lf 981902375571374166) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 112158642389068) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 124809469689944) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440943) (lf 122060556075056) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3424615) (lf 1646737) (lf 1646737)) (node (lf 11142049619144025096206) (lf 8855355985369596788782) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12322920481182758551622) (lf 1026943868799320160) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941709) (lf 1044957168870948878) (lf 1941709) (lf 1941709))) (node (node (lf 1204243) (lf 1026916381612605486) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 9298140896832749518900) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1022401787874983958) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024117) (lf 999913476552523798) (lf 1024117) (lf 1024117))) (node (node (lf 14698373275) (lf 1035930177802911802) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078618) (lf 7896125300132025040954) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520556703776) (lf 96765278126128) (lf 193520556703776) (lf 193520556703776)) (node (lf 16913400032) (lf 999917875270189088) (lf 16913400032) (lf 16913400032))) (node (node (lf 88859811084653856798556166) (lf 1135026961187028997) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1008918475173527628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243941) (lf 999881590043754508) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309881) (lf 122060556140600) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 972891881472720976) (lf 1204359)) (node (lf 3825606697) (lf 1080989263820882020) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1035951066443415630) (lf 14564270277) (lf 14564270277)) (node (lf 15638241449) (lf 5903633721598635327502) (lf 15638241449) (lf 15638241449))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 9298185929530488422446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 1022413881831981068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 936830091722719252) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 981883683873701940) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 9297996782744185028662) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 1022424877887946778) (lf 15101272265) (lf 15101272265)) (node (lf 2023607) (lf 936853186433122330) (lf 2023607) (lf 2023607))) (node (node (lf 2214813719) (lf 1035940071326973957) (lf 2214813719) (lf 2214813719)) (node (lf 175925887434800) (lf 8855401027962940342330) (lf 175925887434800) (lf 175925887434800)) (node (lf 15101272225) (lf 124809065988156) (lf 15101272225) (lf 15101272225)) (node (lf 3293453) (lf 120957419618342) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3424597) (lf 122060556238916) (lf 1220741)) (node (lf 3959808043) (lf 1135039056419192944) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 981902374967394390) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 6125039686479826386958) (lf 1941731) (lf 1941731))) (node (node (lf 5301723147) (lf 3539325) (lf 5301723147) (lf 5301723147)) (node (lf 3557187619) (lf 7896044232040197341236) (lf 3557187619) (lf 3557187619)) (node (lf 745555) (lf 1022408384407977998) (lf 745555) (lf 745555)) (node (lf 8892402629997261095088) (lf 855771900197208086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893719) (lf 837769595309211702) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 1135007169977630774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 124809335013408) (lf 122610245066907) (lf 122610245066907)) (node (lf 1908953) (lf 855785095008026656) (lf 1908953) (lf 1908953))) (node (node (lf 1335331) (lf 123154362794062) (lf 1335331) (lf 1335331)) (node (lf 5167980613) (lf 1026922978078392378) (lf 5167980613) (lf 5167980613)) (node (lf 107598678058756990325784612) (lf 124809335308356) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490079) (lf 936845484885508144) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598057) (lf 3318163) (lf 598057) (lf 598057)) (node (lf 15906250917) (lf 7527109347266800336942) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323589) (lf 1008926171754922074) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 999900281875922958) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 810743599498428462) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 1008905279020580916) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063285182484) (lf 1022408384810631188) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056439) (lf 999900282412793878) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1135007170716205110) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 9298167919530025418806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1135030266232520908) (lf 1022418281623388198) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020088513050675347516) (lf 7674728328156437577760) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342749859) (lf 1080981567373705302) (lf 11342749859) (lf 11342749859)) (node (lf 47834057990211) (lf 8486466156383682871372) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777095) (lf 127558584336488) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244337) (lf 120958627577912) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7379454317793767374980) (lf 3309929) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11142328842320922066958) (lf 1008901980485697582) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1712209) (lf 1080987064327864416) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 990874391325884436) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1135002772535476270) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 8855446060660679245876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068439) (lf 1022418280549646358) (lf 135804653068439) (lf 135804653068439)) (node (lf 958517) (lf 1044957169407819798) (lf 958517) (lf 958517))) (node (node (lf 10805797013) (lf 1135009369000722437) (lf 10805797013) (lf 10805797013)) (node (lf 4094124085) (lf 8486421110491804434490) (lf 4094124085) (lf 4094124085)) (node (lf 15101321437) (lf 1022435874480783408) (lf 15101321437) (lf 15101321437)) (node (lf 3260675) (lf 1044957170078908448) (lf 3260675) (lf 3260675))) (node (node (lf 100617059360931) (lf 119855693938778) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646665) (lf 8855473095452583051340) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 999887087601975308) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473723) (lf 114361960628284) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 120959432949820) (lf 155655)) (node (lf 8486285992611741450374) (lf 1035951066443415557) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1135019264740130892) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960214593576) (lf 7231952416195958210572) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5033271307) (lf 3457387) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221927) (lf 9298122879135705120814) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192783) (lf 1080989263351119972) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 999887088138846228) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 819754097153851444) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1026919679543509044) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1022431474689376278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 855771900465643546) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832328845) (lf 102263507894330) (lf 14832328845) (lf 14832328845)) (node (lf 105015911309487) (lf 981886979388588090) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321425) (lf 1022424879901212728) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 104464610983972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3457357) (lf 14899970238) (lf 1597579)) (node (lf 12416524455) (lf 125353252077668) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 125352782102606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893027) (lf 855766402102116366) (lf 893027) (lf 893027))) (node (node (lf 1207006482650996740) (lf 3539315) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7583703057) (lf 9298239972726016966702) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579089) (lf 1022425976460066828) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194321) (lf 999913476418306068) (lf 16175194321) (lf 16175194321))) (node (node (lf 118209782161559) (lf 1035926879402246196) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 8265060179407863906358) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558312547387064346) (lf 1044959918455324698) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2023641) (lf 6789149504627947126816) (lf 2023641) (lf 2023641))) (node (node (lf 157232310468622) (lf 1135019264605519877) (lf 157232310468622) (lf 157232310468622)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 114361960783952) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 7969930279830390702118) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3211609) (lf 1044957172629045318) (lf 188423)) (node (lf 1532075) (lf 138546921832453) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386436) (lf 8486529212276024311894) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 7305631307199385174030) (lf 1958091) (lf 1958091))) (node (node (lf 95667176464518) (lf 3473791) (lf 95667176464518) (lf 95667176464518)) (node (lf 12550840499) (lf 8855274923874838855732) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1022424877082640398) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 990879889018322966) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 981884783251111990) (lf 5972959257) (lf 5972959257)) (node (lf 3825655833) (lf 8486466144289054965814) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029609626) (lf 1022418281489170468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024123) (lf 8560118000500578123808) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 131950455947342) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1080966173606936634) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705543946405) (lf 124809469542470) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 972881984928546864) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3514795) (lf 1646727) (lf 1646727)) (node (lf 1062946280492531852) (lf 8855274920576303972398) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8117504253868195217548) (lf 9298194960918998990938) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 990899679691046926) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 918829990421299246) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 8265105214304626065460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788950) (lf 1022424877485293588) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056403) (lf 120959030968342) (lf 2056403) (lf 2056403))) (node (node (lf 3959644171) (lf 102263507501114) (lf 3959644171) (lf 3959644171)) (node (lf 11585104750433446281242) (lf 8855473083357955145782) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15034212570) (lf 1022431475763118118) (lf 15034212570) (lf 15034212570)) (node (lf 1720444884832141422) (lf 990900780410650656) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12148088997) (lf 1008926172358901850) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821732469624815622) (lf 8412697194487219961932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 990869992742436876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506485) (lf 120959031246904) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 122059749982268) (lf 548875)) (node (lf 1384489) (lf 1135030259721961479) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1008926169741606990) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 7969885229540465754124) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 9298140893534214635566) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1135033558391292006) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 792714902304587796) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 918833288956182580) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 1080962875072053300) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 1044959918186889238) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 8560009910810986151962) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832279693) (lf 963882476215304197) (lf 14832279693) (lf 14832279693)) (node (lf 12819316910) (lf 1080966172667134010) (lf 12819316910) (lf 12819316910)) (node (lf 15101305049) (lf 138003474743352) (lf 15101305049) (lf 15101305049)) (node (lf 3260681) (lf 122058542710820) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 999907982081310788) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1080990363466727526) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1135039055815114830) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 999881590177972238) (lf 909387) (lf 909387))) (node (node (lf 1187981) (lf 3219847) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 819754093462863924) (lf 16174686383) (lf 16174686383)) (node (lf 1008921229187940496) (lf 124809469067276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175177937) (lf 855768601662275606) (lf 16175177937) (lf 16175177937))) (node (node (lf 7896026202252887867526) (lf 1135006071070359604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 9298077847537477845046) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350227) (lf 1022418281220735008) (lf 122610379350227) (lf 122610379350227)) (node (lf 16577667257) (lf 999890387479085088) (lf 16577667257) (lf 16577667257))) (node (node (lf 270353) (lf 112158642372613) (lf 270353) (lf 270353)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 14899724387) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 855785096081768496) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3342681) (lf 1044957173300133968) (lf 1237127)) (node (lf 11745452171) (lf 6862999539014284247086) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 9298239994716249522262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 999887087736193038) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 102263641554949) (lf 2214731791) (lf 2214731791)) (node (lf 12282388643) (lf 7896125296833490157620) (lf 12282388643) (lf 12282388643)) (node (lf 5973368901) (lf 124809469083662) (lf 5973368901) (lf 5973368901)) (node (lf 679987) (lf 792716001816215574) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1035927978779656246) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974313) (lf 8265123229802647207990) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305051) (lf 1022425978070679588) (lf 15101305051) (lf 15101305051)) (node (lf 2072827) (lf 122056528592928) (lf 2072827) (lf 2072827))) (node (node (lf 8338730055520019054755) (lf 8456355847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 1008918473160114252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003056068993060733092) (lf 124809469624400) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 999907980739133488) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3457381) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 7896125293534955274286) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1135026961321525338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941733) (lf 999913476015652878) (lf 1941733) (lf 1941733))) (node (node (lf 11879587985) (lf 981880385204600878) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 8412697181293080428596) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 124809334915092) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 990900779739562006) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 981886982274367546) (lf 14698111123) (lf 14698111123)) (node (lf 105015911276699) (lf 1080963974583681078) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 1022418282294476848) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072817) (lf 999913477223612448) (lf 2072817) (lf 2072817))) (node (node (lf 1368103) (lf 1035947770123173978) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8412724216084984234060) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 999880490532110348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473719) (lf 999907981276004408) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 936856487383924804) (lf 1204357)) (node (lf 7046766631) (lf 1035953265466703877) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1135026961187029070) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 122060555780108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 8855446057362144362542) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 1022405085738827788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 7969822183543728963604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147925139) (lf 963869285364187188) (lf 12147925139) (lf 12147925139)) (node (lf 11437512781245968695318) (lf 8264979114614571089974) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101272279) (lf 1022413882771505178) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 104463939895322) (lf 7986667575) (lf 7986667575))) (node (node (lf 120957017735308) (lf 981896878013235276) (lf 120957017735308) (lf 120957017735308)) (node (lf 4094107681) (lf 8265105217603160948794) (lf 4094107681) (lf 4094107681)) (node (lf 15101304993) (lf 124807723647036) (lf 15101304993) (lf 15101304993)) (node (lf 3195149) (lf 990888686185218086) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3244369) (lf 8560226106682844512324) (lf 303109)) (node (lf 8560118009301034123428) (lf 126452763705446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504387) (lf 8486484176279750525014) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 7305604285601620901902) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9297978767246163886132) (lf 1466419) (lf 1466419)) (node (lf 8855446076609772716176) (lf 1022401787338113038) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145137) (lf 6125039690877872898070) (lf 16175145137) (lf 16175145137))) (node (node (lf 1677910037) (lf 98964502642695) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 1008906378532208694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 1022425977802244128) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443580633) (lf 7674638256163890004000) (lf 16443580633) (lf 16443580633))) (node (node (lf 15100813465) (lf 117656804573262) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 1008908579568877626) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1022425980218163268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 104465416290352) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3473755) (lf 335889) (lf 335889)) (node (lf 11879669901) (lf 7527091332868290822190) (lf 11879669901) (lf 11879669901)) (node (lf 121509793849541) (lf 8486511200076538052698) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 792711603769704462) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 138547525812229) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 9298077846437966217268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7852466197) (lf 1022401787740766228) (lf 7852466197) (lf 7852466197)) (node (lf 2007267) (lf 999895884366217238) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 1135007169977434117) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 981884782781349942) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 124809469263908) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756268) (lf 120959031050272) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10773132748219717271556) (lf 1008923973335646294) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 47834058006599) (lf 8043744298613848326220) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 1044959922616074328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 1044956071641022512) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3457383) (lf 1384601) (lf 1384601)) (node (lf 11142328842871013457958) (lf 9298077843139431333934) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 100949364581849158054887438) (lf 9298194964217533874272) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1035923580867362862) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 981883683269722164) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 1022405086409916438) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 999917874599100438) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868947) (lf 1035930177937129530) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004372998013082) (lf 8043699252721969889338) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401054597152) (lf 138000520937520) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 8560262115688654241824) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 1135026961187028999) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 8855464088253328293964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 855768600991186956) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359035) (lf 1044957171689521208) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 120960239255632) (lf 1335431)) (node (lf 7046832169) (lf 1080989263955099748) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1080987063388209230) (lf 15638012101) (lf 15638012101)) (node (lf 16175145161) (lf 6124994650483552600078) (lf 16175145161) (lf 16175145161))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1026916381008625710) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 1022418279878557708) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 120956211658772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691192343) (lf 1008905281637974068) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 837769594705231926) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272217) (lf 1022425977399590938) (lf 15101272217) (lf 15101272217)) (node (lf 16577781975) (lf 122058542628890) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813711) (lf 1035940073541779532) (lf 2214813711) (lf 2214813711)) (node (lf 175925887434784) (lf 9298122885732774887482) (lf 175925887434784) (lf 175925887434784)) (node (lf 15101206689) (lf 15235514428) (lf 15101206689) (lf 15101206689)) (node (lf 3326221) (lf 936853187238428710) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3473749) (lf 1044956072983199812) (lf 1351813)) (node (lf 3959775267) (lf 1135039055815114759) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921925) (lf 8412724221582542372950) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056429) (lf 6493974567954688507918) (lf 2056429) (lf 2056429))) (node (node (lf 5301985295) (lf 3359103) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 8043618184630142189620) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 1022413881966198798) (lf 680003) (lf 680003)) (node (lf 974965) (lf 7231844335302459260950) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 918834388467810358) (lf 2214797333) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 100064014483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 124809469231136) (lf 122610245001371) (lf 122610245001371)) (node (lf 1908921) (lf 7674674284960909033504) (lf 1908921) (lf 1908921))) (node (node (lf 2617548835) (lf 125353386082382) (lf 2617548835) (lf 2617548835)) (node (lf 6778626117) (lf 8855473085556978401338) (lf 6778626117) (lf 6778626117)) (node (lf 107598678076771388835266596) (lf 124809469526084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 972874282441343024) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014184452) (lf 3375457) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 837765193437495342) (lf 15906250893) (lf 15906250893)) (node (lf 114912724033677) (lf 8855464095949909688410) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 104463134588942) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 819750798618968110) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1026919677798498356) (lf 33538930286613) (lf 33538930286613)) (node (lf 1531287650483863572) (lf 1022413882368851988) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2023651) (lf 104463671459862) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 100064484638774) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1531963) (lf 1008906380545622070) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 124805710315558) (lf 123710025195735) (lf 123710025195735)) (node (lf 1711436585663037500) (lf 990899680899006496) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 99517145063587) (lf 1135024762163740677) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151012419) (lf 8855401037858544992332) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777063) (lf 5903597691702104670220) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309873) (lf 122058139205688) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 1080959575597367342) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 1135030259856408672) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 6789122476433113088020) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 1135002772669693998) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 9298167918430513791028) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116066455) (lf 124804636573718) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 6125039693076896153626) (lf 2072821) (lf 2072821))) (node (node (lf 10805797005) (lf 1135009369605242938) (lf 10805797005) (lf 10805797005)) (node (lf 8389107771) (lf 8855355991966666555450) (lf 8389107771) (lf 8389107771)) (node (lf 123710025212065) (lf 124809335144496) (lf 123710025212065) (lf 123710025212065)) (node (lf 3416479) (lf 792723698397610020) (lf 3416479) (lf 3416479))) (node (node (lf 127005338427555) (lf 119855223881735) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 9298194953222417596492) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 855775198061051916) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506491) (lf 118760007204924) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286727) (lf 3375425) (lf 122058944577596) (lf 286727)) (node (lf 8486322021408760414342) (lf 1035951068658057312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 1026938369496236110) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 104463000371212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812062219) (lf 3506539) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 963865986225324078) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 1135032458879664228) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735087) (lf 6789140490831622602772) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 819754097288069172) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 8855473082258443518004) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 1022435872735952918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 7305631313796454940698) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805747853) (lf 102263037575175) (lf 10805747853) (lf 10805747853)) (node (lf 105015844192430) (lf 1008908577555464250) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025113761) (lf 1022431476971077688) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178761) (lf 936838887815741476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3490125) (lf 127558114328680) (lf 1335443)) (node (lf 15637749927) (lf 125353386295396) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1080990361923141710) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 7305586271203111387150) (lf 893003) (lf 893003))) (node (node (lf 9731940491) (lf 3252619) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 1080959576537169966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 1022431474018287628) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194289) (lf 122060555845652) (lf 16175194289) (lf 16175194289))) (node (node (lf 118209782145171) (lf 1080962874132037637) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 8412634131997808754742) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558312547386998810) (lf 1022407286104293408) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2023609) (lf 855775199403229216) (lf 2023609) (lf 2023609))) (node (node (lf 157232310435854) (lf 1135019265209892940) (lf 157232310435854) (lf 157232310435854)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 124808529952848) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 999913477626265638) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3227993) (lf 999917878491414608) (lf 319495)) (node (lf 1400971) (lf 138547391611004) (lf 1400971) (lf 1400971)) (node (lf 12248998395249496195084) (lf 9298185951520720978006) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 7674566188674247294990) (lf 1958059) (lf 1958059))) (node (node (lf 95667109314694) (lf 3506559) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170915) (lf 9297996781644673400884) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1022425976594284558) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 999887088273063958) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 981884783385329718) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 8855401025763917086774) (lf 3825639465) (lf 3825639465)) (node (lf 9224362949183415074970) (lf 124805576097828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 104464342548512) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 138546787237893) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1135009369135480890) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 1044959921408114758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 120959031181360) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3375461) (lf 1187973) (lf 1187973)) (node (lf 129754184630412) (lf 9297996778346138517550) (lf 129754184630412) (lf 129754184630412)) (node (lf 8707800064226900869260) (lf 1035947769519194202) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974509) (lf 999906878945787918) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 918829990555516974) (lf 10805715085) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 9298122882434240004148) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 1022425976996937748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 122058542596118) (lf 1859795) (lf 1859795))) (node (node (lf 6107127819) (lf 102263641718842) (lf 6107127819) (lf 6107127819)) (node (lf 11585104750433446215706) (lf 9298194941127789690934) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15034212566) (lf 1022435873809694758) (lf 15034212566) (lf 15034212566)) (node (lf 210015244730486) (lf 999907979665391648) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 15369314469) (lf 1026940570734198874) (lf 15369314469) (lf 15369314469)) (node (lf 98531217821735768226848774) (lf 8855419052257054507084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 999877191997177868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 122058542874680) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 120960775290940) (lf 286739)) (node (lf 2751782949) (lf 1135030260460388448) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1026940568519524430) (lf 7047159881) (lf 7047159881)) (node (lf 15638257865) (lf 990900779068473356) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 981880384734838830) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395921) (lf 1135039055949430896) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 990888684977258516) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556974613) (lf 918833289090400308) (lf 3556974613) (lf 3556974613)) (node (lf 30239992635415) (lf 1135006070600597556) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 1022405086678351898) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 792718200839471130) (lf 8523800631) (lf 8523800631))) (node (node (lf 87971266199692) (lf 963882476215304199) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819284142) (lf 1135009369000886330) (lf 12819284142) (lf 12819284142)) (node (lf 123709890961569) (lf 124809469427768) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 122060555976740) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3457359) (lf 7969930296323065118788) (lf 1089541)) (node (lf 12416589993) (lf 1135033558256893957) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 131949851967566) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 6493947546356924235790) (lf 909355) (lf 909355))) (node (node (lf 13758505101) (lf 3375485) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 8264961099116549947444) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823225868432) (lf 1044959917515800588) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177905) (lf 7305604289999667413014) (lf 16175177905) (lf 16175177905))) (node (node (lf 963870386017198214) (lf 1135006071204577332) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322647) (lf 918834387998048310) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350219) (lf 124805307662368) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007273) (lf 8560036935707285307424) (lf 2007273) (lf 2007273))) (node (node (lf 794657) (lf 112159112544332) (lf 794657) (lf 794657)) (node (lf 14161600707) (lf 8486511182484352008250) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 15235530942) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 7674674293757002055728) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3359067) (lf 122060556402776) (lf 1368199)) (node (lf 12550758563) (lf 8264952088618760306734) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1080981566769725526) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 8560009904213916385294) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 119855827861509) (lf 3288473615) (lf 3288473615)) (node (lf 12282388627) (lf 8043699249423435006004) (lf 12282388627) (lf 12282388627)) (node (lf 5973368853) (lf 138003608616974) (lf 5973368853) (lf 5973368853)) (node (lf 111830139851395718072385586) (lf 7305703369191469744150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877015) (lf 1035927978913873974) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974297) (lf 8412697182392592056374) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103053766861) (lf 1022431475628900388) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056411) (lf 882809991307231264) (lf 2056411) (lf 2056411))) (node (node (lf 1351717) (lf 9060728910) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1026932871938031692) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 1044959922079203408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 999913478297354288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3506533) (lf 1253521) (lf 1253521)) (node (lf 26941189349391) (lf 8043699246124900122670) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139599) (lf 8486529217773582450784) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484301) (lf 999917874062229518) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027071633) (lf 981880385338818606) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 8486484157588052852788) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 124809469132820) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 999907978994302998) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 1008908580172857402) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 1135007170112225334) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556769360) (lf 96763667513392) (lf 193520556769360) (lf 193520556769360)) (node (lf 2072801) (lf 8560226086891635212320) (lf 2072801) (lf 2072801))) (node (node (lf 56628540203047) (lf 1080983766262743130) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 8855446073854818779212) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 6789077436038792790028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 999913478834225208) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 120959433949252) (lf 1335429)) (node (lf 3825541157) (lf 1035953267547095140) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 119855223881806) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 1044956069225103372) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 9298167915131978907694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901283135817486237712) (lf 1022407284762116108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 990893083023835156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 981883680853491717) (lf 12147957909) (lf 12147957909)) (node (lf 11437512780695877238806) (lf 8412553067204515938358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384969) (lf 124804905009178) (lf 14564384969) (lf 14564384969)) (node (lf 2023655) (lf 120956614311962) (lf 2023655) (lf 2023655))) (node (node (lf 120956615032972) (lf 1008918475777507404) (lf 120956615032972) (lf 120956615032972)) (node (lf 4094042145) (lf 8412679170193105797178) (lf 4094042145) (lf 4094042145)) (node (lf 15101272273) (lf 124807857881148) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 855785095410679846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3342673) (lf 999917877686108228) (lf 565253)) (node (lf 1400875) (lf 126452897923174) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 8855419057754612645974) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 7674539167076483022862) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3154255887) (lf 3473789) (lf 3154255887) (lf 3154255887)) (node (lf 3691421747) (lf 7527109350565335220276) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 6493974572352735019030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 98965107228724) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 1026920777310126134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 1022431475360464928) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443580601) (lf 990888685782564896) (lf 16443580601) (lf 16443580601))) (node (node (lf 15100813457) (lf 119852807864327) (lf 15100813457) (lf 15100813457)) (node (lf 5167947843) (lf 8486529196882861523002) (lf 5167947843) (lf 5167947843)) (node (lf 107598678076773038304280612) (lf 1022431477776384068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359007) (lf 882802288551755824) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598033) (lf 3490139) (lf 598033) (lf 598033)) (node (lf 11476967565) (lf 8264961095818015064110) (lf 11476967565) (lf 11476967565)) (node (lf 112713566560397) (lf 8855446081551400173658) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 990888684574605326) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 9060728837) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 918833288486420532) (lf 1482805) (lf 1482805)) (node (lf 1531287650886631492) (lf 1022405086275698708) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2007251) (lf 7674674279463350894614) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1135007170581987382) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 8412724203990356328502) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 1044959919126413348) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347516) (lf 122058542678048) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773348921001831055364) (lf 1026938371845161046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 8265105227498765598796) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 15235530972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522863) (lf 104465953161272) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3211625) (lf 1646745) (lf 1646745)) (node (lf 11142328842871013457934) (lf 918829989951537198) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12322920481182758551566) (lf 1035951068054077536) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211047) (lf 855766402504769556) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 1080959577006932014) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 8412724202890844700724) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1022407285433204758) (lf 118211661586583) (lf 118211661586583)) (node (lf 958565) (lf 122060555862038) (lf 958565) (lf 958565))) (node (node (lf 120409073868939) (lf 1080966174076698682) (lf 120409073868939) (lf 120409073868939)) (node (lf 1126002723126591642) (lf 8265060181606887161914) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401054597152) (lf 1022424879364341808) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195139) (lf 122060555943968) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553286) (lf 1135026961925505114) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575462789254) (lf 9298185946023162839116) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731273498665) (lf 7674566187574735667212) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391803) (lf 107764890763324) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 122059750883408) (lf 1597575)) (node (lf 7046897705) (lf 1135032458745249797) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1135030259721961550) (lf 14564335817) (lf 14564335817)) (node (lf 16175145129) (lf 6493929531958414721038) (lf 16175145129) (lf 16175145129))) (node (node (lf 1206973497100812292) (lf 3424627) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1450033) (lf 8855473078959908634670) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 124803965485068) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 936853186030469140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5838675991) (lf 1026919680013271092) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091751) (lf 918834384776822838) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905540248) (lf 1022431474957811738) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781943) (lf 999913476820959258) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214780943) (lf 1080976068271767557) (lf 2214780943) (lf 2214780943)) (node (lf 175925887369248) (lf 963872583295090746) (lf 175925887369248) (lf 175925887369248)) (node (lf 8302034753247350751392) (lf 15235530812) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162383) (lf 120959031099430) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3490133) (lf 999913479773749318) (lf 1613957)) (node (lf 3959775243) (lf 1135039056553410672) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 8486511197877514797142) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 6789122473134578204686) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 8264979113515059462196) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 124804099702798) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 7305631311597431685142) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 918834388602028086) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 8043744286519220420662) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 1044959918857977888) (lf 120410684874907) (lf 120410684874907)) (node (lf 1777849) (lf 7969822190140798730272) (lf 1777849) (lf 1777849))) (node (node (lf 2886000675) (lf 126450682937349) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 9298194943326812946490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644037) (lf 1044959921273897028) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178789) (lf 120958090706992) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1187975) (lf 3408225) (lf 1187975) (lf 1187975)) (node (lf 15906152589) (lf 8043618181331607306286) (lf 15906152589) (lf 15906152589)) (node (lf 121510062301325) (lf 9298185953719744233562) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 122055320633358) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 819750798753185838) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1035926877187457076) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 120956345876502) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 100064618856502) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 8855464076158700388406) (lf 33539064487963) (lf 33539064487963)) (node (lf 123160269373654) (lf 124807321796646) (lf 123160269373654) (lf 123160269373654)) (node (lf 16980549853) (lf 999906880153747488) (lf 16980549853) (lf 16980549853))) (node (node (lf 12148056227) (lf 1135024762902249558) (lf 12148056227) (lf 12148056227)) (node (lf 56630687948871) (lf 9298122895628379537484) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 6789041407241773760524) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375413) (lf 882809992917844024) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 1135002771931119662) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 9298194966416557129828) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 855771900062990356) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 95666438127662) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1008905281033994292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 124807321665558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 6493974574551758274586) (lf 2007269) (lf 2007269))) (node (node (lf 14832378011) (lf 1135009369000722439) (lf 14832378011) (lf 14832378011)) (node (lf 68723570860085) (lf 9298077849736501100602) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025179345) (lf 1044959919931719728) (lf 123710025179345) (lf 123710025179345)) (node (lf 3449251) (lf 990888686051000356) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298467) (lf 119855828156506) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416071) (lf 1035940072937799756) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 990883186882166796) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522875) (lf 14765506620) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p35919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b63a8905b06ee418c16882d322691e363c6805ca0b71d44328824f04a2416a3f9c85b0fe5455e33c9156910b221431b516b8d1a0a528b4c7450e1a1d9a898c7510dd60b4416991310a91459e3a8854d02e615142a186510dd60de23bec77d1161459623f869ca22b1d2421586612229458e1258652a2c344bc32951578e92218c8ab9124a2934524421515f872a3fca8acc67322b14576403839ea2b709148acc0b304cd455e42787630f0a1af44578754a2ab22fc42751258e92149c292862d22491da63a38768a2a706bc2b951518d0a1da2415d0a31055218e3a288bd11821e143be88af10a245423c0c78110c5454629385250c4e1afc3aa514f820204c28a6c50d09c9141e14f869c8a03141c36f8500a2971a1c85851499152230a8a3c7470eaa45163eb91438e8e1c2c33f87648bb316942ec51418cc21d76379875ca27f089c11085c8a0cb16a42d6820490ff1e1443f863690af215c83290b0a27b1e0442b47618ea21d8289dc661184f1d1c89c8755115e1e1442788bd184d44e621686850e8e1af435f87630962148a89bc8b310a144d621b9130a26702640ba9131886a00b2897c433085e00b2896c763096312c4428512b81320ec4084802ca25319c413151038ce6440a893c873118544963628762a24716ac2d6802ca2431c343b1511f916e209644a8824a23b1a6c88dc8b11166223a88cd0711119445e09084e6a22b23043be8851117a1e1445787550d7e148a889c6790ec5441e2d3866d21a91fde05982648faf43e445e47838f061f5a3bfc7470ed6230c3bf87eb11821df43fb823b057a441c1b1911187260c4a3e9c7d310e722a4439510f847609d2440c8810c6d44361ef85d8a21711ec34e510981d20aca883c76b21ee09d2882c63710aa22544425103816609a2880c2bd06c509be31486350d3a09bc23b50ff829e04a2271c4b909c51d8e3a38762a1fb213c45f881ea1f7213c87cc8bf115d1f5644a87d484f71d1c11d827b0ed643de3ea8895118943d6101868f040d43ce07c81188f1b222c3c650f1859e1bb40828336a1df0e9c1f950ed807a08840e081ea86070c841ad42f985f21b6418150eb809e088c1408202a1d313042a150e781fe03f437650e5858a0dc2871c1290e4204aa870c2c3066d415e38f9056a1bf1b8437584fea1bb00ec0a9807a8bcb16a42f28652a1b71c0417e50d980a2436286bd0d50ca61d3c0bc4f6f844608841314f61a1ae3d842028f6e9ed3436c7b483fd1ec1436e20184091eb143661d683f0a1af10342048f5aa1ab1d441228652a1a70c7c1408386a1a3013c112807aa19f14f432950cd848219cc865c4310ca5432635984b4a18f014420b807aa18b0bcc37f81eaa1870d6c860c701060142fe0bd8300a17b061c18047c1915a1f02001c221000500360ab81b88007013c0e0820680030034001800100ba0f843c388159156205285dc49d00f542e63fb88b30f711d6e457875aa16f02f40d250b58d9a14a2859c24504d206141bb50b18e8e1c3c3b550afa15e1d6c45787850fea226c1b186330d9d42be31286290d9e0d8c856c89f11521fe2855c06f0a3d42a645f87f4a14f1d1c15e870f06d6423c3b250a5a12215ba851c8bf10b912c63be88c0895712ac03984b0a0b341642a450a19fee381c2208ffaa13f11f42b9509d8e8e1a1c11d8769211e0d9a84dc341073942661628300a12f02740e78268a10f14342b7507d8b4e171a836c7210dd9318e3a784310a8d309e3a38685085a1d8c362852297f7322c6138b6599122fec42b87810ffa2d925fdcc8b210e318c6138c890dfa1d343a3906d17f61d82836c4bb20f92fee645908718c6309c644874d0e8e19043378bfb0856149c0af8169177a41b41bb5087984e3224837c6fd20c141a6464839f101f1e0c4074b658dfa41844638c8b18c61d343a3906f0ece1da454f86c70c5e42545de906916ca421a84ac16906d54246838885c96cb1d1c5b2507d8aa615646318bfb0856148a82fc6fd20bd309e3a3907d177a309c3c288af0de60df43ac508383ca01ea613c747117a309a83ec74720fa420c4578785117a2d963b387690e1e1a1c5b28385153d420e3a390830e8e424c0af90910d7a1afc3b388c102e61df463188510a49424e3a8824506ed42463a3815f0eaa188c3138769118205cc3be8c6310a2149a841c2c5160e1bd41c08758a0fb09143a8874706e20b2c162906916ca2c1c460870f0dea1df4428907d2106318a845c747212142163a3908b0f0a22bc84287f70efa2304848c7670ed21af43118756a10b0d943609084a11f2304846c8b30fed422e3a387f5117a0d943638766a1130ae41b1508784960dc2842c3670c521d5a841c75102e60dd2840c747109e21443c2877d115e23043aa86230ec541f63a8874720fa22f43c288af0eaa189c293815f20ff09141ba507d8ea21d1c3b190690c5a1a1c2938a9f02be092c1bc507b85960e3a83cc637118222064598880a0d71d248355077874e104437f83cca0eb1d240b48366a0e7201c838c8bf117941be3438768a0db1d24645842b20d223043be885120d712ec291506985962d94833c70f0ecd41963c088c6a0c7151c3758376984f1da43428c26a0c3154c82fc67120bb1d343b0505b8a8e416626384c90059415e2d4868f040217ba82ac3ad07f1414e21483df08e5) (ReplayFast.packedGroup 6 0x229c3bc47cd914e1f323d8c8a70f611e9e45387a69023229c40c47e790221f9a3dec8110f7920fe432883e904f219441347bb90ca1eea43ec895110921ae44a88928fc722a43f1483b915220ea409c8a910d52016402881290f7201443e484d900a213241bc805106d2076402881c90b7216c43d47dd90b61f723e7c85b0f9d1f1e42d87c68eef22b43bb477591561dd23e4c8ab0f911b3e45286ce9113228c367488791421b3a441c89b0d9d18de44486368f23221c31b478f910618da02ec79100b91e263c7805c8f0f1e2402e477b8f0e0172009c77b00251de63bc80128eef1ddc009523d877a197c37b844d013a09a40e785bc8fff1ffc40888c90ec548ee0b483650d9a1d1c1b386350d8e18bc3b18851918222cc4288528a2a31d1c8a843638e960d8a1b5c74b06d50d963a5836486d31d2c1b447558e8a1d52293c7490a4d148e3a485228a4b1d2429245298e9214a22dbc5a30b6d16ee2d185ba8b73168c2dc45bd8b4616f2910c0512441487e025921ea1ff013487f5179809645e28e7c5a9239d456e339915aa32701448c9507f8ea241fa8cdc2412335438e02690e2a1eb013c87a513f8b4e44fa879c03b21e543be02890eea2530914894514f809a453a91cc685224143a63a790e8a1cb1d448724203809e080a102c04f0409081e02782068417013c10543f580a20fd21fcc05107f10fce02883f287e301441f843f780a20fda82ac05120a9082602782088a8b1d3c2a245438e9e150a1bcc75106f115263a785488a831d3c2a045478e9e151a0e6c5ad03990ece2d583b2818f012c06345ef8b5217ba095c04d025504b6026812c82630134098412f809a04ba062c04b0189030602580c08187012c061411980760462094c04d025117262d385c88b9b169c2e645ed8b5217b22f5c5a90bd517a62d485e88bcf16a42f341eb807a07aa1e5c03f07950f2601f83c8879f00fc1e743cd807e0f321e8c03f07a10dc63a8837086e71d441b943758ea20dd21bbc75106ed172e2d385ca8b9f169c2e752238096488a90dc7452435481e01e92068b8f198c2e351db8cce476a8bbc74f22ed41960279064a0ef00fc83b47758eea004a91bc5830a3d48d6060809324670254329523180ba04443d28788a45f0fd42d583af0dd948b63258251049e1bb4915c4c3098a00b2804c64b201148a66d48da3244f134c67150098c92026c8914f9ba012174c7cd52258cfe175a911c0e5243d48861d683f2a43f0254061521d8096013c14b51e98b5208048f4521b8e921d1c636521980a2140290bc5ad0c9607ac1325215885211f423b52138e161c34625520986aa4822908d0511f1e16cc81d520f86aa049419c4aa18d0e19fc550520d848a05f413351c58a364712905c5190a0948261a9807aa40f018c00e81eaa40b3a9470c84711d45480e026804f067948068388866a2f716943418713240122c68bd88b0a40307bc2eb47f58e8a1fd28ffc7d304e91d6e378865d0e8a1d6a8fec6f10cba1d5e3a28756a3f716a48f451f9885a41aa8fbc03b007a33846a382df1b0147d61ef8dc4a3e700e401e8268a3e300ec01e91eca3df00ec01e890523db1c0484c5073a0e60e728f5c23b21691d663a28758a11308ec84451e98c161c5c8e751e783da0a7c13a50f9897e14923fac75721f21fd28f2d1e5200520be44a882ea3cb16cc7fb51e3835e0e728f0c2df0735477e45d880f073545163a291450ead477616a86eca3ab1c048ea51db807200f4156824104c9476615b83410625475e3ea87faa15b42b436751d5807600f416191d48fa322fc3e851d586a20bfa8e9c20f1ad547068e0805ca3a301748e080a4a39f1a2c2f451cda152201a427c84f117e21742b751a5a1fa11122e3c5a70dfe184c2e3486d912a21b22eac67f0ba91e2e453878b00b9126624c91a500b946a602e91a903a9472e43588a9116947260a6807aa38f0a0410247ad91561eb28e2c51d00f546c60ab91b0913b22cc44e86ce8f4b22b43d251c380ba027c8e0c7950f1112a6254807aa37f1c2c3898b6ea37b0ae415e8ab4a3770c5446187eb91521faa8dcc55b033146de37c889f9152227c36747e191661f82423c8a7108d1e7e455879ea36b0e2c14a476b8e1619fc28283d30ed6449c2ea483390661e564568794a36705648d8c0ed00f546be077807aa35b02b41334ac187020df456049e793d2279c03d4a019402280c03d51ab80ba075c8d4c7c10f1146968d2878aa34f126c42391a5914e20d28d1c2b100f51f0e45387c2a3432894513807aa33f41cc1cd519d82b601ea8cdc2ad23331a3414c51978272051c2725195a0d61bcc31387548a570d9c8c2852aa32713041d783f0a3230cf419a8101029a04aa8c7d1770a8e194c26484c7048e4636121802ca31703bc0dc80770965462616982d1225d461e3a482bd02d2425429291858ffe204442c51838e96419a851d0a3109d0c5e38a8316a30303b40dc48439152210a418c865106122f640887fe90eb225443a47f5917a1fd43b2c7470eca1b1c1b1450788f6141a8bfd0a9115d440634d829f052942d63a59100a0eb1d2c0b4907506ca18d485a517d8e9605a42934785909e06bc3c2885d0ae545ee459885ea21b1694886517981c6030a8bbc6490dce151a18bc121062d45d61ef85d4a2e7218c89251718be61a6a8b7c41d00f5)) (q (ReplayFast.packedGroup 6 0xebc2655361885611329afc1210e2a4d3a9aec57b0ee54d6e165838524cd4d66080812aa6af4d4c29253558a4215929a9c15f21254d46362862d0a454d3e1a082b706294d361a89336a6970b2c9665349918e22e43b487670c461af43aa534782420c529a2c2cb0dd94cfe42c913d117a231c99f53438c6a0daa9a0c16926454cfe3b4933d8ece18bc363836aa6770dfc44a53398d0e1da299bc2c321b54cd639785e6a6670b3410253318e0e07a4997c2c306a20bea996c24104cd4cae1208298a6531c1c376532781a60292992c16906d14c8e25d8524a6430ef42de531f83d20c0297cc2c525864be298ec66115a60b1432a86610cba2fd40f49066a637060c0bf8e7ea1370e0484d5319a48e1d641c08ad2a62f091433990d50dd20dda452c42d0d1211e23c1c2bd114918de3c18636a4bf1c1c92f53158eaa1f5c3b35313817a11e2988d22d06ed4c3e38e86eca61b1bfc94f530b8c62148a984c08900594c1e38b85ee953f1a1c54f53058d0a42c2981c12107be139a8c3c1490251229642c913d117a231c452862f2161215e0b491870a4a18bc42b530183d2172297fd12722f54bf638e85e8a5f71694389889ea5f30b141b952f78dea1d6297ac0bd0d1209da18bc2bd062d485605e868924294bce08b807aa29b12e48a652918ca2099a5a8c42d017a1a2423b4b47857a0d9259cc14f025d2cae17187e78fce1b3a104c22504112c6658c876f16324a445ac92f316562ce45a881af16da4b545a38553204a43a40b9838a967342cc8aa885d16714bce58c92f18dfa4ada977c8c722a14bb60f49102a5d701bc25a52e9858a0bf2973c47b0ae54b963308755115e4b8e83891509deb3bd40cf8e6ea5c316742cb8f72a4df052c0944b19a5c249bc5b5929116324042970d26f0a9a49bc5b58b590aa22cac3798b190eb222e43c08b39835e15cc23e8b38a5bf07a433685cea4df2dac5a8926f16d94b6e37992daa5bb109c95652db8cc24b663aa88af22aa42ca95ec17322d94a4695e92910aba2d1c5b68b39247223043be876f16d62c6496bc6f30eb14b3e21892aca5234b3c5b686fd25222daa968c17325954b3e9678b6b25a22d6296ac70d0a1a4b4e3b390910ae14b465b681af257a2ce48a888c70f0215cc23e8b2b0a9f153c337905ca59f1d4c3b952cd848a0dc2965c4310aa2151a964c2c50dd94b1e379850d0eb24b164588570a5870ddc125838ea58319cc059846ca57b2d442b292bd16d94afe89e88c70ecd4af63b78b6b24df49bc595913b167149be59c913922a21f5c93752bb91821df43aa52b98cba1bc43aa52b78cde156482e52b58126031a959c24521c94ac60ef8262a29312ec8a45235886248d294fc717253d4a469488b38a5531bcc386850d255215c2957c3ab07914ab633980b308d14aae3aa87d70ec54a9637d889ea2931bcc840c8b32102148c46092a489cb452427252a990be21743be9071254f1d543118762a54b18b43b152a38c5a1da2950c5f107a6179a94fc609227d4a6e89e8524a5231a1437786ff16be197494d513f8bce17b431c868f227e4a44101529d8fae1d5a94dc755253322bc94bd0710ed14a5634785e6a52720fc45c529183821722947d24708fa490e92188b8a51b066c272528b8eae45fc1b252898cbe143437b84b9077a135c222882510794a1e0948021018d4a161138202a50744dc29152818e020d6a93fc6f3248d0f1e33583c720f949f63a382b90ec649ee44e88c0a4f344f444452578cd2495a93bc091018149d60a6812896330e041be8ab3163249ce0b99271858a424a937c6730eb21d541be83810cba2c645598b5f016609140f48268a4db08bc1ad526b8f121f3c0f8526985320a6c1248206a4cf092c1b852658ffe48ea931c2b906c9498604880c69eeb3cac2e98f74a32b197c8ca525f83d20bea92ec8c1226e42ca92dd0fb0ead22ce89b877d1165496609187ad0ef5495e381907ca4ab02448bc52538122030a928c2b906d5493e8518570a49b169c120924b8cda194a924c83f10dd491e3308754914711f4451524581ca0312921c7810add490625f923f8856148a91ac54b0a8148960d78570a42f08c4310520f885a148a905c4d71076214a901c029025147460808128a38f19848a351b18aba13042a05195877a16d28c8c23b06d5463e07180c4a2eb0e9c1fa50f9a27a148a862c7750ef542ce215906a8ed71d1c3b5509580624742844c74f231d14ae3a5852a84df1a2413750678ea242ca831c745215d41660259234a0a7169c90b48bfa4064642459c745232922b63a7905891571c448ba427b8d0e09ea454c22b2189229e3a89062914b1d2c84a48a38d02414a450c5a52449226e38c920e912b1d2c84445d58b4a1752449c04f238d222e11791b0910b1d1c87c48838e32482a181c14d060521e63a3906686cf1d2c1b345b58b4616d2088c0330221075e01a81d683ab00d40ea43bf806e0efa051c0310145027e018809e814300c405040a580620292091c045024502fe02180be83e7011c0f941f5808e07d20f8c04703e1076601a81d883ef011c0fb43e380920f8a1f2c04907c90f8602483e087cf01241f347678e8e1d9a2ebc5a50bad2086459882090d322cc4344865917e220a420c8bf10811ede45f87b68027222c00947c591161f123ccc88b0f31206644588788ef3) (q (ReplayFast.packedGroup 6 0x8546ac54f39afe0e5c6d054d1882a5342a78cd3d1ba737342b68dd2a9df33ac2b68ce899a7339c2708cd2a9db0ffc3c354eb8b4e16b4a5954e9a1521f7aa73c5b31a65539602480451a05538e0a694e18dba1b9c2d485ab07e61412a6fcd3b29bb372c2b68dd0a9731b7437494b8a9b7169c2d6822d03d5536624683bd1b6d535e69984d31a7153562d385ab0799414e033807101d603c482954cfa99e34a2a69c85b0f1153462d485ab09d60fd2a67c5d31a6953361389402a99742341b154c988b210641e554af807652baa63c41907995316460908d06c9530e2d385a900ca018c31054c19b220e646bf54bf9a8a16cc6c254bd840e0a529ffc0eb27fd52de0ad807b045e52daa5dd0ed052952e60938338a96f08ac13254b581d612b28fac6dd0dce16a40268051140e14244ea91f5137552ce11581ea9a1737146e984e11a1552c6119835aa95f03ec0459122a95b169c2d4807700ea1882a55c859117a0d92a54c4210d6e529e07884b28e071c0c82e54a582e205b401653018e0e4c02a51c6390c820a62a50c66d20f9527e0a784f10259527638090f2a9370e9c1e65499850a0aca27ec4f709fa1bb2a4bc225040d43ce0a490f2a92b1b8436c907d074e44fa1b8c2d1049e0dc2a49c5ef250a179aa48c5cf045a41f2535c48d090a29aaa47c66b078a173aa46c67304d14cd638b93350dd9522e07480f108cd522639387330dd9521e33284a5290b039c234548382e615448b646b18d621aa432954818862152c2a251318dd644c2a3fc651049e0944456547d897e14a2a3dc1211ded51e62188540a8ef009c0f554758e360cdaa39c70d097e4202a38c529227a231c91c546fa53a1d8a455c5a5115551b60a5812aa8d71d5487d920ea8d3213c90753f384324fcaa33c14d025d519645b886b0d3144c62a484372261518e26084fea8c314ec8b6545f8e364d12a2ec66d04cd4d163a89344a8b7157487454598aba48d2a2bc2bb21891f6610e80d5013e0a9c3ca87d8a8ab1d8ca29c62f06c5514638e85e6a89f0b2c1b8544d90fa221a3f3d3b3056e1f9aa25d2af07920e9c27f544990da2152a23c82710dd511620e83d0a88718243a1544187be48e4462882f08e550fe28187eb02360c52a1ec3b5088950ee0b49366a87347341cd543785861bb2a1ac5f1053e1a6aa19c1c1040550c62188435079550be1168620a85b1b8417d542b83d219b4131486990d2223aa14c159284f03bc0dc54258592045417e542384d6099c0ef8247005950862f985b4a83f1b7c3a152ed848a4bb2a0ec71b06a24382a0dc6f528330dfc3ab541789824b2a980c66d2601505637987548e6b040c08287298e6a1ca43765413825a504608281030dd9502ea05877a88db18e4322846688cb11b431f8464a81f0b1c166835aa81b0b44127837683e7174c0f9540b8f9207c413680c08bbf00c406b877a89df177c27783f4a81319043288468a80f0bc408c54058e0e173a3dac81d0f69500e3c487dd054d4fce0238035037a4fcc0f987c90f7e1dec2fe81d6900b20143ce540181e212d29ffc45f09694ff603c80750a3d4d9603a9364a7f705640dc52cf8aa24b3a9fcc6390c8a11a29fbc07703714fd6403839ca7e700d42fc85f32355447632c911ca7e3100c3c553ef80f20aca9f6c6590dea0e043ab53eb85864ec29f4c71f0d1e08042f453e78c7e194413147058ce20cee382905c86670cec3708332a7cb050407a84e102454f8e339846aa7c321d444353df820e1bb29eec1c503d54f6e2c5851e85ef08b401390e705ee4f662e081eaa7af0444004809ea79b4f340ea53d58dfe17229e9c4df0a3d1f1e193831d0dd91e6e3e3879aa7a3170c1e653cf89f20fc29e6c7c70f554f2e2cb84b2a79301fc05f45bf8b7e0f329e3c79501414f1604480df01851d9683890a90ec94f0e4048807211a41c43b253c18dd21b7419c53bf8e964ef443e87fb118a1d929dec6c30d964eee3b193b9a11e0d8a9dbc24521260b14168826704d24ed611481eaa23b44743aa53b3856e0d0417153b18e360cd29d7c0ed001945be01f916e8933102c2b680db09314eb62aa92aca757130428153a997320df462550ada15a22529d3c6c706c54e9610881f6a747102c6e753a19b86359c2e98dd4a73f0c84097539d8f12216c302539ba456140a9ccc70b2286449c2ea53978dc21bac2815395847609da9c9c08901814e460de81d4a71f0b846a884d31a954e3667882e11aad4e2e1e68462a7131bd45765175a0fa0f1c8ba53878de2451a9c2c1af07414dd601f803908cd4c669ba85530aa2153498c8c79270731ec5f786f30cc21d5498a88af0e1e41c458c9355a6724d6c54a5319a6ea154c9aa85510a6249c498c8c01185a1a149c0c47d26ff06bc9bcc769263b42442b953198de64c649ad8b190e1e21e498a88c1263a4d763be83810eb14c669bc88c10efa4c629aad3750aa2154c9aa8c8f180606bc9ae87810ae64df623e8c2ea6f71d44165906c86f30b2c1bc5379a672454453e537781c203129bad35526ea31a42ab8564a6eb4d5463585650aaa4dce5f386f30cc21d54457907126e345446094e41834239029b7c2b725f54db69a58b18a6d7092c872535d91724d24635855124fe300a9aad35d0aae4d529b4c65f26414d9e15c837b06c94d9603782b286f30e141258378a6c7) (ReplayFast.packedGroup 6 0xd6aaa3d4110255551620a83f0aa8703e4095432386460c6437650c7845a431aaa0c213041e3eac1788f7ca7e301249f8553f802a006c03d5539838a0b52179c2f305d61bb29ebc79527ad4f4e02281350ef61eb49e9812290e3227443885d8aa6b13ac1f8552d88c20f22a94c7190e2e0fd2864c4210b224322a92c2eb03d50bb608c82ed05ea1bb2046c08d011e194a9e8c41d27a1548e03f951588820282a89c14f26b1543e01c80e700f553e61bd8894a9eb1c3c1a0919f0ec51e6e1d583ce84ff09fc14586528147028c3cd9390a9e703dc16f81108b83170487654d9808e100c2e9878929731f3c0fa54b78056009c1e68077023151a60398071079a4ec601581eaa71f13d4082812aa453040487f50ab80e642aa8fac66508d53dbe6a38d929b3f3dbc4498337040d35b66b68d71073236026c7cca70ada32a26b6c395072e35b26a3c3951b053516048912299df34842b68d1e9563192ca9f45a186a253aa0ecd5350ce21b543b6876f0c9647cc82e85a70b5615642a983cf19de076413495190b420bc45584cdb809a013c9e04ae581c60acc143828327612b6e25d9468956315946c783951b3d16860d486e90daa063c17e934d0e7e0d648e885a11562448c0b787aa956305ac3d5c38b2451168636e86e700ca014402f84b50a0a157c6e991f483b3169c2d583cf19de192c8f986e70dd21b540c280ad0152063412c90930602336ca5b85a12246042c0ec822f0e7e0c0c91445a18b4e16ac1e78065124224a448e890f2a2653620ecd38f027a169c2d583cf009a448c07981110f521f143d585a11aae07641ca952d2722351a0ecc1d91a89168636a86e9060216842d385a9242e1cec2108ab115b62afc57b8aff15f22bac3a582bd22861c3c37b84bb24f52b6ea8883951567361c2b68d889563169c2d583cf15622acc55594d9155d1eae026912301e61b5437483010b4e16a418294b90f56158c90b873b0842374c5688ae515f62bfc57c8aeb15b610ac33c847f288152de37485a70b560f3c32591f30dce16a42d6804f1ede081c4499123060a03cc0858325271e1eac39d9228a71f543c67047ab827a04443d487ab0f8a1fcc9c78d47072a35129c7c1d9042e0d2a0eccd91297e08640ec4cdb84b2192c8f986e70dd216a42d68d55045e1cf466d804f040e0c94a854d55aa2a35146c082e119bd336eaa082592a2a53f432591f31aae35546788ce519b6337c66c85b3008e06f4117873f03ae0acca9387bf0f8209b43e4878703e6036c67394b719d1355636a86e906021b74373938f2a26019403b8079083e448c3a1810b06b6049c2b18d5505c2367a9c7d5152a520b846a2873f271d33be32591f30dba1b9c37485a70b5a1b541338263030a02a40c6952329fa53e4a7594db03d6481c3a18d592a8201e403a91232a26147c079810b09da33bc9e294f529e6363c16e8d9ea9e704f408887a929e61e34a90c0cd199153e637486d505ae0bf419f873d0e7e54846ac95272a825494a9c8d771a36358406c80f7008e53e2aa0c3fb2a26474aa9cd525072e134c6bd55358ce21b5482e864b2a72062c133953901da19c436a905d0ede550437481892a695506325818b2a7f09a4a8c8266aa7b1a5c69b553b99ae050469c55398ce21b543b6876f0c9647cc82e85a70b5216b42d58559079e34cc01b953b0f2e1e54a9c8183031a09a41338c950452546417881151a5a34c44498d29008e084ca9e873b1a7e1024a9f8787027233d402694fb201154fe06480cb05660a1c65b553d9a5a00dc36e85a70b521b5469c8743080e051c90b878b0842035c69b55398b4e16ac1e7864b0dd21b5466b9539030a09a413395192a820bf2a9dc5a70b560f3c699953d2a720614a9d553999ae169c2d583cf1a1e063c07b80a92a72349ca9f8d2d2a831cfca6b553f9a5e0b8432585a90b5a04fc10b81110f521eac3e287f32a560d2c69483051ede081aa9ccd2f04b2548c6958d29008e0844a9c94eb072634b2a9cccd71a1e03dc2d385ab079e34cc37486d505ae0bf439e873f1a7e34e4204814129f20374a9c553d831a54ee64a95372a7312ac69b55378882035c0525535801a0bf2a99c2dd027e0442a98c80f074154be4358854aa5b0e546ae550f872a337aa85c10b2245474ea858dbf080a373a6abd50f23a6355aa95c2e1272154a6a7e8da11a8e33846ca8d5d1b32543ca85813d0b66011c0de80db2355549e0a2813d19d554961cb8cdcaa47192c8f986e70dd2169c2d485ad0daa013c7b7820721da448c17e832502155486a7e85a90b5a36846b88d811a2e33846ca821d01b208aca75813d01ee102416b81110f521e3402380451aba33f4a8fc325040d037e06f9392aa3b034ca8dc081013d54662d385ad2769545e06e80cf19915456a8a8ce105b63362a8ac2dd05be351aa89c59127fd54466cc856d1b35543e10c82151a81543601b80351a95542e20684091b6d54260de91a8aa0f174c6cb550588824252a81c0d301b6329aa80c78b0f0e1e5c9ebc7a527ad53fe23083cea9fb00cc01b8ce4a9f7038c14382b2a9e7036c09e80330f521e3420694f2a9f300cc91854f785e253aaa71cdcf0ada3752a5bc0510c9616a42d5859108260fd49ff826904ce00f411580f1296e538c03d54f5808e010c65d54cd8d2e53326accd591afe08446b54d59843a)))) (q (q (ReplayFast.packedGroup 6 0x3f02438c1f71f7a3a3420c956690b7161c0dc433189a63edc7df84112aae09ac22c83311c010c260fb8fbd1d1a0c24ab345df9c024f1472a43099d9a178c7e181f71f7a1ce474685df06123cc4207885b0bbe0114438485b8bbe011401982f508323eec06d885a90e33efc207803305ea00a4aac826b08b238047dd80d310b715b4424c78d1092144a2efc02909be13847dc841107e10c2694f93d31f72104476680450bc63f0c0fb8fbd081e1ce4746803305ea00a41848fab02ae54fc06480e10f0e39543ca923686133ee4208840f00660bd407980291ae635bc26a84cf2ab20f342d783091f760c3622c8fbe8613011406b85df0f121eb442d81230c021814184830b061a19dc438552d8832117622e83c8a7a7178c7e18ecd03ee3ef439c8e8d27a6543e0108fbf2ac206840bf8f0ea7a700cc17a802900e6032407380e127e2380472a8797246f556403f85e1887602820fbc1f70b833ee420a85c083ef178479881f71f760084aad8e55065f039406141f78e72178c7e18e8d00660bd42f08f3101b6100c024832f1d9a1dec3e4819b2ab63c3c72a8fb502d60e2c1c6830504da0a347c885d303ed0cbe6b88d75029e3ed47e084ed025e0cbc398941091531cc439294108bc31ce42f18fc31d1a0bd400d801502b217847dd840d11523b3402292371f723f042c1952d2a1e01ec70080c901c2177c72a879f08e24f240d0826d1e1e3ed40648159006603cc0b593d3060a0e1aa96c41b1f6e54b406b929eaa5b00cc17a93f10f2e3efc0c5817f1c023c3c0409514a46f3f0420a815909d648da454c159003600544548fb9082a13c403d81b70a3d22a60808f0f0bc63f0c2f08fbb02b21ce4746803305ea006c00a802911523edc20d950f00f63804064808127e21e5c050843b079122a602481011e1e103401982f51152380404080d72382545239cce8d026a050409f8ecd1f7a1ce47d545e1883e178239ccd711aea1cb639687388bc7178c74680290e763ef42698fb71f7e1074a9653d98042030a2f1ce010bc63a3417a80290e763ef40a084d31f6e3efc20e83c9087611647dd80d7081642522f1c0450bc63b32135c4d32ab211847db426184c2190413553cf88e2558294fce011153062c7df45e3804e00a4024804711523ee47c88127082e178c1fa425784ae194a454c049008e3ee44548f908f6b3ee49e78fc08e6b3b346b88d750e691cde7de872b89e20fc22f0c15901de54fa2e0c0292a6a3f02198c0d71f750bde09187b507c90bd617a8fab043e3f0c10b8f7d04263e4410680271ae235d419882f70bc2081c1968fb486630bd47d5821f1f86085c7be82131f22083401380291ae235d474693d11f6e1cac9ec8737040e081416785c10e520bd47d582131f220cc47668d711aea1b7c08490f11e1e0a34ab9473785ea3eac10b8f7d043e3f0c013820d0e5618240f5472b85ea179616490da85eb00a439582c90bca0bd4746873706024f44aae42f58bca1cac1649563041a009c6b88d7501fe0bd4aa086ed1f22178410345e59f86009cab185e52ae2083410a8f910e2e081a395c5e52ac6083401387370e563f0c10c82151efa3e440f5929f040d1cae39b85e52ac6083401380291ae235d43a08fbd2ada55d41038f91041e3df49e88fb70e5655de2698e8c8e571cac8735575aac64a7aab6c20d004e00a46b88d7503d63df41078f91040e17848738e8d09a655b239bc5e52ac6009c36887372ae308347e182151f22081c87a85e68bcb083401395711f8608647be85e50dfe1c040f545e5841a558c01395711f8608547c882070e2e080c10c8f7d0bca35c46ba90e72aea07acab2866d04821044aab8267016254faabace8d041a558c01395711f8608547c882070e2e08647be8d711aea0bcc26295750e7e3ef2abad5750822559aabac02907e155ce0d08e54aae3558c1068027005235c46ba872b0e6e1d0445490e71f7a3e44746820f1efa4f44ab3c4d31f6d179639e85e49153178c10345e586b2558c1068015004e35d47e18219042a3df47c888a903d6559410382030cda0904aab826708ae1792ab1d5631efa083cab3556f88c2553c700556d9f6e55a620e83ccaac71c6cab19568aad7063413355699f860854ab3cf91063e3ed2ab2d4a103d5558e1a88d711aea0bdc746820d004e07ac2e1955daaba3edaaafc19b1e6155763a085c189a63ef2198c20d1ae235d42e083311f560c941938f91042a083c7e1955d1ef90cc62e095631ae235d41098217043e3e447be8fc3066255922e0c20d0b823eac0a6955f06b5170610b8f7d043e3f0c6b88d75041a009c1098f91040e1784a0887010b8155962e094108e731ce4a08556381f2557c08190daaabf55947e1955f041a35c46ba9563064a1c7c7c8955d041e3df2ab1d55f020a35c46ba95671f22083cab18f7caacf0534ab28fc32abe03e4081820d1ae235d42f0955d21855596aaf81051ae235d410c821f1efa3eacab1c71705e5557e10680272abe3f0c10a821f1f22547c7d5555f9ae235d4aaf8701282155860618e54aabf03e408186d10e560bf2aaec105004e504417993d8aab7067c0ce8ecd02023c3aaacc4d307923eda994c2c32651555e1d384110791555622e84acaaa7106c28f551581ae5452aa8c5890371553e04080a0aa9b0ffc1f0554b82b203840dc5549844a) (ReplayFast.packedGroup 6 0x4402ac9c37d0eae22bc854870f216a18bca375559915e18bcaac55918482199c329558f82d21da43b3862f0c5a1b14295558da0ae4fa4ac5c41707e145c61509170ab131d5cac3c7d710f156162a692bc8b831a1c05e85c10ec551662609458ab0705ccac0c2cb06ed4ed6339948d276a099a254d365056604640db8198894f129c254557fa83645fc99d557d8be645eaabdc2cb21254c463a893108ed716943b550798e8e41e2ab7c64d2add4aee32c92baa53b196494e40a3841e028aa6cc21529b10bb60a982eca66b16a499a4499828a1262916c751245948be028922e8eff1a1c3bf47ff8e1e1ffaa1cc37b287135c632c8d70a8831a14a2054618a5a51828bac66b22e94ef631593bcaaf319e48584f31809a3cc2a79c13f29e555de06a80a0a653169c994552381a2548aa95c20f2a5507ce10a81f2a5c31614970552584565492abac1492a854e461079390a0a718ec8294ab18c762ac2a03c153280d4fae1a893ea91571a0445553c981964f229cfc14d273d228638588a08bab1c2c2ea48938446224aa19c2212865526e208949aaae7106ca6a52df8e0e4b7aab8c413244143be20890ee8fff1ffc85a50798b4a41e48a1556f8f6a02640bc4e5b833e396aab6c3810542477c9f652bba57642c27dbc2c91f6d559e897918902d60dda94ed29d2161558e46295618faa4bd28c6c0b30b4e10c4844846b0ca605b40b883c5231950e6a1c94f8aabf0ab4996555d85624822aadc8bd11761d62aacd0a906c5523e38381e92206523c1238243005a0b2408a8300aa8310c42a88544aa6b555c2f34369a30a0da2a87c6230c524eeaa10c3630e6f22f439b53df8c264c028cec22f23394f4e44e87e906254f3e18f90eaa79b1c742f65359808a04ec3c54805842a16cc0ebc1bd03ad0efe02d8055014a20141df4291849a0a4491952c9809e00b40ff8128a53f039492952378a2a14028d7c6670d7541660719276a08318e432382629f871c642844fbd81ca03027dcc099012e194a7dbc2c700593eae07581989f2305d40164f7d8cc210ac2224f31829646ba787c75125913b362ac833a9d1b424c86a8e6f82de05ac8914e5584fe380607190589aeb10a42224d73a2361a726b8c2a10d350a6e20983f285270a6c32382929adf19f413b48a98b4a19dc43f4817991a2dbc5548c870e7318249f44703963a29a482b8bc08cd319a4381473791921da239ac8c1211a2d1a396ce6f09c239a2395c1e103991ca68919077074e1bb4168802c8bbf22dc43685bc8b830cc40d2445d8cae50821f3c0e124a50f869c793590a8d0cc63dd88c6861b1b6419b42f5848e026a135c23b214d07de737904708e24102082c4f90255021e0a68321025100566b88d7503ee3b3400a88a91f79005604384df0e5a07dc76680f91d1a00cc0808f0f002a01e417a8029020a0c34aac8fbb08763efc1358e0101ae553c3cb878b00921ce2082c401020a3ee2184c7952a9d021e0438fb9020a1cb40fb8ecd01f23a3401981011e1e005403c82f500520c247de83e11f6e0f9c1108f91008e0cc4aac878708763efc3ca956e87cf0f847db83091f7a021c7dc81050e5a07dc76680f91d1a00cc0808f0f002a01e417a80291efa0cc4aac843b1f7e1184700954f0f2e1e9c3c594f3008e3eac1128f9087c307dc76683091f7a03e4abb4309810e1702119c0290e5504160fb8ecd002a01e401481051f86103c39b4105805207dc766810502060c247dd80f91d1a08cc1868fbc846707dc39a408783ee3b3408181051ae235d4043840108063ef43948fc2810f3f040fb8ecd01f23a3401982f500921cb400a80871f2208847be82251f56040478794f30f521e3403880210bbe3cc41f093cf04663eea1f0c1f71d9a03e474687a3102a00540438f91044a3eac1108f7d05be0f84008845c810f005403880212ac200540388021010e4f3c7dd8fc10466556c7984233802a01d4038885a810f07dc76680490e5a03e47468033002a01d403882f5010e00441f088150ef603340688f311f760c347de85990371021e0fb8ecd01f23a3400a808707ce174c7e1822d04663df47d582df08bb1cb40fb8ecd01f23a3417a80f3279a0442043c1f71d9a0404787808700921cb407c8e8d0066005403c82f501e600a440b88150eee1dec1d280d101963edc7dd845d1c011cb60fb8ecd01f23a346b88d75028204fc7de872d1f5521c6a6986008f6b04249ef473987e23ee22dfc07f0b7d0c3600a80790052134caac830d1f6d178e03a8071037116fe06580a083ef07dc798801500e2543a0fbc01500e200844384015802a03ec07c8f0f1d9a07dcaaf44ef882a01ea184c3fb081a0ffc7e18fb91ae235d4202840b1f6e13bc7de41f7802a05440fb83092a7d13be2df84ef0dd90c2607d8f0f01f23b34070957283ef005407c8ecd00e603ec78780210342558200ac3090f6a052c0fb8fbd1d1a134c7db80150092010c7dc8e5508220384a9f40159d1a0c240808f0f0f6a07dc7de8fbf0e72178c7e1840f05ea005401987870f2a062ca8d8e008f6b005418485e31f8607dc7de87391d1a3cc401087b500e621c6aad95608f6b3efc0808f0f00660bd4014955904d610ec700808101421e5c9f887b4802b0324184801b002a21c403d814b1e62177e06680d30bbd21c6064807710e23eec06d8f312aa2)) (q (ReplayFast.packedGroup 6 0x25cae8948d2bff079485d55a584865692afec63f0ca209a2afdd3c50329570eae18178abeb00f401c8260a80b5014afa85c8a6534b7c9809329075657d2afcc49d079957de96f93012beb10741e455f38cb6195c5fb53c7a78e1e1aaf8c02902f14c7e383931eabdf0e5c7aa55eda7d23232865c665219541ee83f907b212557a61cb8fb0a92b10a42265105a20a3c4aa48c18104d105763b8815ca3c3077c134516583020bc41304ff18202021a7f5c3a908713e4e5b582a114b13b861ca8edb9dc2067c72f4e5b9cb63b6a76cc555016606626f5c4bb10cb10b429448298cf645923efd47f22620dda187c5430a8a1bac328837685cf07bc7c9415d8ad61dbc647830f0af616342ca854d0aaa486c6368c050cb605740af8183030a05ac0b782e7161e1c04976909885cf30140af8f1310aa21ac4298a4b148e448c32d84bb048a1bec17381cf1f5a321c33681e104ce00b43ef935b16de0adc97d8c8d0d1e4c341d690d48fbf0a7c602865b155219f42edd5d90d390b9e37d8f1310b2203c429883b097609a4130866d053e321c1de8fad09ba0b848f0415d98da12ec602921b048a1d441bb86d9056a1b8437486eb058a0b4c1658b0f16de1bec1a0815d021a0634879811905da140c03a874318a21c542ed81cf27ba0b9c30487df191a169443245db80ee301412282690cda321c1e883bd1fd505761228377058a2c3c1658b6f06821bec16986e1056a1b64a06842b191e196c25d8a4b148e2914524818f013a02b4054802d0bb620a4643866d1bd6079c0ae873d20fa52541da8c8d089a4bec411415d9496291c3a186190c1201ec646815d0b4a1c4c08d92830fd20c52414c3410df6196c2d183bd1052113415282a31046204c41d889f0b6a137426b8715081e043c4244deb848a0ddc36c83750cda173c13183a90512441a2edc24506ee0b1458782cb16de0d0437d82b50db25034647865b14962aa41508829190e19b46f585db191a169438981ef27a520a637d83bd089a208c41488131076203c2de84dd05c20e6a6f5c66d0b9e4f54131861b26ca45ba187c76f191e292c52387511db2057cac2816b02de486c6369123097637ac162870125663fc4602865b25da426417d81810e4e0d4439e82ed010e09845b7838f26021e6c140830f190d4bb60e781e929213fc65258a472b0a31b412292ed22b6440c643829f1862077c32b867b085a559c29492ad10aa11ec435869c9bd71dbc5258a472b0a31b425d8ed902d6057c58786fb2bda3014789885310761f8c6f5810d02f6046426e81532bd20ed41de935b190e2dbc33686ff0b9e0d0415b81cf05cd37ae0af8f1310b2203c429883b10aa21ac412842b191e196c25d82451fe206a40be8deb07420a7c13382610cda073ca48cfad190d37ae32d86fb06822dbc9ad8aa9054219f434e839f05ba13742208dea9fe3323c32d8a4b148e066404e80ad089a0ed41de8c870cda1bfc83e94910e761cf430c8ff100f60d04af4935b16dd57b65878a4b148e5614636824522b6440c059829f045212a461881cf26b610b45b7852906820adc42988590fc6203c17383a1021a06a40cc55e9991e2aa49b282a128f73efc7d883951e6d3eb637b83bd2bd23c4e25d8fac9db31dbc1228751281a0ddc37086e90dd60b1416982cb161e2dbc1a0947b21e6046417681511e263b640cd8f40a8f72dbc5258a470326065c2cd8589036a02a4094939b28f631427ebc86d104a48f27d6c42b0a513cee7eb8fad072e3cea254d109095157ae434869aabd351242de55d988fe30c2187c4bb0dee168c1de830ea4f318e432284629f430d049d995d907350c461d483ce861f10ac7748fa10a520c441879278abcf106c1e655e58cfa1a6aaf1c6092bc31c5c2f455df83c600b2aeec3a907914b0e9618372abb7017441b84948b9b2dbc1a082b70736202c3f192fb276632340e786ff0c124c342e485cd08220e9c33583c8abb31f844044871881a21c2aebc1550231575602883ef0059574e0a7812aa40701dc90155d18132022c2344ff19fe23a5c2698fe88bb71bac37094950b8657442ed83ad220d5746a4986450765573e1d884caab9b0a548bc829cab97437c87f8508ab9307ec14b55c783f60a4aae2c46508d200fc89755c3804a132a941c74909762272747cfd11d1e134c7e551e7a24212fc94188c08fdb08ec15e81ef062609d43ea87eca39f1a2c35d91e7239d57060f68274a85b1b44a1652b184864ac2adfc2c303be56e2aded261018e024c1bb55bb8e1e41c485487630c5e42d2adcc24903f6073286cd3e920ae105c8c990d90a8d1b1e8fe88af215241c4378865d25160d9c36395b78c5e1d8aadac65d0de216daad9c4310a8944d637582c9226a1522ad8c54d2b5956be38082fd022e1c5c8e2807b0c1e1d0a6b8c67d1ae156b6ad494a50a86151426495ab886e00b2ad4c4c7086a15029f1c43101664f8aad3c245058a440c0ef824522b6440c3398229056600f402f95671d1956960ef81ccab4719cc059826704c20664a0481e5022e42ee25190baab4310d421b94a5005a04540c9559dab3a1bac2a0559f85f24f9c13081810a8d56762a285410dae131c17d81df29495656aca8756ab3710b431b92f4ab33199cabec24504c547fe0f791ff2af9565e1be823b23fa56568bf90b4a2031a3c9f482010be2) (q (ReplayFast.packedGroup 6 0x37aa3e9c5cd02da1dbc3e985551496291c0ae962f291e321c2d1865707822aa44058c6d08624f8c95688178b0a1274ad483cc878302ccb0087010aaa0904b0191592206574415482ab03be42ec03d92ad08ca0f043268649225644bc7db86ed0e4e5092405cc310cf61d2c11d959a8fa715545258a47053e58a42ce95a28bb716943e945cd8ede323a0b6c76f02da2c3c60285db0b991f9685493248bb71534636815d1bb258ba2e6cb0f180a3fa463685cd0e360c140ae962f0bb609b41bd82b90cb61d2c3f28c87102e1ce433b8c3108fe202c2f8873b0c321a64448887311563144260855d2362488427f480b8b4a19b437f86fb1496291c2e481cf03c256b42c0855d0e86314419f84b90e222caa3f2c6fb25da46544338813215222443f24809859a56e23f2c37b0572196c1b1862f2bb21a622e6cb0f16de0d040ae962f1fd231b460285db04da0dec15c86fb0cb61d2c2e68fa10736514c406880b101221ac3f1908d05ca4d9c85a810f02be18bc319945b0d3a314424884b90e2a4fcc9e945cd961e2dbc1a0815d2c5e3fa46368c050bb60dec15c86fb0cb6405464386ff0cda30c433d847f085217343f284b70d8a12e434c8c511122145438c855d287d40560ae8c6d180a16bc1de9105202a51141c59026a02b292c52385f10d2e17cc64687170d1e17a42f381fd2aae56b41c5858520293fa60ae962f180a2c3c6ecc1691e261f9e8c293668b9b1bfc587837b0df630143a58b6f068217343f287e7076a41f46c6c73d1fb51f9e5878b6f06821bfc2d387e70e461cf430c8d8d1fd20f249578029005647723f3cb6f0dfe40f42e48dd92aae073c3f3930d0e2632323f2c65b0be21a5c83e85c9076a073c22287e527654bce23d8444a5db17c42f995ec8bb7196c55482a10cfa53e43fd886b0bb549261268249005947fe23f8d74a20b0ef40ae86958716405a0b6d2ed02da16542a6855718da301432d84bb1496291c0ae962f0d2a58c46d28c87077a441437b934d265e04340e784dd249216f2882cc05190e2914524874b0ad658145b748a98dee196caf591948d2b196c215874b047619f4454865b085612ec2d186f7077a18dc882887f107a057c40f84dd26c2043404e818e82db1dbc0b64637877a1bdc2d1842b0cb621b4412887d232a1a54222416d980a292c52392ed02ba58bcaff8c6d02da369431b8c869b4b090497946378cb61c045258a470dee0ef431b833f284a3f7cace8581186219ec23f869d1122204c8ca85bd0be2073ca1687428c6f09045258a470c6e0aa415591c509fa31446d28b6f0e364d341a882c32b7e4cbc08a81172b5e096c0958d9f067136963a582bd1b4913f63a787010e321304a2d855d2362140c0b895a909fe19247db84fc9b4b1bdc2d184b90e2a22743f493468c6f0ef437b96352c6d05b60ae962f25da3014aff8c6d0cb61c045258a470e962aa411d867d02da0cfca12838d1fbe56742c28c3108fe10a497a8da50c6d3f7e21b84351f6e00b40ef82fa82db2aa433e816d260207a4304932f191a2dbc8df87ec82db2aa46028c87077a58e49b2816d06a24cbc0f282b300e60e341e88fde82db19f411d8b6f23fe323438b944d18a21454260945b0aba140c0b68128a89b08ec33e82bd0dee168c32d874b09721c54a268429186158e61c68fc6a65f1c0499756338e4e0bb2affca4b148e0b5caff9631048258cc64392f3a60207a4a15873d0c32186c15592f305f158ce21584bb0cb6291452486f7077a05a4789885510a621b4412883b232a4d8422284dd09ae17fc2fe849102825402affc42b0cb61d2c11d867d2bfe22a664393010be2182434d8c8d11522232affc74b0b4657fa976c15d2c5e15ac14f82a12c6258cc2a6855718da3014120942b190e196c380963916de0d4416182fb02d24bb2b1cca4514921d2cb02c2bd02d25812b19c76f054258c414f815d2c5e301432d82412856321c37b83bd2c6631b4b1b863f2c6a292c523833f07260e64ace85890b0a57647a456378482196c1338263013a073c61885bd08fe10a44378827089158d63a782412856321c37b87011496291c31c863b0c7e46c462884b92c6a1c6c1a882c32b3a0bec376858904be14ec0ca5635848250ac64385a30e962dbc15e871527a607b48da563382d23c4c976885504c2209404e9360ac631dbc554562f8ede2f1aa04c0b3255a50242328265085e4f42b16c23b06cd58ae2698f70ac5302cca049158ac4f1a2c8d75447a88e4d82b12c4d7111320fc444562389821bb2b10c55d28c5587e8aa90a920e9532e0cd839ca8a70e6ca2988090c52532ab0ec2cf0059514e1cd880d101221ac84694530d35586e0ce839eac2319ecb0847e5904e1f92b0cc3cd08c9585e38f820106713b363378eccac2b043426e5613a4921372b08c47f0d3121a64348698ac1f0a7c1509159048229a21b4c3691e251f4e388889e8baf09d43e985d6a7f31554059960127f158362f89300ab4b0b1cad2560b81f60462b04c41b0791581e0f08262ac0b0ef432b86f70b4612ec215852910aa214c43688251076227c2da844509ae137438a85ff081a12440a08848ac0719cc2aa80b3220647cc0ca819703d2077c2ce8115275a1194217912f00ca0f32b00c1b5022e3b62affc169220b10ac88253f98ce6191c9fc948d23e657faae8c6730032) (ReplayFast.packedGroup 6 0x1d5c45d880f115e42a445a87e3116e21ac412886d2b4627e44fe8af505724d9c1b1815f02ca058411b862f0c6a08f41db8beb0aaa02cc8b3901507360e7c34e8347069206a40d6819b0906064484a90f31be1405605986730aaa0a7c13281cf05c60ba41cc810d032216242ce940920a21a5c80a43b7a3560e6c1cf869d220a0d1c1a4848b076d46ae15182a5283e122c34b919523560d241dbc78b0ef61e5c3ba809f076e11328d5c39d05c606ac8d5541f888a507c22555a382ba1bcc32c816d287f0df4a1f541f876e027c3ba8792a2174b740ae86f30cb205b41be8757116e1f54457835d283e0e3488593eb04760a8433e95c0a83f057496e86f30cb205b41be8757116e21b4457907513fe0b0c8ea83c12c5e2faa9a3c1cf26414b760ae816d06fa0d741c592dca0531a5c81452dd9ffe15ec8005167a0ea305a885d075151d369628a8719275536366c6857b0b123d2a6c6cf4d0b2a4042187c5f1061d1c0e38d870106a21d0a187c33f0e8505b60b6830f02ba16142bd86590de636345d5855d2bfe2e7c5c8867b08fe10a4ad18755071a0e2c45b826d060a20bc23983d307be1c0a6c6c6f30eaa22bc8aa90b320d64b745c044d98dae507a172c2c506ed05b66c6830f0b1215ec0b6824502e6229ca068195212610c421b843500720b4c4d9802c82db363418785850b1215ec0ae86f30cb21d5445d880f048a05b44ff89fb17d657b4956915b01663b64881935b2ace065407d81df03b612a20b6c15d0de619643aa88af22aa22d43f1883b0ad612ec991906b09b2057c213934724e2424c0b68193165e2b5c15a810d07020b926c6c15d1b1a0b2c37986590eaa22bc8aa90b3116e21ac849935b02e658c26c6c30f02ba1bcc32c8755115e455485985850b1215ec0ae8d8d02e649c4849819305a600ec08c80612b09363637986590eaa22ec40788b710da57ac6d2963515ea0e04805839b0d2e3632187d10b061e2eacaff916722160c3c5d58989130a057437986590eaa22dc435886d0a9a56b4166961b2b72073c0f093211775586e53482a110522e428b3d10b061e2eac2a69166ac0b0ef46ba516787164092187d03d2c0a0574b0d910b0de62fac2aa830f22cd581681e961b2216057437986590eaa22ec4078beb2bdb2d54af595ed2c0958d65aa834115e9586e885815d0de619643aa88b710d6586c32c903d26b658c654782a10cfa1a7423f8c16ac5f0d44997925f039e4c84630561ba216057437986590eaa22ec40788b50fc622dc412886d207a2d54af58da515ea0e041a093b30736073c14f904104c24f9c883809d18c246541de8697089d36964fd89ff048a1c0416290e51b4a49c463091950be64c842f88c67039e1c5c34785e905f642641409164abd72d541228a8f2bd60a841cd834115ea4b661c790e4a217442c0ae86f30cb21d54457915523f22e42885d10b25b2057437986590eaa22bc8aa93478596424c966815f070a37ac5405317880e2122885d2d902ba1bcc32c87551176203cb0d934722162e044c28989163a29a4b17839b06824c5ab17c989130a0e0498bc3c11591442e9a3961b02ba1bcc32c87551176203c98b839b02ba1bcc32c8755115e4554885834123f22cf298bc15d0702442e25d86f30cb21d544579155116e21acb17931702be14a4b18862d22154c5e83f927121260e3c144893315ae24dc8c49316ac6312ecb185347ac36057437986590eaa0a7c9a3962f915e45548fc962eac6314a46f58427275a2f4a6c6cd8d202558be8ad8bd2ac1f1c5c2f35347ac1e2e0296cc15d0ad64b6426cc6f30cb21d5445b87d5116a20ec45791551176203c150867d10d635c434e93232c3e103425d85cd23f241ac31a827704ea034410a8495106a1e2c9a38147027e1362b0fc047008609e2b0dc15d25b3196437992d8ac2b1b643708742a2cf2eac9ad8a8e861f459c182830f0cfa0a8413686590ad62eac5f589f913fa58543ab88b711761f54417886b101e35c434e839b073e103410f80db02861e2c41a8495017a4bd413c86350472536423c561593fe0e0491a8af4a2cf459cb0a903d2bfd585632c8bab16aa2a3c5f595ed0eae22ec407960593f627fc8ad83c1053e2bd41a0839aabdb27ec4ff838107822bd28b3c26d2bda0e3c8b395fe861f0c3caffcb81130a262425155ed8cfa0a84136865917562d54af58757116e22ec435880f0d3a0e6c1cf847b067e0d040d4859f15ea1cc428e8515058a509409695bd1dc157ae1c08af52bb30e3c95955d1885221f23e6c7cd03e956be1be86f3293352643ac55a78d1221f2ad1c47f2039566e38a906285cb0d041725499a0ea22baa29c5f127d141d6854915506fa41d2a26c04f00a217ba9cac2a10cfa58b4b0d9394a87f1d5cb0f88aea68f0a8433e83a1033a148c31a8276a61b20cc24a52ed8382081291ad3f92b4d172e33685caa3bb15340b9945aa20b1244069869d0c5a112a81ec54d061f05cc1875015a02a16542c88f6ca02b412c2ce8f768fa70e647aa45cd806600dc26e416d8ce6155405993ad08d616741da9615032105763b8876f1496291c2e6816d02ba31b4251c4310e9e155433980b327c64ab42c284a3093a48d4ad695a9079a1b5c375824303c2463413285c9039a08c4a4c415d82ba58bc3b787d31fd32c3c6188b2ba8761ff489e880b82d2))))) (q (q (q (ReplayFast.packedGroup 6 0x543ca3752a789764a9aacfc23b2b3d4c3e2d4930ea8a31a3ca28567f8d161c7430385e6acf7006cb3d559f86c645fc3ab52ab88fe3032953d2a70c4a18ac9555235a46a567a94ec679253959f632c8754acf7018408c50dd845e43720bac2d302ea0dca89fd07d2aae44fa987c4c1261d59e60f787f90fd60c4a950c4290d324a842395677a78a4a7c23452bb8cf24aea344c23b0d1159d6120942aa307460cb2088c30c56227aafcd23d18a5278e4f189e50cc21974afc8be2a54f1d1444e889f118222d49534885910a59ce2589120ac831d243b188c32c8223029ddc68704764eeab38c89f10ff214c29146898d1210a443f52498d1a1d3c3329248ab4f10b4ad3566f8c8e099aa3cc55128f159b63338264acd707ec19a55ab8dd6587421a85488a8356a4ad58540a8ab41c48549454acd305c421b8548ab9b07ecae656678d0a1d8ab32c66704cd176633f85d8a7c715449f1555b86fe556ab31d0fb2645598632b887cacbf0f3c212565d81c2030ab2dc2cb2cb305cc849561d859a5872b2bd3c5052d59563288435086e47cc01656538aa61c1296ec5cf25b959463288546ac9f00f401d8300a77f1a1421493bea0f319fc83c525da4ba1d9ab26c8b9248d54d63459534a25b44b4859564b89765922a9ac6072a6a41f2b24c169267e1492b23cdd915fd584e32f96132641591689e90b2ac37586c55f83811765590e16281732585590644f930ba26e4c2a367c7470d9d58fea879592a57f4afc442563da28630fab1dc17306f158e63a7868d219958de258920eac6b1fe4b1a46cfa77a1b3c44f88bd2c6b230ca2a53bd8c664ef2b18c4b1264558be94188c0aab7556c44a561b86fa0dec57e51638d1a458ab01c41d29a956463469590a7df01cc9f755ff893e0f3282dc17320b557e6a478c528d9742343a5837b05721b2c44e49cd89722732924c4310aa24b2c8bb84c7099249243295185a30a4c8aaf6ce611dca067c7aa55eb855a579612091588a5710b40b4852aabbf0b141228e8d2206077cab355c188320f42adcc66117d9568e8aa936ca49f493c8fc5493abaa524aacdc7b51f7205e2aa1c2412205526632b9480869f0b0c08b834f05f94d06912885f226e4d02a40c2a12bc9507e20d83d0a8130ef426b489990d621823e8c88f111a226484687d1280b203c9ca532985424ca29b6c1691e254d1e23e884f21654ca633e869c8b9f00fc01e85cea5bb577ca02528b91221a7291ac261031a0be290ec3951ea946ae056819882bb1dc40ae516789422a9a89ac241265657349e29104a26757340fd9132a217092c34682ad243a476c3a7838506f20a540bb817503f6448c8999590a20b070413250af886211a283ad55709fd41460a98118a02b05cc78bc24b05c9313e4128444968f05cc0ca4aa788624eb227ec127098a042a254c68d071d128e1c792cc8783035ca8042c1853e1aea0b6c26d071d05760b6815d078212a45e284a3161a1bcc1be8759116a22bc85484fd16da53e455382b926ce057c2a6945b189e43641608c8a89fb0df45a38d8d02be1534a2d8c4e894705740b684a90782128c27e4a4188d257e423544a39482290c25149cd86fa1d1415e8715215d13f65e2837d0de6300c3ac88b7115e42a427e8b6d10da198437989cc89fb1c041be874f1482290c5a3815f1b1a313c38c855d0982152427e8df18c921bb26c6c2bd0de637c2254c3c102da12a24fec40f109112a65208a432b090f060b6815d0de631ac1e08b0d07021d6445784a920ea2f12254c15d0de605b41e08b0d07021d6445a89fd1806363416583050aaa09149b6915b2126440c1c2822902d612a26c6c7e316da4ecc0e7824522050f060b6815d18d61bcc1e08bc506fa52621e0c3c102da27f46018a4326b648d21e0c16d13fa300c0ae86f316da0f045e2837d0eb222bc8548b47216a057c11b9602878305b44fe8c031482290c95983c1071d27f60ae816d25b631aa4e6c2c306a2497c9979347190924c638c8701058a48b417244fd858e44d223ac3bd0be2135c2858702876f3edc37642c18de61d142ed416d93fa0574379865902da0df43ab88bb101e22bc85488b70faa22d49ca92dd058213f40af84750a9a516c80a82b9076e43644988431290224d62c293ac92631bcc3a28be117fe176e25c85da876f23fc1db447586fa19643ab88af215222ec40788b70faa4e5443682c308e91b2e31986cb06c513f632c837d0eae22bc85488b710da4a2c9b382b5202a11d68ea847506a21c6c1db934d265e497c08b9543039e0ce4b0b804f07822fe45ff85f32b6911d62a6851528b226cc27e43b79206128c53b42c1a5ba05b40ae837d0de619643ab88af215222ec40788b713fa22d43f1886b105e209443682c102ca05846c683b705720afc571842912610ede1b1862f0c6a08f44988475076e00cc01a82e888eb18d431780490086273423f8474926324c449a4d8d93fa15340b6815d06fa4b74160815f28b64d3408b95431dbe066c6c642c182ba1bcc32c816d06fa1d5c45790a9116a20ec45b886b104a21b4945836726ce1b3415a82bf058218d411f85cd1e2e24d649a8ae308fe20a4152941e9e2f153438091d508761c6c3a79329265e367478b81cf03be1bb499084c7144e529280ac933126e128c56b4df18972566a4fed10b02ba1bcc32c816d06fa) (ReplayFast.packedGroup 6 0x18242f657398be61272b9bc71728995cd60cf8f652e6711c47b54e2b88e238aaa4fc60b2c1d431e01e90c684671054119949ea3b31c3c8ec4509809a01442845731938a270c01655cb8dc2572ab97c721059a1bb28c3d5e30cda1824a1993d483eb0c2c0fa511181f2461a277c05109dd443e888910eac4b05cc83f55618dee589274ed0050f733a74269900e84f306bc84d427384f218bc139452b8f7210b411d81690a5614a41cb956110a9475e34191d68feb1a1c3fa5699833a398aadbc4bf2d324d0c1b588c12b6d5cb68a1912711415cae20983f4ae5317c4455510d8e2244321dbc7010e9e192421b83b69be31d3c6f88548acc312e438686ce8e0f131c264863f0e0d44d63899134a54b12ec95250c98b465982227c0eb2191111e2278627088d472e93f91cb26d14ee637895928feb1fd4b9486c127715ca63b186bd0fe95c9e32c8756ae4b44f44638859117a4e9aac5c5ef0bd20eb4ac551d7a3d607bc8eb8274ae4739747a3819f1db944968aa907122494436340910cae43022c01653878cba4e1ab11c74f2c455c7e36686c50d7e0df4aacd50f2d0255643ab571d8e0200f401d82fe8e0f10dc2188706ae37073cb8d4007800e07528e6c047041d1fde33987f6a32347348f147b982d210b485b87b9226e423429486cd23215c6e14f9040aabf199caaf46898e961a22b8cc65d177d585eb0b838cae2f22f41b15711ae224652b8ac54d23615c4e1be946eae23472c93f44b1a3f212c4b33570f82be4be2b28c54d2ca15c36342868714b959460b9965105c95c2e21496a6ae1305a40d25707950a4fa45a45705a15241c49d3506ba0d644f49a453a78ed21d9c31793a6ae0708ecad35701a4b647e2b7fc07327ed5bf625c96fca3cb12ec1de84dc9f0b47947c256fd8a1a135aa23c3bd288e4da2b78c7c50fe15bb6248844f01aa1a7288fc657077a447c93f56bf8cf25b7a8d2c657077a10ac859848d2349460e3879182acc71c348a456078be622aaa69c78122a54fe60af8528a237446c923511fa23e47fa973c2bd25f54b4eb319414a51346548e58756978317ccb5f4bbf897651aa5dec70f22912ede1be923a974b19cc5d24baf8cb250525d2d3f92bbd2e6602480470bb10b0623d82c08fa31f446b84b8b86fa1d8c5bdc7d725ad2b0e21696ec846b079411a4aa7897e05a4294497388fa10a49444603a9a6180a24ec973175e12743b78bbe92e712745df86fd256e25ca4bac1af25a525ce0d78b7b17825bfc4638781213e2e2a2a5d0b328924da224ec49d175e152c96b88b90f0206bcb7e8b7b12e62e9497392ce92e74b5c4579155154d152e24e8baf035e5bf45bd897312ea0e04561948f176e4ae445791550a962e94553d1f91715152e32e92cf08f65bc224ed705177a1964b808b9902ba1c34b7e8b7b22922e94b818763118a21ac2a5897312ea2a9c9f1867308f6161424e869d2b5256c414f83cd0486581ab82d7011732057438696fd16f645248b38ba4ae071a145c548178a962a9c9f1948f102d5c065e096fd16f651645d288b311825bfe8a88b8aadfb49fc45c8781115e41c45c591512df605745d756fb835e427ab7cc2a110515bde38c8742adeb11ec96756f3a22a4d243b3913d0d8a48fab78c6f10eaa22c42b951ad8cce46b288dd11b26515bbe0488178addb1a148f356eb8cf2479a843c47d210d5b3685596ccadd31c3488956e7890a19642b788b10ea95b9615b86fb11395b8e387912cadc30a841cf56df8ed222cc46055098cf21da2107c20f2a115b7609781290e3250428cec41b007e012c071919ca0b75b042a9905aadb704640c7564da27a5932b6cc4bf241d5b5e2f896d5ab6a472c95c51c1a3825472b69c86b0ff550ae12082ad28555b46215887ca2c71d448b153218dee4c82865c74f21954c3e3a7930ea6d31bdc9b445d98e1617626d2c55d1b49465637b9194abe71964af95525838a5492b60c55302e60ddc36c96c1114d502e023940a8e53014439456cf905e4852b3cc65f2d8d44d615e967923d51e3e97d878e87ab0ab489a40bb885211fc33d847708e602e405d83d4ad9b107c25644af80ee12bab65c1c704155b2625d84b918755b1e1de8d74ad8b22dc4128d74ad8701bc2564d7588fa35d2b60c63f20b94a3e612928f17f112be03784aea2ff45fc8f556bf8cee1a62b5ec0b304c15aee1da85f124ad5ae611d83629053196c41456b7855a0e22b5ac2ad052d5ace15691ae85c70dec17156b1874e0f2a9a1d08d226e4d0a364c6c9247d5abe242869cad5b123432d869cad5719e434c50cd8e9e16a434790ccad5312146005435a60250d4a155343a68614a2ae8c6612ba15a9e2d1865f2d455a96322846aad471d2c343823b10f9460e15e874b0976460ab50c485091a2f3ab4fd6372ccd563e0908c38a47748ec847958e87ab0f54862569d8ec6450c3428c28ad37090434682ad05295a6645e88c90ffa44f425f87630c5a14a2b4bc68d052d5a56242856ead2703743c3568d8d0e5a32b1fc2bd2c7d5a461208296ad1f1c7434785e884b7094c12d8652ad1b1a1453f568b85e20662b44c68b0bd54f862d293e122f51836306871d0d160fb42f356258b460ef4b12426b8d0e09aab43c3d308e55a16055843308d15176122945cad07052409652dd817a398a452c0bd11491c1e38392dcad03)) (q (ReplayFast.packedGroup 6 0x535e6518ca909a6324a6a1c64b0c8618ec39e975d0d76099c075873f2852414c6a18397001a4e32a68c5a7190e0e8c82954cf980a2e041be9052a8531dc4bae41d78e7e075c05394cf00ee0d6c032873d1baa36fca6882f128515346053835b0c961ba431d90c3234609a20ebd75d0e7a01c41178d7f1b420e5c69f81d70019533e39e8dbf1baa5d742d480a70b5a081c39e8d6b299e53440a99428a9a335341ad54cf814e190c32585a900965ad4a604d4d8c76192c8f9864300f60ac48d78d4d04c553064af8a3703de240aa1cd5071ab950a62698cf0a71b535c66b53758c9618ec13450539b363654670c4d319c135ee37b90529a875dac6bd4d2f829a54fc04340a783b2029a0a7c3971b29029e053873d1a86029c1a88b0f0b42053c697938d1b4134be6a180a706a22c3c5258d2f029e52bc32586e91b420ddc947c37b178d4a261c0837d1591468e01c80a9022a448a8a6c6430c761cf435d4d439a8634bc01c80a7029e36841c0837d06a23a3632186490dd218ec56489371d19420e64f8d9508823662829c65d2511350e39e80a69a4b34340cd8d249a5f192c053863b0b4209a2679c64b0c760992512ccf3196a067c6874205844e08122fbc0a904d1029ebae85a90b5a029c8a68cdb0dba190c324864b0dd218ec19a85f7071a47cc74645f7aeba0ab4053c63b014e17da0ebc6430c76167435d40a78dba1b540eb874329b6029c36a834e814f5d7436e86d503ae1d0c35a861d29b600f466d86e905fa045405341d783ae00f466d975d0c8618ec39d86bb0ee25444a8c41d7aeba15d40eb8599285115d636e86d50d661d0a0ebd75d029e075c35986b92981075e3598d3e829f5d7436e85a90daa17c469781d70e86142c3b88a25029e11ec35c8d432106414c63b94291a5a34ac1c991fd11721e042ba5053aeba1b542f886dd0e861dc4841803d19b6544420f86dd0dd2169c2d681eb21da414c03a833909e206e4a675083aeba1ae46b64d4d807a192c31d826703ca03ac03d4d43aeba1b7436a85f103ae053c3b8874328525d7436e86d50be2075c0a786b9144a1d0cab994bf29ce0e646a185b31aed053e512975d0dba1b542f881d70ee21d0c66d86430c761aecbad814f210613c48d195731a99468e01e822923453536321863b0be25d7435d86930b5216b46a6914d844645326a6d4bf0be2474c18291811a9913c62d485ab09e20fd2841c6dd0be2075c36a87430c8618ecbae86bb2eb6053c51287710d260c142d485ad00e601e41fd851708361054841889303724a3c6a694bea51f5d6c37486d52a3255d417e4d4d843e5434a7381431a82011c9478d4f1a9a036c2e98602a51f16cc0de8db71b6a036ca6c4d419a8216cc6b050838c8618ec2f8975d0d761b7437485a90b5a4a3a512d75d0dba1b542f881d70ee21d0c69785a7144a145c20f908318914a3e19a914d855a0812841c6430c7617c4bae86bb2eb6046c2d485a719021c4463983a325ae22d4421914c944b075c2d3975d0dba1b542f887430c8618ec51286bb2eb6053c15782b123412896bae81d71a5e1bcc36e85f10daa1d0c2d3877118e61ae4bb2908308f6142c51291a1037216a42d38c810a1634f42ba94d110be34d43be85d3248e34a45fc822101665dca841c1592ec12896252928e814f448c31d85ab2846029c84141d783ae5d4a46cc63b0bef192c1314499883253521d1c5a7144e289432186490dd218ec1be8e8d1775075e14f833f1a5e5d7434986490b4e18ec2d483512872075c01f802f11b224cc5128a3507021dc439f86b90bee47f45089375116e22ec4d78825101e0ef4b3c83a31b7212646db54398b4e24dc513838123bf477c8fe41d78b425d742f8822f0d26169c3b8954b00e60fec15690651aae50e430288770f825d940068d2703ae34a2a1cd75d1a5e0d443b8833f0c861924374863b0cba1bc4746975d055a0a7caae8aff176a50e454c555d853e5dc456483812ab95dc614f837d2abb1d5c45d880f035e0e8aaa5d55d2eb934bebae85f10ee234bc5878a4b148e5442a73d4e71a4d544638183510daa1ba417e82fb02aa5444114975b056201ec28b9574aa231ba436a82fd2ec2552ca12818702f64022697d75d0ee217c4325863b05ae5dd4a7583550e7e098c63e975d0d724604bb88bc706f65444697577585ae5d743b886d50dba1d0cbba95191aaa055463e91812ee22f1c1bd81af1a5d5dd6bae86430c761aeca149760aee7192c31d8265055a0abc8325771948e292cbaf51778b5a16ac8bb4aa38cfa19dc551576f8cee19ec615576d828a2122bb5ccdd09a635dabb4c1d90ee55d9e2d385a900e601c43105177a94a45dabb2c1af18e55d8e3a185150ee55d6e36e864b0dd218ec2d485ad2eb55d866b68d2f1a5a0e4c695553d9a7e54f4695575f8c861924374863b1d195d760ec974eaeb7367c9e057599aa616cc6dd57578c92169c31d85ab08325d5623483cea38334cc6518d1b01a604f48e0575386a2192c31d94eb04c55d46a1280a9224535160808d44ae9f05743b9574d883e12ca613c659184d17668a191270bb143ee87d92d6ae971bdc8ca8757134d5d26336860927a941b6b0e906cae8f187430f807aae8b412c738847120853f0e028804d09823f0aba1d14309395d0603280610a3d5cfe2149440ae7b510424e573b8e2e) (q (ReplayFast.packedGroup 6 0x8bc0a683d9021a1ba412c90c28f971e846d1816d0fde35dc69783fb029a0f646b080470066032c09785171b7205043e54d2fa46208bc69752318b5216ac03980e301e203a46628db719464f2423883c08fdf05341ec8d61008e00cc321864b0b5216ac14f82110fde0a5c094802124624e4c03980e101ca0fcc6998db71b6a04f4a765393829a0f643258643053e1fbc14b93d9025148c606480c28fdf1fbc06480d5019e328c9c98cc48fdf3584019873d1b7e48c43f787bea74b102c8e987411b7105b66d183d902d9083e34b820ea45f16740dc47ef82821cfc6dc47cb8b0e1e1a1ecc3d90642368a2c3c215041d0f661828d61008e1f2c3d780330dba1ba437185a90daa340419e813501ea048c26f93cb1aee08446de93e50b0601cc06487ef245e1e1c6628db504e20f649d245838b0e160ca14ccc5033e34ca9f2c13501ea048c26f86dd0dd21b8c2d486d500ee056c9178db927ca36d23f7c6dd0dd21b8c2d486d500e60324072922f0fde1e1a2c3c5831a66066c9298d1a8b0706e42c185871b7236dc2059692a7974f2c6628287231d4f2e0cf8d331b7a055c07695508f7f011c10a8786841f1cf46df400b80161efc19f86dd0daa083c3a1526b86965bc40ea47bf867e1b7436a81590e85002e076800b04da08c435a82b28017002c0998143028e34cc6dc820f8b364602005c7bf041e4f2c109804724d6096465180310f0e1dec3ca87c903e2002c04f526b808e352ca8681bd24d5083e10783050616444468053cb8b4e16a41fd8cbd07f636fc8e9942901e21ae49e547ef9b6e0ffc6da420f867e36043f7830b1a0233946a582df027e53f402387bf041e169c2d483fb246232f46df523187f650a420184f189e236d26c0c6e90daa0bf4a8c47ef99ca04fc1098d4b037a0b7c0f887c90fde0d2a51ac0f524611efe1098d811a9606f490387bf1a661f2451a81f11a020d04a6080f90202339468d94f30f521f149c854c1860a0c2c9378d008f7f1efc6c08d4b27220b6c6ca5207872a365288ec287272536066c08d7720d30e4c6ca4d81867e1ba436a82592a32365465182fd072a035c6998db702a235b62ce9180997b08c435a862099670e646bb4b1da45e36d251ac213061607c24afd069228517de06680d9197915de325863b0bed075e6c0819b033a32ca053c1d7014e28d4a6085f1014e16a45b485a716c61bc4b6a81cf11b20a7c35a8b6d058319dc88e41d7814e16a451a8b690b4e2d8c90385f316da1dc43b68b5d014e28d44ae895f2ebe029c51a8b6f0b4e2d8c32e86f10eaa22ec40788b90f021b740eb86d50b522da43a1850b0be62db458e837d1b260b041c482ad1ad90b06321863b0aee0b041cf5207814e28d490394c183b22dba903c0a7146a25744af8da106fa5d7c58e51f78b5216b411182068c0b0a943024e8dae3a24ca6c0ccf5034232da6aec03b0b5a16ac04880fb005933f62d485ad044e081a51aca351b26075c6c08cfd1d1a35748fb975e9abb029c0eb8d5d1b0233f4499975e9abb1ba46c085a90daa3572746c0a7071533f6026804f19f928d60eb85a7146a3a3400d8061240e24dc08c8d549d1b28d40ec8e8d148e2c3c1bd975f178d3a361c08e8c9a0733e468685d31a05468eb6b86ba9b071ba4b8e86d52ea128d605385a90daa075c37482fb000628d4321864b1b06012c481829703b20ab4ba74d8383ae1ba436a82fd146a192ca6083771b061d4c1be91a314d2557cba74d83946a53040ec81d70dd25c7436a94252246029c2d482fb00060bf451a864b0c762aa4054900904ce0a1c8888d831abe0c2c67f54c1814e16a436a81d70dd20bec00182fd2e3a190c325863b01f6448c048951129820d740c1905d07160a7455454c183ae1ba4b8e86d505fa03ec89180a70b520bec00194c0aa23075c374971d0daa0bf407d9123014e16a417d800306fa530604880a70c86192c7378a6928730e2c14e4d5d85f60bf4001911119f928d605385a90b5a09b41058a350712357c0f795111b260df40ec8c8c946b1ba484985a90b5a029c136820b287209b405385a9298207bc51a8e6e99fb33f41858d5caa2312740f78a68aa0f1c4c34187eca9a301dc03c835a9acb35946e053a3a9a234d21d1c3a3081e10346e443a3a74637520ebc5a703ae16ac1e783a329bb192c88154c98b4e16aca644d659b9e174c6b254d19a52174c69f54cf88760f3a6a6c07729a90e8e0eb94d503ae10641d185a70c9216ac9d683ce8747029c11581d929d6073c0eb83b520a61cf4321863b0b521dcc1ac83a30bbe292c6468b6f1a9a106435d82ad155207bca1cc38f1abd177e32e86f10bbe4ae21d1c5a704560764a7581d7014e414c39e85a9144e32046438d4d07461044a1c8da0a85310242078db8a0a716a42d694969a8716a42d583f287830fcc6da41d7878253dc1e0975d28521cfc0eb864b0c76350c35c82629a87169c9ba818d030e5d6469d94dd18e533661ad822f04c50f06bae876d0e7e075c37485a70daa0f0418090531a8633646a58ce505c22c3c746c93306fa3a3266cc5b319b1350e6438381160933666a884d319b10f0639f975d0eda075c39e80a70b52000ca7582d71a861ae412c82ad23a6192431d846729ae0f04a678ce4878353f4a678d611b7236dc023821502820f02a67d4d1014e1ba41de84a3299d) (ReplayFast.packedGroup 6 0x33162d585a7079e118469d47bf8dba1b54285874289e333f469f84991a6e169c2d5822b29d653dc16b8cd72ae634e40a087cb29fe00cc206864b0c76325413380d727ae1efc2788d288f9719243e54b1d8796192431d80ef29091fbe07093f729a91eb600285a90f5a43bc3f794d508320f642c4884700091fbe2d490ef1a6a11c466247ad800a169c3d687ef293634d23f7c00509321fbc0024adf8b4e526c6e047ad800a2c74662849915be061c0c487ac95bf580c24c8dcf08060f4c6d38ce90dd216a42d686d51a02224c6b28d1b1b0e36046a782ff05be2b7a68dc0ed0b4e16ac1e78dcb0aaa0032680c0331b9e010c05a8d792a2e0874ab98dc902821e2c3cb85a70b560f3c6e5843b08c216fc6534cfdaae6339636e86d50e851ade2d385a90d6d331624c8d368d6f1adc90b4cb3864a414a58ec00507fe2c7469d960308f603442d385ab29aa0f3c21d8461192a01fc05087930f3a1e7c41b80bf092e09b434993ef2a792c7658e8004994712e426e4b1d88f61fbe2d385ab0fde0f3c3d68555108f5bfca6a47ef8c92062c3e5d2ad0e811eb632485a70c7616acbaa47a38d2618823a0c5a70b560f3a27cc65d0de24512200c5a729350f666e684711b890f06026810105f9075626f8512829f2fa40b48b7e800b00146728dbd0782137c1ec8db903aa052407c84f91b6a01242008dbb030606240c68d1b1a66328c0a2803101a654740948797108e1e2c289856d1b6e053c6c294f7064a1cf46ab43f58dba1b9c02680510a090f661e08dbd09da07521e0c00519ca55d40eacd011b760014672818903aa34ca106c04b261107ce35c940083ab0014672819b033e346c0ad8cc482db03e4891415b80963572045c5a90b565caa005c7952a350016002808b1b0a043410d82171aee36046a5400582b636dc0458d85027e001468080f503e604443d4800b0f8a03741e08d771ac25d6c8fb400b81ea01146db808b1b0a04fc01985a90b561e8c3d487ad0f1a0fec8e983ff1b6a0fd426f8123060a0c2c67e8d60800b056c6db808b1b0a04fc019820d07b21ea40058005198a010c3c387c102da352c16f8111001e075217ec5ad0b5600e4b90416d82b636dc005820d01160014662810d0dd21b5417e808b021a36046bb80431b0a04fc01985a721da536c6b094cd1b7d00161ec87a9009a022c6c2813f000a352c01e8d451a3603dc0b68110800b0f643d4815b1b6e002c106808b1b0a04fc01982df0222001400791a88017022c6c280c901ba034406b80db1aee33146518d33001602246b0828301810f660ad8db70f8a0f6406e80d1078235dc6628d610b07088c278c28320c90f660ad8db7041a022c6c2813f00661b7436a878d009236d41ec8415082e1d0a1ecc03302b636dc106808b1b0a04fc3c680491a8636d2106c3fb08160ffc2788db882b7022c6c2820d1a6632cc0ad8d1b01ee022c6c2813f03e604443d487c5021a36046a585a90b5a368c44993911ac108360458d8501de08340058d6123ee5d6c0a5922e841b35dc04590691b0907ce0458d8502db0b746ca415b8116043437486d502b605b417f8ab082db056c045810d0c9618ec6c0826682b7056c0be8d3282b7022c9038d84829f169c2d4820d043e086c6df8d770d6e1084310408b8116056c699814f1aed056e0458d7703e605b40ad879502fa328c06a809f00fe4a7c662408b83e6056c3d283d9194600e404582591a963654170817d1a6604f408880f301ea448c0268d0087b30f642c1816d02b61d04699813d27ad1d060ab8d6c87b305b407881f30196494c662420f850e49da0f9c583041e34cc0ad87951a3607cc65185871aee055c07b816d0f4a04440a083d91b71161e06a951a8b070b5ca758d4b05c236521ecc5992301083e68d81f31946056c3ca951c83e7346c10781f31b2a03dc0ad87a502220b5c17094eb1a9507ce0ab816d01d600e40ad87c1028204d46dc8d01083e43447988d61045607ca107cd331a364f143a0416d82b61f04019816d1ac2011c1e083d91aee08442c38d33027a083c1368271198a037c3e5858702da35841ec8d770422011c2c1803323811f2e1ec8d7702da3584019804702b61f041e082110b0e34cc09e820f04e233141369260841f36dc107858328051d060ce8cc48b0f056c3e0816d1ac20f043ca85871946062c6dd4587aa36346c0bf8dba87b3056c3e0816d1ac20f043ca8587198a0f64651807f013d0f6612c83d88b0f05b46b0815b0f820f040f9804b02b61e5401e94eb04b20b5c65193d72a3604d468d8d451a010f660ad87c102da07cc6b043c19b6e037406b8d77194609640f9cd952a56352a0adc15b02db414c18f8da282b7056c0b68ca2802307cc2e9801107c905b601c8d6102da340409a85870066011c1e08787021a1b9c3748da3279635dc06c80cf1a663314025808902fa542a1e0c5a90b560fec1ec87411b7e100c1e043d987f61b7437486e30b521b543f78db882b735840b68d01026a161c02380330dba1ba437185a90daa1f2c1ec807702b6055c6dc8d3301a61e1c3f7c40129c22c723e5c0c90f0e160c07280ef2851160e9d28db687b335840b68d01026a161c023803307b235dc2c18dbc87b305b468093cb1b4505b61ec87a1029a368c0b687ef1aee48c46978ca30f96331414380c1004204a2697c7ef1aee)))) (q (q (ReplayFast.packedGroup 6 0x99c10c81d5041e022c0508089019601640648001076a169c2d4805d0746003c18291f7001a33d465b8d391a7e4e8c69a84e11a62311414394e724ee53dc0c7400f8746028404480cb00b203240078583001a32da007c3a3043201740ea820f0116028402c805300ae015406480010802003469c8d29274634d41d284e107ca0bdc40d800f297110061d180a100b203240068cf48747086402e81d519c9083e36e86e7041e141210cc1d50142022406b80590192000469b8dc9037205442698ce883ab086404480d700b234dc0ac80a103a9086606480a127f60862192c001076a16cc6a094bf061633da10cc41f0142022406a8059019234ac35c84b28143022402c80a1043216642bf8d3c8433035c02c859b1a6d028604480d700b21b7437382190a0a140c05085891a6d0866044805904320c942008461074633d42c98d0888c334e42c98dd0880300041da86490c76164423543a381aa032c02c80010b4e16a42ce8cb71a5634d402e858309c24e8c5ed83bd18890c9604480d700b234dc6e5857d1b9908662d485ab07f1083e20994e08113022402c8c95195a0864107857d1955086600083b502b2535a107c059192a075606481b88113016464a81891955016604480d300b20334648950319420a1c922408981b6022402c84f1019244746d340898b5a016406685a9011207544498cc283ab033404480a1198e000402c805d19a2096465c85b300ae015465d85d30c0221dc3e0880481471c3c15e95b6811302248bc8058814316a42d5829a80bb108435b40598bee4f143e140058d6612ca000c0052ae60014b018ce5000201646ea805d042a359c2d0905280fb356412c8d5680b3000402c821519ca028c03e800100b208646729053063e16846a4407d80fa356467c819b1a26067c65d820f1abd01f66598d591966357c32586e90b5216b44498ff106420ddc6898387033a0a1c65d405980fa000402c805519ca001424c94c90746028c325863b29c633c405094eb05ae0c94657826727ae21146d9840103aa4e7a200cd0d1a4a067c668820f81c6083a192c0a319ca00040508da104b20e5c6bf40a19aae414c18f8db280fb00046728499014653dc6ab818320a60c9469294f71aae414c192821919ee066c688405d9baa08646a8400199ca001424c80a3007e000402e94f7030634840cd8d070aee05b202ec0010802370c0518005093253246e480db1baa169c2d5952719d600cc9f88797079e10ec23080a11951000605180010366028c0008ce5000a1264a6483a308022b7c03e81450b4e16ac02e80330f0e1e541e780050932532420080a30ada374c2b58145007e1b74373843b08c2329c2f085bf0a6233240258d45061314142b0405d814600042b68ce5000a1264a6483a308022b7c0a2833f0b4e16aca7f83cf0f961eb4653843b06121e1a000c0050b4e16aca6780050932532405185a70b56211c24c800529920e8c672807d0802000456f80a3028a0cfc58e87ef0f5a12543c3805d0f2a20dcaa7884d19ce060c68e484da9922134a7b94d50f96060c0398079093611c46888cb50d261a5c68a85830566344c13693f2909b33a466a849b08e21a5c658925519b9125656f80a3028a0cfc3d6805d106e213443d84948fdf1fbc0024b1d89320014a6483a319ca01f4200800115be028c0a285a70b5600cc3c3805d0f2a20dc426887b014253fc24ac0a3028a0014a6485a9194e329424d84710d261a5c6568c91193615ec071822f0b060acc28981d9193209b41ef93f30c02177c63a40a1a64e028a000cadf0146051419f8005299200fc2d385ab29aa0f3c03284612a061eb43c3805d0f2a20dc24a8dc1194e553c68f80a10b7e000466484e11a8a34123d6c033006a00c43d68c9295bf1efc65994e4908f53fca81407d800a169ca4d80a3000a1264a648dcf01b605141d185a70b56371c0248847195e00c43c3879529aa0f3c039843b014216fc03e80c319a1211e00284990fdf169c2d594fe8f9733a40c18d1e8803100400245e18146001424c94c901a633bc56f80810062169c2d593f10f2e17822bac5a70b5215d431047ad992e53dc64e416d809a05b224cc00509321eb23e1c0d901a6326a3dfc049008e358a3d6c7cb00091d060a18d8889e3036ca9040a3800a13c405194d5278a5d5a048c0890122065a051c0a30b2a00143f784f181461eb400284f10b2a211a278c4f10b123332278cd4d0372169c2d580731639028e3d680050b4e16ac65b9569014506f62d385a91979028e24c8d3f09e2349c10c80350b5216b469b840d198a55cc69c80a31a561efc06e81bd0f864d6467a8741044a547a3a0cd2927220b5c87941bd82b6343c3cb8d3b0b4e16aca7f83cf192a10ec0409576814734dc05180d7192a02248bc40a389e2349c2c18d29037a038c66295731a72056c69f8d37081a086401a804b007e192c37485ad0b56028c64a8089005a03e467a813b28160c1469883770715028e69480471a1e34fc69b840d1a4e086401a85a70b56020405187870f2a17862f083ce8147343c0408d292ae634e409d8cf50e8210ec87982d70145331669f8d37081a335c6628c9501ae33cc67e813f028234b48ce8d3899fb13c469385831a52011c69f8219006a169c2d587870f2a33f468794cf2a9d33f6071820f1a6133ce66284f119e5) (ReplayFast.packedGroup 6 0x7ca423c0d32a9d1fbe33d886b105e11fc95047ed885219ec23947d784e23e7a384c66704ce098432381cf23450bee38082fa8ac3033c06a8de48603053494096dc85931c04164830088c3123423f8b868387098413381c303d510ce00b90bb255901b60c081871e0501ae331861327a901a619b88930671019e00b804d239100fe379925b0a4d00e601284332d0a531c235402f8c72191c1344017802e00e40348067007e01ac03692df2342251400b8709130a11841be803905ae00bc4238560805f11843848017130a00bc47f959712b91c268f8803888c3118400b8a46807300e401787d68073005c01c8932814f0ae4a7c94e905c500e62308017148e00fc2e38017005e01a4033803900d601b437a80a711fe468432e8709135e19944e587ef115e2efc85489fb29f210c44c290d50d4a119a384c381002e01ac034806700da00fc2e391a10cba1bd43ab88b7104a1dc45089679139517f611d91d688c300bc033806b2bea1db4159410facf243f48fc40898112399a00bc02f00ce01ac00b85fc807b195c34391712232450a01dc2b92775005e087876d2bea199c14f91f30d6a1ae400b824512f9005e3b684610d0e043c017803b002e00f40358709125a475417c820312ae0cfc8fd870f0fda28c2384c46104761a1c08782b906f653e49dd87fb0e121c2c3ea91cf14611186017846111ee043c3b688fa88c300bc033806b0d2617f2087c4610de6043c33c86730cb200e401e803f04c257f414f846708f635ccb3e446188c247c447688e10dea043c472c8e52cf923b608791d511da243448288c12a112416087877d27d923b647688f191821df493f48edaa12043a474d27f11cb22bc3fad0712a11118601787f511ca043c017846111e2447c47447f5821e1fd447688dd127123b6087865910ed2386087890511bb1bcc95d47f5821e19643fa887786fa164a3fac7f5021e49fc45b886b054220a44b247f5821e19644b1957f23aa24322e7c68b293d164e11d87f489f31bccb80410f821e164c37985cf005e2374343806b002e080c01f85c723f6252c4a6865d0e1613e4b89838123de24e22e7c5cf23aa1fbc45790a920e200bc43b88e106fa4e9a43bd07126711fbe01f85c70fde21361c092d68fdf4ae448f410f805e23dc343929924fe4ae40874593805e164c3ebc06700d617f615995f48b27164c379802f09a223842e7c2450cce47ca2c9c5930de6452c460877d24fe173c3eb85fd12191f5e01f80390862199423386b92be917f6380803b007a134484c89628b9f452c46187eb0d0e01ac0178017060a080c38785cf0cba17f43e5c1ef23b1173e379838128dd164e2c985ce8bfb00fc2e391fb142d173e0178bbd11da24643438381128a53d22c9c70f0de61c0424c91f112da4a9c15a964e89331bcc26843a3856e1fba18ad1130fae59f2087ca1b09322682017c593007600e4017803d007e043c16b91d50482476c96f91f10746173c4ab8a3b144225f438795790cf2195c15e88c511862324436886b0fd6203ca4695f505f2269c14f833f2642465434e83a106260c542fe8491026e47322e7c10f23e2476c8ea87010b261bcc2e787cb12ee564c4a847cb821e164c8ea91f1007e4b7c12087cb115e41c4abc893912960df401d803d2bea0be414f8847867e477a3e5c6f3007200f4b93927f06fa52344b144d18e1e0df4b1f410f908e1f2c8ed810f109a0e8c2c9950919262314460886d10d61df42684599a33e1da2268c6570482164c01c803d192e32942cc974a821f211c3e5806900d60d6c43b8941118a230c460886d10d61fac49e8c9b0b261c3c32b86790dee168c3a3826d007200f401f834123b25b944f784d1021e3e042da8e0527e60b8406a94f493df195c01d803d007e3a1c74885b3194a251614f95f49283164cabc893d8746255a423c7cb0dee164c32e92b9115e41c48ed884713de55e44828381127a45144a6493d8dee28ac49e90cd128a5c644a04a2ba23e25024f7c59312a21c3c98a4847915e41c42c9914313de28ac9f485f1108e5c4486689a093df54242c948478dee27bcb8c8846994b19e434d4ca1918a1da264dc3a312591f2e3e58461123d1f2e23087cb19360e8c5104c9b8b26326633c929927d9325e2f885f327d228c2649d1d5125a4d6c1bd897c992319e432c92990ead31160f691fa963b0e048fe49c385020ce243dc04524b121de8ed884d874628ea423d1db138520de362911290371234a3248058d0a51ba3f7c5a3236d1f2e8ed8a1a8b330a7c2cc45cf8caa197432c85cf14351f0e32c875c8f83068476347ad9e0a390475d46b782d21806a5585248bef1e148fc45e19eba58ac74145998ce609922c9c15d0746476c3b9457f82863a522b0c93305863a32278c3df09c5118637f8460893319ac37f85ce892b1c8438082c32c45118633685ce880319648a343e585720dfcb4043a3848219c48f9429d809e012c328864505390bde2df847126190a0e20896b084330a0c159420da1ea4cac10141d5835e4b1a050c71327c1022681984712059003e02c800f011233d40c58d088113003c0448059030e063469d4089801e0164044817d030a34ea044c00f00b21b9c374810b00a6022437386e90216003c0c580a10342348a050c18b00a6332a044c1d71a1d014e01c85ad0b560832007c64b0c76)) (q (ReplayFast.packedGroup 6 0x4dec16584b726a614a24dfc9c70d9a1c4c2d28a450e8e55e49cc88c107a60f7c4ee899b13e644dc25d8deb10165b940af897b24e224aa272c12109ca42c24cdc7192c41248e01b80330a16145426d84b913b91b3649189eb0d9a41bc51749238d9a28bc49192f11335248e4df8db51245281601a80370df216f24dfc6cd145e00c401b8ecd133628ec50a86690aae28144df8447091a28a24dfc81f22aa47e44df4a3b8d9a28bc766899b006200d451d4db58d9a28bc25d86fb0b9a20f44128031006e10ac226865b14531db451448d189761732366c8d1006a00dc0198db513361bcc2ef8a151a66248c1c092d7116a0ba641d87e30b9a1b341744db5937e19846da8825116e50526dac031006e52526d9c6f30976173441e8825006200dc33093609b4f00d401b86f10b79368e1c0837d156d05b6a9582e10f8a1ea44bb4017802e05b26cac0171cdd361e00b975e9b0b005c8bb4d7f802e5d1a1dbc017076d13be00b84ee9af3005c8364d77802e4af240bc017102d2e9600b8ba49ae7005c82d4d6d802e524a3efc0170fbd359600b961c8a83005c2a04d63802e56aa6b0c017249124c600b89309abf005cad84d5d802e577a6acc0171fbd355e00b95d49a9b005c85d4d4b802e56b26a4c0172b09351600b95a0894f005c2534d43802e56726a0c0171e6134fe00b95669a67005ca474d2f802e4b22695c0171f6d349e00b918c8e53005c3944d25802e520a68ec01728fd346e00b94a49a2b005ca114d13802e44c2688c01728c1343e00b93109a1b005c9cd4d05802e48aa680c017245933f600b900899ef005c8954cf3802e4822674c0172389222e00b888a99cf005c8c44cdd802e422266bc01722d9335600b912e99a3005c89148ad802e22b2016c017005901ee00b807a99971a1c4424cc982f64d341c7817d2abd026604c8438998b005cbaf8a1a9987443465ed127247132ee136924525b932e6342870d0ec642448434cb58cc2446a1eac66707a932ce3a492a4996305448c04caf8e1a56da656c6eb2b9532ae01a91cc994f197cb024c9b8dee5c625dfc7492e0528263798bbe923f195c5044097812e247a3f6c47f0fd915d62108574992f19749dc4c938c8a562a5dec5ad2e5d291e37b91e49477197ca234a318cbe3eb2515c701217d25de09a897689fb0b1417d42cf859e13f21a7c701069d288638092e894371c047874a178e0250921eac68d07a92846386928c941319dc8b84a018e0242f2171c2b905c527ee3a295d093df1bd4aad49cb8c7e59524d7c7492b4d269e33195348c6f1d2431b47d38fa63f1a4d0c6492add1dfe387877e933b196c8ff4985802e108c11891b292ef03d4088496d8b86250e1d59568908f110442349398efa423415c941b0c520d8a43fc70d2ab118ce31a86330e9212ec952887e82ef005c0bb86452265229e0b988a68ec31bf43b0466f8b8e290a2a7c6fd20b90f2e1e589391366273c4d08a1287970f2c337854f00a2012c0268e2b1dd9153e2a783cb00c2017c0258977037206bc7254939a59e24e2337c66f0795250636886d70a0919be025804d13090f2e4a0801f00ca26f44a189c90cde262c1e5806100be26740dc896c933b0ef44de496d809601347ae8e65033e3ba24b2cdf91ed611047ae466f9272007c03284310cde4e2a4a1c94311821df495c4941927225044b2899d12221bd44a188c10efa491c4b6494380a221e499c91431382250c82b88ea933b269c2a78965128224e4025804d1266159c4c2899d259e243a4cec48500a21bd496789a32cfe26748a1935d1181269e2a789a18096013423e89859de239ac4bbc06100be01444c2496592ca10ec4bb498583725cd24bbc01f2bed259649c896512db4b3c4c549658a9e018402f81b900a2012c0d78f652e66392a4a0c54f128224e43348965147e12144b689772226231c3c0969492fb4b3c4d5497780a2013c386870b13be28cc30493cc92db0144026850b12ba159c4ef8ef309c240fa4aec051009a25724b2c06100be0144027804d23f628cc0dc9143035e231c49e87810ace130438c850512c7142c2b8495d8982255a4a0c6691391153e49c89bb1282153c2b349578e321412240c429090202e423b454f8982014400f804d00ca1c64282854f12ae4b041e6866b016642ba4abc01f0096013403289970792255c1de8a030b8e282423f8e6b033e3bc22a7c06100be014400f804b00c601944ae854f132e0f244b18a01077a06e47ac8f5b08e2390a4b1c73b24ad153e37e854e92bb4b3c00f8065132e0f244ab83bd1406171c3b9495780a2012c8188e6508e240aa4a0c941128a24f24a0c94d0096013471680511cd201840328fc313aa147c27081f69273012c0268565127225044f289bb128a24f48a888c1226e25347168951833637aa4a6c051009a067c4a5ceef08e23bca4a2c06100be06e24a0c06100be06e40d78f76927b01440258f6d1c9a11c47b349398aca273c499c05100965d12496d0b32892465248fc017049e3e4244bc27f231d0bfe38082fe89f70384006412f829a4e3c3e38129025e13eca0848319062225a48cc01721e24582486c211008a04ec20793f3280524163878679250623043b148ff84560bc4a3b940691f700c4065877a91ef1c6c3a1433786664ccc19b48ed835e4c74a8448e18e4e1ccc3da41f3883e) (q (ReplayFast.packedGroup 6 0x378e2d686ec9bc30e541cc8fba91f705bc016479f91f61e7c9e44ddd808e010c70e4dd59dc2396a6e5c48d090a262a2bfcdb70afd2a7e6f08dd48f5b012c54f46a181920334025807a81b71eb46e540d18e020d5c3a140cd819a036c06b80d11bb9036e6fb80cb1c8d033606980db019a378a008c40300211a7e0da81b700f5188e35086230d3d39e631e864d08d1390e347944c94e304f47214a6b849a48cc14b4a458d2629ac5228a709cdf3b5c1cc8ec088230144208807a9cd7067c7584e65809e399207ac0f50245399e0cf8efa9ccb34ac01681c12181392e0cf8df29c87050409a8ec29c8304dc0a28e789c730e4c7a44e338cda38be37f907c9c5706141334e25830e099a70bc6e50db6108c20b84fe9c1f07642ad4e05865604a26ffcf431e720e4c7a64df58e020bbc3764de5808e010c71d4de1842a087c7924dd59e5e084c7a24dd38446080a272c70d09c9373e1698cac9b9b12ec4894dcb9d5a3c140cf8e328f5b1eb40ce819b1c491f066e287c1033638b26e2cf0b0f8239326e1ce1f08e23b3a6e0d195102658d26dfc39707323f62315c62b2c8136f632d886b104a1114b5d86989b771c042d4871f286d028e0b480a29b73169c9254881a5fe452a364c749091a10ac34e888f226e1b244404db7828205140a38e7c903b156c26595cf031a0eac233481580665402008c7c9102a00423cec0eb08325552002c42100090f8e1fe83a508e2548c1f1881d0f3936d6a08946c8fcf45f40b487e690ff0ae41bd86f510fd36ce34795e28f8306743e04da79c5e3bfc0cf8ea8998b143485296e8997b0a7c6524ca389721c549814b6d8abe407a5a2c70f0e161c345a24aa19e323c6c2208df4953f038c03d4333809a013c1994a9582d246149924a7d89d20ce2444c4b91112328a482c2bd120929ee37b86fb1609291654a847f14f528ee37b85b6910f12ec443446188c22ddc2428b70945f1c3c1894a29805200ac16a4a1f9d66067c71c4a1996220adc55b4a1588565a9a35fc6270d7e148a4fcc5f12c2927ae15c837b06c50ede21a83b6916315cc458875c8a5712ec29547358e6a55e24e8c06f06b5271e5b68b2f091a2d724dfc6fb057259824cfc07725d5264e3b1908f26cd25ae33f8679153d1cae121872a92d30eac1e649618a8e03fc08c4939845e08ac130492b81ea54ca493d07310f1248e1bf89388c5718b431596708497013c0e08d4a82ef092c1bc8385053a05da48bc5a70dfe1bb2489d29b0ff92426b2287fc91f31ff43b38769227a4d4246ac66d27a9234e16182fa919f0554aa948cd84520bea465c70f0ffa44f43a384bb0a4618b431887632dca2302275c4eb0abd1ff6463914311721ff446a88cd22a21da443c88cf11f22a84465816911a523e6b4691e91675233e3b688cd918e1ff445c88d511f254248a8876910f223340b488ce91f354248a88c2c91ab5b7c311941491a7450c24e950910f223523fec7fd118e234a46acbc323d22c6a469d50922a21da443c862325a623345c788cf8eda2e32466c687119a233c9ad876d1631233e3b68a7c919b5a349ad8b3a91972a849ad8b668ffb231c3fe933d118e1da2141c2830f36507c27f483f86fa20fa110c22125d921069388245058a4c7c33681e9292120fe32c875d116e22bc45d87d521525012411c6630c261aea340c7492da10f1e07894a9078e12ca2ddcf9b202511767078dff0ba6385a171c2e308ba16ec3408771143219743788da710de20fc46847e38c8a4eb2340cdb30d020e043b888d3133e34cc49346819b661a042aa803101663822340c771133d16ee37988d1252659f2257c4af0b3d136e115835a88bb1b34171868108ba0df42dd815d0de6471c26d45bb8de6233c4b58917174a264c330914713f111763798037006616ec96b88b510761734651845d2e3e05722ddc6f3006e00cc3f18ca3107616ea3f1c6f325ae22d441d85cd096e1f8c46789d1122e1c6466247e3a3ba594448946818de60e042dd82e9806a00cc174445d92d625a42a6851513365164aab845c8b7722d496b44e3905e4c4a26dc4db1196352448444dba4e62584466881688bb00dc80242e38ede0b8c340851513ba142c366845d1046271c366851513ba1c4428583df137e269426d89231072210427144db91aa1bdc37d8a1f1a6624aa22ec4b9006e00cc409883b10e6117426d8a1f0df624ac4e397292601117637b845c85c71b344e385bb142a277417189550fc648e40ae47e389720f7c38888c31086445a171c9c70d9a16ec50a89dd07be27ac01880350e361c0c4958a290dfe1d0c3b8833f148a28e491c88c5118620943f189bf134a45d437d82e312f64d6c47c80b322b6463c05e8de09453287c2f98680942b1a044f586cd138e16942f98a1f148a1d1c3859151118a230c4608825226e26fc4d2945913e612ec50a89552dca4c044954a158d9a1bfc522870b0e32271c46a85a50e0624ac6f5880b1966057c4bd82b51a1d26fe0188037089310a432d847f089116ee4e386cd0b761b344e3877114721bfc4df49eb8d9a271c2f889eb0b7716ec50f46818ee228e22ddc681006e00d4522870b0ec6231443686f70b7527ae2f889c70d9a1bfc3098a39137f26fc4f58954915732f445549eb948a45449cc88c107a60f7c89b89dd133627cc21689eb101625ea4f5c0370002) (ReplayFast.packedGroup 6 0x106420983b283bb077417d4b9397fa4da463f4865a04240742b68f548d631ac46c38d8517261ac436a863b20ba21946ce4b938d62361c35886d50c7641746c28d9d17263e326c2cd850d613f7e33c96730a513f6637e945e910b19e444246b1a0be1ac271cd57528392e5671a8c7a8d631dcc3588d771729339e0f0806a972b339c71c8b95176a2ecc8b488c10efa4ae45d693df2c364bdc55f4e398d623f6467386b12c360df42b38e389fb3159c6a5900104860e341c5868d055a3f64aaf4e398cce352c01182c703be569495882fb055a45e48698e389fb34f14ae44f1f86b23c7a7e4c35906ae3eda7ddd61505f53d2e8078f4b0ada402a7dbc4a5093e01ea7d7c0772d85339e673856720213e0e1cb8eec99cf159c6734f81848600b212ed6150e361c0c12e4f338f8e23da78dcf3b07263cca358c6b10ee53ade9b2926c8d633e043338f83048a1ac43a8855f1eee0e5c1ca90251fa63fcc35387330e4e43541568f1b01320ec475b4fada27251ca673d04f1eee15b41cb904b0d723f4a358cf830ea2456c12295eb0166440c0cc95750d6234fc67381e10382128c47f8f9b8e360ce2358c6b12559214621688512ccd3e4628681f69f0f44f43fe4f839f063e1c7c6cf911f1a30e27c8cf8d18a21ff489e84bb241e30227c6c50d0abe413a7c3cf8117273e1c1c087731f1a2e4c5d58abd0e1a4f7c5d186f10cba4c527c6cf870ee60e047c68b9f159212fc9ef8bbb0de21974a358b909f1b0e04b318abb27be2e5c95c88af20e223e27c3c37d1f0102be30e80ae9f0721947c0c56320212196b0d8f8110ca1dca7c0cb95176a2eccb318ba090cb486c1be8c4118b231f425f870d0ece4f7c46188c118e244dc2d186f7113e307c1af88649e032e3c23e8b7e85bf3a847f382df1f1937de3528df69d5743b4b3f80029c634df46014e038d4a49e2315c4bb0c5537de35686529b8f3a3474a81011bed108e7558e31033e3c0206cc423083e1aea06ac0d91e6e03546fc40d981b2034c70143fd800210241fe8dc69407280c1de89969ef7012c0eb4f6b835e3d5a790ce71033a3c82714c47d1c513da615782b100f53d9e0d7970522b93d9689e91f89ebb198423e88b09ea306bc7a84f598a163d62459c8b320d623049514f5b8e1644b27acc85d0ae13d462b8878126911afe3ae86bf0eb13d26387969e9e7b1d1c385927b228502be33286131afe12940578468977f47f432e8bbf116d3c7e1ab807a9e2312ec90591f89e0f43ec8fc49278682249a77bc6091c653afeb92852284ff038c90f827e88d33afc2344edbad323c72145c28b231d38d671a8f3d090a2f4a75fc42f2c313abe32c915684fb09f414486529c8b3ddc77b819f1ce138d62468f3c9c4f4b143ae463d8c7a19342334dc59b8a391475f81a11e0d37166e28e35033e3aba6e2c19d0336389a50fc7c1143e3712300c1690c01358eb348d629c73307c96e8a9698c7130463140ab9c723c7a01cc0ab00710bde1ff82f687ab008c1ea4e419db63d32104c2091e21364e1118d928aff04f42bf47c182be1f026e7c2cb1b9d0ba637d82e88d8f0df436340f5826a03d24cdc13d1c81246628a899a83e7165c0f948d58296460230dc61b11a90cce1998918921b00d44864f458cb65bb2693c66d1a4d0bde06b82f687cb1bd41f24f43842e49aa6b6c71d1ad935663808d588e531d443944d5d8ce6357269fc6511a7d3cf6610847f17e53ce638591489e6b12742f98bb89e63517cb6e41f983f20ce2434c8690b6d3cbe8258e15088240ea763cec71fcd3c96889911919493c8e80f90291f910a5631c864105293c7e7bd8f390d2e3db278dc38d1e3356041c742a985560aa403d4f11a866082c16382fa9e1f0db41c54e97827a3a5a46ac1e711a93c365c7837b15c1399e7338f7a9b7336e4a50460189761802784c42b007d3a4e7498e6c9d832104a1784fc9d6f1bb41b6959a9cd714ecae14e4faaea036a512c18b24f1075e0eb8a249c8f19cc1334e378c725a92714ce471c5206747354e299c6e066c7144e3d9c9e3c340d08ec89c3f0a846b74da79b4e38f40ce819b1c3d38f671e81a11d6d391e7608e4703423c22308c61100f51f5e3eb8fc69e171544acd4f038a62156a77fd21f0a913bee31d864908c53a1e37486e71d0d3a4607c96829b733a446dc4eed9e6e3d2c1c98f409dab40347b683951fdd364e14082b29a8f364c6a38d309d23106caee47d38fa63f9273ecf69212938e673e8e910d2e3b540cd8f108faf1f5c7304de19bc238e2774d34d27ba0976876833884ab095412e865298335a8460c96a108fe2fb26dfcdbf1c713b8631f92909daf18e4b3743e380024e8c65b8d371a6a0f8c64a4ecf812a031a763cfc907323d5a75dc5a30b4a3202758c6792edd3ab601180932979295652a848d14ad095e12f82569d373a6c7a8489991321a7274dcead1fc13a4e0ce8f1e9d133a247498e9b05be3e1a744ce9305ba0b6c7444e939f063a4c1708fd89ca3012402380431ca13a360118e8c9bd300cc01b80311bd1378eab293dd1bc53ab61ca8ffa9ccf399c7394ea9850e3804bad83869d2b0094af84e919e46066c77d4e8d804e05e2743c10b19a139f678f819b1de539be7378ed09bbb01146ee4de19bc23f641cb8fae9c733cd471c8f3c9cb7066c78e4e1d815a01ea6fbcfb90059)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b541e0800f041e022c56f83fd1a1623641158de30b420b5ca4b807d0f0e21243d28ceb12ee341a0adc591008d042e00085a713220ef44eb40f3808e03cc672857500ba08b446c40f38ee2042ca7b8577002e3dec079811519a1042e02385910325014e085805303ad011e2b586e9008e33943b894ad2ece530c17e83d902b652bcb0582fb218e060c3a08cbf00020ed469b8c9512ca34d417b8cb6997f0e546c5474180020ed48418d99193e32fc17b8d9687b30bf4023877119ca1ba486d94db26ea339437490db29b6530c1e08d8711b25d6c1c58d4685fb011c67287712986192c374863b05fa0bec1168d8304ce285c67e8391a9f6351a17ec04705fa192c374837721e61d04bb042fd808e000466381930af634f41ca8cdf09a63622023c04729ee0bf49ba433da9ee4dd217ec04703021dc40798351022a014c88881d681e753dc0a9864b0c7643cc66c864b0c760d4c07981d70b06098a079c64b0c760cf4131404780020ed436e86e70dc6169c36a80470e7a4dd41158de30b420d640cc818f0af647440798147871636ba079c6e70dba140c6c3804b00a20f6468589b4808f33e4690856b000200dc1da86dd0c861b9c37185a70b5216b436a873d199a0f040078ced0456378c2d0825905ae525c03e80470f0e1e940c280ad028e014492982fd1b0e5a4407983910222338a676cccd078216b40c288d90f7233b42c193cf2bd933b61e08ced1aa233ac683816d1acd33b66768000828f37440a38dda8f731ee40004cff8dd2361c9ad8061218533363b8864b0dd20ddc67090c1032615ec46c8ccd045e53ec1818a1e99c3190c32585a90b5a168412c94971a11331e0008ce11b351d06bad8740995334a41098d2c8e830e2c6988d19033633fa082c1451a42000401b93c101f255d408284df0f7e32a219ec6dd0dd20cf4a7d81d6828b05143a08d38809301240218cc699534c5c6548d389a43000420284071b9134268da8389199933e6a93953a9953000401b8787262e1e546e48d21108e32a2676c4d319d9334e00083b52719333600092271b51117e0cd8d08889f117c2274147800200dca72800f19a627f20a2c147028a34b21ecc3d91999011e023804519f1334e2698cd299f7019402f84b499eb33ec696813919e933ee09b814319f53ae61c6838b065a5a4271fc74f219d318e2b28c630acd388676786528847108c7108e3f03423ae2710c19d03363882813c751048a1abc32950218db25284a924fc79e8e3b740cd8f149e7f3974772cedd03423c5274bc665215d3a06aff906c9ceb1c8419c490d8816469c8b047d78fae3f1c7cf8f8b204e3b947309021019e243213bc68704ed071e0e3910488af115c7f5413f827e050c74b413f9e8204fc741420ba50a589c10546d78a061b5c3758d0e93373e647da82711cb91c7628085030e3a0fca018c99b0061343628080511a191b5e36886d70a0536de0008ced09a63742018ca71006204ec73a44099b6e40d48248409205d36de20590388aff15fc6db8f3f027e050c7405039880a103481c51898c22578281ac407081e40d26c9c2591b2607328c2c21d13f945f628c851700f545de3048e2ea2eb0f142364e23808a010c71151718e1e46ec85846118c1e18428b6c70f0961457639e92572a4943d60ec915c9c63089487a4b959c622e528b0c40b0a25457612286711dae3b8432949d180e227420e1c6730385304e5f3847d18252266246889889e31c442785157a11a27aa44cc8990ae544ce15e83128e6f1cdcb5c513188fa5aa2844c29f2111106e37f86191c66106c3a148698cae21a2869cbab21a62d527efc4bf1fbd44be4358ca4a25b1c4438a8b68a2571a3cb0751278d1e0a62891c42d08562dc279ec5a51e794476b6993289c3f08ec70f511b829a504a88bc1ed27d5443623d9686a15b1d2c15c86fb215943f66bd8c2488df21ac3ea823b05424ca4b51846f1add43ee0f49748a1a747ac5474bbf8b462efa04cc3ad013143464489480a17f0f7c3f64cb3918623049858cb2853b10dc21a829d005942f620695da8fdf196c3f750bb89721b2a657c2b9195d426608d84e6a12307b4844c0b50525421e14f932aa0fb1c5c37f94428d971bec36550738e2a0af444f4e6ba98a1da26ffce6b1bfd41b621891f4a0d3093c16881cc9f6756ec1a093f48f3f010c3cf4e5b9cb63d5a735cfb31fba0e647e04031933629c4740400b8062002c3c3499f933e509a084c1091cd54196af78fc68c2f493412094ba8c2b185c30a807aa0bb18fc32286baa0b703bc0064f1d9cc63c740d08ee6938751d438d89c2840b182c10241f98dbe1bac0fc4fe38e36401273bc13b028239da7e2cfe31ea60e647e2505384fa0e327d9c397072a3eca815c6b926c93ace2a787729cb740ac72d8eb2a09f3b5c8d7504b8c82191c35d432982060ca40984f1b9e363d1a81dc7270e660534aa35031ac6603f4a44502d8d721dca815c19b1dcd392e6c293fe9bcf37ec7258de6a053398c773819f1ead407632e95b89eeb0f441e7807927610cc619881a29ec712fc21694708db73dd47b146d38da61b6c3a150139c6607aa807c41908d50f1e1e384aaa0171cbc39186eca0132d143b14e319c6a38c2649c717192521f62f89398810b0214041887ca00b1c04a1b4fe7859a0ce27f0cb450ecd3e364b587689b0b) (ReplayFast.packedGroup 6 0x4046445780021ed2179c00105e50c8e000832285db0004176444f80025042219c00126891016000945e87fb000487343f5800243c21f1c00121a90f6600090d68783000432943bf80021bb21d2d14318510e4638782b7196642c21b5c68d2d650cf698081e90e7a0be2192c025005610d44564303943e075cb48832b07150bf6019940285b70b0c19c42cf970a20fc53c42c185420e8213fc67925321f0a113ce652b49085e000827e841f3bd47b9420b8c8a10dc69785e88157287ca7d80aa83e7000479941d980020b14a448a2083af3b6c7ab41bd8cb63c920adc4172325051e0a38c47150a0a8445441478cb61c348908f25118a0a8443691951535003e202800e828b374c105413f8d0e1cda085c6eb1ac500de3a78036820b0af41b540ff86fa421207bc08f08ad03ce386912c81c7445488986bd08561b14b26852281171c6c774405d8cb61b2202cc0ff1039014e75692688093155421940378aa2349a00bc29f1b7d003e22080d72a2a20cc24d40078aa61592000c0070002166c01b4001801e001c4a2800f07ea0144026800700020ed42ca859d0b123bec00b4037801e251400340179a16042a007c007006e0124029800f19623602007c007002e01244c28053001e18ec2a78d870dd20bec00083b50b4e36746c58ddb1aa65d6416d8ac116050126007804900a71cfc00b4037800e166c00b400f800e005c0ac858f001d005e003801719ca014c0de8077230200dc00385891bad014e31d8ce5000e192c374805321b6536c13140538c9618ec71240499b3a362c1c98d7c806f005c00386e90312062c86d8ab0802f001c0ab8d87002e46046c380170e7a001c2c4803715621c0c0a34037845e001c3748259030e05f40548a011d0e0c0c6d740178c76192c133863b000e192c0c38ce104c5003e8c0863b000e192c0c58266800f001c02e805300be003c35c85972e99003e02e80170dd2038c17d8259000e1cec029804f020a01441fe8001006e0104026800f19ea1e1c3d2805900960f8c04581830091022e0008037001e33d43c3879502b6022c1ca8c9c81c7017400b80070e76014c027810500a20ff40008037008201340078cf50f0e1e94b3d805999b60144027804d0dd2169c2d48d8105fe35544838921124a0c946818d911b4224ac678405380b2005c0294059800e016400b805d0dd2060c0c680f305f6285c1148cfd01c645f4aba80f6820b041410f82151ab504166c882131ad503de02e864b0dd20ddc00b839100ba005cbad96b71a8d03ce02c818d1561022e0008d99193e211c68b4059800e005c02e864b1b02016488181f280b3005c02e8d811aaa1ba4003873b00020ed436e864b0c7616a42d691d300b2064c0cc83c11b3e354c09f8d69001e32aa02cc059002e01746c094dc80b30764045855b00b2001c37486d50dce1b742d685ab1a3637c404580f309da159a079c0a91d0d022e003801700ba147428d8d8705520e346a3405d800e1cfcbb040598b5a16ac2ad8d1b031d011e35c94a6802f1cfc003c01700a6011c0c18006808f005c672804700b2537c02e976080b3005c67286e921b6536c003818526e9011e00b8ce5008e000432586e90b4e436ca6d8d5515ee0ef48818ad0800f001c00b80539a7601266c583951b39001e00b8ce50c9618ec003805d089e099a003c007002e33942f8808b04621ad40de94c3082e0164029804901e600041da86490c76119c690814503b24dd40e780f71a7234dc69a80d7088254dc1d290950f2e0efc40896d50a1a44c4aa640f79562045407b8cfc809301242c187be80b3005c003808b031a339435a94c304622ac408a8cfd0b06016465480f7a9f63dba02cc01719ca022c0de84170d6a530c003818d1562045467e85830f7e34840a2800100b234dc64a80d72a09016600b8ce50daa1b7404586b52986011c003864b0dd20ddc0c68ab103b2045467e85830dce00041da86490c76119c2ad8df1295a190c3718059020a3dbc8888ea88117005cbb04053831a001e00b8ce5000e113c0c74007802e5d8400b8ce50d6a0a7c37490db29b635542f88145008e07640298cd31a42000401b805929de33bc0eb80f702221ea43d287c5000e085c5594007800e1e1a029c5a70b522bdc57c8afb15fa1bdc160401780a653dc045820f032a083c0298d3b1a4602a400b845e841f014c0c6833c83af35442b68d4e80a736dc0ec8053008e40b40eb81d900a6011c816864b0dd20ddc00083b511b216843d5407d80ca017c25640539b6e014c0238001076a192431d807d29e2061423381d91e05075e325863b1c5501f6029804700020ed432485a70c7616b42d5818508ce280c68d8e0e80a701f4117818f04b203a4374818f0e7a00041da85a90b5615dc029804d029a019c66890c3084a0b3c1fc415b8002546ca9b8d1e81e7363c64a407da29a011cbb440538dd21b9c029404780fa33940238575045a0174079864b0c76056c1e0826482b703cc03e8ce5008e15d403185851b2a089c9e0814680fb03cc03e94f7011706049ba407d8ad633e439e8771008e075c0ad80f30ede161411780f1056606641178001006e16a42d683c104b2003c1078cff01162b7c1fe8d0b0f724ea46d7889300fa21249d041d782b6066439e80470b0a33e4079856b000200dc1da86dd0dce1b8c2d385a90b5a)) (q (ReplayFast.packedGroup 6 0x2b424c7cf1906e926364db81428ec35b042a986410ec1248e0a1876d0ede26dc5f748f9828623e449187052ca6155c4db8be315862f32491c92302861bf43869061159e12c456549239022050a47cc1430ede26dc5bb486382be37320a1c86317be1dbc0a1486397c21f463c68b731322050c6a48bd50fa24d6c4238a6c8fa32c843e8849916e51f46590870f0fa120fe37a83812b0e1d623f8d56326091f460a189911a9245245ea4493828e167a10fc131020620fa0d9c37f2e0a248c45788c12115050e0d9814317c2124c5ef965317aa12ec6e69649043d124e5f0849317aa40545b9878d86fa1806b8288af25ad124e5f08bb711f2218c10fcb7302be3c5a0a1cbe1036629b499c88c1226e050c5b9821f17be49cc9388bd502be45ca10fcbe102862dcc5369339118244dc4c88d7314d62f520a1c14314e506ce5f08acd03662f7c37a8381043e2dcc3e882b914e65564491870b11822f6c8f4950917b9087e56681b317be0e045eb8245035e249c59082cb26b60ddcb2c8a6d02be2f54431933883672b344c881b316e635cc5ea8be11b9a232c0af957b164106ce37e837b0572180453c414386ba1f4453681430eda2f720a1cbe102861dbc5eb4143860a1bf44c7898d135e050c313906117aa12ec75f4143854219f411d93c3073e06cc1cd81430eca2234a40869d043e124c3c6813f0fe20ae41a549af84760dec56682c306a2594c92f8bd517b223e42d18657118a26bc5e447d196e629b45ef837d0fa22f6432e859317c11f465ef8ab116e60df4536871b0dfe1f4455982a117ba4c045668be100761c2c4d38bda95671f441be8ab28fa30df42f886130fa22f72559c23b17c2164c32c930117ba2acc99d8acc95671a1c3fd88bd0faa23248a18275188a2f6a558cb7306fa29b411d8b21216a22f4464914b17c11efe95a87be94e72c8424c8bdf0dfa29cc53cd06117a929ce24c8bdf0eda2f74abc88c1226e29ae8fc8bc89437077c40e47918f2244f492049b78a1a1c344ba498582be39aa4b2d3ef280124ae609848d090a2f2a1c8c2c70721248635383c0920f3da433382452b32099c1168e1c91c3230c43c445b848e3e02228c45b08a20f0244bce5b250e075a449d2771c8121c6330865d17e9003e72f8e0b201a401c03f800e866b1b6419a483fa222519c86d478f8cce0f8a361c381159d1396811901909a63a82248c771028d11062769223233510062d2878e8723077c17d42cfad461b0c88941e38dfe1824336913e83b30df41c08ac4828f15342aa85570ad60e441678c6917d231b42bd85910802231446188c110d642340a3871903c611045d481d90be21c0c57994f9151a4fa4632870b0be61b2c62f84b720ea38ca220cc6908022314435844083c7137c636840111861fac462886b13ea27cc5f48b5303c62ea41c582bd03b212447ab901f204606ac0d6848b109112461a18215145d078e38c84df18da1004462886b104a19e44fa89f317d207642f881e30506317c20483bd0bfe3d147af976d206d078e38c86ff2dee078ca68944b1c65078e97c845f030605bc68281e323d9076632d96111829051e6368c690cf230e438681d909222ea485d8af306a21c0c1a782c31bfe285c92f85f10256270c0a3449190d631a4220d35b151a5be460a41d998da30e438684b90fd6486c5a9958f26be139457981d917520e2c15e8dad1dce227caba84d51d4107663a892f9030606140b5914f03b237cc77984cb08820eac7754401a2a23052167c3910a9a15540ae937302ba0e442a685550ad61244379967d115e41c441f915108020b3c39c93e90be22f2cb888c0e88031bccb3e88af20e245442008c108923225c44996e926b6444c8a191510d8a1af4b3e88b7116a21ac41d85cd179626dc53c8cb51ae212442f8870315b255b410f834913fa502443848d982d623ea44bc83f11272304442c77d175d20feabc915116651f966bd8c608723155c2aa815d07221f94b798892872305742aa8557107e12ec44b8c010cf20e4416588850ed1225e2ab815d107e42cc89e88c710f24ce444b935b2a122a9244bd509163120fe0ae85570aaa5bcc1c8935b059620fa3f2c7e5097620ccb248bc2906720cc859489389765924b5f8b7c8fcb592c5bf403f82d21bcc15c837f0eae00fc45786350fc92216460913726ad20fe41f8a73108f1a1cb6f483fa6a63aba419d13d118e54221c8c833165a300443c84bb0722230497c913702be1492419d1490e1e5afc58c481d8e32341422f4391897619e4b5f8b2d07222b52408c37b137d1f1e4428ccb14e51e462d286830f211f161be8d8c8f8730b41508a7e8003000471f47bf800238823dcc001204d1ed6000911a8f57000482947a5800240ea3a0c0011be91cde0008fe28ddb0004805425580020952374c0011bed1b9e00090048dc70004a4446dd800240c236ac0011fb11b260008dc684fb000413e465380023cc2325c0012a8d19260008f0a84af000412b4643800229aa31dc0011b690c060008300825f000409745ad800223822d5c001112d0cce000833284b7000412d45a980021f1a24ac0010929169e0008e548b4300046bc45978002588a2c7c0012db9160e000959a8aef00048b14575800258e228ec0011f71146e00090ca89db0004ac8429180020a4224dc0011c01117e0008a1a811b) (q (ReplayFast.packedGroup 6 0x2a4061841d0e9e199c00084ed04820ab48cc96910a7a16241c5831f0656108c1c98da680031574342854d071a15fc1be8a4d0ed202f44628cc113f616242df8237000116fe72781928aff144c52844f395c22c3c20e842909e60fec6af81c114a20e3496e41c18cce0ab4b4881c104c513ce2a686850c8a1a3434591b114a22c2457384e387be48e427188c488a71074aaf857f15c22c3c528868509e6114cb0d44f38afe557c52884f315c115fe20e837d2512128455c44f38a9a13cc930838d0a2702f473044f38a9a06549bb838d0b124b72250c68511e21da2234c38d0b0a32ea229c7692d9e231220ec66707f610745708ad5161e154421880b32bd64b3c8b3868514a21044b0d8cdd02be1da446381af0f7642da20ec3fb06fa4a246d18ab901664b3c8a888c10efa104401b92b9158110463548ed6880f368c56a43fb925e0df448543f1a222065a1ecc1d916150f1e32d867d054222621e2c7fb118a4e9a1b8c855118a20dc291430b90c25bea109c431126a51e2107cab910522ada0fac48d11d906ee07381b8834b4f140c7415583ae1d34763918f0ce2085a099cab109e62ce2094d2df2602107439d944a820310ac7ef40df8cc23c22069c10124dd03362e189430e81032ea4e818e814b0554aba911101f243cc87184e90dcd012602493fe810f054c26d405b8b8a109202bc2611dae3b8430b404981be488c2764047929638b2007c0551a4a15940248023048a50340b58673078a0f640598d2500aa011c1b8915b00ae23540cc845508a6109c8bc91030382078402d915b11aa02cc0cc855902be06bc0078087183e41ac61040878a4e44f446388b922a22bfc6398b1d18f9003e0598aeb18b2316c37d83811922003a02dd15b11aa02cc0cc855902d609148818229087623546f280870ee60ac435a8f61153e016c8be95d280b703342bf90951bf5015e6928049048a440c0f081c1281a19cc011915b22f20f140b583d900aa011c06580b3014a05fc06684550ab2015c6ee843b00b604cc3b985650d6a37ec7b080d280b70124122910303c25034339802322b60f140b583d900aa011c06580b3014a156402d8f6900aa1dca02dcd250092091488181e103820dc4a0686730046456c8bc83c502d60f6402a8047019602cc052817f019a015c6ee81c508760fec02d926d070a15949f78dfb1d0a1ad439f8a7101a7399c84a82151e59016e059867322b602942ac805a8197456c059845303321ae48c540a5833211a403b918080b70914881915b0452016a02bcd2500920f140118245281a05ac33983d900aa011c8ad9179220607040e2802b016606a40cc845308aa015c8ad80b31bd206a406681990ab2377421d816b0ea2159439f80310ee61a4c35a86e3041e399c26584df035e27f448682151f4d015e024802322b645e4692805500ad016e3b995eb0116128a02bc5651ba9011ea06915b048a440c0f080b302d6060c08c94b700ee011c23240558092008c122940d02d619cc1e283d922b645e488181c103c206ec0158229016610ec2b5855502523b64879811902a652dcaeb80770266119425080cb0c42324c2e884df01a601542c28dd480ab3d0402a80571c923b0c79585bf0616084c3e6879680af144c02d8057080e02947948ebd0f2e0c2c3e64055909621143e78795014a16fc02a8e3b03ea386a069cdf901a60e5470440d39bbe067c6f740cb80ee032c1f892fd2ae1032e0998ddd0b0a38540658dd5153e39f2065c0d301963932094c245220601242aa83c5281a008c8ad917902be07040158229016606dc0da817b0d3e353423293d1082217ac3b881b7036a0914881915b045202cc2aa846508220fec14f843b02d60acc136935b29a204a472881a90ad6162491b8ac3158a04d470a8fa9034a0f1c84a80b901ae39b21e3c213042a3fd20d2c15d1fc2231c46487bb101e06941d082130f3d0f16024915b06e2091488181e1045202cc1e2846d28d20a2435382b2878b456c1448245220608a407886a905650126024816b85a605ac8494049816609149da8d3f220e440c8ad82290ce61d44024907f212609f416584a911f501260598245276a012469f91072206456c11486730ea205bc57d802d2bd609f41e2926708ce1b641e340499a7e441c122910322b608a405980490aaa06d471b8195078a236257dc16b02de23ec01686a922e923ee69f936505660464076948b031e0f1447d4af7a5b62b5a14bc38f09520a5a56fc4f917a517066028bfd17a229d438585c0959b1c4c2eb48ef91d623f448188ef2276239a565c089240a134c0fb4ac59c5a37cc77782f71de52b0e7518ded1d4a0bdc70c4ab39122204c51d45d78d0607bc2eb4ab1889e43fa2e4c3fd280e172253cc4910b3d29ce026921883e758540f9927494db10ac31b82371fad29ae22781308e0b1c14338956a935f55042a88c62932308ec85b90b924a1263638c85969247196cb08473585720dec33c83412b761cd48b88807299523e60b484bb26851f1e7c391f88c630af42d186f7113e230c88943a38ede0e8c4c689230d2623e40a18b250ec20b2c9ad8be32126057c3e343a3931a050c38689232226230489b88c30cf223e412296c107461c14938855702be4c8c5f143a38e1a1d1c25c899107465b944d786310cd2155c8f38be2935f1dbc5f649918ede) (ReplayFast.packedGroup 6 0x14a4028804f009a29cc89c873b0e321cfc9e68509096e1bac84083390e1e1c2c4a74047811205e4294866b00a20134023923700a2012c4f0913b0fa21554ba24047811205e4335805100960134023830702b914a633587c714950c1e21680510096013491c84bf118244dc29487c10342166c3964179811205e44fb866b0eba283c3cf83ca82f30224335806100a2012c03286f302f215acba2879f13fe0c1c4e984e38a3e3e42183c051009e013453987190e761cfc28493cd09c612dc37589ed1cea3cf430b89471f460c1c7f6479f803e01942a883c91f860194030856b0a3e0144025804d159606240c18a1e82f302243358179142627947e189d5247223043be927f132e1e462a883ca82f30224335875d13fe012c02881790b2a5d120bcc04b00a2013400d8019127a287c4a68179199e39a4731915106da23043be927f132a15542cf923700a2013c00d801f13a6132c1ef86ed0e4a17b44f6475d8a9a24ca335c01b0032007400f89cf139219ac4dd875d13721e443b897308f231e444da870d0de619e432c9713207a259a3c8c54d00960134539859b1c891d7602889cf009a598c91b89b48cd727244e7866b0ad60184025804d00ca1d7428f89b52552143477a475d80a2173c7e189c11e7226e2335c9c9139e27140fbc67925322eba044c76f01121db40fb4617809e012c2e98e5308e23e9a271c051009641147398471209907de4e78051009e284c521848503ee138451b8fa7207e0f7c2e989e1209a1cec53944e18e2e390a0fbca4300be018c48182b30542138a044c76f00a2013404489bb0eda271433c84e10a0207dc28689b489c31bf4028804f0e765d049e68fc3256e27044dc8f5b131507de37e9047256e372a044c76d00a2013c00f804b009a019437e81f71f861c6453985090a161cec39f84b70dd64adc19c83c90112495c50184e1132a0ef44f444e1a68e3d2449f41f780960144026804700c2019428f81f70cd6185c242903f09c241843e389d28cd72754830870d0962279230bc50d13b5138e028804b09c63f3216dc35105b518561a88f9a8bd70144025804d1b89176e921875c8baf1984b6294148b8b19ecb57457f89821d3c38c89168a0f19ac71744e39cb211c47e7442388561e4220ed17f0eb10d2e4f590b506950c3e150826f061e541a1eac7011a560efa0eec0231a563c7c0ee426f8e260a848bd85d710e618a486841c18cb61234048d11d29f1016e37d85da8003015c02d826f2c3602440e0838d083a0f543468f0d06f6000220ec0570382016c137961b01220e2c1c6841d1e1a0dec8a88ad5118a11fc41787ed07a6415c584973f12322b9a20ec05704de586c109809084df015c78681c104de1a141fdc47b26fd0f66343912087ab0dec585432ba7ba1bb2137c05703823c3434292cf04de44c49bf426f80ae070478686852702016c1bd841c8383144c587405b80ae2b1c5c7805b2c3606bc0e085130d0a4de2107c15706b5070623d92cf1e01016e02b8ac700b6024202bd28906fa0e040e0841d156e0f64967821308f6015c476961a83834a241be83810382586c9a487812df62ae20e0d28906fa0e040e08abb11e245a20e0c057071a0e2c1be83810a9a4a24485855d23621c8455c8d5f0c8a45440e08809118a0f640e781e110da1fbc56097392b69079e05e96f91062044e33d842908fe11da02bc09107020df455c809107020df49448057149a242c089915109c623141ec886b0cb20a8499496f5041d015e1be83810a9a090402b8ab923361a148a883d9118a1964435826f041e079c14f8abb0526528c131855d049509be96785072bc9079e1be83811572368c107847f2e7e0a7c893849c812302440f3837b08a62b84120854d0d0a015c8cd83d92a122314435826f15ce0cac56a92cf219a579423d8b09053e5104313869c865711fc414973f053e449c584426fa8b25c5456a8645210e20a20f3c1e715c2079c528892f08a6024405e81130aba138c57383d9247243dc70f41e786f60242089cd5f00460fea048cac7178e26040488d5f0046044c53383fb1e19044e4c08ac70122357c12180230a9a56a45c783d500ae0cac5e181fb10125734137829303c218e43228b7f04b2290202dc51306f60e04786821316fe0e34120838b0a9a26043a7826f1786199c27682ad2abe1a340e0842304c610dc21a853d0a72272c05693c51d725a442c4855d21da079c6b2958d07f2064c089953f077e185425380d900b509bea8488c5105e1fb41e99057093a0f7c48c8b9c84270e343a784310ce61eacaf2409186f60e045c785130aba2e7491c88c510d620bc3ea832b09c62f0c2c4809114ce02f4b7c82a11ade2dfcb7a826e812315345c7855d173a090402b85bf0a7602441098b7e81231a1432d847f08524404b9e40578e9e4f1402b82ab22f2495490f8091032a05444b044e389c613ce12082ad2abe4f148cc44e38a9a138c9e2926126ee0652271c4f309c5144e944928e89e715341c0837b0a26299a271c55d0a9a107422984290d0a00042bf868b06fa127455d84e31499114e9448b0e884726046af802303820e3453383fb818e4b720e0c2432abe1a349e281c086572c6c387930511861fac9a7935f023636945ce400188a602b405483fb018600046af8243038213cc1c6837d25ba2932000c453015a)))) (q (q (ReplayFast.packedGroup 6 0xb2027c00700f50136332851b2b9e0f02025d0230ada407a023c4851161007e32b8bc080334c3c2b240078032001c2c28085009601340bc8a1e8033006400f85590792001a00fd05f0031007685287628033001c00e8019141e001c0308a33284e013a00cc0470032007c028891d107e2522028c061000e509c0288047003e001c41f804f0ee602244a7405180c2001ca138019009e1dcc0448924808f001c00e804700a202140309427009e55ec4b7404f810a001c027804b009a17ac0d787730d6638f42e98eb51c76068477e4051810a55ec24e4047800e007400c801f000e11ec0d9891d124a19fc9bf401d80be014403280e2803300741388019000e01f48ac805f00ca1aa4259401984e20c1c027804b287209c4183801f008e2604b9b8018808f0f3438782bd008e126447e404784764eec1be8046879b256c46f8bb710ee251c32c866112a6146c49f4271860e007c003804f009608dc32382410712011c1e6893b11be0df47cc8e5d205a09c47da43cd803e1c3c18382370c8e0904023973700320df415e87ff277619fc47a4019803e006424e93872e5a58344b8404780a2013c4c088fd12b60af4387914b2776231446187d50fd60f2c983804687971a1c13a8393145d0c1e04282c5003a4b0a16dc15f01fd0216042800700c2017c42d808502be0144025804d060e14c40b995ed07160e3482b82db0796007c003847b26fe1a1433f89c08797007c4b78a0701fe450c50788c1211a4d9cb29891c85b70b6c0424307810a159416dc585000d02160af804b009a05e47228085009a012c722801f000e11ec02883070a020b6c38680410ece164446394d313c90c1e026804b1c8a001c2c583070ab20f263b68cfa860f162c816873f1bfd0b6e026804b1c8a007c003847b13a6449442e82db22a6275216dc591000d05e6003806100be48ba042c00700be01942a685510959010638692be803f0574003805f00a2013c025806502f2007c35c86a50d661db452589cf095a5a448ad890313120df44f789372602289c2dd8bbf0aa227fa00fc00702f2284c02f8065096a007c9788a4a803f290c33b800708f61964183801f144e0b6c5e0401f8cb21d1421d86770b4a235c003847b00a2013c020801f0096141ca968459175e117445b88b9010a21ac3c0869d0d3215bc2b085f90bf614449e3430794861964003847b0be21a6416dc885111d05e602f805100ca28dc071c5cf09650226028804f0d665a22031c1812cc9007638d801c808f23f451981ef12b50076027804d05b5006624e893b03de238a003c0470032001c3a98773128a15943c880510b9e007c025804d00ca0f242e3801d079614c42b3895d0a163d444e78e29136500765098a07203a006e3799146800f006c00c8007008d006e00d80190ee5006e00c876d149601442e78a330e16283c00d89c909621e444fb401b80a2173c5199143118a209400f806513560f242e38a232cf22722003c00707950066023808902ba16242c0857b0036006400e801f0ede1dc40318a3f2e623ce44f8855d13b60f7c2f5815f02e603fc4bc406380c6450c462882f01c627dc4e484bb2c6e450a071c55d1392277c1ef87ed12f9018e32c914311821df4462886b10ea21b433f801f01c6175445096ab0d360ffc14f80632c2205e4b148307257226620bcc29f27da013c0258179121e1f8cb484063a7da018c488829f003e0c1eb1495f680c70a949f685d100a2013c026806300ca188427191fd2b6a0e5c6558ec902761b6a071d14311821df42f885f309c617cc2f8914311821df49f68659079a13842ae850926020c1c071891a8a13018402f806300ca28244f344e3a7da244498089bc89c34fb448a930113ad0f362f985f1228623043be93ed0cb22314417801f00ca0f7c3f6830726020f349608998860f243c50492cf123502263b880890ede273c4e08051009e138438b85ed0be227144e488eb1ae24464a844089808e02241838581146e1dbc3b88a33145a138c64c892489c728b432c868500ca1bcc50489ed0aba276438681212e26253c24e870306a23b02183c0470b0215ec028804f0ede1dc427087170bde17b431c86470c8a17c4304873d02ba017c03182b3060e138c28488df11e6325c47192ad114e23ba284d151118a21b44358d7112a6287464b95b512f2073cabe44e3947e288c4ad88fd0cae1c3c1508f24860f0144027804d06721bac16182cb22a2141446288c110d642343be8307130223f4a7c892e860f05e44ed897910fe24a20bccd7127da236a044c771008e15ec3b7815d0d0a05e41838a330cb21bcc50489ed0aba276438680892e262494939849c860f05743b780470b1215ec02f8051009e007c026806300ca138438b82b30bde17b42f886090e7a0f3493c95f3060e11fc737430791ce5204971888c82f30144027801f00ca28b451f87170bde17b42f88609079a287493c971113450226028804f01124fb445b88af10d641c491c8a3709c21c5c48185ed0be235c2044c05f00a2012c02680631466138415988fd0542370c7684047811219ac0bc8529008e0c1c7d68a1309be0184028804b00ca138a183c047011205e4294866b060e284c4f08a730a161bcc64d8f112dce289c1da866e860f02240bc85290cd60c1c0288c2713b6173c8a4870b13b10c1e0bc80890cd6) (ReplayFast.packedGroup 6 0x4d94114918f28021a840f5802b0996137c1078019172a40347b68ea51cda384c09e807f0012027c16e87971fde1ec419080f51de5083e551820f0616149442a886b2d5a2fe45ff891f14ed0c2e6398a3117e5083e5f58c61115217cc633409180ba05ac0f186930ce219a404886d526b60b2cabd906702de07840168085075607061f18ef70d210246048874900ba003c3ef820f03822cbc56b8bff09761bec15b92fb10a647e45e9420f80ba003c0f187df01221d24334855717e62bfc5ae8c7709761bec32d842b056e19dc3898633080107060f1848d012212ec3c2923e812301740f186930c3619a42ab800f0ec22bd45f58c5b091a02445aa8341035e15942558fef041e3db2048c05d0ec219a42ab8c5b001e2fac0f1935b078e2a3a02ec76f00ba02440f186930ce220742ac855317d62eac57a8c5b091a07045478c170cf610a4185444b86f63e8202ec6fd256e1dbc048805d06e22bfc6ec8bf280bb1bf495b876f012201742258ad70dfa4adc5958bd280bb19c402e809103c619f45c88dd915c519f6246842b0cf647e404e88548617027418545fb891a454c851936c8b8b47e4a9785c480bb024402e867d0ce217ec3b78bf28cfb017404881e30d2615ac33e881d0ab22b5c53b82b906f608ec54a467d8ad60174048844b83c61a4c40e85591701017604881e300ba0dc453483c7835e0f1a1b8c15d1769017604881e30ede591c02e8dd914a5017633e82a104760172048d06f06e2592c048409d90d6209432d844b0d3a027414f932c8c9743e43fe40918dfa4adc3b781e30d2602445f1892b0dfa4adc048876f0c962f8a048c1e303ea0244120876f03c619e4575837b0f321e9c1e281e30ce2110c6de8c528f4f10a46064799a556078a048c6fd256e1dbc0f1879901221234575859115111e66567859114dd02463b781e30cb623b457580911511192e47681e286e31bf495b876f20de078c1b88b7503ea2e821b8c6fd256e1dbc0f184bb22460dc4291913d25dd0dc623091230cf22dc45c38371234a36f45c4462f853e57920f1c76f03c61db437e92b720c231ec5f78c572166497425d913d0e1e59244638b5926aa2ec22b6c0e3088d13562b28dfe8707098413193e7015a02a4121845b009e038c6c241119f5e509a004c3831002200c3d38799013e002403f81111c310c9e16187012aea192c19390da899f37847e2856d1e35078e3b681e2869b0d340f288d2891f2bd4571934715ad111e39086e6803b11f4342801c88870ef4436882526d2425c223435f8e320a0ca25812929a2106a0f1c6710bf615ac40e8553102e31ac338874d0ebe078c317892b26fd078e2b58c6b035e2f9c96a8c37091e078c5d3835f133e06240c58845067a2bc41bd8591124e3fec7038a8b163210fc221873920f22fea1afcc6b035e4b5461b8719091e078c4188ba70c3620dc056818d0e5a21147a38e7f1e0a3d4c1bd84d506be133c5788f3d21f62fea422cba718d60e341c58739269a2fec5789143211e27aa41bcba718d606bc41b838d0716090439c932d04d22fec14f81e912be0dec57848378ad615947b54831974e268474a817f030a160cafb8ed715e21eac1bd8f4683c71c64122931903c605bc0bf81851eae09a41b681e101c6245a0f1c2450e320ddc83d83791b9e078c1e9955717f621f4719448f98d62f9c0d792d5186e1c6462e83bd1062123c5d3931905063d7c0bf818b276d123e6359371118a230c46088c710da1fac846878126d246544f585710ae6073c2f88af10a16143c288848f1f764cbc655833f16320af45174831846e18bc31a87691fae231240ec6711d65205e40b84bb0dfa4adc4188b7d02d22072418c909178a4db48aa885d1061205e25d86fd256e205c0af881d1e26455442e890910635bec617481d9226300a40bc6fd256e0914338927106ee1b841658b19102e300c4658ad2902f2c6425d87490856242458686fb247e21544298fd726de32140f18c8a8fc70ff408c47df8e2e078a139c515092508e697a88a5017a122411c94d904e51f460d5919707411f3e40693848bf715642a740558bf601522c8c2b906f604fa2c6c57b0b2216542c6849287ab0ff48284007800e0f520eec00703b9015600380548f9b001c53c400f800e003a249c0070925116e003845a8f83001c40e479f800e241a0a3c007028d124600384908f23001c50d4325800e0c923aec0072311184600386108e5b001c8be46d7800e1b5a383c00721b91b6e0038fc88d93001c78f46b1800e1ac2354c0071f6d1a7e00386c8815f001c057469b800e3da2154c0070551042e003810a8d33001cae2466f800e1a7a04bc007012d19ae0038d7e876f001c1db4639800e1c1a2d0c0070b4118860038d768c2f001c40b45fb800e2e922fcc0070fbd17be0038d648bd7001c4e54541800e15022eac0071ac1174600389308b77001c6af458b800e35722b0c0071ab114a60038d4c8a13001c6a54507800e3522280c0071a89129e00384a689c7001c6a144e1800e34ca259c0071a5500de00380368963001c692445d800e347222cc0071a350f360038d148793001c6894307800e3442138c00722dd05e60038d0e81c7001c6824089800e3402042c00719ed01f60038cf280f7001c6744065800e222a030c00719ad017e0038cd480a3001c456402d800e)) (q (ReplayFast.packedGroup 6 0x6417c81cf26d24a5c433409d83c619c40048ecd2ca60cec2ab801914420be40e781e9013a03b4630936910de209cb3c8c1681db073c10b409d976a316c0b4830a8033078c00486710676155c9a696531d9a1d3419f8019039e07a40ef9525013a04b407681bd0dc6038c05481c1053e08cc62d830b18e629b40af880d031e06a41d04233891a091c10b8c6108861f3a10bc54b041f17ec5dd41c1804a008405483cc837b078c33c867100120cec2ab96530e9a1b8c25b80e30986131405483cd053e06f4b568891111e2234409913720e248fc9b49579169d06f60e081bd0e1e2d342a58b56838319e45d68ba1162a29b446290b0837b444c462886d26d22d5c42b8c5281db078c00486710676155c00c809d025a07a4a9281df269a594c766874d01da1b8c25b80e30986131405483cd06b206f43878b230ffa3d9458f41bd8e8e06f45918b750c622f920dec0a92226230489b932302be46040c7412d848a0b940b7879081db1d340048ecd0ce20cec2ab934d0032077c0f49525013a594c5f58bf317020d64371879b01c6130c26280a9079a0e2c8c0818f035e4d0498d84d31e9d032607a80ed0cb604b4215854b019104b662d8c53169a1bdc2de920110f103b607a83bd01da314a07ac3a317e503b61de842b019331ccb758c3c813b19c4004833b0aae1cfc00c81e92a4a073cb298ecd03c61a4c3a684ab0abe017475290470abe134c819879b0dc501763498b9518320e8c246847f0a96303200cc67100120cec2ab96530e9a430416482c30e7e0d6400c824104c609a415480a903160614259805d0abe085c04e405d87d2159486f401980120d64338833d21820b1c16182b523da0b2419f80910676155c76681e30d260e3c101801900ba03244b2838281931d3418080c880bb19c4004833b0aae594c76681e30d2601745ca8485091a2dc4349964b1255017633880090676155cb298ecd03c638d402e8be317da2c945bb85a30dee241202ec47f01da017423040ed8e8e2a4452a8a890b461bdc536870f110d017659a82a10cf255e48b8826b1192066ca984019801247b486080910ce21b84b29870103c61a4c3a6801927de4424032802f00b9006600490c105860b241ac812d23da0b1c0488203071e19c439e873f067a1bac370833b0aae3b3438081e30d264104130826327ce17a422d8e4b019203b424680190d262ed44e38a99061e31da076c69307462ffc53b89c7061e2e02064ce9f1dc63fec7ce816d1f11024600481e501220d5c17c409180123b34338833b0aae01e40f2834d2ca61c040c1818d0312045413495fd04c224e4120845b04620beca16838f26021d0c37583d1076613ac1198e5a80bb160c0c7403d863e234a004c6710012153a00cc47f18321234522803d1835002602e80190012061483d40098032002402e800f048a05ac3b081e30d2619c43a690f504d20a7c9f793650452046402780ed0332063c2ab815f02de1bf404881e101921b5432984a31d6e1f7c37081bd0746196c07a41bd837a142ca8488c31182231c3f591370f024c8c9128b4d18aa2a243e58aea837b159468640f58cf242ac8049615118a17c489740c9810a4abc0e040918dfa01740b581e30d2600643a690f526ca04649f782450ce209a4114804f01da063c0af81990aae03c406487ad053e0024007876121da3dd49ee81eb259a128c015871b0daa12dc2658091037a04f407a873f14f906f66e6807e827b19e46529297111903d638d85f10e861024190813d0cb603d209ec0311bba54246f388c1212a44dc2ff852517c903d612286792a12379c46288c110da209443591370d3a5ab4292843f2bf1024625b81cf0cf213d4a84808b118a2304464833f10da21ac89b880f0a4a02449b496ad18a502469c28be280ff196c32b8be480331dbc02e816b003250340f18693103a1d7c9ad92c300fe02a4016818b20fe1bac37080090ec215949e29509118a230489b809122520274656872922ba37fa04ec131143d024602e86710e9a0a7c13e8427075a373c048407f80ba41fc37586e1281a4d6c004800f048a05ac3b081e30ce21d3487a93b704d20a7c11482ab21d609f46d984270aca542446288c1226e01fc01280910e5a32b436b83f3082e07ca048c86b03c619e402e800f0ec219c41d196ad013a11fc8598c0c80ff1d840168feb075a495c6e785f107462d140de401983c61a4c40e805d0e9a05bc0c290f522f201743a6867103c61d84007800926b61a4c40e815f030a43d400c8565030605fc3af9029229e04cc1af84e480330a7c13e8427003219e403f96310ed101fe5f18b4d2af2231443588291819006633c9509118a2304464886b226e203cb568527159e2c8c1a093848013078c349805d0ede20740048091001e09143b086710e9a006403f92cd09460ddc0b7818521ea08a413e81eb005610e203fc09100ba003c00c81e30d261dbc40e874d27ba549403c8071045212d487a818b172a378200cc1e30d261dbc02e881d0ebe002400782450ec219c4abe906704d21b840c58185031a41fc00c93ef1d6e4424a0082310e86142c5ca8e89091e2bfa00cc00f050e2e5425585651d263db2004c05d2af6057c9a582cb26b60c14048800f02d61d841ae81e30d2619c43a9874d0dfa1dbc2a786d520ce05fc0c28183096e073c87a829f27de) (q (ReplayFast.packedGroup 6 0xab4120966c806b00d404f808102d2003c5c84081810200d404e91f881031db4040409f810200d43b69323013b44f445c80a1013a47f4618842d0fce003c5e3409d801e020e28984528103002404e808301022f1432b8bc70a2613e45c8409d8106020456440838b5e29ec041865d287d020e0048fe88103003c01a403f8cce09a201ac09d097603cc2158009006a091404091f9077a215401f88251fae26743338c8e8103002461880f3013a12ec01f90b2806b03cc04e8009006a2f1c0868983130e020201fc3bd0df22154429913d10da20ec45c936909ba0b848a04035821a027437c80df0b6200fc4578035001250646024035807e22bc41c881f021a037c2d9809d03a616c401a82b90df210ac08784bb26c2291c06484d7088a035c170840f02521e1c3ca951b013e020c1b441298012292206fc03f013a219c9b480de821f0dfc8a040df81ea0dfc3ad403f813a568c0048c050cba00fa040c3bd0cbe10ac37c83810eae037c45b88b510da209441d9369089a3df406481d30102103406b91c2821b24b407940f580123012079c009013a301432e838115bd02760ae809c819312ec1de8a470282135a050d2b9161d027656b8aff021e2b8a048caff091a2b5a03fc3bd085642cc49688550d2e313a02ec4c12cd2001a017c47d114620ac2b7402594d22974012876f22a2231c3c0876d14c229942429152804b29a453380250ee229748a888c10efa44dc53293ed149a47e493f8a5f0c2e296a012ca5d14d24544460877d0ee6299c42692b9149a4f7c53140198da20c3200bc0db03ae4e3c2d440098ce2078c0048ecd0676594c2ab801903120094998802f06a201745fc8beb0cae2fcc34984ab17a62e5400b85c480bb0094004874d03c61a4c338833b0aae1cdc1a8802f01224cc41618019031a03b40c192710312594c76683a301c6091c0e08ae50136109c14f84b706a20b0c380807f138613a4b7b85f12a12230409e913700b901fe1c6856503ad0176291807e805f00940f1867100120cec2ab933100ba00640c19271021a594c3a6802f18e6083c630405d83c600240128671067600640c192710aae594c3a6805d0e6e07d425b8c532c922eb202ec02500120064086874d005f0ef437b932f0e6e073c25b9612804b19c4004833b003206340c481170aae594c766870103c60094120932d04d20a7c15582a9039e07a4178805d0cb60274050867926d200bc409928a8143073c120810d0d262e549b4844310de20f44138a47194e305a04ec1e300121c0476696530ce20cec2ab8019022e0624012818d265a0aac154824104d2073c0f482f100ba02746398c610cfa309204ec0090ce20cec00c818d004a090413481e903c63b342ab8c190e02594c08b8189265a0aac15481cf05e2017432d829f0e9a19e404e869d0e32223c4468741226e41c425b90b1247e2d3a02ec05d164e2f945fc916d179d017614f86930956195c37b802f1d360a24140875d1d621a74434888d0be641c45ff9579165100be32b8693172a017428b87190e8617c45598ca4804b19c4004833b00320634076818324e204540c481170122155c76681e30d2600bc0f482f1004a116c01683cd014219e41c793ef28021eb404d84270192168c32b8e9b148a1184b518ca08193306474d40a18012006408a86710676063401283cd1d9a00bc17881890aae078c349838f27de50045ca8e9a804b002401781e9039e19c419d8019030649c40c685572ca63b340f18693019200941c782370e0a4fbca0083d101422e0411d8a7681432a8485083611756152c5dd402581920094004802f03d219c419d8019031a03b40c19271021a155cb298ecd03c61a4c3a680a1071e1d042558b9501c62db2050c7190e2e0282064c019001200bc17781e9039e1c043a680c909861c641df402f8ce2002419d8019031a03b40c181890aae594c3a6826904c200bc123849b01e6038c748855f143d03ce0048019022a1d3433881170676063413080f305da0624766855703c61a4c076802f04d2116c12395fd0306594c1c793ef025a35b407a83d10aca04a207ac70125be03d41d9412d8abe055207ac3f7242e5bdc275889681e71b8436f86e3285903b612191e0819303b406440a1814203d462d812d18e5028607996c9014103ce0798bab234a2eea079c65b1d761d2c0de80f3025a2d520decc61189232042118a9c81e70af43a5812d18761bdc1de80f3111104b631b883d148d02865978bf917d62e045ff8a770dee0af43a485f3014103b600486710676155cb298ecd03c60e8c076809c819319c4004833b0aae594c76680c903c503b62468cc526d2152c4338b3f20e255e204ec3a30192123433c8cc518665b8c5a140198012006417c81e9039e436c0f186930ce20cec2ab96531d9a02740768bf917d62fcc37b8bd3172a19ec56d88690a1627e2076c0091d9a027400c90db056a0be40f48a2103c619c419d8557269a594c33c80ed0b461bdc0968b2517c61c3cb1790b0825b0024766809d2ca6078c9a680191442436c17c81e901da0ad40e7812d1622592c591412d8dee195c2d187470e1e18acabc88c51186231c436889f0f0216f42669695179503b65bc8b2717ca12ec42b409d83c60024b2986710676155c00c8a2105f207a404e80ed03ea314cb258bac81db078c04e86790012) (ReplayFast.packedGroup 6 0x1d3c26080d328b20f9c8ee855d0a9a43a416680012e2a109c0af83f30dde0b3c2dd80272b521c8448b8da504d604943ab9145115e42a423092630d8e2b72230c49d08a71cbc10542cf80121c845c78ae117a2498c3fd88bd10da23243b88917185a308caf982cf22860ef42da8a7f28a630a2002c0090e321dcc26094170862521c332817d03724fec00690af08d6052c0028505088b41dc3a1444382de424a190c321029a163a21fc4850bed10a6387934e88470d449a69271030605eca3d437f9e363cec1bf83991f69107e4908266883714cc1db429d8ca2191421b84352b9a17bc14e84c9077d105e37190da85c312e437b82e0881b0af40f78683221d1026310965902e614bc1e44401aaae45da1fbc5a50cfe1a021fac1ab06920e721f9d45b0aba0b341d94021804e008422b8050828f15f40a3433398d22f0c552852b185905b60b683f50666093401643f18df649f21f5c169195d0f9e24a80d2828f15e40a342cd8dd60b34083854087070e0c1f840d39b4a1dc406943cd81c20f9c77f40d38a9a1574a2c945b01a648a425791d087671c842cb43a5869a580433980b30a5203b434c43a3abf616fa1bfc33f072a3c6a111c7170bd90866111821886c31cfc76a401180221dea1afc69327dd0cae307807700e61a3c895875d07d607f401640fb81f60bb2193c495064d0b6e427924085a723148894293886e00b20eec2d305262d7c5b1877103ba2d5a169c00916c10a4e1498b62859305cc2fc429380122d8432c8293169e282459b42938592057c14980ff162d0b261498b1703ba2d5c2a686f328b62cdc5a186850e1a0df4b898c910cc22d7c8b38b26852707742838b5683bb077458b8b3705262d3c89d8c27164e2d7c122800f04d212a48724293966e077458b856b02e61bcc97289af164d07761498b270de60772149c56b176e2d3c16d89ae83bb4b9459b41798d461aac1e04135826a0a4a064c259033100f63a88447058a0ddc872803d039a05bc071406380c602261ac81171441018e044835700c6187c38182c50ee201e403881dd258628840bd83a481130b14380875101921c640448179131a0efc26186a90ea205bc16940c98d72129c354876d00c60b140648351284e0e8c96140c98592018c19580eb01910cae1628a21094e018c3358703284e0eac96142d388721ba2164c4a70acd018e16280630e7e436a031c6b9058a424c1228062845f08bc4664293808a00cc51a42918f7e075a138c24d0c860a4414c416d859a59aa0acd3c5052505567e9901107263fca0a8c24505920ddc0a89271030e0b4c16580e724de456c0c581592afa19b4138815729a20034aa494b107a2167490881551f1e4044753816d1f5109c60ac957d0cda19549f3959905925034122837705a60544054802d22b60024165926f0db249c437086eb0bf2039c0d4825f0a061d0c2f8944507660f4c3b981b50c2205747f09399118223243be880f04e22c64583909b191109c6a0a8c6510662ff212fc59b27f505661649271048a0ddc16582dd02a2097c0c586d90dc209c403a8159036a4f743a186131d6509c612282c906ee0b2c93882dd02a21b6437086eb01ce06e42cd8743065608b413882fa85bb055c26d42c982fa05460a882452cca0b2416e435b8b1a1dca16ec73f0ee6166c6ff4151848a5994164877301921d44a2e82612a4a0d84122837702fe0f34371873d127219bc0b7817302d6055c0d4815f2cca391c164879b02ba10941d7802d0996077c1f6835b26b625ac7978f8d0b822304b6f877d159e4fb45f3411991fe46e2064c2452cca0f34064849307e50326064927102f62882064c0c902a20462064c24504c2517476b8e472cca0fdc2c682dd02ba099c32a82c90a0e3dd487681b7036a065c3ae815f01921bcc3aa9147115e449457740c995e62c2c56a80c916050b76122945d1c8e59941fb858d02d606d41af82611eea16340bd82dd1fb60dfc7df43f7848a59941f9c2c90ee50f361228e472cca0d842ce899e878f1c5c00143619bfe0914a2e82610ea254941bb83610b5a501c0cc4361848a5174130952506ee599472382c9028e0d8216ecea705ba3fca195c22d0ea2117c19543ab83061ac21d2c18302de1f0435843a386c21ac208cc16b02310e0e069911103310dfe1c98e9c86d314d42ad436182e6156a1afc119032d054e0a9960a867b1994233404b80963d5a19dc3f92cbd0cd687e8bd2861b0cd44629143061a312a19ac86d10ea228463f919517f90c3e212866e861b48e41d2430b801230e217dc61b1c66186433742ef8a5a0142172c53b0e6d070605981c0819b033499b40df8e9e037a170c74b20e501763a7805c83bb00ac0ee42738ee209ca02bc75300ad0b263a890f484d7196443842698b16003a119ce811d2d03a60748d92846305bc0164217831e3c0c0cc420f990e00d463641f58cca118a0f1c41b21d90706339805f201e4ab20dec6d1066906c688885e524dd055676f85cb1d963bc477c8ed304c2410434b91af16020b840c38e7a828355d4888844721e504f6032817d04c104b61188270819b234c38d80cc821f096c2f595ce821b107c9ed40b1855209043398e4704c602c40f2804e81e7117c373838a81bf1304a31812f0a0903261de865b00fe3f2a050c34903620e7204fc7192ec50276264802c8103))))) (q (q (q (ReplayFast.packedGroup 6 0x516c0cb819301ce16240ab859d0c760c942a185452b6616ec375863f0ca207341988263044a552414e9108808b002400a835b0ee6005c01880010e9e1ccc022807329a20fcc3d2806500ce14ec92983232e45019e03985bb1012224a032c5890b762024030c38d2001011600b813d0012054c00a835b0332002400a8773006200043a7873f008a1b8c29d849301d601f41c59000808b002439f803100021d3c37587330e7a1c9c22b81f3278a05c402285ef1e1e5c8a022ca29015a01f200bc009006200543a787270e661cf4115801708ae1dcc1ad8171008a0714a9290212a7217bc284866d06aa0f0c2c485c92356013a022c009002e00541ad87270e9e1ccc01880010e7a1b8c2cb84c70a76092c02488bf071a4fa41fc80090e7e0054115877306b6005c3a786e30a761c9c3998457280e1cf401880010b2e131c125804906aa018445f8459008a1674212872b04263dd2022c0090e7e0054115877306b6005c3a786e30a761c9c3998457280e1cf4018800100920d5403084930a521064719804480c3013c3378fab092501261c58ffe802f00543938733002e0124030874f07fa501a030c0090ee616240c94049802e150c2a295b3099201a4a0381e1008b002401880010e7e3dd474e403380120d6a018c621002f00241ad80158012005c35786a7002a1dc43a787330e7e4ebc0188045000200cc399873f0ee21a9c3578031275e1d3c2298049063a17bc03084350b4d01869d7972280a30fa406f40498e9e1ccc39f86e3076614d4358404585961014a278373098e025a018d3af0e9e0c6419183b30d6214cc29a852d078211743d5401780120054024874f0e7a412c82e9583000200c400b84ed0719005e39987710e9e1c9c00b84fb00673f1c0979000802f0d543a780171e7e18ec18e898c806300243b8801500921cf4825958300020d540b880310376413a018c7270e9e1ccc22b87710e7e00c435880df09822ef46ab90ef0dba3a72018c7330e9e14d429883232001005602487710e7e1cf400a803102e6412c1ba84a9235d00c6a68926d0d4e1ee4032814d006217e42978060806310d429b853d0a7e1c74358401580921d3c39387330e7e1cf401883fd08ae113c004800129a2005403296b71f8d005600484c9004e0004a68869320ba00542a3805107123fec8018ffd1dba3a6420580dd043a39dc0228033273a16bca598f850aa20f42028c74f09d900c6024873d06d60024028800129a201243a787270e661cfc39e83891ff6400c7fe840b00f23ed406e821d00620b5437185970f6a3b74022813b235e1a4c3458e3123263e647fc85d30d9a180a018c02320063ed410e8ffb01ba3ff420594d113a21a4c33391af04c6076c34580c105ba021c00180671c4600c474c899b05f901e6004838900021cfc7fe805129a227443a786a70d5e1c1c1e08e990bd6339ca1884d31fed014603c824300a101e600480490e7a412c936814d29a20194000874f0e4e1ccc22b807907123f1a03cc6510c8209f47e340518e9e0b5437184c708b5012600486ad0d4a01e402483e3000101263b8873f011a416c35887330e4e032c3a787b50d5a1a9403c83c100a203e41c58edd00921b8c2968535014901261c5874f03960b54077810700923c540d08e5c81f31dc4046905b0e661c9c065874f0f6a1ab43528079078215dc128824f071e05d401684c70dc60dbc7e3408d81962744356874f0d4a01e41e080510ee21ccc4c681cb01fa03e4046832f07c60b541c58e5d020e040c77240fd81fa12b207cd05b13a203e425640fd80121304968800081f3072c26092d101df0b5407e8107031d032e02886b90e9e1c9c399873f0e7a0d4c03e80eb0196263406f84c1063647ec87785c71bc60982065c00900a201f407780e501d60d541a986a90ee21d3c399873f0d62032c20285a9000200243b8874f0dba085c72040cb899214d4b6d407980a21dc43a787330e7e10c421a8437095a03bc4e885ef0dc60ecc29986b080a31ccc39387710e7e104c06f856700121ccc39387730e9e10642e380790e7a0144a9290131bc6596412180010dd214cc80840518e9e1ab435286b900a21ae41304051811a098c12193e70a12061402840a5840a065405280090ee20d6a052c009040a06541ad8e5b031e032c0d28db1001202940a480f921c655d40a090f309ee130c26093eb265e0d4438185cf0ab6088435586a302d908169e281d6834b075c72d911103490436004824502a216243b981bb2cc9042638f82c3266e55d4b0b90e081b34e7caba933680b30d4402c933680d30ec4264829280b34cbc0ef83510e360b0c3808069031a557c02c8743040a55d419c405980d206341a8932f142e0d3c0ef871b0cce233c39d810d209e1a9c02c874f0bd6096a02cc00900b2156c31e86e680d30d44997834f03be079433382c3021242ac28f84ef0b9e55d438d9475067201a4110828f01b104261a88a17069e1c6c33382c30e021d0c358861d0d6a1e7ca36818728ea4cb41c640fb832a066408480fa88a71a9c357851c83f707ec7f3433b9cb640a492a8ec686630e2c1c6958d101207ec19c873d00fa078419d42cf83be28aa135c26b0d0a14542ae854d21d2057c2dd802701a60fccad484c12e2a1c8427f85030236049416784532ae10b3e2cf81a906621da2135c7710012) (ReplayFast.packedGroup 6 0x26a167c2ef17022dc4342870f01360bc41678b7c85e30bbc1458b8116e21a1404d90b111821df48fe942b16f10bbe1458b8116e21a1404d82ef16fa0bc485888c10efa50ac95c8b7885e3368c04d42ef9702237404d42ed8de60c52145cb8101360a2c46e8b7c859f1964379946e85172e045b886850e1e0c1404d868b0ec623043be92b9230e2de2028c0070e8500861f980d2802f008457a814901e62eac1be92d7116e22bc854801716aa0d44436932f142e073c0108af5069e0524379852903d20d340ef8c610cba472c2de8beb076a02cc354805f0679005e0a4852901e62eac1be802115ea0c1485a801721a608dc31a805117d503ce294802115ea03cc113c667058a110c0b5824524e21d44380934d080a4cbc0c087912b9e107a079c02115ea5764079868d044e09a45f54285835e3d32113c02115ea03cc031814928560dac63085f12e2103ce0108af526d631ac42080fb01e62faa07dc2690512456a079cc610292447c60b402185ae008400780f2804314a45d580fb04762a3c0a483810dea18a43ab88b7104a0ab431a8227039e0084af28bea84ab1bfc30988f68043199c0a491cb004231841b58e2f08f650f2113cbab01f608ec54782ad0cce08dc13140fb975627ac0a488bd11762132079cbeb0292057493f8c5b11721e04b7d8c1680bb1f6422640518cce50ac7eb8c60804305242f886130fc9005e0a48bab06fa57ac869401580b212d2003c0f30e7e1ccc3938015002e001c35880fb131a06640c982c7015a116402886c8800f005401080f3002e1d3c393873d083614b42a882f30dba085c05680a90d92001c6c284b50cce08340dd8262804303cc00b80150e4e1cfc01095a900ba1ac2010c73f002a03cc00b83510e9e1c9c399873d08360084113898d098207cc9d54227896a1d3c20d84ed071e1ed411382f30a92061413090592051089e29a8e5a841b1a9c12a41bb8c8e095482540fb8e9e0ff417684c10d6103ce0dd873f002a005c248835706b203cc2c28509281e077c9f390c122ca1512079c0150e7a06ec39f87330e4e005c1a884910e9e0f9c3da83570f9a03cc07d93c50152089c01584c7041a0bcc3eb42278f9a03cc24883e70e9e001c29d83a2813b1d3c04e80068433008c013822681f71d3c5a380fa83771cfc3938015002e0d4424883e70ee20d5c3a781bb0566442407887cd01e64acc07d41bb802a1cfc3998727002e0d44248874f07ce1ed40dd828b051257b20ddc1bb002a1cfc393801709220f9c14282190b3d0a161a880f325661d3c07d850104a903ce3a7838b060e03ca10cc73f002e12442c285088377005415587330e4e0d443a783e70f6a1cfc00b84910ee200ac01195a5000e08641408285037609540ca853b205106ee29c853f143d011626e869c802f06ec3938015002e0edc2188639062214fc29c84c9098210dc20d874f06b20d44399858f059e464c82a832b0c420e1c02242cf8b3a0d5c39f873d061d06ee00a801706b21cf48c0905b20ba12d200bc015002e0b3c1ac81bb2302077c13042cf802a005c177835906ae503c2c482cf0a890bbe3998727002a0d64015874f0046001c1a8858f0b2a14d429684fb281a0e2c78e4017802a0d643a78727002e16540dd918109f605fc13082f505de0bca00bc01506b21c9c00b85890a11005e3a781bb23020984178801705e50cce5c183f909322cc2004c0090665101e00484068233002408c436980120da2186c0090619027e004809e841f002410742178012085a294c0092e9d020e004808280030024000452780121f0a291c0092d39147e00491308a3b0024816451380123c0227fc009172513e6004961a89ef002479a44f580123c320a7c009029d13be004970689d70024ac744e580125a3226ec0092be5136e0048f92899b002490944cb801246f2261c009237d12d600487728967002463844af801227d2256c00913e512ae0048a38894f0024643449380122562247c00912a9123600489a8890b00245b3446780122c6a231c00916a511860048b4888bb0024546445380122942227c0091509106600489dc882700245c743f9801230221f4c00915c10f8e0048c788767002462c43b1801228321bac00914150dce0048b9c86df0024563435b801225fa1aac00912f50d4e0048ba886630024632432f80122c2a191c00916b50c760048afc8637002463a4319801231f217ec00914b10b760048b3a85ab00245b7429d80122eca149c009188109f60048bf084b7002460f424f80122a5a125c009185108960048a7e8427002455442058012312a0f0c00918a1076e0048bc6839b002464641cb801231320e2c00916d506960048c82832f0024616417580122a920b8c009186105b60048c8e82af00245e14153801230520a4c00918d904f60048c688277002451e412f80122ad2083c009161d040e0048ae681fb002457940f980122c22077c0090ab503ae0048bd081cf002460040df801229d2065c00917d103060048b2c814b002456a409b80122dfa04bc00917f9023600489a4810f002462f407d80122a6a03cc009184501ce0048bf680d3002458140678012311a032c009177101160638f1c8063030c7224017898e132422d845900d2142401680a90322026c2c484fa802b002439987270e9e0f5400a835b0ee6005c018873f008a)) (q (ReplayFast.packedGroup 6 0x6bc14e420986f600920fccb19023a500a0eac1cd05aa084ca8381da8137101c1bd809a83571c7c2f3419f80420752096c1b5025905de25c9062826f05dc2bb4135944a11b208fc17b07550276124824d0139043e2b28f7681f700841678bb711825d0a079c29d076614ac12740f18dfe014430984b481c7198471340439176203c45c8781115e1edc83888b510761bcc01081af1ea2542499c9153073a0e7c288850f0ece037410d86c5054e17343ed8043280502be167885f0ae6102c05787bd0de64b5c96d8f07116a125c41d883511a21e2c021d3590086069a06ac8bb1192422a057c85911761afa02bc02125ee22ec4078278807b09143a88447007a077c071402180ae008425a4029858a4acc07d84a2804302bc0148021044e008405782c500ae00a43a880d526d64be4664866709da0ab495880f081ab0084aec80af80ae00a40108245011202bc12f800d037215940a58151055a1ad483d961502fa128c01f825504b902be02b8029015e1cfc06a82ad09a9035605787310e4a1cfc01082450112003c0b5805700521d4483d816f01aa575c25183bf06d20664079872d09d207e407140f38e7e158c6ff95cf0419035601080af0e7e05ac02b802905963c3c87f8565067502be010800f00ae00a405780ef0d6102be010802900ae003c2b287510e3202bc06a82ad01e64b0c83f86d70db20c8426a40f3855a557c3a884ed03020614832836d01e200ac67383cf1d1e0e5c2f040f1810a1b8c26a40d582d609143a8907b094605bc36c86eb05a24e5c0f98dcf005a0eb40bc40af804200a402b800f0aca0914044935b269641ec93b80ef1eee0c1c8af4089856246b202bc021015e0b142218055108249c40b5824500521dc4044856b0ea2163402b80f301aa4b6438d873706a24d3499781810f360e443c8812b26c60ce4110811f20b20acc08780f10bba1c0c2b483611ce2385479782f72085047e1a88f8308450356057802100521dc42c6805700aa49c404487010ea20e049ad858f026a047c5108eed03020e5c06a411f80420b1409b81cf108249c43a8873d22ca1b8c39f811f0f360e5c7474137a4e213f48b291ec826b1d44380808926b6163c162844325660a1c14095a50f8204362b48e4480af0b1422192b324e205ac044875100ae04340bd8a2b0512105c0ef8791021d03ce1ab822f01e5047e1c08ec51e6e3a0c7bc8f7112ee087420784d30f5204d42ef88190c09035606a90651e6e3b4c1ca81371f62067c39e873f2d16395c7ea8fd11efe0a342078cab1f2903ce77683952bd102be01480210702003c0578af701e502be010800f00520e0445986c324fe22bc838915115b1015e16280570945024630c83c31c5d015e9a6817b24e100e60d5811f034500a601084b1070200a402b8ad70cc200840b990930dc21b6402b8029007218842fc852f0a0e0e04379927f116e21b457f80510be2465458291070c2619d4177931880af49cc0104029804249cc010862102e617e429784b10ea20e04849907b059613b4014887911821df493f8baf15a500e628580210c4205cc2fc852f0962141c1c09625212649c4165803900ae024498c84a90f1d0246285809115fe490c93f405782e649c456b4039804205cc84982cb24e212c4283838100521c3c43c88c10efa49fc4ba8ad0805349c455586f325ca2ab2010c05706fa0084014801725b6006c2708bbb19362e42014c6f3116607dc5d393df1746197495c9387262a22bc24e870f20e247ec589876904025c32010c37d00520dc41be8057004200a401c93df177619743799415116e22d4412883b015e006cb638b90815f4f7c3a780b32bd6154496793e3093e10441da949b12d21144b7e87372d962e7c1c180ae80734f7c5dd87710b9e2ed4a4d93e31722006c1de85d6805300843b886f30042199c3a780570e020df4014801b0cc2451c24e868b0b9e1c5c8fd860b00a210548c980071b760efc1db8a17058e13b41e0845b028a0fbcb6640298cce138405995eb0aa24b3c9f1803901da08cc24f8411293625a428480290516159c1c18d6d041202be24f84a50db6220c057804f0d3608d20ecc74f069e0c9a010c0570e02076401984b5000e008450b856109c60f841a7821e83b31d3c02b8033096a001c50b856109c616240ec838d07160b0c39b932f0e360ce429d828f04ae06520ecd21d1fc9015e18a837d0702076455c86591412015a18ac37d0702015c0418315156e57ac4238024862b020c1be83812de6015a187c17301dd063e0cc8649031d0c1e7228ff11e423dda17ac4b90e1a0fc2170c5a305c10bb61be868705da2e2c45786bd0eb10bce156868d0e4646ba178c36b0f3a557a177c81b248d0bb611d86870ec9044635c811106fd0b3e89b877d0d7d015e02b8abc851712542b3401b80362c441458b7d059e026c24a877100b1026e5c0809b22a22dc204dc09b1b460bb4460877d0eb10bb6379809a859f2dd404d88b317010a2e04d86f311ca2e0200dcb810e1e026c145849d00362de48a188c10efa0bb496b8b7d27be368a00dc09b0cba0a2c24e801b17010a2e5b882ef01360b3c55b86f505e22df41828a1905162e04342870f0e8a0bcc0a1923928de230431284b911390bce04d86f517021a1438788050ec6189c32e88c516f220bc303967f221a0daa178cb81253a) (q (ReplayFast.packedGroup 6 0xfc04283a5030a02642b2803081331d4404c87250266544c2748731086502661228085074a06141f8803f02e60a2408c822b0aca0264087411982de02141f8803f22b605f43c8816b0ea2046409d828f27b904660428173051209141d28185259a3fc404540999fe60e647e9408b8aca0552042c03f048a02240b9816b05121d4428e81f9050e072c135826907c6022c08c817d0276128c042812504aa013c1888099084904ee36c813a82fb0a2418741198e5a544a045c03f02e6022a042c26b07c609a40fc803f02e60a243a892cd09461b8c18f8085070e41a412c8118811709ac13481f9231e0a2407785651c8900fe12280890512089c2f1817b241a05f4006825f03f20a1c46a803f2c2a128c12a808a832f07e4040832b075643b204ac0951f79002690f843900120eb41b84041918a21ac420935b0082021c22e9499032d0106165909302be0102207c173071906062b3902881b74f140c080da861f0c3c358440b855a4c02203c173044e41ec2048326880b05cc4d743af892a00520c7c0b3031d0bce3a783d9059e0bcc1db4377848a218c1bb4295942e05d2118c1ed056107f63a887170e02115c16283bf0d1e44acaf083af03fa08c20acc29502b24cb21d3c3a72a5211121ffc0fd0682118a004d697001104de09b8008841b083400441bb83760022088c1110011095612a800885e30bc400443f389e60022179c2f3001107d60fa8008811302240044197832e002202cc05900110dae1b58008828f1a4c0a3406380c60022019c693006505e60bc8008867b0cf40044297852e002201fc03f0011027e349809e87e3566400443e78d2614a2040c08100110f8e3c78008809b013400443e1a2d600221ecc44100110f0e349852681571a4c0554233846600221d5c823001105160a2800881d31a4c07443a5acca00221d1d06d00110e5e8258008870f339c00443818dd200221bece0300110de69ef800886e33aac004436d8e120022035c06b00110da6306800886c319ac004434b8b9e002219dd55f00110cbea15800886575a6c00443278aee0022190c5d500110c562ba8008860f269c00442f7a2160022177d5eb00110b9634984da85a3146c00442cf89da0022166d1e900110ace2e38008856347ec00442afa3360022156c60700110a3e3098008851b1a4c25a428b8c160022144c77100110a1e35a800885031acc004427b8d5e002213cc6ab001109ae353800884bb1a94004424d8d46002211ac68d001108be3458008844f199c00442218cca002210fc6630011086e30f800884231874004420b8d260aca0fcc2ad001107ce35c800883970abc00441c5893e00220cdc6bb001104ce3988132832f49cc11340298052003a0bac555074905b61bd8fb280ff196c03f40d981b2087a0abc02109e904f6166810a82771bac0f94121a1c6082a026c6e5009903764f183b2815f086c3c4821b0fba1fcc1a5823b054d0026117800880ab1bcc010875911721e040d785710a2215cc45d880f073e0e7410d80dd015d002602a8157001245a4460877d0275015609e805502ae00244598c3680ab05b40ab813d02422e6c3868055004a00243798767004223043be927f0eae2df431392cf219a2e3423d973c8243048401080088243055c300800880ab01540ab82ed0011015609e80550242141c5cd412182ae0f64460877d001249fc02a826d0242141c9678469171905b6283805482130d44084415782ba015209ec05502ba0024010805511662dec13593708277002401092d68243141c5be405580aa2ec4004878d18f501560049383001212c462b802125ae22bc8aa91f91839002625a816d039604f40cb9151118244dc6f58121039604f402a8157032e10b40b69151118244dc073832f1192203c46187eb118a20bc342800904da12ac09d815f06f20714387834123b24d3c0d0819b08ee11e41d083ff042203740fc40e78e32117c2e884b727f101560b681cb027a05a499f880b032d00260e5800902da05d499c88c1226e072c09e90b300aa039a100c37b24c9072e0e581210aba12d20e5c1210396034c25a41cb824205b40cb86850982072c2a4843104d60f8c28f937e839705cc0af8121092a0cbc0b681970d0a055c15c80011cd50486100815f0396065c0b681211ec604f2090c12102e60802090c197039608040af8121038a08840ba8235027a3a5425f958d16ca1c44428816c846b08840ba8157032e08bc1f1874f039608040af8121038a05b4386868513260cbcadf82e50b7508be2b584b48443065c11a816c840305b40cb8121038a072c117823502ea08840f6820119862d92110c22f02ae1a140e5870d0ec6230411081cb0d0a1c343b188c1226e08bc0ab88c31086423411a8175049a0974553813d0e9e04840e282c30e361cdc1a884b721320ce212ec121038a072c31a89eb065e0b0c25c84e702361852126c121038a072c1e983df20ae2d9211ac1570d0a072c38687631182423409081c504da53e405e838d065e445c13d422f824255ec0e24221a1760cba090c16d060a08840ab812111c108860e58221060a590c97c813d02be12e438a8851032d08860e5832f034b4d7c3f588e082432c640e581970fd60c5c0f6884302421c5425c8ca305c2139c5b281a507a65cea008c40300210866a4d907d21dd00ae0158218843b) (ReplayFast.packedGroup 6 0x26b44d880210e3256bc5f580ab17e606bc96b88b90f022f4c01f85710cba142c01c403f835e008496b88bb101e0e7c1ce88b90f0222bc85480470ae20264458403981e22fe2013c013033e2fca009c0130512004c01382450112101c113875100720b3c9ad81f9265a023c9f3803f25f241fc06180f7052e0acc8764039804e004c018907a802707dc009402780361e34009c027011a004c01f9270802700e4046801301821c3c00d837900e61d9c461804501be024417081428123090411381f904c6079495880890e5a0244103838b06550246380836905620a2c36480c6808b004c060870f0ece230484688c30fd623143ea803923d61dfc2068044811b004c06080a5004e09f4046801b035e05b2046c039014a004c06084071196032a022c1ed024100e6013828c8027009c146802700720294182827d091a02340d780450036026c2c893bd2e0a3d9c06f8807059a02841ce8097068e450c33f870b1182231c4c9908d0f7605840b289eb047a0bd436584bd0ef2004c3ed87b3054e048c06781a6808b0b2c2038377019500e601382c3075e032c1bb964b0035009e07380c100720a2402280a50256032c0118581004e1c0a022c09102861c3401c801b0512010633c87632176230201cc28901ce030405b8039014a039c06080b70122050ca8488c310862324407870d0a0e12e43e8935b01be032c462886b105e1f5433c808d00822104022823901d502de15080b68073039c0608039016f4d6c06f40398122050ca8488c9101e00e41cf81ad0cf216641a483470ad61234046826d0266025428380ca812b54244609137118a21ac38684bf28fa21443139481217a4ca201cc2d701ce030404881432a12231c3dd88c1226e231443587d50cf21c342b5848d011a02549ad80cb01be04cc25f82a1007251f442886350c4e09d413b94812652085405b90bc8123043c04880a50156032c09d8769118244dc846943b00360464099c15f20f5046605581190195043e04880a50156032c09d80e701821da4460908d28764d6c00d409181ce0304048935b015604ac065409181ce0304144810f003602ac06580912475043e087803c81cf04ec09981430156032c18280e7216104ce182813b2162230c3f5935f014a03ac09a80cb0a0e0a2400d8091057a26140994135814610b409a801a82771a140754135860a230c46087eb226e4d7ca3e970f0149039e0738143097e230c3f580c10e1e03ac428828902be04cc9af80a48267230484688c510d6230c060870f24e2006c15e809105c242d4a878073046e50d2073c8c1226e230c3f588c5105e030438787190a2a039c052934f01d610b409983d308f206846f5413381821c3c46187eb269e046c28284b71e91039e46080eb097644dc29080c10e1e10b442880e7029d0486158809681230d74010809b024204cc06081350cda07a4afb90fb0122025c13780df2cea0aa408bc11706b20be209ac0c12af22314435886d0e1e0d7426e80731e4a520451d829f01be073c120826104c60e2c9e294a28267008409080c12af22304461870f057a0d7404d85f1260201cc2d186f705c24a0c0a180cb026302ac146412186ba026c3808021265e0d440e781e909ba01cc0908a3b0fea219a095c01b02d24cfc40580ea824317c42f9809f0212025a08ccdeb01d5043e0b78251131d03a638b805081cb05e43a140e184a60e5a069c4210f4503265978b691696228c59e40c78e860f1c7dd40c58c9e091c121856c815f096417c40438042010c96b40ab8aba008a04ac5070001009e0ae80270cf2008c2f8855d012a196c47480ab09721c343b188c5118221b443591951246329403c829f0786141c20986cb2cea0fa2055c5f107f2248c448888d102641c48ca966700ce18242664095804615740a185f10cf21c343b188c311821df4462886b09721d1c0a3874f175e03ac45580970c1213740398ca50b461bdc14f889f056a001c376853b29021f4c06f850721b20e2a013c5890047008c2dd80270a9a06d428380ab24de51b40ec90e3012a5164874857f0a2a05ec00082831d3902ae2dd85070156000400383908157141c2dd900107160e3438d800703f501c6aa2815b09b1008e0118da50046034c09285bb004e153409e95a92e2a13043a782730dda2464090829a804701c42dd8023015e031c50f840f205101c62dd80230a9a02bc06280c300e203942cf82890e7603240558e5a819302bc2dd854d018a008c06180e50b3e001c39281fb22f205cc1c5837e818b02bc2a68e44815f02bc0628507071903162dd8249004e04c405783850a9a574caba859f06524e7c06c81990002031407481f2818b3f047a683991fb902beaba854d0b76008c013812b0262574c037814d0b3e030c05788090192571a057d02b0fa50266288850f090e02ba023c659008d025609e817f0215024e240877a810b07e4b484077812a3ef4049838080a70fb494a400d9e3a396c146800d050e093413c80e11b620314138965c801b03840dc8077051a178c006808504be014c070800d04be13641e686d30132088490f81350b56066a04cc0ef2049014e26c83cd2c2a51d43699377074e08d499a902500a611540774053846a5974049805304f60f02042c0e104be1674911800d051a0a0436982cf018900fe1468031851209140b781730112)))) (q (q (ReplayFast.packedGroup 6 0x14c5cc972d0ef61f240f881bf05760fdc1b18352814321acb55848b10da19e43a386f9140a16dc2da81d1087a0ee486480a106e65bac1a940a1a476498c11f84af02c2431204fc36f247603f204cc5f101661fdc2aa81cf08ca0ed42e185b90119025e1f3803d012a0a7c12086550cb6195c00987f70aaa026404680970b860bea04cc22d259e43349f185c301a5025e1f3803d012a0a7c12087f7016602342b486ff0b8611942358e372446268418140958be219e43b488c9101e230484688c510d63294311839f0c52196c23d81a9035e004c967807f0aaa15a439d859e80ff0c744f5829c80fb01ec00c871b007a0f9c03f82a12a12446403e407f88a600944df844e80fb0f9c1c685f1194a188c32a865b0cae11ec00992cf051a02349d686ff0c32186c3268645134215a4337829080f700642f8803d07ce19e43b488c50faa21ac03d801f0542520431492f502ad01ee01e80190be20a341f3867900021da4462886b00f6004c491815680f717c405985552a8657942b48229053e0aac311807b08f61194096859e80330f9c01e8019000201fc081807d01f901fe01e801907ce00041bd837306a601f633c8769118244dcb6c8156803f08242294019807a0f9c33c874700fa007c13682a1071a025c3ea961f2a12230c46088c910864234407889507ea5b841cd8373035e0cfc1a3870d053a01fc37786ff037a006487680652aea12e42d182df113e15ec16c8f8a80ff06bc14e81ad06aa0f9c47b850b0b02008c25c807f06a6284404a40978ff6231444a912106e5007e1f3803d00fa025c266801f05a5025e18293e909de26fc012401f87ce00f403e84cd2226230400f8053899a127485d8204803f0f9c01e807d099a444c464880f07ea231c3dd88c1211a21d44178825060a19e45cc801f06e6106491d899313d608f411f830b02be058436584b7097a4b2c3ba877700261e4c3d087af0246014c4af81a7054a0a8c2c380bf0ef60eec2244053833a044c1fc401f87ce00f403e84cd003e014a03fc81100fd0236043923b00c901fe419835280a70f9c2669113118244dc02083532db2104a00fd1131186210c460886b0e3601fc967847b003e42ec03284130dfe014c028407f905e004c02090bf082501f638d867906de040c91d9121078a03f446188c111921f5443a8843211a203c9ca845327d203e403e80692c0e0fa203ec0f902061bfc02883e900a7142c278403d80a600f403e803d00a60d3c161870107ce19e43b488c510d60d4492f809f0be201fc308828d036e0a541bf84dd197901fe01e805307ce19e43b493eb03da1c041a8809f0be25cb499781cf0586497c50b8391118a21b41a687a309fe00cc0e0403d80a60b0c38083e70cf200f41c6808d092a1da4462886b06a2285c92f809f0be2025c00984dd1246329403c807f02a5025e24a95bf04820d3c339817522b202c402f85651c2e1eaa046c3e70cf21da4462886d01b2014c01e838d04820b0c38d8351265e042492f83391386073c0f69159061a13fc2f985d900ce0f7c03c403d858649c4939935b08864d34ade803d030605ec06c810c80fb38e49a6405387ce5424461809700fa17cc04680130132014c242883305c20cc4098820480a70f9c052808d01420e2c14680970be25424462882f0e0200cc38b80b7013e0d5c06180c70b3a19bc2c48f2300a60d7a063c1950326444406d40c386ae004c74680c328a2080c11140c387a61fb4060c83302a502de050838b0ad24092052c0970be21c0414680230b0203a2050c08d0026025c03e85f30be20f9c93980a081330a340468013012e01f42f985f126020f9ca8488c50132141c050c0a110660cc2050d2b3071e07f4938409990d621b427b841326d21c5c414971b0fdd02361f39509118244dc014808d013212ec9078412813737ac2094099811a0f9ca8488c1226e026440582dc813302341f3950911820af447c408d811a0f9c014809700fa17cc32b85a30be2542446187eb118a1c04231835306621c3c170830b013e0cfc0a9913308de07b4b47845c811b19cc05980ed011901f604b85f126020f9ca8488c103ba01f40098673016600a40768065057a23e4043808da59e15442848585051901f61f380970be24c040ee870f2a12230c3f588c510d61c04419808724e60e2c03282bd013201f404d829f02b207b418b8313011a019a04dc82900f10266150823b0fe201e204bc3e72a1223144358097053e0a8404c809b09c259d400989230449026e03e95e50026248c03c409987ce5424462886d10d6025c04c82a1053e230484686572d5611ec04d8013259e00a48ac95e5046e009422e81690209026e1f39509118a21b48ca4099853e0b94af29675002646540ee409787ce19e465286230c52196c32b847b00261384967802900ca07740438169214d023e07e8deb07d1023619f809e80e719cc0c74047976a067c5cf4045ab5e2ed201cc4bb0c9500be316863505720deca10402783c2009c0b8850b00721c943988013005e25cc0e68307094d009e0f08171002611f401c850d12e6009c01784a7039a0ab437f80e88073006c2b5828c804f004c16d81488037057418c4013802603d4013801b0072141c01c802700360a3420340398072004c0ae403980262fcc5f5828d00a9009e009815d0072009c0a140398026) (ReplayFast.packedGroup 6 0x310c37a935f0fd21f849d981cf006607e4120808107164f1414c403d80a6010441f803d09322afa01ec00b007a0042029c04100c20c641498323034a0c72020c0610016004400f901500820c641498323053a014c43c40418016004400f901500c21bcc03a8041176a273462140418042002c008801f202a1344ac4865d008101d6010800b0022007c80a8061162a2d745a0916901fe23040af877d06424504009406f8ace0604929800c80c30184037405987161d3c005823501220162037c06f0016004400f8235006602445da8b15107e2afa037c00b00220184203829c80c3002c00884c10e9e007c11a835d07160bcc02cc3d9055e4f140cb405391860b8419784b2808b08d40424031806219fc3858b8a806f0c540094031987e21fc57c401f80a60114018801f001600dc02c8407093901661768c76806f014c0188021003e01640308bb5047600dc63986f10cba01bcaca8b5c80df002c0148c730cba55fc57f4037801608bc205803715fe004c37a82b90cc2567a030c00b045e00ca02cc00b00b208bc0108227006601845d6840b055a00dc55f883f162a10040d54061a3fa22bc8389151170d016611780210b26198400993e3006e526c1a54053808a00c400f800b15322a4c029802500b2293c2058a91192e0ebc52b405983662a62029c00b008a2a4c1178033003d011600f800b008a014c203802480a701140188a99270e2a44385867f00160f941bc8a4e808b007c0058407003e00c40228053282e004c33085a500421bcc8a09147115e2ed43448c2080a700c400f8021071a49840298e61017a30841768b8680a714c480040458062008400f856705920182020c379175900c600f8031053a00f60058406806710241f140318632093c343801f001608ec0188323057a452c3ff8023118a230c18d87d50fd60ac40f683ca806308ec1ae8319001600a427c807f063a1fec408803b05261c2c18d834b05620fbc0ff825b08b2505c18c80132aae0accb8584b28053125402c402383de0af4343823b22861ffc46288c30faa1fac1e5401f8016004200cc37900b20772008c0190012004418c804518b5004600f86f3002222cc5d084d100b22d3200fc3b305260a7401180a307d60c6c19181090639006600c801f0766002414e80230636096c40580f30f060b341914023853a05a425d870b10a2096a00fc01f0012004600888b303662e8200fc6f3001222cc5d084d1169a03740629147069e0d340448c5506d2013a00cc31918b656bc0048bb4802313e4575923b157d00260058289001615940188011001e0b1400586e10db200a41228089044e1d4483d81f9064e0cec1f88151243e02a450f800914d5003e005800e8023002c165800f8062424a005c00b004209fc1f3400b801e002c00992cf051a1614011400b801e00f4008800100160f9c1c595091192203c460908d11861fac462886b105e196c00c801f025e123c249846105ba119c1fa88290fda4efc93182a307b608f40b080ba803f007c08183e906de079c4148113062e114c14f9090803f4d7c39a8372803304c40074011801e141c146400f87ce002ca8488c30fd62314435882f007a19e400784df0032118c07e84af095a054c38791d9269e1cd408e83530052004c0f384811052248c3f682a30021006600c83e700165424464880f1182423489b88c30fd6231401e838b006650ec20984670e1e47641a0934f03da01040098951003d0106435882f03ce20a40899089004900cea8488c1226e0dbc0b4808e801f0f9c00595091182423446187eb007a00cc007804100a604bc051836e80a74d7ca1d84668083040ca1d8372801f0f9c01e800b2a12230c3f5800f0067118c275842901f9006600583e7001f00a441980128017003c020805306a600f407e837b07ce0064a8488c9101e231441788c1211a498c4f5863502a60a34037839f054a0e741a3833f0a2a15ac0b0823d0c520fd425684af118e1eec43584df060a19e4019807b002602cc03a96ab08e64614201800b25c2384203dc5150ad61c8426f830508fe248c3f685f1230a0f4ca6c84d925c2406c2828fa5024e0494702406f833a01bc089801280a704c400c404187ce19e43b488c1226e003c01e80412476202c0ab4041807a003c1f386790ed2230425d8053002601042aa856b0166232440788c70f7644dc462882f0032137c182835b06aa0dbc209809b0df610b40b181670a2a01bc00f833f06920d1c03a8b5108e611dc01283d30172415c24e83dd1e7a0f5ca2b4075802611ec244848308ca21ec84a88490432069c2388e0c80df14540af8555016619cc39083e70cf206a40ce819108ee11e4879847b07a64eb473c9685128210bc3f183fd005a17bc1ea807500de226c0fd820b038d01061f3800f0082373421f81690825007e1ce82c1074218bc00f405390660f9a020c03d07ce13e491d829c801f00f41f3800f002620cc01e800f00260b2cb2c935b08ba079c0a94019807a0f9c00c82cb26b6596400790930026057c02081e701810106227810108b9006614683e7007a006403d809505460a9414f807d0be219e43b488c9101e231443588c10e36025cb55847b00a64b3c009892307d2104c1fc870d0081014e43585f12d5611ec120826d211a21d443683050132004c245809f07ea0284046873905c6)) (q (ReplayFast.packedGroup 6 0x17c439d828f001e163c0a580390aa200da01cc00b05023d2c008400f80160844145828f0e760a042f884c112ae003c91080370aa207d201bc0030022004c7ae8334806b002c0018b3d15022e444f7959715c60de4612402d8042198421d85db228211f445b88af105e41c47f080c918161f145c8402b8006104c3e383528053002c06280888037002c14382810be2006c001802b00525b540e7811706da02b41b040298016006c0018017051e00a2015c00b0036000c00b828f006a00a600495af1775006e005801b05120044391873d051e1cec14382810722285c01480b322b258a4b5e82ef00be0cf4327896d293603341c784cf24de05fc184800c8053002c14480ef0115006e00585f1050e0a3c14582790036002407d802901f2127401780388053002c1448011051617c4143828f0e4609e400d800901f61cf410d9143118a231c43a87bb114207b4014802b00160cac02280b5035e0e2c0d3811b03f607ac9e28080805700448a188c70f76002407d80251102119c1c681af066e046c0d380bd082500a60059143118a1c2c33f828f04360a1c014820108a601a450a80130166070a014c00b0be20a240089143118a21d445081ed118e1eec02280b5035e5c2200dc0090052021c19880fd06a61c2c37c837b057200ecb1a950f08ba204c12085b7039e006c1324029805600a48a193870c5223045769157174500ae57781b3093900a6385867f004251bc9c393888037021c19880fd0e160024059835300260dec15c8dc0801f526c4b489568007002c00d802d039a00a400782d500d60de40e78003020e1bec01381db0056112c109829f07160f82013c00b004d00b6005800f003608bc156918705120bc4159402b820e006c16a834103b6020c89a4029848a09041098029020e002c0ed800f00360b5437d806b039e0d04053402980160de4007c00b001e009e2038008801f002c00d800f020e076c041828900220b541a08027232227aa013c00b001e041c0ed801b01060a24008820f004e078411d80590425009e005874b00360b5415b84a70b461c5425c850d215a558401b8212801f002c00d800f02ba004401482ef0122009a014c00b02ba129c37b801b05aa003c0ed82bd0e96084c1c48029005600f414f8dd3005a0ac40e681d503de17f41ca8f9f03123c9a01ec00b0426089c25385a300360b5413082672866193c15881cd098607bc1738f9907264f4c7cb84b705d61b8a016c00b094e006c007815d071200a401581db042608ec16b82d502520a7c1358dd3050e1474af081cd03aa07bc566834506863a2c7ce8dfd0bea035c40a402b816602a400983bd005600b4077818b000e02bc1bf402d801602cc1138dab202e1e6c1889445283e570420b820d0376585417582628057002c08a818d030e00b47ff8dab202e41941d4820c8053002c008822703be0b1c076802b07224ac4500818d0e7e1474432400f858a003a00dc0290036057401380108037002c1138029003602ac24a805b042607e401e932c80b705c400d80ab002200a4009847d0e424854416882f10422184b3c84a70ade002c285828f0dfe014201ec00b05ee00f2014c00b00360c540058289002206bc00d840503b6084c0148495282e041c0af899102e101062b394788053002c0f0821300360a2420281db0e9615440148107057253e43fc805b039a01042b385088053002c14480290037006c00481da8037052425d835d0036041c04182b90d6d006e0058149051212ec00d801300160d740088149035e05a429288590f7a068c08d941d05de0e3200dc00b0292006c0f0842b26da21544368825018a089c1bc923d094d006e00d81490a1a06bc927817080df40a434f81d680c3008c3bf82310661014e748817b023e0e2c855806e809b15ac2b19024808307fc1584033801607e412091590066090400581f905ae0e9401ec00b03f208d401e8241278a595c157832d063e002c11381f9046a090413190ed0756078ca5a403d80160e2c1f94033801608d40198008806302f44d7855124c2398200fc3b5077a4f8c0094019a83e0f3c1e8949b2406255a008c00b003e08d4008874f007a1c6c166801906320c6c02084b3043e1bfc147813700a2450c460908d006201fc11b82d11b7100c63a782350dce131c04e80308083002c01e80110052006418e801f001600f4008963b053a0ae437c84f906320b3418d870b0cfe0dd41d8914313261b3ca2a88c51182057c0b2816110ce201c417908d06420fd41b1801304b608f49b484bd232a074c3ba85f50125006600c865d003e002c00880210e9e0c541678013084e45046bd83bd116e17c441292f306d5006601e800b00220064260801f059a1d3c18a82cf002610dc21a86610b421bcc37f8c73228e31ba00cc01900822bfc00f800b007a0044b1d8bb505721bd462182cd18ee1c44010817680830064010803d0e36002c008874f003e08d437384b70992131c04e86f3009a004c8a088b5107600c463984751af500c63a7821f0c720f0200cc021007a0c14005805311821df48fe80190016007c008805311821df4020803d059a58ec0188abe80a7002c00f803d059a45a4b1e40418dea00843ab8661006d00f6005801100c20104029803d16ba2d04557887f080e2c5201ec05300420104030800b0022007c11a803d15fe) (q (ReplayFast.packedGroup 6 0xe2c000870100121c640018011002617c4126828100361cec145874f09820edc0728237000a1dac0a081b105f2012c12b8073042d0016004871900021c042cb82b50006001424e80212e2e0352003c00f0716000400487190e7e001c1ab85651b620c0428184c50019004e007838b000a000438080090e321d0c50b850b21fe00340098021001e0122009c0110aa2004c010801d0352038a006c00f07161594812800d2dde05fc814400f80021c04004849506a2006c00a88f6800b002c00080090e32003c2608495076e0e2c00b8221282e1544b3b800501660e0caf640178016004c00880030012003c0008719092a0e2c3808597058e001c04884e50ed2231c3c0811126fe5bec0a2851305ba089415880230495003e00080090036003c38180158a32145c014834d009d003e0058003000200ac0079151118244dc00491f908c60244030845c801f002c001815305ba460c37b837900f10006012800f002a000400b8003002a003c0009705100e0024265813f003200b40088003001206bc00f402d899604fc02c8452803f05b402c82fc803300441ff91e2800300041bd80fc802f002c00a800f0022000c00b801b01fa164422e82cd066219fc1fd836a802f00440d7800b0012004400180152e0a201c1e2882510da1c6400b80f10032057c0b294170026007c1f480791ece00bc2c883bd232a197c02e401f80260044001970510ba427a00cc3c510da0c1400c91511182231c84687bb06ca498c1b381a3073a1b0415f80690c5204e400f8f430b790066005909d07d2089415c82cd1cd619fc12540178022000cb828f58802b003c008800306a60874000841322a2231c3c089630016000c8a888c70f762314412800909820874008871901e20194b3c8013282e15440af80050346046c4ab949b074601b42f0400f800622cc29080030ffa44f4007923b02d20dec047400f8a4200aa004c0170012004c0018021228222bc8389169002e000c4598017001e00240098021228222bc838800300164ce48a188791506005461a40178012004c0078003002e2424185400980160bbc0044015859a2cfa004c00b001e158c0048221071a36c400a825d00ee071403785e31a8200340bf9024802b002c007801b002a0e5c8ac40158016003c2b18009071a36c4110801104d6126c03788d5009a05fc00640098012003e00789af0026005400bc003136e004200ac00b001e005438d800700320acc2b380168033000c012801907f1009600880430005005e3a7810b064a55041e78017122d003e007801102e600042b3901102fe0a1200cc0111972454446288c1104a1df4b3c927f00cd005600a8018803b3ffc80085311f8d00661c5800f0002159c800401582e659642b383c8801f002c003874f002a1cdc00782c5202a4b6427e86ed00c60382007c00b0e9e005439b8701001e1c5c15883b7077e00940e482cf0405003e3a780150e6e003c00c80130e02000c3a38b45005a1bdc32f83bd0062073c01983bf056a00d4028850b003a558425c8332806b002c001800f0032004c3a780150e6e2d1437b865f077a00c40e78007050e48d2019c007285900c62ef85bd2402148a00ac00b002a003c00c84c70026001c018852d0c4201c41a58033005b0044001802d0a1a019c2508c06806700c42968621002a003c00c879b00260ef434a4031802a003c00c879b00260b24018803500660ef480c4035898e001c0384033801607740088003069600b4286806709322e5a016c00303ba1c3c008801d005a01e200ec01d002100c6164801507150096005821b27fa034200cc00b000e1d3c2a8843100621cdc2638233004a00644694031808212c400386eb098e009401a8053135d00964a195e709b1005e005828f0566131cb0484d8801f002c1bc4003801e009400a80030022067c007871b004a005c0188ae9189200ccb2d8b9e8067002c001802100224b5c45790a929f22a1c18a801f0026175c60540318016001c3a780030042004496b88af215222d441d86f305660a3c37f8255076a142cb7e84d715d212dc2198b9f29f22a1c11a8315048236e200bc0030042005c78380250022067c60540258016000c008802500aa005a012c0030042004496b88b90f0222bc854800f092a00940138ac90062294cb168ae302be5beca0b80128063002c008831500265bec5714025806600dc01380030042004496b88b90f0200941c68b912df600c400940378006008400892d7116a0ba445790a913de0ae41b180330c52240401f8a80801f002c008800f00060084379819f1696015402b801715d249cc1c58047083a0fcc543403580161d3c003855108620bfc1d1801986fa095a007c027001e005c00c803500264b6c00140358016000c01b8b3d17223094acb8034806f000c0108f068033002c001800f002e1c6401082b30dfe0ed400c80131e0e002c0018021167a2e44379841d006b0bbc54040198016000c3a28011087619848a08307116e22d44128d75167a2e4461586f309764b9a007c0270016000c010800f0dfe1304003838b006a00dc2a8818b0026006408890a0806f000c0108ffe806b0e2c00881af00b23d5400881af000600842a880351eba004a007c011035e001c0018021001e5bdc28580370c42012201bc011035e000c010855101c6004a007c00b0e9e) (ReplayFast.packedGroup 0 0xb0512009c0058007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35919 : (runProg 6 (evenMask 217) (s35919,get4 s35919 0) p35919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h94 h96 h103 h106 h124 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3601,(R (R (R Z7738 u31 31) u47 47) u94 94),(R u1 Z4 1)⟩,⟨Z961,Z4650,Z961,Z961⟩,⟨(R u4 Z1827 4),Z5703,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2690 u60 60),(R Z6819 u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3803,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R (R Z5267 u103 103) u127 127),Z1160,Z1160⟩,⟨Z2034,(R Z5856 u127 127),Z2034,Z2034⟩,⟨(R u53 Z2818 53),Z7077,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4251 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5404,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2237,Z6202,Z2237,Z2237⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7296,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4416,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1513 32),(R Z5531 u127 127),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u128 Z2486 128),(R Z6494 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3337,Z7514,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R (R Z7787 u31 31) u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4686,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R (R Z5737 u103 103) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,Z6906,Z2715,Z2715⟩⟩,⟨⟨(R Z250 u14 14),Z3839,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1191 32),Z5305,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2070,(R Z5994 u31 31),Z2070,Z2070⟩,⟨(R Z2885 u64 64),(R (R Z7142 u31 31) u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4292,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1373,Z5445,Z1373,Z1373⟩,⟨Z2295,Z6274,Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R (R Z7392 u46 46) u47 47),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4498,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5559,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2507,(R Z6562 u94 94),Z2507,Z2507⟩,⟨Z3384,(R Z7608 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7824 u47 47),Z88⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4718 u127 127),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1937,Z5800,Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z6937 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3882,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1254 57),Z5334,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),(R Z6065 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z7196,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4326 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),Z5474,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2342,Z6350,Z2342,Z2342⟩,⟨(R u124 Z3098 124),(R Z7440 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4536 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,(R Z5580 u127 127),Z1739,Z1739⟩,⟨Z2601,Z6630,Z2601,Z2601⟩,⟨Z3489,(R (R Z7649 u47 47) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3761,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5228,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1968,(R Z5827 u127 127),Z1968,Z1968⟩,⟨(R u53 Z2761 53),(R (R Z7005 u31 31) u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4198,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R Z5371 u103 103),Z1305,Z1305⟩,⟨Z2198,(R Z6130 u94 94),Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R (R Z7254 u47 47) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4373,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1455,Z5497,Z1455,Z1455⟩,⟨(R (R Z2449 u79 79) u103 103),Z6418,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3209 u94 94),Z7466,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u86 Z897 86),(R Z4620 u127 127),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1787,(R Z5679 u127 127),Z1787,Z1787⟩,⟨Z2648,Z6724,Z2648,Z2648⟩,⟨Z3564,(R Z7699 u31 31),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R (R Z7750 u46 46) u94 94),(R u1 Z12 1)⟩,⟨Z968,Z4660,Z968,Z968⟩,⟨(R u4 Z1834 4),(R Z5723 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2694 124),(R (R Z6844 u46 46) u94 94),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3809,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,Z5285,Z1164,Z1164⟩,⟨Z2040,Z5864,Z2040,Z2040⟩,⟨(R u53 Z2822 53),Z7089,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4257,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1344,Z5410,Z1344,Z1344⟩,⟨Z2241,(R Z6218 u46 46),Z2241,Z2241⟩,⟨Z2999,Z7301,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z691 78),(R Z4420 u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5536 u103 103),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u128 Z2490 128),Z6514,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3352,(R Z7533 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R (R Z7794 u31 31) u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4693,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5745 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6911,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3861,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1209 86),(R Z5312 u127 127),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨Z2895,Z7176,Z2895,Z2895⟩⟩,⟨⟨(R Z540 u79 79),Z4300,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1379,Z5449,Z1379,Z1379⟩,⟨(R Z2320 u46 46),Z6298,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3086 124),Z7415,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z758,Z4507,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6582 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,(R (R Z7627 u46 46) u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,Z7835,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4731 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,(R Z5806 u127 127),Z1947,Z1947⟩,⟨(R u117 Z2747 117),Z6941,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5339 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6078,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),Z7200,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4344,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1406 32),Z5479,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2347,(R Z6366 u31 31),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7447 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4548 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R Z5654 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2608,Z6654,Z2608,Z2608⟩,⟨Z3498,(R (R Z7657 u31 31) u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3776,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5234 u127 127),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1974,Z5833,Z1974,Z1974⟩,⟨(R u117 Z2784 117),(R Z7019 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4210 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R Z5389 u127 127),Z1313,Z1313⟩,⟨Z2219,Z6146,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z7268 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4385,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1472,(R Z5502 u127 127),Z1472,Z1472⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6434 u46 46),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7472,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u86 Z908 86),Z4628,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1793,Z5685,Z1793,Z1793⟩,⟨Z2661,Z6740,Z2661,Z2661⟩,⟨Z3574,(R Z7708 u46 46),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R (R (R Z7763 u46 46) u47 47) u94 94),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z4670 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5727 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2701 124),Z6869,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1174,Z5292,Z1174,Z1174⟩,⟨Z2046,Z5954,Z2046,Z2046⟩,⟨(R (R Z2857 u103 103) u127 127),Z7120,(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4272 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1361,Z5419,Z1361,Z1361⟩,⟨(R u42 Z2255 42),Z6238,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3013 57),(R Z7340 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4480,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5541 u103 103) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u128 Z2494 128),Z6526,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3359,(R Z7568 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,(R Z7804 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z4702,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R (R Z5752 u103 103) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6921,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u86 Z270 86),Z3874,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1224 86),Z5321,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2080 u103 103),Z6030,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2901,Z7182,Z2901,Z2901⟩⟩,⟨⟨(R Z545 u79 79),(R Z4309 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1387,(R Z5455 u103 103),Z1387,Z1387⟩,⟨Z2325,(R Z6314 u31 31),Z2325,Z2325⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7424 u94 94),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4511 u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1703 65),Z5568,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,(R (R Z6592 u31 31) u47 47),Z2573,Z2573⟩,⟨Z3425,(R Z7639 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3735,(R (R Z7849 u46 46) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5206,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,(R Z5816 u127 127),Z1951,Z1951⟩,⟨(R u117 Z2751 117),Z6964,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3954,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z5356,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2145 42),Z6094,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2930 121),Z7232,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4354,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1424 124),Z5484,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u78 Z2383 78),Z6382,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7455 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z873,Z4589,Z873,Z873⟩,⟨(R Z1764 u106 106),(R Z5661 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,(R Z6674 u46 46),Z2613,Z2613⟩,⟨Z3536,(R Z7678 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3786,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,Z5251,Z1135,Z1135⟩,⟨Z1984,Z5841,Z1984,Z1984⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7031 u46 46) u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,Z5393,Z1328,Z1328⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z7279 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4400,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1495 u94 94),(R Z5521 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6454 u94 94),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7479 u46 46),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z938,Z4636,Z938,Z938⟩,⟨(R Z1813 u103 103),Z5691,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,(R Z6760 u46 46),Z2666,Z2666⟩,⟨Z3585,(R Z7723 u46 46),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z7773 u31 31) u47 47),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z4677,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z5732 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2706 124),(R Z6898 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3832,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R Z5297 u127 127),Z1179,Z1179⟩,⟨Z2055,Z5978,Z2055,Z2055⟩,⟨(R Z2880 u64 64),(R (R Z7128 u31 31) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4282,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1368,Z5427,Z1368,Z1368⟩,⟨(R u124 Z2278 124),(R Z6258 u31 31),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7362 u31 31),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4492,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 Z1623 32),Z5554,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2498,(R Z6546 u94 94),Z2498,Z2498⟩,⟨Z3376,(R (R Z7588 u31 31) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3707,Z7810,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),Z4713,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1919 u103 103),Z5794,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2737 117),(R Z6929 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3878,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1242 57),(R Z5329 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6046,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u128 Z2905 128),Z7191,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4314,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1391,(R Z5460 u103 103),Z1391,Z1391⟩,⟨Z2332,Z6330,Z2332,Z2332⟩,⟨(R u124 Z3094 124),(R Z7431 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4524 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1718,Z5575,Z1718,Z1718⟩,⟨Z2583,Z6610,Z2583,Z2583⟩,⟨Z3462,(R Z7645 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1114 86),Z5220,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1961,Z5821,Z1961,Z1961⟩,⟨(R u53 Z2755 53),(R Z6979 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3971 u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1290,(R Z5365 u103 103),Z1290,Z1290⟩,⟨(R (R u42 Z2159 42) u46 46),Z6114,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2934 121),(R Z7244 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4363,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1436 124),Z5490,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u78 Z2394 78),Z6402,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7461,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z890 u22 22),Z4604,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1773,Z5674,Z1773,Z1773⟩,⟨Z2639,(R Z6693 u46 46),Z2639,Z2639⟩,⟨Z3546,(R Z7691 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3797,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1154 u31 31),(R Z5260 u103 103),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2003 u47 47),Z5848,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z7048,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4245,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1335 u94 94),Z5398,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2233,Z6182,Z2233,Z2233⟩,⟨(R u57 Z2955 57),(R Z7288 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4408,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1499,Z5526,Z1499,Z1499⟩,⟨Z2481,Z6470,Z2481,Z2481⟩,⟨Z3321,(R Z7484 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z945,(R Z4645 u127 127),Z945,Z945⟩,⟨(R Z1817 u103 103),(R Z5697 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2672,(R Z6789 u46 46),Z2672,Z2672⟩,⟨Z3593,(R (R Z7734 u31 31) u94 94),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R (R Z7739 u31 31) u94 94),(R u1 Z8 1)⟩,⟨Z964,Z4652,Z964,Z964⟩,⟨(R u4 Z1828 4),(R Z5704 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u60 60),(R Z6825 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3805,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1161,Z5277,Z1161,Z1161⟩,⟨Z2036,Z5858,Z2036,Z2036⟩,⟨(R u53 Z2819 53),(R Z7078 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4252 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),Z5406,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨(R u121 Z2977 121),(R Z7297 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4417 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5533 u103 103),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2487,(R Z6498 u31 31),Z2487,Z2487⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R (R Z7788 u31 31) u47 47),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4688,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5741 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R Z6907 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3840,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R Z5306 u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2071,Z5998,Z2071,Z2071⟩,⟨(R u128 Z2890 128),(R Z7155 u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z517,Z4293,Z517,Z517⟩,⟨Z1374,Z5446,Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6278 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7395 u47 47),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4500,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5560,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6570 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z7615 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R (R Z7827 u46 46) u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4720 u127 127),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1940,(R Z5801 u127 127),Z1940,Z1940⟩,⟨(R u117 Z2742 117),Z6938,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3883,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),Z5335,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z6066 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7197,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4328 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1399 32),Z5475,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2344,Z6354,Z2344,Z2344⟩,⟨(R u124 Z3102 124),(R Z7441 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4538 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z5582,Z1741,Z1741⟩,⟨Z2602,Z6634,Z2602,Z2602⟩,⟨Z3491,(R Z7650 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5229,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1971,Z5828,Z1971,Z1971⟩,⟨(R u117 Z2780 117),(R (R Z7006 u31 31) u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4200,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R (R Z5372 u103 103) u127 127),Z1310,Z1310⟩,⟨(R Z2210 u47 47),(R Z6134 u31 31),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2939 121),(R Z7259 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4374,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1469 u31 31),(R Z5498 u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6422,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7469,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z899,Z4622,Z899,Z899⟩,⟨Z1788,Z5680,Z1788,Z1788⟩,⟨Z2649,Z6725,Z2649,Z2649⟩,⟨Z3566,(R Z7700 u31 31),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R (R Z7755 u46 46) u94 94),(R u1 Z13 1)⟩,⟨Z969,Z4665,Z969,Z969⟩,⟨(R u4 Z1836 4),(R (R Z5724 u103 103) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2697 124),(R (R Z6845 u47 47) u94 94),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,Z5288,Z1165,Z1165⟩,⟨Z2042,(R Z5865 u127 127),Z2042,Z2042⟩,⟨(R u117 Z2833 117),(R Z7098 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z436,Z4260,Z436,Z436⟩,⟨Z1349,Z5413,Z1349,Z1349⟩,⟨Z2242,(R Z6222 u47 47),Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7304 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4472 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5537 u103 103),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2491,(R Z6518 u46 46),Z2491,Z2491⟩,⟨Z3353,(R (R Z7535 u31 31) u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3680,(R Z7799 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z4694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R (R Z5746 u103 103) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),(R Z6913 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1211 86),Z5315,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2077 u103 103),(R Z6014 u46 46),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u128 Z2896 128),Z7177,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4305,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1384,Z5450,Z1384,Z1384⟩,⟨(R Z2321 u47 47),Z6302,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3087 124),Z7418,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4508,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u65 Z1694 65),(R Z5565 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6588 u31 31) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,(R Z7633 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3730,(R (R Z7837 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4732 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),Z5809,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),(R Z6942 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3910,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R Z5352 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2131 u106 106),(R Z6086 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),(R Z7211 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4346,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1418 u60 60),(R Z5480 u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2376,Z6370,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7449 u46 46) u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4550 u103 103) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z5655 u103 103),Z1761,Z1761⟩,⟨Z2609,(R Z6658 u46 46),Z2609,Z2609⟩,⟨Z3500,(R Z7663 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3778,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5247 u103 103),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1975,(R Z5834 u127 127),Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R Z7023 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4212 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,Z5390,Z1316,Z1316⟩,⟨Z2220,Z6150,Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R Z7269 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4389,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1473 u31 31),Z5504,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7475 u46 46),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z914,Z4629,Z914,Z914⟩,⟨Z1794,(R Z5686 u127 127),Z1794,Z1794⟩,⟨Z2662,(R Z6744 u46 46),Z2662,Z2662⟩,⟨Z3575,(R Z7709 u47 47),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R Z7764 u46 46) u94 94),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4672 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5728 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2703 124),(R Z6871 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,Z5293,Z1176,Z1176⟩,⟨Z2047,Z5958,Z2047,Z2047⟩,⟨Z2859,Z7122,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z467 78),Z4277,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1363 u31 31),Z5423,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2267 u60 60),Z6242,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3014 57),(R Z7349 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4481,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 Z1617 32),Z5551,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2495,(R (R Z6534 u31 31) u94 94),Z2495,Z2495⟩,⟨Z3372,(R Z7569 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,(R Z7805 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z4704,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z5790,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z6923 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3875,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R Z1233 u96 96),Z5323,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2081 u103 103),Z6034,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2902 128),(R Z7185 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z546,(R Z4310 u127 127),Z546,Z546⟩,⟨Z1388,(R Z5456 u103 103),Z1388,Z1388⟩,⟨Z2326,Z6318,Z2326,Z2326⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7425 u31 31),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4512 u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1706,Z5570,Z1706,Z1706⟩,⟨Z2576,(R Z6594 u31 31),Z2576,Z2576⟩,⟨Z3427,(R Z7640 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1103 86),(R Z5207 u127 127),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1952,Z5817,Z1952,Z1952⟩,⟨(R u117 Z2752 117),(R Z6968 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3958,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z5359,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2151 42),Z6102,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2931 121),(R Z7234 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4356,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1429 124),Z5486,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u78 Z2384 78),(R Z6386 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3158,(R Z7456 u31 31),Z3158,Z3158⟩⟩,⟨⟨Z879,Z4592,Z879,Z879⟩,⟨Z1765,(R (R Z5662 u103 103) u127 127),Z1765,Z1765⟩,⟨Z2623,(R Z6678 u47 47),Z2623,Z2623⟩,⟨Z3539,(R (R Z7682 u46 46) u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3787,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1150 u31 31),Z5254,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z1998 u47 47),(R Z5842 u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7034 u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z387,Z4232,Z387,Z387⟩,⟨Z1329,Z5395,Z1329,Z1329⟩,⟨Z2225,Z6170,Z2225,Z2225⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7280 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4402,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1496 u94 94),Z5523,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6455 u94 94),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R (R Z3314 u96 96) u127 127) 128),(R Z7480 u47 47),(R u128 (R (R Z3314 u96 96) u127 127) 128),(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩⟩,⟨⟨Z940,Z4641,Z940,Z940⟩,⟨(R Z1814 u103 103),(R Z5692 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2667,(R Z6761 u47 47),Z2667,Z2667⟩,⟨Z3586,(R (R Z7727 u46 46) u47 47),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7782 u31 31),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5733 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2707 124),Z6902,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z225,Z3833,Z225,Z225⟩,⟨Z1180,Z5301,Z1180,Z1180⟩,⟨Z2056,Z5982,Z2056,Z2056⟩,⟨(R Z2881 u64 64),(R Z7131 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z493,Z4284,Z493,Z493⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨(R u124 Z2285 124),Z6262,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7364 u31 31),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u15 Z706 15),Z4493,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5555,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u128 Z2499 128),(R Z6550 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3378,(R (R Z7593 u46 46) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R (R Z7812 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),Z4714,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,(R Z5795 u127 127),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z6933,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3879,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u57 Z1244 57),Z5331,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6050,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2908,(R Z7193 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z555 4),Z4316,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1392,(R Z5462 u103 103),Z1392,Z1392⟩,⟨Z2334,(R Z6334 u46 46),Z2334,Z2334⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7435 u31 31),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z811,(R Z4528 u103 103),Z811,Z811⟩,⟨(R u42 Z1723 42),(R Z5576 u127 127),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2584,(R Z6614 u46 46),Z2584,Z2584⟩,⟨Z3465,(R Z7646 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1115 86),Z5223,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1962,(R Z5822 u127 127),Z1962,Z1962⟩,⟨(R u53 Z2756 53),(R Z6989 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4192,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,(R Z5366 u103 103),Z1299,Z1299⟩,⟨(R u42 Z2160 42),Z6118,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2935 121),(R Z7245 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4364,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),Z5492,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2395 u106 106),Z6406,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3183 u46 46),Z7462,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u86 Z891 86),Z4608,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1776,Z5675,Z1776,Z1776⟩,⟨Z2645,(R Z6694 u46 46),Z2645,Z2645⟩,⟨Z3547,(R (R Z7693 u46 46) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3799,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1155 u31 31),(R Z5261 u103 103),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2030,(R Z5849 u127 127),Z2030,Z2030⟩,⟨(R u53 Z2809 53),(R Z7049 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4246,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),Z5399,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2234,Z6190,Z2234,Z2234⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7290 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4413,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1501 32),Z5527,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u128 Z2483 128),Z6474,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3323,(R Z7486 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z954,(R Z4646 u127 127),Z954,Z954⟩,⟨Z1818,Z5698,Z1818,Z1818⟩,⟨Z2673,(R Z6790 u47 47),Z2673,Z2673⟩,⟨Z3594,(R (R Z7735 u31 31) u94 94),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R (R Z7744 u46 46) u94 94),(R u1 Z9 1)⟩,⟨Z966,Z4653,Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5707 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u60 60),Z6831,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3806,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1162,Z5283,Z1162,Z1162⟩,⟨Z2038,(R Z5859 u127 127),Z2038,Z2038⟩,⟨(R u53 Z2820 53),(R Z7079 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4254,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z5407 u127 127),Z1341,Z1341⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R Z7298 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4418 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1590,(R Z5534 u103 103),Z1590,Z1590⟩,⟨(R u128 Z2488 128),Z6502,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3341,(R (R Z7522 u31 31) u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R (R Z7791 u31 31) u46 46) u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4690 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,(R (R Z5742 u103 103) u127 127),Z1865,Z1865⟩,⟨(R u53 Z2722 53),(R Z6908 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3841,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),Z5308,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2072,Z6002,Z2072,Z2072⟩,⟨(R u128 Z2893 128),(R Z7160 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z529,Z4296,Z529,Z529⟩,⟨Z1375,Z5447,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u47 47),Z6286,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7412,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4505,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6577 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,Z7618,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3726,(R Z7830 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4729 u127 127),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1945 u46 46),Z5802,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),Z6939,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3884,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),Z5336,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6070,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z7198 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4338,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1400 32),Z5476,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2345,Z6358,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7442,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4540 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5583 u127 127),Z1744,Z1744⟩,⟨Z2606,(R Z6642 u47 47),Z2606,Z2606⟩,⟨Z3493,(R Z7655 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1125 86),Z5231,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1972,Z5830,Z1972,Z1972⟩,⟨(R u117 Z2782 117),(R Z7012 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4206,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,Z5383,Z1311,Z1311⟩,⟨(R Z2212 u47 47),Z6138,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z7261 u31 31) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4378 u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1470 u31 31),Z5499,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6426,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7470 u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),Z4624,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1789,Z5681,Z1789,Z1789⟩,⟨Z2658,(R Z6727 u46 46),Z2658,Z2658⟩,⟨Z3569,(R (R Z7701 u31 31) u46 46),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R (R Z7756 u47 47) u94 94),(R u1 Z14 1)⟩,⟨Z970,Z4667,Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z5725 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z6864,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,Z5290,Z1172,Z1172⟩,⟨Z2044,(R Z5868 u127 127),Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R Z7108 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,Z4266,Z440,Z440⟩,⟨Z1351,(R Z5414 u127 127),Z1351,Z1351⟩,⟨(R u42 Z2243 42),Z6226,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3011 57),Z7305,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4477,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5538 u103 103),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u128 Z2492 128),(R Z6520 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3355,(R (R Z7536 u31 31) u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7800 u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z4696,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5748 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),(R Z6914 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3868,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1212 86),(R Z5316 u103 103),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2078 u103 103),(R Z6018 u47 47),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 Z2899 128),(R Z7179 u31 31),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z543,Z4306,Z543,Z543⟩,⟨Z1385,Z5452,Z1385,Z1385⟩,⟨Z2322,Z6306,Z2322,Z2322⟩,⟨(R u124 Z3088 124),(R Z7420 u47 47),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4509 u127 127),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6589 u31 31) u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R Z7634 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3732,(R Z7840 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5194,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),Z5812,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),(R Z6943 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3918,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),Z5354,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2138 42),(R Z6090 u47 47),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2928 57),(R Z7228 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4350,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1422,Z5481,Z1422,Z1422⟩,⟨(R u78 Z2378 78),Z6374,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7450 u47 47) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z859,(R (R Z4551 u103 103) u127 127),Z859,Z859⟩,⟨(R Z1762 u106 106),(R Z5656 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2610,(R Z6662 u47 47),Z2610,Z2610⟩,⟨Z3501,(R Z7670 u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3780,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,Z5249,Z1129,Z1129⟩,⟨Z1976,(R Z5837 u127 127),Z1976,Z1976⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7024 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4222,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,Z5391,Z1317,Z1317⟩,⟨Z2222,(R Z6154 u46 46),Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z7274 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4390,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1485,(R Z5505 u127 127),Z1485,Z1485⟩,⟨Z2472,Z6450,Z2472,Z2472⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7476 u47 47),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨Z917,Z4632,Z917,Z917⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨Z2663,(R Z6745 u47 47),Z2663,Z2663⟩,⟨Z3577,(R Z7715 u47 47),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7770 u31 31),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4673,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5730 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,(R (R Z6878 u46 46) u47 47),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z214 65),Z3830,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,Z5294,Z1177,Z1177⟩,⟨Z2052,Z5970,Z2052,Z2052⟩,⟨Z2865,Z7123,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z472 78),Z4280,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1364 u31 31),Z5424,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u124 Z2274 124),Z6246,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3015 57),(R (R Z7353 u31 31) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4484,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 Z1618 32),Z5552,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u128 Z2496 128),(R Z6538 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3373,(R Z7574 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,Z7806,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R Z4706 u127 127),Z1018,Z1018⟩,⟨(R u117 Z1914 117),Z5791,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z6925,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨Z1235,Z5325,Z1235,Z1235⟩,⟨Z2082,Z6038,Z2082,Z2082⟩,⟨(R u128 Z2903 128),Z7189,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4311 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1389,(R Z5457 u103 103),Z1389,Z1389⟩,⟨Z2328,Z6322,Z2328,Z2328⟩,⟨(R u124 Z3092 124),Z7428,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4520 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1712,(R Z5571 u127 127),Z1712,Z1712⟩,⟨Z2581,Z6602,Z2581,Z2581⟩,⟨Z3430,(R (R Z7643 u31 31) u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1105 86),Z5210,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1955,Z5818,Z1955,Z1955⟩,⟨Z2753,(R Z6972 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),Z3966,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,Z5361,Z1282,Z1282⟩,⟨(R u42 Z2152 42),Z6106,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u121 Z2932 121),(R Z7235 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4361,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1430 124),(R Z5487 u127 127),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u78 Z2389 78),(R Z6390 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7457 u31 31) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4596,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1770,Z5672,Z1770,Z1770⟩,⟨Z2634,Z6682,Z2634,Z2634⟩,⟨Z3540,(R Z7683 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3789,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1151 u31 31),Z5256,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2000,Z5845,Z2000,Z2000⟩,⟨Z2806,Z7038,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R Z5396 u127 127),Z1330,Z1330⟩,⟨Z2228,Z6174,Z2228,Z2228⟩,⟨(R u57 Z2953 57),(R Z7284 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,Z4404,Z644,Z644⟩,⟨(R Z1497 u94 94),Z5524,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6456 u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3317,Z7481,Z3317,Z3317⟩⟩,⟨⟨Z941,Z4643,Z941,Z941⟩,⟨Z1815,Z5694,Z1815,Z1815⟩,⟨Z2669,(R Z6770 u31 31),Z2669,Z2669⟩,⟨Z3589,(R Z7730 u47 47),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7783 u31 31) u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z4680,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5734 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2709 124),Z6904,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z228,Z3835,Z228,Z228⟩,⟨Z1181,(R Z5302 u127 127),Z1181,Z1181⟩,⟨Z2067,Z5986,Z2067,Z2067⟩,⟨(R Z2883 u64 64),(R (R Z7133 u46 46) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),Z4288,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1370,(R Z5430 u127 127),Z1370,Z1370⟩,⟨(R u124 Z2287 124),Z6266,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3039 121),(R (R Z7367 u31 31) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4496,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5557,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u128 Z2500 128),(R (R Z6554 u46 46) u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3380,(R Z7599 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R Z7813 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),Z4715,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1925,Z5796,Z1925,Z1925⟩,⟨(R u117 Z2739 117),Z6934,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3880,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),Z5332,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6054,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2914 57),Z7194,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4322,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1393,(R (R Z5463 u103 103) u127 127),Z1393,Z1393⟩,⟨Z2336,(R Z6338 u47 47),Z2336,Z2336⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7438,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4532 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1729 42),Z5577,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2585,(R Z6618 u47 47),Z2585,Z2585⟩,⟨Z3467,(R Z7647 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),(R Z5224 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1963,Z5824,Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R (R Z6992 u31 31) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4194,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z5367 u103 103),Z1300,Z1300⟩,⟨(R (R u42 Z2161 42) u46 46),Z6122,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2936 121),(R (R Z7248 u31 31) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,(R Z4366 u127 127),Z595,Z595⟩,⟨Z1447,(R Z5493 u127 127),Z1447,Z1447⟩,⟨Z2428,(R Z6410 u94 94),Z2428,Z2428⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7464 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z892,Z4613,Z892,Z892⟩,⟨Z1777,Z5676,Z1777,Z1777⟩,⟨Z2646,Z6716,Z2646,Z2646⟩,⟨Z3550,(R (R Z7694 u47 47) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z175,Z3800,Z175,Z175⟩,⟨Z1157,(R Z5264 u103 103),Z1157,Z1157⟩,⟨Z2032,(R Z5852 u127 127),Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z7071,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),Z5401,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2235,(R Z6194 u94 94),Z2235,Z2235⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7294,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4414,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1504 32),Z5528,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2484,(R Z6478 u46 46),Z2484,Z2484⟩,⟨Z3331,(R Z7502 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z956,(R Z4647 u127 127),Z956,Z956⟩,⟨(R u4 Z1822 4),Z5700,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,(R Z6809 u31 31),Z2678,Z2678⟩,⟨Z3595,(R (R Z7736 u31 31) u94 94),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R (R Z7745 u47 47) u94 94),(R u1 Z10 1)⟩,⟨Z967,Z4656,Z967,Z967⟩,⟨(R u4 Z1833 4),(R Z5719 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,(R (R Z6839 u31 31) u94 94),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z186 1),Z3808,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z5284 u127 127),Z1163,Z1163⟩,⟨Z2039,(R Z5862 u127 127),Z2039,Z2039⟩,⟨(R u53 Z2821 53),Z7084,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4256,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1343,Z5408,Z1343,Z1343⟩,⟨Z2240,Z6214,Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z7300,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4419 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5535 u103 103),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2489,Z6510,Z2489,Z2489⟩,⟨Z3351,(R Z7525 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R (R Z7792 u31 31) u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4692 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5743 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6910,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u86 Z257 86),Z3854,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R Z1205 u22 22),(R Z5309 u127 127),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2073,Z6006,Z2073,Z2073⟩,⟨(R u128 Z2894 128),(R (R Z7167 u46 46) u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z535,Z4297,Z535,Z535⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u47 47),Z6294,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7414 u31 31),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4506,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6578 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,(R Z7620 u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,(R Z7834 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4730 u127 127),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1946 u46 46),Z5805,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),Z6940,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3885,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6074,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7199 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4340,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),Z5477,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2346,(R Z6362 u94 94),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7444 u31 31) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4545 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5586 u127 127),Z1750,Z1750⟩,⟨Z2607,Z6646,Z2607,Z2607⟩,⟨Z3495,(R (R Z7656 u31 31) u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5233,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1973,(R Z5831 u127 127),Z1973,Z1973⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7013 u47 47),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4208,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1312,Z5388,Z1312,Z1312⟩,⟨(R Z2215 u47 47),Z6142,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z7262 u31 31) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4380 u103 103),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1471 u31 31),Z5501,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6430,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7471 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),Z4626,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1790,Z5683,Z1790,Z1790⟩,⟨Z2660,(R Z6728 u47 47),Z2660,Z2660⟩,⟨Z3570,(R (R Z7702 u31 31) u47 47),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R (R Z7759 u46 46) u94 94),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4668,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z5726 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2700 124),(R Z6865 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1173,(R Z5291 u127 127),Z1173,Z1173⟩,⟨Z2045,(R Z5871 u127 127),Z2045,Z2045⟩,⟨(R u117 Z2845 117),(R Z7114 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u42 Z456 42),Z4268,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1355,(R Z5417 u127 127),Z1355,Z1355⟩,⟨(R u42 Z2253 42),Z6234,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3012 57),(R Z7333 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4479,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5540 u103 103),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2493,(R Z6522 u47 47),Z2493,Z2493⟩,⟨Z3357,(R (R Z7561 u46 46) u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7803,Z35⟩,⟨(R u68 Z1013 68),Z4701,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R (R Z5749 u103 103) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6920,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u86 Z1221 86),Z5320,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2079 u103 103),Z6022,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2900 128),Z7181,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z544 u79 79),Z4308,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1386,(R Z5453 u127 127),Z1386,Z1386⟩,⟨Z2323,(R Z6310 u94 94),Z2323,Z2323⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7421,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4510 u127 127),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1700 65),Z5567,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R (R Z6590 u31 31) u47 47),Z2560,Z2560⟩,⟨Z3424,Z7637,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3733,(R (R Z7843 u46 46) u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5201,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),(R Z5813 u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),Z6944,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3942,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),Z5355,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2140 42),(R Z6092 u47 47),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2929 57),Z7231,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4352,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1423,Z5482,Z1423,Z1423⟩,⟨Z2382,Z6378,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7453 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z864,(R (R Z4552 u103 103) u127 127),Z864,Z864⟩,⟨(R Z1763 u106 106),(R Z5657 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,Z6666,Z2611,Z2611⟩,⟨Z3505,(R Z7675 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3782,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1132,Z5250,Z1132,Z1132⟩,⟨Z1981,Z5838,Z1981,Z1981⟩,⟨(R u117 Z2787 117),(R Z7028 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4224,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,Z5392,Z1322,Z1322⟩,⟨Z2223,(R Z6158 u47 47),Z2223,Z2223⟩,⟨Z2946,(R Z7275 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z633 78),Z4396,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1490,(R Z5508 u127 127),Z1490,Z1490⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6453 u94 94),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7477,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z935,Z4634,Z935,Z935⟩,⟨Z1805,Z5689,Z1805,Z1805⟩,⟨Z2665,Z6753,Z2665,Z2665⟩,⟨Z3581,(R Z7720 u47 47),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7772 u31 31) u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R (R Z5731 u103 103) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,(R Z6879 u46 46),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z218 65),Z3831,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,Z5296,Z1178,Z1178⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨Z2878,(R Z7124 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z478 78),Z4281,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1367 u31 31),Z5425,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u124 Z2276 124),(R Z6254 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7358 u46 46) u94 94),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4488,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u32 Z1620 32),Z5553,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u128 Z2497 128),(R Z6542 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3375,(R Z7579 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R Z7809 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4708 u127 127),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z5792,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6926,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3877,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1239 57),Z5328,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨Z2904,Z7190,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),(R Z4312 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1390,(R Z5458 u103 103),Z1390,Z1390⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨(R u124 Z3093 124),(R Z7430 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4523 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u42 Z1717 42),Z5572,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2582,Z6606,Z2582,Z2582⟩,⟨Z3460,(R Z7644 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1108 86),Z5215,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1957,Z5819,Z1957,Z1957⟩,⟨(R u53 Z2754 53),(R Z6978 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3970 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R Z5362 u127 127),Z1288,Z1288⟩,⟨(R (R u42 Z2157 42) u46 46),Z6110,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2933 121),Z7242,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4362,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1435 124),Z5488,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u78 Z2390 78),Z6394,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3180 u64 64),(R (R Z7458 u31 31) u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4600,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1771,Z5673,Z1771,Z1771⟩,⟨Z2635,(R (R Z6690 u46 46) u47 47),Z2635,Z2635⟩,⟨Z3543,(R (R Z7688 u31 31) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3794,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1153 u31 31),(R Z5257 u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2001 u47 47),(R Z5846 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2807 53),(R Z7044 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4238,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1334,Z5397,Z1334,Z1334⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7287 u46 46) u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z645,Z4406,Z645,Z645⟩,⟨(R Z1498 u94 94),Z5525,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6462,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3319,(R (R Z7483 u46 46) u47 47),Z3319,Z3319⟩⟩,⟨⟨Z942,Z4644,Z942,Z942⟩,⟨(R Z1816 u103 103),Z5696,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2670,Z6787,Z2670,Z2670⟩,⟨Z3591,(R (R Z7733 u31 31) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R (R Z7784 u31 31) u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z4685,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5736 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2710 124),Z6905,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3837,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨Z2068,(R Z5990 u94 94),Z2068,Z2068⟩,⟨(R Z2884 u64 64),(R Z7139 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4290,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1372,(R Z5443 u103 103),Z1372,Z1372⟩,⟨(R Z2290 u106 106),Z6270,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3040 121),(R Z7385 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4497,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5558 u127 127),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2502,(R (R Z6558 u47 47) u94 94),Z2502,Z2502⟩,⟨Z3382,(R (R Z7601 u31 31) u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,(R Z7820 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),Z4716,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,Z5797,Z1928,Z1928⟩,⟨(R u117 Z2740 117),Z6935,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z304,Z3881,Z304,Z304⟩,⟨(R u57 Z1253 57),Z5333,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),(R Z6062 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7195,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4324,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z5473,Z1394,Z1394⟩,⟨Z2339,Z6342,Z2339,Z2339⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7439,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4533 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨Z2600,Z6622,Z2600,Z2600⟩,⟨Z3488,(R (R Z7648 u46 46) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1121 86),Z5227,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1965,Z5826,Z1965,Z1965⟩,⟨(R u53 Z2759 53),(R (R Z6998 u47 47) u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4196,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5368 u103 103),Z1302,Z1302⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R Z7253 u46 46) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4368 u127 127),Z599,Z599⟩,⟨Z1453,Z5495,Z1453,Z1453⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z6414 u31 31),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨(R u128 Z3196 128),(R Z7465 u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u86 Z895 86),Z4616,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1782,Z5678,Z1782,Z1782⟩,⟨Z2647,Z6720,Z2647,Z2647⟩,⟨Z3563,(R Z7697 u31 31),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R Z5266 u103 103),Z1158,Z1158⟩,⟨Z2033,Z5855,Z2033,Z2033⟩,⟨(R u53 Z2817 53),(R Z7073 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4250 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5402 u127 127),Z1338,Z1338⟩,⟨Z2236,(R Z6198 u31 31),Z2236,Z2236⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7295,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4415,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1507,Z5530,Z1507,Z1507⟩,⟨Z2485,Z6486,Z2485,Z2485⟩,⟨Z3333,(R Z7508 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z958,(R Z4648 u127 127),Z958,Z958⟩,⟨(R u4 Z1825 4),(R Z5701 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,(R Z6814 u46 46),Z2679,Z2679⟩,⟨Z3596,(R (R (R Z7737 u31 31) u46 46) u94 94),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35919 ok35919)
