import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s40582 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 1044959921408114758) (lf 90117)) (node (lf 100617059377319) (lf 1144014369366392839) (lf 8191345279398627213400) (lf 100617059377319)) (node (lf 125357748953220) (lf 9372080992216517935150) (lf 125357748953220) (lf 125357748953220)) (node (lf 9003074083391570215076) (lf 1117019159478976596) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1253509) (lf 3440973) (lf 7674638246268285353998) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 15033073671) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784583) (lf 9371981916323250487348) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 1117024664016584816) (lf 909355) (lf 909355))) (node (node (lf 5570256915) (lf 3482023) (lf 91269800181786) (lf 5570256915)) (node (lf 828761849185206420) (lf 126458870685798) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641372183) (lf 9372062982216054931510) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919587536) (lf 1022431474555158548) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832328853) (lf 1135002771930857477) (lf 104465416306736) (lf 14832328853)) (node (lf 16711622809) (lf 819750795330633774) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 138546787287118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 208915598770268) (lf 1022413883576811558) (lf 208915598770268) (lf 208915598770268)))) (node (node (node (lf 1138823) (lf 3309863) (lf 14496325720) (lf 1138823)) (node (lf 7046766631) (lf 126450682920965) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 981883680853688372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 1026943874704900182) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2885804043) (lf 3473749) (lf 7674521155976508391444) (lf 2885804043)) (node (lf 62125695688721) (lf 138547391594580) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396576851988690042896) (lf 100061195911222) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056363) (lf 9298240003512342544486) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 122052099407904) (lf 83418980840614172431630340)) (node (lf 11437260579666835947542) (lf 1080989263820882020) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 135804116066455) (lf 126450682986572) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 1022425977131155478) (lf 2023651) (lf 2023651))) (node (node (lf 14966513807) (lf 963869285364187188) (lf 12751192124) (lf 14966513807)) (node (lf 173731159187508) (lf 1135002771931103278) (lf 173731159187508) (lf 173731159187508)) (node (lf 69825364451415) (lf 125359358771278) (lf 69825364451415) (lf 69825364451415)) (node (lf 1720444884026638398) (lf 1130512369932877872) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1220741) (lf 3522869) (lf 82472767504396) (lf 1220741)) (node (lf 15637881001) (lf 9060384846) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 963869282075836468) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 9298276023513268551766) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961448974183116652550) (lf 3539291) (lf 7969849205141493235732) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1080981565829988357) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1135007169977679926) (lf 6107586627) (lf 6107586627)) (node (lf 1957999) (lf 1022413881831981068) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 9060335621) (lf 91270471270436) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1135033558995271782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 1080983764853276748) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 1022431474957811738) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 1144013269854748677) (lf 108864402407486) (lf 2617548835)) (node (lf 12819308721) (lf 1135002771931168814) (lf 12819308721) (lf 12819308721)) (node (lf 123710025212121) (lf 1135039055815114830) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178761) (lf 12348842040) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598023) (lf 3195197) (lf 127552744914956) (lf 598023)) (node (lf 96768433094796) (lf 131950455947342) (lf 96768433094796) (lf 96768433094796)) (node (lf 44535388921925) (lf 9150566944242804670516) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 9371981937213971415130) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 3506535) (lf 96767089967126) (lf 5436219409)) (node (lf 33538661834773) (lf 1080983766262743130) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 1080987068085960758) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718383) (lf 1022425976594284558) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877015) (lf 95666437783598) (lf 96768163708966) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 1144050653250650117) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51133398278171) (lf 1117019159478976588) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 118753900298272) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773348927598900822020) (lf 981884783385329718) (lf 118760409858116) (lf 10773348927598900822020)) (node (lf 14161633475) (lf 1080987067549089838) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 1080983764853276756) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 936853182742134846) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3293473) (lf 972891875365814352) (lf 155655)) (node (lf 127005338427555) (lf 5637767173) (lf 127558113624156) (lf 127005338427555)) (node (lf 56630687899719) (lf 7896026217641687826484) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208364209916567371846) (lf 1135039055815114836) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 1384593) (lf 3408207) (lf 1044913185855340558) (lf 1384593)) (node (lf 131403519221927) (lf 125353386082388) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104534087) (lf 9298276004821570879540) (lf 52232104534087) (lf 52232104534087)) (node (lf 13355938164704931299370) (lf 1144050659827368056) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14161191059) (lf 3473779) (lf 7969849208440028119066) (lf 14161191059)) (node (lf 1098977826827436180) (lf 136354475212807) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12617996333166656798742) (lf 119852807864396) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1085498367650955440) (lf 1022439171136667668) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120956615032972) (lf 1144009971924451374) (lf 118759067680816) (lf 120956615032972)) (node (lf 4094058539) (lf 8855256906177794457646) (lf 4094058539) (lf 4094058539)) (node (lf 51133398294605) (lf 1026938369496236110) (lf 51133398294605) (lf 51133398294605)) (node (lf 1711436585126035516) (lf 1022424878693253158) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1204363) (lf 3440943) (lf 1044959922884509788) (lf 1204363)) (node (lf 3825606697) (lf 136347495530501) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 1116991671688069172) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 1135030265761988694) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3473751) (lf 7231862348601457147924) (lf 10403045515)) (node (lf 1369155862660448272) (lf 139646903238740) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132506252353681) (lf 1026920777310126134) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194661) (lf 9372081023002843512934) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3473789) (lf 990899676335603744) (lf 810731505810817156)) (node (lf 101717107957911) (lf 1117018060974129252) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 139646433132620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 1022435872735952918) (lf 2056371) (lf 2056371))) (node (node (lf 122056126677134) (lf 1026919680013271092) (lf 13288128572) (lf 122056126677134)) (node (lf 8523341871) (lf 981880382318821422) (lf 8523341871) (lf 8523341871)) (node (lf 1576329145188302934) (lf 138553498501198) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 1148555359906676926) (lf 1130525564072607792) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 122887) (lf 3522871) (lf 90169349013516) (lf 122887)) (node (lf 352267) (lf 119852807864325) (lf 352267) (lf 352267)) (node (lf 15638077641) (lf 1116991671688134708) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205487591464) (lf 1035951074228093018) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11745222795) (lf 3342687) (lf 114359142055956) (lf 11745222795)) (node (lf 3691405347) (lf 1117010364392734806) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 8412679167994082541622) (lf 14430134419) (lf 14430134419)) (node (lf 7584210991) (lf 1022425976460066828) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 125353386082309) (lf 7674701308757696561188) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 1144040758250029158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043033) (lf 125359358771276) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 15234973722) (lf 17114783959) (lf 17114783959))) (node (node (lf 87650737709102135901454371) (lf 100064484229174) (lf 8560262132181328658494) (lf 87650737709102135901454371)) (node (lf 12752191664) (lf 8412679163596036030510) (lf 12752191664) (lf 12752191664)) (node (lf 1013431976714764496) (lf 1144052852273938510) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 124807320944700) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598021) (lf 3547567) (lf 7305586271203111387150) (lf 598021)) (node (lf 129753781928076) (lf 138546787237893) (lf 129753781928076) (lf 129753781928076)) (node (lf 44535388872717) (lf 1035951071677956148) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 9298276025712291807322) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456909) (lf 3260777) (lf 8117423158830949711894) (lf 11879456909)) (node (lf 33538661720085) (lf 1135026961187028997) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544200348022960848916) (lf 8486529194683838267446) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129454063665) (lf 1044959917650018318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972878684850667668) (lf 981880385204600878) (lf 107763280150566) (lf 972878684850667668)) (node (lf 101717107974297) (lf 1144052852743716988) (lf 101717107974297) (lf 101717107974297)) (node (lf 50033349713947) (lf 1135039055815114828) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 811040) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15369314469) (lf 1026920779659116598) (lf 127556503011396) (lf 15369314469)) (node (lf 55531042021443) (lf 8486529190285791756334) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 125359358771284) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 990896378270679102) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 1130531063778312272) (lf 548875)) (node (lf 8486285992611741450374) (lf 117656804573260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8486322028001467220020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 1144052852273938516) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646761) (lf 3211601) (lf 8191237152325639897102) (lf 1646761)) (node (lf 7010555477762724118670) (lf 131948912214021) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 100061195894838) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941707) (lf 9371981942711529554020) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3375481) (lf 990882084149297184) (lf 12013756563)) (node (lf 31339772796967) (lf 138553498591356) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 131948912164940) (lf 122610110881991) (lf 122610110881991)) (node (lf 679987) (lf 124804636344342) (lf 679987) (lf 679987))) (node (node (lf 14765162636) (lf 98961147199495) (lf 12348522552) (lf 14765162636)) (node (lf 4228276251) (lf 95662746730542) (lf 4228276251) (lf 4228276251)) (node (lf 1567303803656110156) (lf 1135024762163740750) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 139105000128732) (lf 1022435873809694758) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1597587) (lf 3244337) (lf 14898978910) (lf 1597587)) (node (lf 11879653543) (lf 138547391594572) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 963869282075787316) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 9298185951520720978006) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1206973497100812292) (lf 3227993) (lf 96766955749396) (lf 1206973497100812292)) (node (lf 11879702673) (lf 123159664697430) (lf 11879702673) (lf 11879702673)) (node (lf 131956429430928) (lf 1135007169977630774) (lf 131956429430928) (lf 131956429430928)) (node (lf 7315693645) (lf 9372081032898448162936) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777027746147745798) (lf 3383707) (lf 14496235552) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 1135032459483644004) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 1035945568885194828) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056518695862450) (lf 1044959918186889238) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581216882830) (lf 1035926879268028468) (lf 14496235580) (lf 999903581216882830)) (node (lf 17114325175) (lf 1135002771931119662) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862871) (lf 1117018059967332430) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227907) (lf 16845766704) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3277113) (lf 9395732492) (lf 1171591)) (node (lf 11745452195) (lf 15033491534) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1008923976355463220) (lf 5302231115) (lf 5302231115)) (node (lf 128108608659657) (lf 1144037465285181530) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731791) (lf 3424613) (lf 84672461881366) (lf 2214731791)) (node (lf 12148170915) (lf 1144031961552699399) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076883) (lf 8412697182392592056374) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523735119) (lf 1022438071088152588) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 139647037456389) (lf 108862657576996) (lf 3825410069)) (node (lf 66524279136309) (lf 1144046255204073477) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 138553498501196) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577650871) (lf 124806381305888) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 100061195714565) (lf 127556100358206) (lf 12013887651)) (node (lf 5033730115) (lf 1008926174976098350) (lf 5033730115) (lf 5033730115)) (node (lf 123709958062288) (lf 1035945568885194836) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244301) (lf 124809065988156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3227973) (lf 792711602964267022) (lf 598041)) (node (lf 34637904994343) (lf 139646903238734) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 1144037462735044660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579047833768) (lf 1080989269927788644) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1204243) (lf 3441003) (lf 108861718052886) (lf 1204243)) (node (lf 11363464594523139899412) (lf 1144034160575987717) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48934106587207) (lf 9371972910223507357750) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510795824) (lf 124804502126612) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1270064574753816586) (lf 1035923578652311557) (lf 118758396592166) (lf 1270064574753816586)) (node (lf 16711622839) (lf 810743595673223214) (lf 16711622839) (lf 16711622839)) (node (lf 12765561280206010400794) (lf 1144052852273938508) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1121531563521802424) (lf 1022418281489170468) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30239724216359) (lf 1080963975053443126) (lf 120959567364166) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 9371972905825460846638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 138553498501204) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227927) (lf 1022431477776384068) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 990910671921840216) (lf 1138821)) (node (lf 1384489) (lf 15033008133) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 9371765743541136310324) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 135805189808295) (lf 8855419057754612645974) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812045835) (lf 3342673) (lf 118756785979406) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 136348368306260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 1026920777310109750) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958091) (lf 9298276031209849946212) (lf 1958091) (lf 1958091))) (node (node (lf 46732801122323) (lf 3473785) (lf 936845484885409824) (lf 46732801122323)) (node (lf 34638307680295) (lf 139653010219134) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 117653516222540) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 1130500273559961622) (lf 2007267) (lf 2007267))) (node (node (lf 12819062927) (lf 98964972666932) (lf 118759604551736) (lf 12819062927)) (node (lf 1414164371881672730) (lf 123156979875886) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 16980386013) (lf 1080983764853276750) (lf 16980386013) (lf 16980386013)) (node (lf 210015244632158) (lf 1044959919260631078) (lf 210015244632158) (lf 210015244632158)))) (node (node (node (lf 172037) (lf 3391797) (lf 8190993956846249820172) (lf 172037)) (node (lf 12416524453) (lf 139646903238732) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1080962874132250676) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 9371981935014948159574) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187981) (lf 3391835) (lf 990873288056471572) (lf 1187981)) (node (lf 1450129) (lf 1026938369496236039) (lf 1450129) (lf 1450129)) (node (lf 5839167571) (lf 123157516812342) (lf 5839167571) (lf 5839167571)) (node (lf 1974509) (lf 1022401787203895308) (lf 1974509) (lf 1974509))) (node (node (lf 14429659287) (lf 3506559) (lf 14898937888) (lf 14429659287)) (node (lf 135802505322663) (lf 1080990363466727526) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 1144031961552699468) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549861) (lf 1022408385213284378) (lf 16980549861) (lf 16980549861))) (node (node (lf 19327623184) (lf 1116991672560844852) (lf 15570108476) (lf 19327623184)) (node (lf 12819292335) (lf 123156979941422) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 1117019159478976590) (lf 14967070935) (lf 14967070935)) (node (lf 3482023) (lf 1022431476971077688) (lf 3482023) (lf 3482023)))) (node (node (node (lf 57349) (lf 3440955) (lf 114358605185036) (lf 57349)) (node (lf 11879620749) (lf 126452763508814) (lf 11879620749) (lf 11879620749)) (node (lf 5302214667) (lf 9371909858729212428340) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915977) (lf 9371972930014716657754) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473613) (lf 3359079) (lf 8117306065240637866006) (lf 3288473613)) (node (lf 819754100241744018) (lf 1026940568519524359) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 46734814781461) (lf 9298140897932261146678) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114734831) (lf 16845471756) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 819750798753185838) (lf 8560280132286187012132) (lf 5973155865)) (node (lf 66524279119897) (lf 1135043453861691397) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 1117018059967332428) (lf 1794139) (lf 1794139)) (node (lf 206716307046456) (lf 124807723647008) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 55528894308389) (lf 963870381587218437) (lf 108864805060676) (lf 55528894308389)) (node (lf 13624713411) (lf 9298140893534214635566) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 1144031961552699476) (lf 811075) (lf 811075)) (node (lf 3211535) (lf 811068) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3227975) (lf 8560027918612425900046) (lf 1253511)) (node (lf 34637770743823) (lf 119852807913477) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114897932) (lf 9371972909123995729972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893003) (lf 1080990369439416422) (lf 893003) (lf 893003))) (node (node (lf 5570207763) (lf 3375473) (lf 122055857782806) (lf 5570207763)) (node (lf 101716973625493) (lf 125359359041636) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 9150666024534118629430) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 1022418280415428628) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698111115) (lf 1080959577006932014) (lf 127554489745446) (lf 14698111115)) (node (lf 12416622745) (lf 9150395804158429397038) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 125351037141070) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072827) (lf 936838889090973732) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 1135007170581987382) (lf 8560280156475442823248) (lf 88858040197222780681601030)) (node (lf 109964384813188) (lf 9298239972726016966702) (lf 109964384813188) (lf 109964384813188)) (node (lf 9003074085041039229124) (lf 1117018059967332436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375385) (lf 1022431477910601798) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 13288366150) (lf 155653)) (node (lf 127005338443943) (lf 1144014369970962486) (lf 120960775323736) (lf 127005338443943)) (node (lf 1630279) (lf 819754093328646196) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1135033558256894036) (lf 1892455) (lf 1892455))) (node (node (lf 1384581) (lf 3457357) (lf 96766553096206) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 15033491540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 9150666023434607001652) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 1135039062526099568) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 3359091) (lf 96767358402586) (lf 10134659219)) (node (lf 1098979476296319140) (lf 131956428808304) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12617996333166656897094) (lf 9372080996614564446262) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1085498367919587504) (lf 972858890016981012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832328845) (lf 1135002772535476270) (lf 107763951239216) (lf 14832328845)) (node (lf 9150418326558640242840) (lf 8043600166933097791534) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9224362949183415074970) (lf 139646433132622) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 208915598770236) (lf 1022418281623388198) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 1204359) (lf 3326247) (lf 15235481688) (lf 1204359)) (node (lf 3288670245) (lf 126452763508812) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 123157382529076) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1035951073959657558) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5033385995) (lf 3490133) (lf 82473304375316) (lf 5033385995)) (node (lf 1369121227842846736) (lf 138546787287047) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12396716465226540187664) (lf 963870381587415094) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1663147) (lf 9372026979807314968678) (lf 1663147) (lf 1663147))) (node (node (lf 10182981059645284720644) (lf 3391869) (lf 491552) (lf 10182981059645284720644)) (node (lf 11437233557518980268054) (lf 1080989263955099748) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9076798002144061571270) (lf 131948912214092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 1130512368188047382) (lf 2023635) (lf 2023635))) (node (node (lf 14966841495) (lf 981883683739484212) (lf 972885277557686332) (lf 14966841495)) (node (lf 1564735) (lf 1144009971320061998) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 126458870415438) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 1022431476434206768) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1351813) (lf 3408183) (lf 84671790792716) (lf 1351813)) (node (lf 1400875) (lf 117653516173317) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 981883680853753908) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642281) (lf 9372062999808240975958) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593089371192508422) (lf 3277149) (lf 8117423157731438084116) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 1080981567239487574) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 1144014369366638646) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 1022418279878557708) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026202252887867526) (lf 9060384773) (lf 96768029491236) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1144040757645852677) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 1117012562409111628) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 972862188551864346) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885984291) (lf 1144013270325116980) (lf 8117504245614475083838) (lf 2885984291)) (node (lf 12752191664) (lf 1144009971320127534) (lf 12752191664) (lf 12752191664)) (node (lf 123710025212113) (lf 1144046255204073550) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211529) (lf 15235219512) (lf 3211529) (lf 3211529)))) (node (node (node (lf 139269) (lf 3244349) (lf 7674512145478718750734) (lf 139269)) (node (lf 129754184630436) (lf 136347495546885) (lf 129754184630436) (lf 129754184630436)) (node (lf 51132727140427) (lf 9298140896832749518900) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835899561) (lf 9150666044325327929434) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956877) (lf 3539303) (lf 101165136543766) (lf 9731956877)) (node (lf 33538930286629) (lf 1080983766396960858) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544200349672429731908) (lf 1117015865104990262) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144046262788341934) (lf 1130512367651176462) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12416393365) (lf 963865983540641797) (lf 101166210285606) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 1144050653720461432) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398212635) (lf 1135033558256894028) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 124809065988128) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11342749859) (lf 123157517213750) (lf 8191345268403510935620) (lf 11342749859)) (node (lf 8338874188302428700867) (lf 1117015864568119342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 1117012562409111636) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 1022431477373730878) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548871) (lf 3326241) (lf 1022435876628267088) (lf 548871)) (node (lf 127005875298467) (lf 5637767175) (lf 127558247841886) (lf 127005875298467)) (node (lf 56630687948871) (lf 8043600170231632674868) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208364209916567371814) (lf 1144046255204073556) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1646737) (lf 3440975) (lf 9529950222) (lf 1646737)) (node (lf 105015240155279) (lf 126450682986501) (lf 105015240155279) (lf 105015240155279)) (node (lf 43435743043599) (lf 9372062981116543303732) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958125) (lf 1144052858850623612) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3506547) (lf 114359544709146) (lf 10403111059)) (node (lf 1098979476296204436) (lf 136354475335800) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12617996332616565440534) (lf 15033024588) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1085497268139327664) (lf 1044959918052671508) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14765211796) (lf 819754097153851444) (lf 120958090969136) (lf 14765211796)) (node (lf 4094058523) (lf 9150404811357684154414) (lf 4094058523) (lf 4094058523)) (node (lf 68725718605909) (lf 1035945568885194830) (lf 68725718605909) (lf 68725718605909)) (node (lf 1711436585126035516) (lf 1022425978204897318) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1335435) (lf 3457327) (lf 14764761180) (lf 1335435)) (node (lf 7046832169) (lf 136348368306252) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 1135006070465986612) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 1144037465016746070) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624270987) (lf 3490135) (lf 8560027921910960783380) (lf 13624270987)) (node (lf 1450159) (lf 139646433132551) (lf 1450159) (lf 1450159)) (node (lf 131956429430984) (lf 1035927976699084854) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389533805) (lf 9298276037806919712880) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237015) (lf 3506557) (lf 13153894432) (lf 1237015)) (node (lf 105015777091751) (lf 1135032458745249797) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 981902372551442508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 1022438071759241238) (lf 1859795) (lf 1859795))) (node (node (lf 122058542629014) (lf 1026919677798285319) (lf 13959299132) (lf 122058542629014)) (node (lf 69823216672815) (lf 123156979892270) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195735) (lf 139653010145358) (lf 123710025195735) (lf 123710025195735)) (node (lf 9408965512754617893054) (lf 1044959919931719728) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 188423) (lf 3178809) (lf 91268860657676) (lf 188423)) (node (lf 1433771) (lf 119855827861582) (lf 1433771) (lf 1433771)) (node (lf 15638143177) (lf 1135006070466052148) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205353373736) (lf 1080987070501879898) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 783705509597364358) (lf 3514795) (lf 118757188632596) (lf 783705509597364358)) (node (lf 417827) (lf 1135024762163740677) (lf 417827) (lf 417827)) (node (lf 14698569923) (lf 8855401025763917086774) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 1022431474018287628) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 126452897726469) (lf 104464611000356) (lf 3825410071)) (node (lf 1515577) (lf 1135039055815114757) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 126458870415436) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783927) (lf 90166597550112) (lf 17114783927) (lf 17114783927))) (node (node (lf 11208532131) (lf 100064618446902) (lf 118760007204926) (lf 11208532131)) (node (lf 1507504) (lf 8855401021365870575662) (lf 1507504) (lf 1507504)) (node (lf 1013431976714764496) (lf 981902372551442516) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326217) (lf 124807857881148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204817) (lf 3490115) (lf 7674521152677973508110) (lf 204817)) (node (lf 129754184581260) (lf 138547391594574) (lf 129754184581260) (lf 129754184581260)) (node (lf 51132727140365) (lf 1080987067951743028) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579048063144) (lf 9372063002007264231514) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940557) (lf 3309929) (lf 104463671476246) (lf 14026940557)) (node (lf 11363464596172608782372) (lf 1135026961791287386) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544200349672429617172) (lf 8855464076158700388406) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13577312605488510992464) (lf 15234875406) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 981880385338818606) (lf 8191246172719034187814) (lf 1269787)) (node (lf 136901614297269) (lf 1144052852273938439) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765570287955625001034) (lf 1144046255204073548) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 136904835801273) (lf 1859616) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15369412773) (lf 1035927976698888197) (lf 8560226107782356140102) (lf 15369412773)) (node (lf 46734412161093) (lf 8855464071760653877294) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134568226422340206660) (lf 126458870415444) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3326229) (lf 12751495230) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 13959454800) (lf 286739)) (node (lf 8486322021408760414342) (lf 119852807847941) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848774) (lf 8855256909476329340980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 1008926177660452950) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793767374980) (lf 3244369) (lf 107761669537806) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 131950321729620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 963870381587398710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941675) (lf 9150666049822886068324) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 3408249) (lf 11006148640) (lf 14161240211)) (node (lf 34638441930791) (lf 139653010145285) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881943) (lf 136347495546956) (lf 122610110881943) (lf 122610110881943)) (node (lf 203416228479026) (lf 1022407285433204758) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 10403111055) (lf 98961281417221) (lf 107764488110136) (lf 10403111055)) (node (lf 4228210715) (lf 95663149383726) (lf 4228210715) (lf 4228210715)) (node (lf 139103322218715) (lf 1144031961552699470) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105000063196) (lf 1022438072832983078) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1597603) (lf 3260721) (lf 16846143582) (lf 1597603)) (node (lf 12416524455) (lf 138546787221511) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 981883680853704756) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 9371972927815693402198) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887797105876965343236) (lf 3277145) (lf 101165002326036) (lf 9887797105876965343236)) (node (lf 16174686383) (lf 123159664312327) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898621072) (lf 1144014369366589494) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389501005) (lf 1022395190134030348) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 999920069864292384) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 1144039658134208517) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 1080981565829988428) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980582645) (lf 15234940950) (lf 16980582645) (lf 16980582645))) (node (node (lf 158331889188880) (lf 1080962874132037637) (lf 999920069864292412) (lf 158331889188880)) (node (lf 1564847) (lf 1144009971320078382) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 1135032458745249870) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 124806918275128) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3309881) (lf 7305793435686459179020) (lf 1237127)) (node (lf 11745452171) (lf 125351037091845) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 8855401024664405458996) (lf 6107537483) (lf 6107537483)) (node (lf 128108608659625) (lf 8486529214475047567450) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473615) (lf 3457381) (lf 936831191234117654) (lf 3288473615)) (node (lf 12148170899) (lf 1144031962157006934) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 8486484158687564480566) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735087) (lf 1022439170599796748) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 139646903238663) (lf 114360215797796) (lf 5972893717)) (node (lf 66524279136297) (lf 1144046255673950320) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454570648) (lf 139653010145356) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 124806918242336) (lf 2039929) (lf 2039929))) (node (node (lf 8338730055520019054755) (lf 100064484294710) (lf 7674737355146901635140) (lf 8338730055520019054755)) (node (lf 5570650179) (lf 8486484154289517969454) (lf 5570650179) (lf 5570650179)) (node (lf 123709823844560) (lf 1080981565829988436) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260685) (lf 120952923586620) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598057) (lf 3260741) (lf 936826793187606542) (lf 598057)) (node (lf 26941189316623) (lf 139647037456462) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 8486529193584326639668) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052578913616040) (lf 1117018066946818148) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1543675923) (lf 3457387) (lf 114359276273686) (lf 1543675923)) (node (lf 101716973740197) (lf 1144034161046044762) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 8855473083357955145782) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488242360368) (lf 1022407285298987028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269907) (lf 1035923580733145134) (lf 8191345251910836518950) (lf 1269907)) (node (lf 136901614297257) (lf 8043591159733843034158) (lf 136901614297257) (lf 136901614297257)) (node (lf 12765570287405265141786) (lf 117653516222542) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 9187586568371679461560) (lf 124805576097828) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 56628540153895) (lf 1080963975187660854) (lf 122059079008326) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 9298194936729743179822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 139653010145364) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 1044959921273897028) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1022438076188426328) (lf 1204357)) (node (lf 2751782949) (lf 15033008135) (lf 2751782949) (lf 2751782949)) (node (lf 1035937878814244998) (lf 98961281613876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394310) (lf 9150566962934502342742) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2885787659) (lf 3375445) (lf 120955809267726) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 136347495596039) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 1080963973643862070) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958059) (lf 9372063007504822370404) (lf 1958059) (lf 1958059))) (node (node (lf 46732801155093) (lf 3506553) (lf 11811553312) (lf 46732801155093)) (node (lf 30239992635415) (lf 1035953265466703877) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 119852807913548) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007251) (lf 1022418280549646358) (lf 2007251) (lf 2007251))) (node (node (lf 14966546575) (lf 98961684070407) (lf 8191345261806441168952) (lf 14966546575)) (node (lf 1414163271698956314) (lf 1026916379263598638) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 138553499295962) (lf 1117012562409111630) (lf 138553499295962) (lf 138553499295962)) (node (lf 210015244632126) (lf 15235072038) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 303109) (lf 3424565) (lf 78074720927756) (lf 303109)) (node (lf 15637749925) (lf 139646433067015) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1116991671688085556) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227497) (lf 9150666042126304673878) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1171471) (lf 3440987) (lf 1044916484390223892) (lf 1171471)) (node (lf 1974449) (lf 1026938371845161046) (lf 1974449) (lf 1974449)) (node (lf 6107603027) (lf 1026920777310175286) (lf 6107603027) (lf 6107603027)) (node (lf 16980484325) (lf 124803965255692) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782161559) (lf 3539327) (lf 15570108448) (lf 118209782161559)) (node (lf 135802505322647) (lf 1117019159478976517) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691760790363645214744) (lf 123159932780620) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980549813) (lf 1022413882771505178) (lf 16980549813) (lf 16980549813))) (node (node (lf 158331889188880) (lf 1116991671687872519) (lf 7969876249829001691198) (lf 158331889188880)) (node (lf 140200551833775) (lf 1026916379263664174) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587355) (lf 1135033558256894030) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 1022435875017654328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 139271) (lf 3473723) (lf 118756651761676) (lf 139271)) (node (lf 15906250917) (lf 126452897726542) (lf 15906250917) (lf 15906250917)) (node (lf 6107521035) (lf 1008926175378751540) (lf 6107521035) (lf 6107521035)) (node (lf 136904835915945) (lf 8855473103149164445786) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957261) (lf 3408231) (lf 90170020102166) (lf 5435957261)) (node (lf 1482805) (lf 1026940570868416602) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 9371927874227233570870) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194287) (lf 1130485979371716622) (lf 16175194287) (lf 16175194287))) (node (node (lf 84628054252200188107210772) (lf 95666437718062) (lf 120957285662756) (lf 84628054252200188107210772)) (node (lf 11511025036863824265240) (lf 1135043454465704056) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52233044189267) (lf 1135032458745249868) (lf 52233044189267) (lf 52233044189267)) (node (lf 206716306915384) (lf 124807857881120) (lf 206716306915384) (lf 206716306915384))) (node (node (lf 10773132748219717271556) (lf 963870384875814966) (lf 8191291225207982391364) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 9371927869829187059758) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 123159932780628) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 1859644) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3260743) (lf 90169483231246) (lf 1384583)) (node (lf 34637770711055) (lf 119855827861588) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139655) (lf 8855473082258443518004) (lf 44535523139655) (lf 44535523139655)) (node (lf 892971) (lf 1117019166458445926) (lf 892971) (lf 892971))) (node (node (lf 1812127763) (lf 3408241) (lf 127553416003606) (lf 1812127763)) (node (lf 134702591025317) (lf 125359358771207) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 9298239977124063477814) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507057856721) (lf 124804502355988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111123) (lf 1080959577141149742) (lf 101166881374256) (lf 14698111123)) (node (lf 16711622837) (lf 9297969756748374245422) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 126450682986574) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 1022431475628900388) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 1135007170716205110) (lf 120960238452816) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 9372026949020989390894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 1135032458745249876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 1022435875957178438) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 15235334214) (lf 548869)) (node (lf 127005875314855) (lf 5235113989) (lf 122060286967896) (lf 127005875314855)) (node (lf 47834058006599) (lf 819754093462863924) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616103) (lf 1144040757645852756) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1646725) (lf 3490125) (lf 101164599672846) (lf 1646725)) (node (lf 105015240155303) (lf 125351037140997) (lf 105015240155303) (lf 105015240155303)) (node (lf 61029271347279) (lf 9298239976024551850036) (lf 61029271347279) (lf 61029271347279)) (node (lf 811051) (lf 1144046261780856944) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3391859) (lf 101165404979226) (lf 10403094675)) (node (lf 1098979476296319124) (lf 136354475212805) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12617996333166656897046) (lf 5637783628) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 8892402629997261095088) (lf 1022435872601735188) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832279693) (lf 1135002772669693998) (lf 108863462883376) (lf 14832279693)) (node (lf 4228358195) (lf 1008906383766503470) (lf 4228358195) (lf 4228358195)) (node (lf 9224371956382669815962) (lf 981902372551442510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 208915598639164) (lf 124805710315558) (lf 208915598639164) (lf 208915598639164)))) (node (node (node (lf 1335431) (lf 3359023) (lf 16846094424) (lf 1335431)) (node (lf 3825541157) (lf 126452897726540) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1035926877187440692) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1080987070233444438) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3408215) (lf 936830091722489876) (lf 9597722763)) (node (lf 1369155862660497424) (lf 138547525812308) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12396716465226405969936) (lf 981884780365332534) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224444023323630321834) (lf 9298276032309361573990) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 3416479) (lf 972881979022753824) (lf 12147925139)) (node (lf 11437260579116744491030) (lf 1117018059967332357) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8191327264458147414166) (lf 136347495596108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023603) (lf 936831192509579286) (lf 2023603) (lf 2023603))) (node (node (lf 14966841487) (lf 123157382996020) (lf 990899676335603772) (lf 14966841487)) (node (lf 4228309039) (lf 95663149400110) (lf 4228309039) (lf 4228309039)) (node (lf 69825364418639) (lf 131956428636238) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555360443678910) (lf 1130517867491098672) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1613957) (lf 3424567) (lf 9395503116) (lf 1613957)) (node (lf 385067) (lf 117653516173319) (lf 385067) (lf 385067)) (node (lf 15638012101) (lf 123157382594612) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 9372081014206750490710) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961593105863934074886) (lf 3162463) (lf 107762072190996) (lf 9961593105863934074886)) (node (lf 434227) (lf 1080981567373705302) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 8043744286519220420662) (lf 14698602707) (lf 14698602707)) (node (lf 8523751535) (lf 124803965485068) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 117656804573189) (lf 101166076067876) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1144040758115811430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 1135026961187029068) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130743) (lf 1044959918455324698) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422855203) (lf 1144013269854748679) (lf 114361960628286) (lf 3422855203)) (node (lf 1556664) (lf 8043744282121173909550) (lf 1556664) (lf 1556664)) (node (lf 123710025179345) (lf 1135043453861691470) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227913) (lf 16845832248) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204805) (lf 3309885) (lf 8559955861018387841038) (lf 204805)) (node (lf 1062946280492531852) (lf 136348368306254) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 51132458688581) (lf 9371927873127721943092) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803273) (lf 9298239996915272777818) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879456911) (lf 3178857) (lf 10066821142) (lf 11879456911)) (node (lf 33538930286613) (lf 1117012562409111557) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544200349672429731860) (lf 1135030263614505014) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1974385) (lf 1022431474152505358) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 963865986695086126) (lf 11140562982) (lf 14563877013)) (node (lf 12416639157) (lf 1144050653250650119) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 1144040757645852748) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905641238745) (lf 120952923586592) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12148056227) (lf 123157517230134) (lf 120959433146436) (lf 12148056227)) (node (lf 1613893) (lf 1135030263077634094) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1135026961187029076) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 972881979761164350) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3359011) (lf 1022438075651555408) (lf 155659)) (node (lf 127005875364007) (lf 9060384844) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 1008906384169156660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208364209366475784230) (lf 1135043453861691476) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1384601) (lf 3457359) (lf 7305793436785970806798) (lf 1384601)) (node (lf 105015105872015) (lf 126452763508820) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 9372080995515052818484) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941731) (lf 9150621013826612281444) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3539315) (lf 127553684439066) (lf 12013723795)) (node (lf 1499191) (lf 138553498501125) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 125351037091916) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 15234924564) (lf 811091) (lf 811091))) (node (node (lf 14765211788) (lf 98961147199493) (lf 122057602613296) (lf 14765211788)) (node (lf 4093992987) (lf 9297978763947629002798) (lf 4093992987) (lf 4093992987)) (node (lf 68725718605901) (lf 1080981565829988430) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054703836) (lf 1130512369261789222) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597579) (lf 3522863) (lf 15235514460) (lf 1597579)) (node (lf 7046897705) (lf 136348502523980) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 1144013269854945332) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 8855464093750886432854) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 90169885884436) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 139647037456468) (lf 16174686383) (lf 16174686383)) (node (lf 123159329702032) (lf 1080963973643878454) (lf 123159329702032) (lf 123159329702032)) (node (lf 7584194637) (lf 9372063014101892137072) (lf 7584194637) (lf 7584194637))) (node (node (lf 47832446984211) (lf 3539325) (lf 13288128544) (lf 47832446984211)) (node (lf 105015777091735) (lf 1135032459349426276) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 123159664312396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 1022439171270885398) (lf 1859763) (lf 1859763))) (node (node (lf 122058542629006) (lf 1026919680147488820) (lf 990910671452045372) (lf 122058542629006)) (node (lf 12819292335) (lf 1026916379263615022) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 1035953265466703950) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 11811971120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3211577) (lf 96766418878476) (lf 319495)) (node (lf 1400995) (lf 15033475150) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 1144013269855010868) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404901) (lf 1117015867520909402) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3375461) (lf 120956211920916) (lf 1187857)) (node (lf 417811) (lf 1135024762902249558) (lf 417811) (lf 417811)) (node (lf 14698569875) (lf 9371909859828724056118) (lf 14698569875) (lf 14698569875)) (node (lf 7449927759) (lf 972854491970469900) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 136348502523909) (lf 8560172045895129923620) (lf 5972893719)) (node (lf 31339772813353) (lf 1135039056419192944) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930329) (lf 131956428636236) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781975) (lf 124805575901216) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 100060793061381) (lf 120959030493246) (lf 12013838499)) (node (lf 1597507) (lf 9298122879135705120814) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 123159664312404) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178765) (lf 124808529051708) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335889) (lf 3178821) (lf 82472901722126) (lf 335889)) (node (lf 1433647) (lf 138547525812302) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1117015864970772532) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855486620552901755048) (lf 9372081016405773746266) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14027202705) (lf 3359083) (lf 8117450180428713984022) (lf 14027202705)) (node (lf 11363464596172608782356) (lf 1135026961187028999) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1761367) (lf 9150611981338590085174) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 16845488142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6107127827) (lf 123156980359214) (lf 108862791794726) (lf 6107127827)) (node (lf 12416639145) (lf 1144052852877934716) (lf 12416639145) (lf 12416639145)) (node (lf 12765570287955625000986) (lf 1135043453861691468) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1121531563521933528) (lf 2056224) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412526037914533249156) (lf 1035927978913873974) (lf 114362497499206) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 9150611976940543574062) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206628) (lf 131956428636244) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162391) (lf 15235268670) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548883) (lf 3260709) (lf 15235416144) (lf 548883)) (node (lf 8486322024707362447494) (lf 119852807847943) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023060679) (lf 9150404814656219037748) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 8412697199984778100822) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1138699) (lf 3260753) (lf 108861181181966) (lf 1138699)) (node (lf 8781442908838841073806) (lf 131950455947348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 981884780365316150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958115) (lf 9298240002412830916708) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 936839987327189024) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 139653010202750) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 138546787237964) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 1022408384944848918) (lf 2023669) (lf 2023669))) (node (node (lf 12819062935) (lf 98965106835508) (lf 108863999754296) (lf 12819062935)) (node (lf 1414164371881738282) (lf 963865983540887598) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305051) (lf 123159932780622) (lf 15101305051) (lf 15101305051)) (node (lf 2089087) (lf 1022439172344627238) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 15571116136) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 138547525812300) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 123157382545460) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 8855473100950141190230) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1207006482650996740) (lf 3342681) (lf 882786895388966932) (lf 1207006482650996740)) (node (lf 1450153) (lf 123159664713814) (lf 1450153) (lf 1450153)) (node (lf 1080987069898621072) (lf 963870381587464246) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177957) (lf 1022398488668962828) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777044238889312262) (lf 3441023) (lf 1044956066809085984) (lf 10256777044238889312262)) (node (lf 100617327796375) (lf 1144039658604183652) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 1117010363385823308) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114405) (lf 16845553686) (lf 16712114405) (lf 16712114405))) (node (node (lf 158331889188880) (lf 1080962875541815348) (lf 14764703804) (lf 158331889188880)) (node (lf 17114325167) (lf 963865983540953134) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 1144039658134208590) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 1022421581366280248) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3359035) (lf 107761535320076) (lf 1368199)) (node (lf 11879669925) (lf 125353386082382) (lf 11879669925) (lf 11879669925)) (node (lf 5302214723) (lf 9150548929844295155764) (lf 5302214723) (lf 5302214723)) (node (lf 136905372803303) (lf 9150612001129799385178) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957263) (lf 3506533) (lf 10066591766) (lf 5435957263)) (node (lf 12282388643) (lf 1026940568519524357) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369429) (lf 8855419040162426601526) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449731119) (lf 1044959917515800588) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 810743599364210734) (lf 118758262374436) (lf 3825475609)) (node (lf 66524279136281) (lf 1144046255204073479) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117012018962432152) (lf 1035953265466703948) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 15234203680) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 100061195714567) (lf 8191246189211708604484) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 8855419035764380090414) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 827491) (lf 1117010363385823316) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 124809468690492) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 9529720846) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 117653516222469) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 8855464075059188760628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909421) (lf 1135032465456332900) (lf 909421) (lf 909421))) (node (node (lf 1812111379) (lf 3506539) (lf 8560280124589605617686) (lf 1812111379)) (node (lf 101716973740181) (lf 1144034161180262490) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 9298194941127789690934) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312604388730732592) (lf 1022408384810631188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269899) (lf 1035923580867362862) (lf 120957419880486) (lf 1269899)) (node (lf 136901614297241) (lf 1008905284254859310) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350227) (lf 119852807913550) (lf 122610379350227) (lf 122610379350227)) (node (lf 1121531562716496056) (lf 1022421580024102948) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 30239724199971) (lf 1116992772206690358) (lf 127556637229126) (lf 30239724199971)) (node (lf 97926681115941660810297348) (lf 9371981913024715604014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 1035953265466703956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 15235317828) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1022439175700070488) (lf 1335429)) (node (lf 3288670247) (lf 15033491532) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 98961684267060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 9298140915524447191126) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5033271307) (lf 3391829) (lf 122055320911886) (lf 5033271307)) (node (lf 1450033) (lf 136348502523988) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 1135007169977614390) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859787) (lf 9372081021903331885156) (lf 1859787) (lf 1859787))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 12348489760) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 1035953267547095140) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 15033073740) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 124804636573718) (lf 2007219) (lf 2007219))) (node (node (lf 14966841499) (lf 963869282075574277) (lf 120958627840056) (lf 14966841499)) (node (lf 1414164371210584090) (lf 1035923578652557358) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1826911) (lf 1135026961187029070) (lf 1826911) (lf 1826911)) (node (lf 210015244501054) (lf 16845684774) (lf 210015244501054) (lf 210015244501054)))) (node (node (node (lf 565253) (lf 3473717) (lf 7674512144379207122956) (lf 565253)) (node (lf 12416589993) (lf 139647037456460) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1135006070466002996) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 9298239994716249522262) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43433863553039) (lf 3473755) (lf 9932603412) (lf 43433863553039)) (node (lf 16174686377) (lf 1035945568885194759) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 1080963973643927606) (lf 6107619411) (lf 6107619411)) (node (lf 1941733) (lf 1022407284762116108) (lf 1941733) (lf 1941733))) (node (node (lf 12282159251) (lf 98965106622469) (lf 7674593222366639472676) (lf 12282159251)) (node (lf 135801968320663) (lf 1117019160485757030) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900403601495359512) (lf 1026940568519524428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16443547829) (lf 124804905009178) (lf 16443547829) (lf 16443547829))) (node (node (lf 158331889188880) (lf 1135006070465789957) (lf 8117450202418946539582) (lf 158331889188880)) (node (lf 17114325175) (lf 1080959575597416494) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 1144040757645852750) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 1130525564609478712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3506491) (lf 120955675049996) (lf 204807)) (node (lf 15906250893) (lf 131948912164869) (lf 15906250893) (lf 15906250893)) (node (lf 14698504387) (lf 8486484157588052852788) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803301) (lf 9150621008329054142554) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288604689) (lf 3424615) (lf 7674593214670058078230) (lf 3288604689)) (node (lf 31339638579237) (lf 1035947767908483077) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076821) (lf 1026943872557416502) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718439) (lf 1130494775464869902) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 95666571935790) (lf 122056797306916) (lf 10268893333)) (node (lf 11511308765289750364184) (lf 1135043453861691399) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52233044189259) (lf 1144039658134208588) (lf 52233044189259) (lf 52233044189259)) (node (lf 1693419987324829752) (lf 114355853721632) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10773348921001831055364) (lf 981884780365135877) (lf 8560226106682844512324) (lf 10773348921001831055364)) (node (lf 13624729795) (lf 1026943872020545582) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1026940568519524436) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 2056252) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3342663) (lf 7674593210272011567118) (lf 1646727)) (node (lf 61027123585063) (lf 15033073669) (lf 61027123585063) (lf 61027123585063)) (node (lf 52232238784587) (lf 9150620987438333214772) (lf 52232238784587) (lf 52232238784587)) (node (lf 909411) (lf 1135033564967960678) (lf 909411) (lf 909411))) (node (node (lf 3422740499) (lf 3441009) (lf 10335027226) (lf 3422740499)) (node (lf 134702591025301) (lf 125359359058020) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641470487) (lf 9372026953419035902006) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507057856689) (lf 1022421578950361108) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698111115) (lf 1116988374025961518) (lf 999895880608219184) (lf 14698111115)) (node (lf 136901614280873) (lf 9371756733043346669614) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956933029675210) (lf 131948912214094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 1044959919126413348) (lf 2056411) (lf 2056411))) (node (node (lf 88859811120682653817520134) (lf 1144014369366392837) (lf 122059750096976) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 9298276001523035996206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 1144039658134208596) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244315) (lf 1022438074980466758) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 16845946950) (lf 90119)) (node (lf 100617059360931) (lf 9060335692) (lf 122060555403356) (lf 100617059360931)) (node (lf 56630151028807) (lf 819754093865517108) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273252903) (lf 1117024657037197396) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1253521) (lf 3359055) (lf 936826793187835918) (lf 1253521)) (node (lf 97318524477583) (lf 125351037140999) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 9372026952319524274228) (lf 52232238784527) (lf 52232238784527)) (node (lf 614443) (lf 1135043460572610680) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 3424627) (lf 10335256602) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 136354475319416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617969311018801217558) (lf 117653516173388) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1085498367919390896) (lf 1022438071625023508) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10335977612) (lf 1144009971790233646) (lf 114361021104176) (lf 10335977612)) (node (lf 4228358171) (lf 8412535048407959912494) (lf 4228358171) (lf 4228358171)) (node (lf 1810525) (lf 123159664312398) (lf 1810525) (lf 1810525)) (node (lf 1711436585126035516) (lf 1022421580158320678) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1597575) (lf 3408175) (lf 999920070199853148) (lf 1597575)) (node (lf 7046766629) (lf 131950321729612) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 1080962874132234292) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 1117015867252473942) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 3424599) (lf 9932374036) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 139646433132549) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353737) (lf 123157516763190) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941613) (lf 9372063008604333998182) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3441021) (lf 12751192096) (lf 12147957909)) (node (lf 101717107957927) (lf 1117018059967332359) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 138546787287116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 1022431474689376278) (lf 2056403) (lf 2056403))) (node (node (lf 104463940632718) (lf 1026919677798285317) (lf 13153894460) (lf 104463940632718)) (node (lf 8523341879) (lf 963865983540903982) (lf 8523341879) (lf 8523341879)) (node (lf 1576312102422495310) (lf 136354475212878) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 1148555360443547838) (lf 1022435874480783408) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3473719) (lf 7674584201973245181964) (lf 1105927)) (node (lf 352291) (lf 117656804573262) (lf 352291) (lf 352291)) (node (lf 14564335817) (lf 1080962874132299828) (lf 14564335817) (lf 14564335817)) (node (lf 108807751456828358694338600) (lf 1026943874973335642) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745239183) (lf 3318163) (lf 108861583835156) (lf 11745239183)) (node (lf 450611) (lf 1117010363385823237) (lf 450611) (lf 450611)) (node (lf 14430134467) (lf 1008923976489680950) (lf 14430134467) (lf 14430134467)) (node (lf 7584211023) (lf 1022421578413490188) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 119855827861509) (lf 11006345252) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 1144040757645852679) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043081) (lf 1144034160575987788) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 10335576090) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422871587) (lf 100060658843653) (lf 8117540274411494113342) (lf 3422871587)) (node (lf 1556656) (lf 1008923975952810030) (lf 1556656) (lf 1556656)) (node (lf 123709890961617) (lf 1144050653250650190) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 104460248924220) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335877) (lf 3350935) (lf 81373390077966) (lf 335877)) (node (lf 129754184630412) (lf 136348502523982) (lf 129754184630412) (lf 129754184630412)) (node (lf 51132727140421) (lf 1026943872423198772) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803241) (lf 9372026973210245202010) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14026940559) (lf 3228009) (lf 7674701301061115166742) (lf 14026940559)) (node (lf 31339638464533) (lf 1117012563415990362) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544182333624451366932) (lf 1144037462869262390) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 62129856913489) (lf 1130525561790906382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 104464745218086) (lf 14564139161)) (node (lf 101717107974313) (lf 1144052852273938437) (lf 101717107974313) (lf 101717107974313)) (node (lf 52232909840411) (lf 1117024657037197388) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905641238713) (lf 127558583386144) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12148088997) (lf 1026920777309929477) (lf 122058944790596) (lf 12148088997)) (node (lf 55530505150531) (lf 1144037462332391470) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930430971941) (lf 1144034160575987796) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277077) (lf 1022435875420307518) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 1044959922079203408) (lf 286731)) (node (lf 6715398561535624495238) (lf 117653516156933) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 8412535051706494795828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 1144050653250650196) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646745) (lf 3490127) (lf 7674728318260832927758) (lf 1646745)) (node (lf 131404458745999) (lf 126452897726548) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 100060793241654) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056429) (lf 9298194966416557129828) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 3252619) (lf 936838887815544864) (lf 14161207443)) (node (lf 34638441930803) (lf 138553498501127) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441748119) (lf 126450682937420) (lf 119311441748119) (lf 119311441748119)) (node (lf 811059) (lf 1022401787874983958) (lf 811059) (lf 811059))) (node (node (lf 120956615032972) (lf 98964972601396) (lf 127555160834096) (lf 120956615032972)) (node (lf 4228276267) (lf 9371765740242601426990) (lf 4228276267) (lf 4228276267)) (node (lf 68725718556749) (lf 1117010363385823310) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105000128748) (lf 1022431475763118118) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1335443) (lf 3211569) (lf 16846127196) (lf 1335443)) (node (lf 11342766245) (lf 138546787221509) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 98961684283444) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 9150611998930776129622) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 3211609) (lf 91269397528596) (lf 1155085)) (node (lf 11879702697) (lf 981902375571374166) (lf 11879702697) (lf 11879702697)) (node (lf 131955422724240) (lf 1116992771199713334) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389501029) (lf 9372081028500401651824) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256632912558071889926) (lf 3359103) (lf 13959299104) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 1135032458745249799) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1026938369496236108) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 1130525562327777302) (lf 1728691) (lf 1728691))) (node (node (lf 122058542596238) (lf 1035926877187244037) (lf 999917870841004092) (lf 122058542596238)) (node (lf 1564855) (lf 1116988373153202222) (lf 1564855) (lf 1564855)) (node (lf 15101321435) (lf 1080989262411497550) (lf 15101321435) (lf 15101321435)) (node (lf 3195139) (lf 15235153968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3227961) (lf 101164465455116) (lf 581639)) (node (lf 1400971) (lf 15033024519) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 8043744285419708792884) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 1135030266030424154) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140973581) (lf 3391845) (lf 127553281785876) (lf 1140973581)) (node (lf 12282405043) (lf 1144031961552699397) (lf 12282405043) (lf 12282405043)) (node (lf 981902380672499858) (lf 1008926175512969270) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449927727) (lf 1022435872064864268) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 138547525812229) (lf 107763145932836) (lf 2214797333)) (node (lf 31339772813337) (lf 1135039056553410672) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117015867454570696) (lf 136354475212876) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781943) (lf 124805710135328) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 100064618463286) (lf 122058542137406) (lf 12013854883)) (node (lf 4765294659) (lf 9371909855430677545006) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095056) (lf 1026938369496236116) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195149) (lf 118753900298300) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3195205) (lf 84671925010446) (lf 598033)) (node (lf 26941189349415) (lf 139646433083397) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 1135030263480287284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 1035953273654001764) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 936845489248256140) (lf 3391851) (lf 107762206408726) (lf 936845489248256140)) (node (lf 11363446580124630417428) (lf 1135026961925505114) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775721043) (lf 9298185933928534933558) (lf 52232775721043) (lf 52232775721043)) (node (lf 111225344864161882050265136) (lf 1022399588717477908) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6107127819) (lf 1026916381478387758) (lf 114360350015526) (lf 6107127819)) (node (lf 12416639129) (lf 810743595539005486) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287955624935450) (lf 1144050653250650188) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1121531563521933496) (lf 1022408385884373028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368103) (lf 1080963973643681797) (lf 118760544075846) (lf 1368103)) (node (lf 55531042086981) (lf 9298185929530488422446) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568224772871192612) (lf 136354475212884) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211543) (lf 16845881406) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 16846028880) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 119855827861580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 9297978767246163886132) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 8486484176279750525014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3293521) (lf 114358739402766) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 136347495596037) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 123157516746806) (lf 1712209) (lf 1712209)) (node (lf 2056431) (lf 9372026978707803340900) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 3449251) (lf 11140382752) (lf 1220629)) (node (lf 31339772698647) (lf 139653010145287) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 139646433083468) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056437) (lf 1130494776001740822) (lf 2056437) (lf 2056437))) (node (node (lf 14966546583) (lf 98961684070405) (lf 114361557975096) (lf 14966546583)) (node (lf 1414164371881738266) (lf 981880382318805038) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 16980353243) (lf 1035947767908483150) (lf 16980353243) (lf 16980353243)) (node (lf 69826438225983) (lf 1130525563401519142) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 106501) (lf 3375413) (lf 7305550241306580729868) (lf 106501)) (node (lf 11879653541) (lf 139646433067013) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 1035926877187457076) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 9298194958719975735382) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155211) (lf 3359067) (lf 972858889278554132) (lf 1155211)) (node (lf 16174686377) (lf 1026938369496236037) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 981884780365381686) (lf 1728595) (lf 1728595)) (node (lf 16980517101) (lf 1022399588180606988) (lf 16980517101) (lf 16980517101))) (node (node (lf 12282175639) (lf 3473791) (lf 14764703776) (lf 12282175639)) (node (lf 105015642742935) (lf 1080990361923141637) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 1135024762163740748) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114357) (lf 124804904779802) (lf 16712114357) (lf 16712114357))) (node (node (lf 19327623192) (lf 1080962875676033076) (lf 14898937916) (lf 19327623192)) (node (lf 2089151) (lf 981880382318870574) (lf 2089151) (lf 2089151)) (node (lf 140202699612375) (lf 1080990361923141710) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 1130512370469748792) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3391803) (lf 108861046964236) (lf 1630343)) (node (lf 11879669901) (lf 126450682937349) (lf 11879669901) (lf 11879669901)) (node (lf 6107553867) (lf 9298122882434240004148) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404841) (lf 9298185953719744233562) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731789) (lf 3539301) (lf 7674584207470803320854) (lf 2214731789)) (node (lf 12282388627) (lf 1026940570734198874) (lf 12282388627) (lf 12282388627)) (node (lf 51132995624981) (lf 9150566945342316298294) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194343) (lf 15234859020) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 819750798618968110) (lf 8191345250811324891172) (lf 5972959257)) (node (lf 66524279119913) (lf 1144046255808168048) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454455960) (lf 1080989262411497548) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 206716307046488) (lf 104460248924192) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 55528894275619) (lf 100064618512438) (lf 8560181070686570725444) (lf 55528894275619)) (node (lf 13356277955) (lf 9150566940944269787182) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1135024762163740756) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 127558583386172) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3162439) (lf 7674584203072756809742) (lf 1187975)) (node (lf 25841409253391) (lf 117656804573268) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 9150611980239078457396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 1144039664711090276) (lf 893027) (lf 893027))) (node (node (lf 3422724115) (lf 3285391) (lf 120956346138646) (lf 3422724115)) (node (lf 99517816152213) (lf 125359358771205) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 9371981917422762115126) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192074449) (lf 1022413882368851988) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1794203) (lf 1080959575597105157) (lf 122056931524646) (lf 1794203)) (node (lf 12416622761) (lf 8855247898978539700270) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350219) (lf 15033073742) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121530463204868280) (lf 1022424878559035428) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 56628540203047) (lf 1135007169977434117) (lf 118761215164496) (lf 56628540203047)) (node (lf 125907571876035) (lf 9150666020136072118318) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705543946405) (lf 1080989262411497556) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326231) (lf 16845930564) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1044959922616074328) (lf 1597573)) (node (lf 3825541159) (lf 125353251864652) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575462789254) (lf 963869282075770932) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8781695141208057757862) (lf 9371927891819419615318) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812062219) (lf 3424597) (lf 127552879132686) (lf 1812062219)) (node (lf 62125695688745) (lf 138546787287045) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 1144014369366573110) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859755) (lf 9150666050922397696102) (lf 1859755) (lf 1859755))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 114354578489376) (lf 10182981044251920580612)) (node (lf 11437260579666835947558) (lf 1035953267681312868) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 135804653068439) (lf 125351037141068) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056439) (lf 855766399216762902) (lf 2056439) (lf 2056439))) (node (node (lf 12819030159) (lf 963869282075574279) (lf 122058139484216) (lf 12819030159)) (node (lf 8389107765) (lf 1080959575597350958) (lf 8389107765) (lf 8389107765)) (node (lf 52232909938767) (lf 1144034160575987790) (lf 52232909938767) (lf 52232909938767)) (node (lf 1720444884026638398) (lf 124806381404208) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1155205) (lf 3506485) (lf 81373255860236) (lf 1155205)) (node (lf 15637815465) (lf 5637783557) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 1144013269854961716) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 9372026971011221946454) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 43433863536651) (lf 3490139) (lf 7231979442191768993812) (lf 43433863536651)) (node (lf 16174686353) (lf 1035945571099918422) (lf 16174686353) (lf 16174686353)) (node (lf 5839151171) (lf 1116992771199762486) (lf 5839151171) (lf 5839151171)) (node (lf 2072813) (lf 1022408384273760268) (lf 2072813) (lf 2072813))) (node (node (lf 14429642899) (lf 100064618266629) (lf 8560036937906308562980) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 1135033558256893957) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601361141784) (lf 1035947767908483148) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114800375) (lf 1022421579353014298) (lf 17114800375) (lf 17114800375))) (node (node (lf 1335331) (lf 1135006071070359604) (lf 8117459209618201296958) (lf 1335331)) (node (lf 17114325167) (lf 1116988373153251374) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479638) (lf 1117024657037197390) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3383707) (lf 1044959920468590648) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335879) (lf 3522875) (lf 122055186694156) (lf 335879)) (node (lf 15906152589) (lf 131950321729614) (lf 15906152589) (lf 15906152589)) (node (lf 14698504331) (lf 8855419039062914973748) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 9298194960918998990938) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5436088337) (lf 3457383) (lf 91269531746326) (lf 5436088337)) (node (lf 31339638579221) (lf 1035947770123173978) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 1035951071812173878) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 124804099702798) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 95666571952174) (lf 127554355527716) (lf 12416393367)) (node (lf 94300641405253634983526424) (lf 1135043454599921784) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52233044189211) (lf 1080990361923141708) (lf 52233044189211) (lf 52233044189211)) (node (lf 1693419987324829752) (lf 124808529051680) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 88255274414891845003001860) (lf 981884780365135879) (lf 114362363281476) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1035951071275302958) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1035947767908483156) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 1022425979815510078) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187973) (lf 3375437) (lf 91268994875406) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 15033475156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139599) (lf 9298194940028278063156) (lf 44535523139599) (lf 44535523139599)) (node (lf 909387) (lf 1144040764222718054) (lf 909387) (lf 909387))) (node (node (lf 3422773267) (lf 3457393) (lf 90170288537626) (lf 3422773267)) (node (lf 134702322458773) (lf 126458870415365) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 9298276005921082507318) (lf 47834326425623) (lf 47834326425623)) (node (lf 132506789224625) (lf 1022425976996937748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094669) (lf 1116988374160179246) (lf 11811651632) (lf 10403094669)) (node (lf 16711622825) (lf 819750794927980590) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 136347495596110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 15235055652) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952419553286) (lf 1144014369836744758) (lf 127557308317776) (lf 88859811120685952419553286)) (node (lf 125357547602052) (lf 9372062977818008420398) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003056068993060733092) (lf 1080990361923141716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277083) (lf 1022439174492110918) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p40582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16946ce4b8d874e0ea45c651e38d2e4d4a1fdc0270bca17142e38a3507f629b455283ef0b4616248f149a98d2e26a432e935385761c0a4d4d3510d2e4d3c4d4823d0cce1c0a9a8c71f0d2e1c5c3328701135b111c3b649a9a69e4d444d693551fba0afc4d449ada69e4d4435086970e0e4d5c7ee837b073e4d4a4d4c37b135a49341cf89a8935b0e7c4d65357965a2cc404984a91ce94d565968b3126694d4e4d689a901264cd405c8266a6a30e049a7c2bb07954d360b3876ea697102c52a4adb8f9e247c3f74ad795b62b5c04953498b42168c6c45347913613929a2c835037a231c404534380ea07749a0c8110f851f1e3e3811f11ee1f9a943c075250e22ca99fc7c5121e224a409c90f10254cf60738092a677059c049533985660f2299bc5a31b214cd615f82bd01254cce0a581590a094cc69749214a65b0e649638572a65713141ef8418a647088c0ed531b8efa16042bf869926354c6698885830d4a1334265824f049a00d2963c85f10d22302959c77b0e8e1b743d25217874e1e72453c917114d0e261c486bf191123be36384990d1223bc247492f9196223a479c0ed0125237e434885e8713237c1c4932319150e2646f859d0d7a31dc2ea8c290d72320c35386930d161b143cc892f126e24d495989311202245c63088f9124222344798845120e1e0c6368c3b265616ac228849918aa1a2437884930dd6123c1228389053a02ec313840316f21c4c14a8c7d241a13fc0f783251829237e614921719164cb498c89291242240449888df125e4b1a997c2ab05254b1e35c8c830d8a1af463b85d50d261a2c3cd83a3074e0ea460a8b7905564b1c149532d8b1e3122995c3a307522de4994c2ab078d485e347868b242d4c9e42393259202237a90cc5b524314a9634492a510b54a861d392a0a64716d463652c783de08349638c7ca64324bc3cd531fa472248298ec6ed053a0a4a98dc7230f554c663538780a62f102c80253159242221e4988886a553175c95453138d961e62988c69d0e56160a987c40b0c114c3635b878ea6171114049530990021fee48e87faa60f201c982d28700e94c0e402884f921e213a477c8ef124a2222429c8c710a54c06309866ea5ff04dc04952fd8d8a1e6297dc6db0e0d4be64798688a5ef1b643d149238b261e4438d857c8f6f1edc49152f589321bc2979c6b325651efe3df89210f0522de45b87bf25e324843c052ef926222da976c6d10f3d4bae36c87a8a51301d49448362a5d319e43c052e798524b4c61d52e58696154e14e83c28a9f153c04785528a571d440a083488a4b14ac3918524a5c71b4c1d5879aa5c31e0441692df8d961e6a306c5d70c191e2e359878aa5bb0eec3d252db846a08bc2fd52d98bbe178c10852d786de0f12476c7bf11da1a2296ac5b30ba1209e344827f11de249441348bf85660f1a3ddc7bb117d4b4e359858d25a3168c3c089210f7e24bc91452cf896215aa45cc92511714b3622f845d00694b2e24c8474a5931e64258c4b111714b1e313860aa58b4ab449a52c38bc2178c01a52c1898a16e42c252bf8b4a1e6295ec9291107240444152bb8dda4ae6491892511f54ade90888f8a56b12ec2c4856aa56724bc3df89210b1a1e02958c6c50f35215e3a88141068520b694a892e8f73175c42b885b0f6e1ee441388db11e60a0c416860ca55f1cbc296482d89161a223dec7bd10594ab648b88dca557091413f521ba4361a22954c40b0c1922a646f890111514a463d0929104fd4a9e34488bd254b240447952a38576098a950c2c707294a7e12282c707394a7625c8502a53713143a885b9028214b294cc56b08ea22dc498887ea52f22dc94ac931124120ae480882aa52709141d482830f424a464158901126d4a3e10786df04254a360818128a5170d8403a928990a24a1e47b87c68c230f5c20d428980aa184414482108617010c11781cb03d90c06180871d06154a1602a8231050a083a941c14f01ea04740db92818fc649fe48f8802a4fb13142bf527b81ae06ca93cc109020e1cc293bc2cf068548363a7920ca4eb10ec25752738e4a1cbc29152718082058c04952658c2610fc932526f8e7a0c12935c05724d549b6118822f04c549ae1ee8418a4cb0154932526980aa08cc049526784520d6a932c21300661072931c43b0965498602b843f0125497e89d86e9225d49762ef877b0e8e1cc2408c91f1021496e11780550396084a92cc28500aa08c410a4877923a21da92bc77b0e7e494a92ac5b50b99494e37083b50f4949463bc86bb0e721e3a927c7790b321ccc3c8524d86fe0e04049524b86e249261d683c4a48f112404952458972490e920878912421efc42a8903072a1a1438952418cee19ec3898395247f241c48b8858a47b021c2a8417d910a1a243dd88f482f705ec0be8034a47713143be858508ba106a91cc93110a948de163839d244a1e6a91ac4f9091d12c63db8932895712ac04584b0a46705040d852318d7e099a917c1410a4d48b62ee85f8a45705040d552298da21e62913c37b060948964999223924a215a910c2c50729487e45b88b90f7e1edc49089330f0219d43cc521d8d1224cc90dc92511dd48663bd9217876e1ea290ac4bb0b1615aa909c3d708721cd41fe5211926224ba907c7bb127148362ef86df041a188a335c74b0f5519a633480910cd5) (q (ReplayFast.packedGroup 6 0x1dec9c9533f8ef64cfa803c5df200d0fee3bc83faa657015c99552eb8ef64baa986c77926194bde3bd92f6851308c4144528f80aa4a3a96dc5dd25b54a36020928c8c23015c30852bf8da24afa960c77d258149f63be927ca4cb08d493252538ef6494a107c055041d084602a821084270154109421780aa085a20ec0570839108602b84208837015c20d441980ae106220fc057083d1e9e3bd87a68f4b1dec3d247a98ef61ea23d1c77b0f451eae3bd87aa8cd71dec335421580aa08522c0c77d0b0115fe3be857e8b0b1df42c2457d8efa15f22c1c77d0b051e463bc879083a7178c0e943e38bc20f8a065c0510195188e2ef86228287014c0a14129808204a22fdc5dd0bf517fe2ee85fe8c43177c310461f8bbe187a30ec5df0c39186e2ef861a83db010c0f643f9808a0fe21ffc04507fd0ff602283fc8803011420045fd8bba17f2300c5dd0c011e4e3bc87928f1f1de43c7478d8ef21e329d3c043274d17e635a85f8a6231df498852d980aa4b62909c04524251eb63d68016a77f01d408e87e30f854ef60fb862d22f14eee20e85e107be1cc2264c4c7099200d29dcc69f277122be0a9803d115d4ee634e80ad2585483e365860a911f1b4424987a1241e223a9dbc3dd08354ed6028805505294ece39a865d0ed94ec602b8524a75306942e8522f8b6648ba1bac37527514ebe6d485a51c5145a68b491e8a25304e42a493aea22344a42f49110a75f1d0c292852708760f7c20d47779b52168c72747758eea1c543bb53ad8e52174a9d5c43d08860f8a394c54b0e514ea61b98092a74f01ec01281eca74b014c02a8348a7470eb41e4539d8bae1b3c9ce51e38e8a478a9d0c3a927354e7e15d9032a73b07dc305539b8da64c829ccc71b0a1e1dc29cbc6af0baa233441b89210bde0bc42708788a72b1abc3c153938e7e4cfa9c8d147217a0b9c8c8538f88ae4852910c24524414e360f7938b853a09fa9c4c655270f1b5c38153218f064a5694a9320911b240444648558b421e623dfc7bf10a922be26f88aea2d345a430391d8a70b0b643985383848a0e941ca5381857609aa9bdc04100864d7a9bac83705d54d864df935f86f60c029a8c69b0e0d48fe91f8712904b24c4412534184363e62773c0751dce02d299fc6d90f49478e1b883af068140ce1b8902f875e0f22812c93110aa0e52803c6d70c393fde2de92f69f8b1d0c2a1876c9f7b1b6c159870291bb0aec46e4fb786e21d143b745f98bba17e246ec03f008609aa445c93324460e5234bc8dd122e222a2fcc7350cba17e21fdc3fb007e010c8f186a10d2e1bfc13248d39202234a34bc69705761c1a3ebc049123a1f5c0614fa9900e06ea7d0c6cb0c111f1648787c500e93e7644c81b510ce202a7cbc4a3267e01d279ac0752682076a4d4c8d1122e249a393c15f01250fee4d491e307f61c9c34b870726a21df43bd871f0e2e0afc99a924d0ee215242a690329e470a141084edd83764d8429e4edb915a1fb648e87ec8e53153404947278caa18942ea805100ae1ca43b58edb1dba1c9a482c925120a1c4a76ed017200e120c77647278e4e014c02b871f0a52291c81284f9200d3b6e0298f348e530154029877d0ef61ca438f87170ee20d1476d8f351dba0c5c7e24edd80aa3e7276dc52f140627844f689cf0d96168c4f2854313b612f420588a887f726a41fd91e326a23b7438f87171db61dc437f8f2324991f1e3e380749f1b06d4797d35f0fe13c8e8128fb10e4e1c7c350869700a6014402a80571e6a3bb47ce8295200e14a413984f912cd22be78b811f115e1f8e48f87e29dbb4d444d491e307f63b6c07584a91db93c662c68d529e2f10bc29f4edd8bca409476e8ed89dcf4d543e14ee3900a06f276ec77d0802166c7fb902f09b611b468e4edb8bca1df476d80eb095210042cd902f1fee3b64236937d1a753b6e3b586ff0cce1a8434b93750a9a17142a1937124c2014c0288055052a3b747718f191e5e3b6c7918273091a257a771c0511f1a3b8c78b8ee69f1b3b74029871f0e5201541a286970d42014414a8f8d1e2e3ef49bd8fa89e2f140478b4f8d80a61c7c3948055068a1a5c3508051052a3e849bd8fb69e2f1df43bd8a4715a6168c5574edd80aa01440298edd1e2e3e347cb8501091a291a9bfcddb0b1e34ea9bec58d0b1634729bad3750d2e01443508055052a014c38f8729068a3f147d88f351dda3e749bdc31704e625629bcc0f302614dd63be877b01261524819c5bf20661dec9ba9377a6ee36ac2cf8e2aa6ef16842d18d86a6eb1df43bd93739ca24dae6ca85a51c250fee8f186550cce26a49a8869705761c1c9b583fa9fdf393c6a885891be10fee7f783b30e3e1c5c3b8877b0efa0fec9b8937526e649fe07384ac8f9f06cc93f87cea6eb4dc45f253738e3e1c5c3b88fef0ef61df41fd93731f3a3bb41398fb0a6e70ebc10a53718a9a4dbe254809287f72bbc5b683fb16213fbe7f783a307914db61d28c00a6d7478c15d8667135217949a886a106f64dac926802503da098a9b5c6970e0e1a840758266a6d30b141638c16908b245c4224907922e241c3894839924a20e2458c90f11614d9e4009365923a1f5a9b1c1b526c322c49afc90f10094d761d28d029153140c4548608a6b7167c6e453598b1235c29abc89126ab247c3e75337a6aa168499b53559c3a) (ReplayFast.packedGroup 6 0x181c80f54cb89ba047aa64c7c3118a192aa63d3f90f0953162648526a9874b7c96288fea9831cbc29354bf848a0a02894c439225152f64648934a97707040ed54b98806142aa5bc82d0f0952d608e87e30fdd52ce36987a0a9630b0ca2f54af844e4c12a56c6b1291552ae2298476a92b1d14a4a54a9841a0d229abc0db094a4d5c05954a785860c82a4ac7372929529635f878ea5231b4c94854a383aa17b2a50c2c3120d527e343839ca4df0d94167926ea93b0e7c910549b86e20f12432c3a110ca1ed2481c74b0dc2240aa4cc73b0f1d525e16a8210a92b0dac3b854938496099aa48c24b0d49523e06b80b4a91b0e7c5bb548b87de17baa44c1eb0611521e22b86d509294f8e39e93e2a90b1e04416879c912f139444e8932906b20d444b54838a8651baa40c73d245950ae39a942aa8ff1a0c2b5547d8c4a4e72a3dc89d114951e63598d4ca8ef07dc18f54758e7e1e9aa25c6e1289551ce3a08622a8431cd4a1054718e825192a37c74328c951b639a9434a8d71cfca3254698a621412a33c6b327b9519639b837b0ee1518e0f585faa8c34b149ce532783ee4e74993831ea8bf175c483545d91921d6aa2dc24b0556099aa2cc7cb1241515e38688eaa8ab10d4a29c0df28a34c1c0d952278e6e489aa27c4bd0976374aa26c67d0f31512e1da87aaa89307aca23c6bd0c01511625c84e2a887227c464890709ca0b7c3ad5441926650fe3db8780a87b1abc3c0543b83ca098aa1cc4bb285d50de2ca85cca8571d04a1554358c9e1db2a19c3db07f150c63a386dd0f45487e90f856b0cf219fc3c0882d0f3150be2c59331243e15ac499942e91270dec3b7486990d2224aa17c67f0f3150b631284030c3550ae32792daa83f465427c90e2a5b7186c310868b0dbe4b6ca0f820ea85318942978756a84f20b43c15425914624aaa11c0e7052d50863a0864f0eda1dbc297837f0a06100c30d86210d164a3ca0fc1cb0bf550761eb8418a8134fb42989215080622eca04861aa83712f429893faa833152c32c876ca82f44bc896848320e950560e79413846a083a03ac87500e9504635d87390f19503e21e843f0ed9503698787572817236448854099192501e3128756a80b44c489684f921a9500e49988b9278550064828932a7ff0d2c18153fd8f7620329fdc3ef25f14fe63db8912a7ef125c24753f5848219b29f9c6290eb14fc646488baa7df1f0c41081f8a7db12f4298921527d7140c45388baa7d308843e2456fa7ba15ba9f3d13b22621d5488e42a78f8620d415353e58c524a4e3589292a5f3162497c8f22a7c707ac18153e1926622e479153df90de0fc29eed2970f114f6e116821f12194cc645c87b726614f663f687b285630ac41578092a7af14bc3ba53d5876a1b843d453d3858a0e729e8c5eb279f138c9e6c8a311a94f2e3598780a7931d2492953c7a52e1e1245bc6b30b1a22dc9e1538188ae4e0490a53c5911a22f29e1c4bd0b1a4e66229856aa70322f4249c88d09254de611f866ca6e312ec991c4570ad54c6615c82b501254be627192dd913e22ea95ac7c3106a0aa294fc5ab098a15f2949c3ef0bd548ee3578788a46f09141ce522f914e140a907c58b266145c68b8860723dd44a61eb841c9fef486c46d4fa18a621d5a791c45325691ee636a87b89dcf00dc77349318efa4c62477c45111dd249603c91289153175c4544923894e4dc248fc77d124524763699292922f015c91d49158b4648a2487c3a7246d24362eb920e92171d4491749098e464e62481c77b25b92406025937891ff175c7d048f78ef63fda47ac6b9270123c602a8f2291d300ec99148e7874a4a7a2f5c5d50bd5047601c811c8c13175c30441e1807607820eec03b03b9077e01d81de83b700ec0ed43f3807a0fca1f8c03d07e10fd601e83f4816300dc05840b3806e02ca05ac037016904ce02581328263012c0984135809604d2097c04b025d048601c81208183012406040c38092030a062c049018907ee02681fa83fb01340fe41f9809a07e2091c039024507fe02681fe823f00e408f440f809e103a208c04f08211036027840c8827013c209460b8bae182a44ec9251139233e49288ce8f9724c43e541c99262072246cc93111b1005e47b801690e723dc439481f91ee207a40ac8f710291f4e47b87d2919723dc474483391ee20ca3eec8f70fb9225647b889490f723dc43d47b1921e1ec243cc90f11cd21c64878870903b243c40e47f1921e1fc23f2c90f0fc921a64878878909321a4424484190d221021eac8cb07a922ae46588aa9147232c451488591962212475c90125f1234648088fe9193245c48a483b922e20ea44fc917113d231e48b88d090cf219c464487590ce21d245ac86711692266433889890fb219c43e48c5918e23aa432c8c710c920d646388349043231c4104817918e205a3d7c91f0f5d21be48f886e90c3247c43047ad923a1eb2435c91d1189206648e88188e272434389480d92161c4a3fcc9090e251f2e48187128d1323d434447c991e21a221eac86b07a9072640681c882b71fe40ad40758f9601d23e1c7c900e91f063e180748f671f0403a40178f66005a3dac7b5002d1ec63d880168f5f1ebc00b53c187de1ac423b80af04d207542f7485f90be21a449d87a08bdb17542f645ef8baa17ba9dbc057276d4eae2f093aaa727))) (q (ReplayFast.packedGroup 6 0xc2c83d85e905ce427c84287672a75017626f84ed0012017403082db02421fac45a853aa60326ac027909500b2145484c8335009a41fc94682ff05fa1cdc39e907b210a26ec8498b27213e3bb611a9300964f1d542f48b2693770f5c1fe49ab809e425402c8515213214742768335009a41fc20a843f087610e492d909f212641ec2f4864709be419c946873d0ba22bea323c00b00ba018429d83f50c2f21cc4594059866a013483f804f212a0164932909f0c8e42644d5808f012210e40a19093005e042c081821320de419c30b84df15361d54842953b05b64a0c83a49ab8c8e42640279095009a41fc932909f1356050c0ae815f20ce42143ba87551536137ca0e909293570cd40279095006200bc081841d20ce185c2fb873d07fa424c26f8a9b150e1d542f4908505f641ea2fbc335009a41fca9d90850eaa2a6c4dd84df05ce424c83d85f707f9185e0279095009a41fc30b87150e6e484c39a95c1212641ec26f85e9150d191e0279095009a41fc932909f066a058421e81430aaa040c39b92130ed21cd48339093210a0c2c30cd07b05ce17a44d54335809a41fc02790951dda3bac32381610a2a10f42aa8335028600c4aa3861908390cd6029833d066a0cbc3b786132775191e32390749dbb0f7c20c4647809a41fc02790951dda3bac323851b0a421cc419a81cf1dba084c10b82310466570e1d983c89dbb013c84a8eeb1dda148428d873109da4264026907f0012016c02e86132b86427c76e8755210a54ec16d82f520ce571e0dd88030fc6047276ec05b00ba018476e4647a132013483f804f212a016c02e805f2b8e180c30986192b86427c323830d065e42143aa95cb86c23b8e4278ee28c8f3bac7769547009a41fc027909500b60174030805f2b9642143aa8a9b0286023c0ae90670376137c402909310f20f5c32385e507f9572e0af953b02860b4c0878730ab8f4264026907f009e42547768eeb2252424cae395cb24b6499483d85ff213e17a45438ab90a622c9aae5c33d066a1cc4ae4c3df0841571eae492652b8e057c3ba55c9867a0cbc3b855c78286499401787752b8b08cc10955c38c2618643b6528d82ba4a32ae0c1ed061608ec30e54138c46504c30d55bf8c0208ec91655bd81da0f1a0d8c05300a206c2addc4bd243d56e625e8572ab6f517449a55b587de560aa17c4bb0b4650baaabd5571221519e9e1858d28cd509ea1387988e174cd4384c70b0d161c22ad9c5d7261d56c6399930cab5f4a5c2b855ad8f024a5c99155ab8f024fe43ab55a9805e083a31cc2270c71569e2db87aaa81b1b1c2eb862d2819569646c8920ab4724a446886eaab431314291559f8c6e1d5a98ad3150f0156762d5927c905f036415180b126aa20baacdc79b0d020e52accc83b1192241c17684d50eb5565e3ac88c911f956563a6861aab27193436b8700ab2315142e8558f91d61fe2ac6d4bd0f35562e4898758ab1350cc1fc83d70a45561e46988bcab0b560423b55838bd611bcac0c88511a90b7e16f87ca8f4716b43d1557f888a1002abec2c30f9555ee49b888d091d55e620588a8aaef1dec3a59575859e1cc2ab9c6252ae30a74376556f8396083aaa9c6c50c6e554c3cd53ff926e24d446988c90bda1d640ea93feaadb1c94181555baab624daab5c1eb0d7a098aab4c8cf11f5246e48d8934aacf112425955658c6e17b4ab08758aac718dc2f55561919e244aa51c8d32945557e1698125060955760939318aab723443765559825649daaabd2110f3155561cf8782a8c71af4a315553a56e1baaaa8c66711ba024a086c10d021e1d943b08730aa9f09ec0fc554d81a206caaa5c2e703b555260a19547821e043439847df881a21f43ef554584a20824aa1c6df052551ce33694730ce53e7606f8f9d0941550608e835b0fd3214c3f4553f8c0e07eaa9ec0df1dc554ee0af8233065e0e0aa9cc7ed025d1bee06b8037009603cc3e346f78df61bdc3525537a6c614eaa9ac2f9025154ce35a866eaa63171c383552f8e7a1802a96c87d0fed4d0e36e87aa8c73013401d81c1268607ec40c880f0f6618e40ee552b87e221d643a87d4aa5304bc00981f8aa4f05dc2bf5525887e107aa91c6e924154d0e01d862f0c4e4d0a95dc6ab2575548621587c4a55f1d440a092af0a55547e3a786df041a1872a8ec6910d46098aa8dc6bf2a331cec3c64347844a00ec025814b26090cfe1a38725067d545e0a980f309f204caa8ac0270125544e99287f8aa2317d41fe411182221cc2a87c0f3023d54360e681ecaa17171c2a855098be607b2a83c00d01610cc628a941c86530cc41948730aa0b204c3e880b0aa0703d408f5501827e00d2a7fc653261553f628e8418a9f71fbc3f1811ea9f3003405954f781e6047c3f087ed120153d640c880ea9e7205c3f454f1862e07040fe54ef87ae44a432783fc8fb34d543ec47fd81f605c409887f10ff953b6908879aa9d71cb43908344a9d3539c47589370f35539e387888b91161e6aa72c23703d94aee95d8780a9c71d141a0530b808a4c2aa70c5f50801537e2c58e48923723243ac48ab9156246aa6ec5a1243d536e25e84b91bc953662d08e46a9af19d43cd523fa47e4882a6ac75b29a71f2c48854d181f604ba88cc0d301a24462a67c09f018541c606f80d520e142a601c803d007642a2a66cffb1f22) (q (ReplayFast.packedGroup 6 0x5b1e048808f041e00bc0a156c5809605343e256c3844217a443ac1c103b902d639a85fa80e701cc03680b510ea0fcab60c5430a49538622294e0aa2b12a4a8a83f8a99703d40a994ca90e308b40ac87c487e31ae4382400b807a21c43e2800b07e11f5e400800d0fad5afe1399614ad7b138494056bb8d161a6c13156b981ce032a923c23f248d5ade1688034ad6b1acc229858d08dd185e21684db08ce185c1f856b38e924cfaa22c58f28895ac6228846ead5f0b3c18156ad8e361c8c3b849098a4a1d0c4848522ad5710ec20d56a9a6ca1fb40618299801a04ba148c2990d360a42140c6c905015a9e2eb86c311d95a962da96a38b7a361ab50c92911a617bab4fc4c50b6e15f2b4ec36524ed5a6e38e8342a81b14c4a0656998d565552b4bc245121d5a5620596938c5222a2b48c5bb0f4d594e21683cf0902594aa87c1472a1d044e98288b30a7904460898110ad1f11ac059c097019e02cab46c3cf2ccd5a2e0e081f8ad1300f421693048037008c00d8165088e024a3e7c7cf01655a1e21e8092ac6f027cb1b568582925912b41c7630ed249e2b40c0312d0109ae04c966a84c30984349826aad03145420c567faa5a1042b3ec5f50cdd185e30b853aacf7059c3b58382acf310fc20d567788761062b3ac33503d959ce0b3876b08961552b38c43f083159be1eb843907f159b62218550acd7036c23480b2acd302640595655829e5952b33c427081959960a496639f1a04c2b30c2410125214e097836110a61fd2b2fc097019e030ab2ec65d0d6a1c0a981d30306c1595e3f19656acb70344a285659887a1062b2bc803037959560799280aca71404206565184764982b27d35510de592ab26c74b0f4d592e23683f1002202caa90c04f2a4107360e682d8ac930064010809285f70bec17987308fd3054417292670fd2048ab23c46d016559160259450ac870f641fe5641920a236c306563f82520bd417e8730aa07053ca81563d888e05842898550ac77121c0615511888a5442b1cc27b018158de24180c2ac6b0cdc94247c780721f1ab19c3cf0c0e103a7f7d6331fdd4dfe9ac8e6c9fdf4dfc7f75633a6fa3fbab18c4f9026158be07a82e7023958b6046808f0c2619c2b15c85306b558a6046809107fa00c40945627807605340258437295d58960a480fb1f1a04ba016c41f0842022c01680caa47b022c91e5623843607040ef5621848208e42fd54f7828e53dab0fc87b260a0014206561d81ba5142940c1b52502047aa0ec4392839491e0769246ac370a1c108802b0195586601e842f2609585e22083f8ac2b027c060561389f23cc2467c5ed119e236ab08c0a925853fce1f78ff2ac1b1a7cb06560f80a60154a754f7182ea4b0a779cef31ee23ecc1748ef89dcb0344772560d84d2320c133560b9de2054c7b156098d7e1c643c756078c5a37d2b02c46901b602d2b01c2e502a20472b00c14701e604baaf5c5df2c0257ac1f78d671ac3189c6b056018c6e18a46af83ef1bfd57de2ee85df18e731cc63b862d18e93fc67f88ff3085a403a9a0d5f726823df2affc2e9297557f60ab814f1e0949b634f95f90e561cb42ee85df0bc61c6402a926d04260c2c9618305065e0452afdc7e7023d57e6021803f04d1539606b8efb813202c2641c5dd0bc6539263ecc8318f93bceafc8efb05c63bcaafcc2e505ce3dcaafbc22704423dba7bbc03d00763dda7f8c43508623fc279ac1c11e6957d606b80df1d9536de6db8f08abe70be47ff55f1814a032a7c0cf811f5608747cc4f81845608847c055ef82ce10f42ab4db78bbe3c2c7808ef71dea1ba477f84810c0e36daaf6c0f5115d554e3549552abd717742ef8e072bd337e43138e00abcf349469086291a3d57960988edb0a75320e3138c82abc7035c04c95e18f9e02c27ffc5dd0bc63ffaaefd5dd1cde18dc73c55dd8c5218b473855db829204c2aecc04f00963c82aebc0dd25695756390872b0bbe178420d8528aba740d481187551f8557463438570ab9f17742f1823b03d94f4635883ef27a157367fa84df20453d667ac84df1ec557062ee85e107f9551e46287c2856f0adc1208702964f010459354638c4e503e7be8f0b05ce3efa9ddc5dd0bbe01f403d866ca6d703ac25649ad8e421c6422489aca6031c8438c940ea50f10f43b6501d90321eca7ffc23903d93cb63ca937726d53bb67ff901d09f23cb2593c105014e4b0a54dc5dd0bbe26ae047808d0cd9191e39e946280b3012c02c906c8c334a1c29d45f78f86214c93342978d161a4c14b45f3839e0b6219ac6bd245901760b0851502850166026907f009e425419a8059065e421402e87370e7a17c484c85f7087e10e484f85f3212517de39e8737009a41fc02790951376424c776909f0be71d545938a9b20f6137c17f90668be3058428a8121887a155202ec04d20fe01641979085066a013c84a928d20ce017484c81610a2a10f42aa92130e6a1d94849830b0c32427a02ed28d20ce013483f8059065e421419a804f212a048426f909308720172090c04d20fe266c173907b061617cc39a909f0eaa2a6a02ed28d20ce0cd4027909524260f5c09089ba80b30cd4027909500b2145484c89ab2602419c02e909324260f5c4dd873d024317c42fb909e80bb4c04833804f212a016428a909909da0cd4026907f09be01744cd86470bca) (ReplayFast.packedGroup 6 0x6ac06392feab035604a5557e189c65f7e451880cafbb05dc2d7857eafb712e4a69976aafb3131439857d78b565682beac6cd11d952ae2c494aaac431cf4a24864703d652249f19621088a098405c9270afa716cc91542d785ae00d2be8c74f0c415f3e36397c4907f221441f42ed9076232417684dd0ebd5f36343839aaf970fbcab157c9841a0d02ba7d51f2e9e4832be3c3e5022e13a29e6d3cd09d15f1624c86eaaad31b1c31b86a907de1264ab195690dd55f0e96397acaf832304bd657bf8a6238f2bdec1ef06960d02bd3c1772f4d5eee2eb97508f6b205c3da57b98c4a191ab97c2d12e5d5ede25d86c9048a1ab4bd697930e1e2302bdac53109c95ece12188eaaf63041409448c19176230448388df0d0a0e72bd7c44307f15eb62c4977caa7b1f14a9e57ab816e0632bd4c4570ae15e4e2c484532f255cbe126972eaf4f16b42ca931aaf4b0f6cbd057778496177435e94492eee5e82bd1c043007e09821ddc6e1077619aabd0d4490c8e5e7e22283f8af3b1ab43548d5aa9131cf4a44579b84c205fc1805799acde17f2bcbc5310b3e1412bcac45108ed5e4e953977caf2314c4722578f82fe0be413052f58d8e4bd2bc6c1f72ea55e2e31686ecaf133aac74a86291d415e1e31b8ea4af0b138486057838bae07dcb68577d89765df2bc0c5ff1d395dfe4698883278155963549564aefb114c2b857718b125dc2bbdd5690dd95de63e588ccaeef0f64352577587b20ffabb9c44307f95dc6354863709760fbc22985eb2b0e15c2bb7c3d907f15db639a864f285659bc2ff576b8a621d6abb4c16502515d9e02b841700695d961198210aec702442aa57618d321612bafc6271d51550e1069542a9531d3ca54575d8c5a3a42badc4bb0ae1133e0298051035d0f861f084ceaeb339ac6e3859f1c855d5e2cf8e3eaeab398471c859f1b795d4e361862d0c16502c3ac575189762412967c855097a168496754a38c6e1aa4aad92b1053a24dca518262ae9f090421f8672ae9b0aecba5c6b90e0d4e3612282c703ee211e18f827f1056211a382c6d70e0a4e34803556d8e2a55b2a1dc24d28755d26aad92e52e45074e16781e503a55d1e106874f2a3e0d04312974586961d62ba1c6df052655cc30e57418db60ab435c870304c61894b9fc1d52e75074e128820703a549aea8f920d087e4cac9358582ae7b1a043cd573b8d5e17b2966c72f05a64b342c257398b5e5cde2ca9732ae6b04ac0d45733ae6205ec2bf8581099a117c01a5731899611742be572f83ca074ab96c5df151e4b0ab95c6a90c6e234c468956308ce1baab94c45d08be05ec01a812503155c9eb93872f0af95c96180951d04c205fc2c14283aab64ac414f82a1126e5c94415804d00920a0ab93c5810afa1c6c265830303ca05ea051c2c7048a24cc051922307395c96958893711a6558c49a88c92ab618dcb91875702b258644289266ae4718dcb90c91b2561556e36286a9256218dcaad571f8c524e7298ec6df2a3e0834312931cae3b1abc1cf82c5272a409699089210d024092b8dc543098a242ab8cc24b0d721a92b8bc6372dfd15be229858d0add5c5636486d31c155c4e3c987912e231a2c38a87a4ae1f1ac43548d22ae1b164c2d6891f8f261a4448f570b8da609141d488eb10b622f4b84c39d0e2215c2b83c3c7078a0a741a59597ab2e1bb2467c1770b090f4e3548627119e0f4ab82c3ab2dfe52f4958536f894e4dbab81d555263e52721e9c627273904061d983c6814724dc49a88eb108a241c051831f020215a41e981f50fff005c3ff8170ae030aac15d8bbcac0f18dcb0356ff86a21d62b20c5d72c8155463329550adfb1aaca2056fb8d564c82a8ac0452a295af60a796bcac7f058cb1f561f809e587a936c68d24d94a060a79280aa830544aa048ef8d5a23ba94cc45325315b2e0ac96ca90e310dc438566581f65992b27c0d72c9d5be60a481b48df7052437d56f782aa5532a73c67d29cd4be625d92f8a50700e494156ef8dba5bbab67c1612d9d5abe1b296aeac5f0544b17563781aa58dab1dc0d52c7558ce2189632ac630534b1855ff843657fab7ac1492bc5586e072961a856f1ae415b56f3829e047aa9fc2212a7d552e112954aab2316ccac854ef888a53baa0cc74128314cc62c593308393176c0e456f1888615521eac5d907a94c3e366930eadbb1d1cb6e56d382c25b4ab3ec23b2cf9542611d9508ac7b1714b1e567b848259eaa5dc21b2975558e3549562ac1b1a34b06553582c654d2ad9c6cd2b65564e35a9592a9fb10eca7e511981aa4462838c0e120e124060a3890091e308c4478556f845e55ba02cc04900b126ee21c89baabe3038caf855c1888657029a1c7472685512639e9448a76f10ec9db43fb8d1e0fea308c4390c215bbe3a39412addb175c90e92dea88351043cd56b785a65adaa49c2ad29255bae46f892d0f095ba639f92f6adcf165ca0848f78e9223dab72d6e51be21acc68e56e5adce5b946f456e78d623472963d2c707355b9639c930d1bda1ab468e56e38cea19ec44556e1859e0d949f156df8e9e188ab6ec5bd26855b6e2258556adb34e746f5533b847a4ceab6bc6df0c3d5b5622486ff047e19cab69c51702855b464828843063d5b3e197850f02851ece21980e10f655b362238554acfb1114b3e56cb8eaa0d82b64c74d0c41)))) (q (q (ReplayFast.packedGroup 6 0x3f3c48356a58c5a219c97286ec8cd706b4b0d83c287770ec41dd444d873e5baa1ddc3bb089a639c33593432d4a31bc1628e290a62393c25d8c6f0b3a1d4c2a78da91fde4c8c45d889f1192241c272976b05ca3f3ab52c74b2eee162c2ce86dd31da1aac3c0892712424bbcb5257778ea6153c7258e1318b61aac25c8531073e0b14aaa8fcf28b119ae1dd844d31ce6194bbb84bb0b1661e435587811252249c49088d1114e232497798eb06960f0c14e82ab05725a94335989b0d8204ac376862d1c465e5c6d156a58b1612ec2ce96a4b0f336947128e7908ae167c9f6c40b27d961967278c6f1d0638a473e82c50c5a5eec4898fa0aeef392c7098e4918b61aac25c85d72d270b14a2c9554aab32f94455c24b0556550a226d8790b7a05049e4868b0d366194c4d95f101ca099a1ddc74b31e2639c1dd86dd26861674b70969d025622ac25d844d0b16556435598ec889b3a0c714844d1ce922ae7258e131c8e12e4226c5310c6e14144558fa0877763c4c7387530a9e1d2c16793a507760d94b70969d068219a409b83c304620844019801d08424c64255844c87770b3c3a5877b0dc20eecbbb859d2d26638ac78c74b02825a72c77c6a911d511361ff844cad4b5a949c7856b0a6230d43419442b1db392c6d28e2508ae5022c75d76b10ce388ac74d845124d586e118961aaab316743a58781124e24849779558b1cf1d2c1d8933eb1cb35446d484991d056346c688c22b1c734b46a68d0b281a352ac70c751098a05042dc852685af163c9e542d585aa0b5a93ec17724f9636e1259740b0c32f1c5f2858f2796636cc3058dfa36246e43aa9190b1bb1a8c22e845f2bf200d2c6dcbe517ba4f2c35998d3124d63662cb951ab1a331ac24c8c34b16362c4711527d8b7249f2c50cc970b1e3392b49d6930b1e4f2c4948927264a229c46498a106965dacc688e22b1430d0c1a0812b03de618c6c38e2331423882b49ce291b5239f473a84b90a6262043669692b1af010c0208308b1ab1b84ad3c7492b4d634e1a583ef118e227ca45929303aa1d54180811709d563469f98e20b19f17546a458cdb19211446ca58cba7c21e72413c5d70d9e07dc41358c99106234c2ea86b12f664f02c63d2c91e45631612286d32e1653a41c5958ea4670ee491958c3a7c60c141818e77022e07549e6c3ef0d624f34a455889b1123c8aaacd5592d496306866920309be4792c5fc1f70c1962f62d19370b177241cc5cc8b928fd62de2d09438b16b2f8431b8bdcb1671b4c3cd58b1978e0ee4ba358af8e9e401ac4cc6d331315bee36296fab15b18dcab184db0ead62ae1dc9276b1431b34c5058a989624c8ac52c8593149629ea738713120e237cc52c9352b35628e96f97bb1265539e34294e6b14318a4305589faea224cac4ec58b0f01626e0d781ab0152032a9e3ce51278e36aac4cc6d117555baeb759220b12f316c63885a3186962568d891a709be42f2c49c7771d155c6636d9718b1230344b1257d58bae115cbea588f8b7619aac46c7490b6e1e9ac45c74b077a5a42c44c59d2861621e2de87a6b10b4bbcb5253c7a71e162c9e3555989725562b52c59d1c264e3cb5255599192229c298976b0696556428258818806102cc405883880662069068e7cb0ef04acc3b466b877a19aac3fc441080161f60578260b0f71acc6a45879877a16f43355877869649da9ecd3d9026161d6c0b8e48b0e75d9ca0958718c4a18b4a8f8e6eb0df1b7430d586da9a63e82a48c6bf2c125242c35c443080105f60be96b0af8312ecbe05869808a010c30053cf87de4f3cbe5586784c2061418053fb89764feac32c3bd028216f40d757eb86965daabdac4b92f6906c62ca85af0afe1c8c3979837077206c4bf58340b0c712e4a345861b0ba249ac2fc16302516176464976ab0b7175c366845711d55f1e7d0982d09c554be0f5952f2f8e5222c2cc5d5120d615e0ea85fcb0ab14dc29c9450a60f06d40269306b0a759bc916585181ba08aca28584f8b1e162c6a3584d8d3a1cc2c25c2c724894b3616892ccb09305dc2ca85af03564a340c55847ad6e1cc2af1c1572bc5611625c945eb087125c2e547cd8f5a1f32c20c1d5291560fe09581ef069160f62cf938eb0770824ba158398bd20fcac1bc03f00820622c1ac54d0a86050abadc58b2eb560ce21a87c4b0631c6c2c1582f87de5ac2c16c62507ca48b2c15c7410c3560a60a884e4b04f5fc427457e78b96062c29797e6b04b167c9b8582388a223aac10c6d511d5607e0bb931ab03b4bbc355858b2f52115c1c996a6a387163c24c91c2b037120430458198eae134cab158178c4a547ac0ac05500ae188ac09d80512dd207e0fc881f0fe55e2e361978ab02318b47d0580fb016249c3c257a989765ea2c06c45308e9602e1619598b0131b0c316860ab00f1d24ad058058d7a17f2c01c49f01ae1bc433f8474b003030cbffd36703691f3e04c80d70f9d5ff607a811caff703d4bfcc14f2b8d5fde01c803d09d1219e31687589017219c4055385806200cc9c257f589325ac2bf9c6ad08a612ec2ea83ef0dce5e4c47688a102d621fc27494ab2fe3045cbf7c0af030d1b9e1f785d508a6162435688d3110623ac94986e708dd5fb622f845d2d6e00d40f28302afd7081cb9c57e9877252a2bf3c11709c95f9699295b2afc7049418052ff835a) (q (ReplayFast.packedGroup 6 0x241c3e58935119a1e6c96f92930da639e4312951f17c1286e25c85310f96233444d89112916139c173976a94330e4424998fd0d8a12ec07b94110b0e308c50c8a1b058a225cc7b98790696361c49a88c928be62c43ac4d878f322ac62d18d0a912f0b1425d92b1126a24cc464890711720d6434185d90bb63d5c2b881b702da05bc5584391892663f436280f72822161c167836524de045c44b9901318e168c42b8d86871f1c3c1c78390b203215c6964897897614c444b8854b1fb12ec24980f72822161c39c930d1a9a114cc7e8c6b058a6404c82867d0f2e641e48388bb0ad56416c6399038b463692c80d7c1319605ac2ce85a10356050471258fd81ee50442c38739261a12ec167836524de215c08b8e250a621684c7ac4e525ba15aa796c3af092663d472580f71e5a316c16298fd1c8e63fc95883a917a21afc12582ab04c60f0c0ea834b2ac963fe31b85d5126e24d446988c93032241ac7ed25101ed63ee37584991b293cb624998f51c9634ec35682cf06ca0f0c14e8f2d126e234497a8d949e5b1b143cc88571e5963d607b84930d6e5fcc92885871c8e34ec1dd83a3075a562c5e858cd8d62522c94981d50c4a5aec38158c385d213a2ac5c6d30f36633449b541b85ca5daa7e7c5d70d96563a7aec3a931890e461c89792892703dca0d83af07763a14249859702ee63cca08818b1c5639dc6a98117097214c4be583ef11aa228c2734493a83603dc1d783bb1d0a1d4c72884bb318631c416284930a9e38ac29898f11cee5044ac58be71aa6091436484530d5a563c7e78fe5070e5eb47a188bb030251741728f028927506c72898c318e20ebc1dd8e850282354c356958b17ce0914364849302d65eb4bc988bd1176234446483591d0a1b246a986ad16262c5c6d584ab09324bd47ae86eb053e1904b0e449388a6069c0d580bb0b3a3c8c6d588bd0932124abf8c16b2fe1562ea0d8e51318631c416283af07763a1445582ab1cfe0f0c31697bb0696562ac61c4bb283603dc16783650e76354c2c498c2afe71adc3c95695859e0d941a0541b81ee1d2c1d898e712061e943d392b324a25c4c360859d0b0e165cc4398f5097663ecc7e82452fe614c4b4a941b0d5a3c8c7378da1117a175c78f56959a163524b4a8d4aafe73884bf98d2cb1fb2f745cc941b178d63ee7388d4d28363892c7ace4b1c923654709840b0c5a12e429888a8b03f16ecc0f58f18baa18dcc3655a7ab4e1a64b4f425384a60a6ac41d7bd10cd62063268702b0431b5422888eca43f0dbc1e44f1f88ae60821ddc2bb078d0bb645d97ac81ef0ebc07b8f1f07763a2c1d48be505da63cc71484b90a62487a176c0f71e3e0eec74583a917ca430463782c51c9e12ec1768e290a621684c408935114e517cc418502b1034afc6d4555985660a42176c0f70282393c25d8f1f218231bc1dd8e8b058a0ea45f298932ab224d4499890728be22e43418e7d0ae615ac106951f070e0cfc312834b05d955663cc86d11b513c7e78f80f7218231bc16283bb1d161d4c2a78e29097214c47f28907126a1e6c96f86d32ab239f278fc0f7218231bc16283bb1d160c3427698f30282393c25d98a31cfa22ac5f286d30f3624d4464890706b23d5c78f81b7278f3cbc09a522f895612648e2521fa75e36a495f9881221348bc49a50c1875e5f32558c017100d115634d826681ef0ebc07b42cb8d96175c1d49325071e0b3416588eb08b2115424487af0c1a23fc40d822103f103dec7a93c7243e4304be68ab101ee63dc16b892124224afc1d48baa81ef487c9e3875331ea153c86097cd1562442429884b9061a63c416b8927113e2324272976b1f421894116951f01ee4084a2140f798d2550407b9844b1e312e4611839f058a1e1449388c928be3e84c58d8171a952ac68848ab5156231441d4839f058a05dc5e38785124e2484464921131f616740d680c931fa62c42eb98f0b1fb1cbc16a845d0b0963ee3cc86d11b0d44262c3858f1a5a05dc884926b31ef0ea45cc51099846342c6a582c5257e611449a50c18ea663d42a793c7243e5f34c7d9025097214c47f298f70b3a05dc884912503564a3486092832886249c49a94d7a9ae1e02812cc511a5a0e7c16286b3204a0b5ac7dc75331ea153c2c791cb1a5963e60c695f1035963de7f294850f3a1acc49a94431845472e29891ca86b314e41ac875a82f305e422f8584ae8f18a448656eb9a965d1c5cc53c7877663d471587530a9e4f1cb7558f5a43e63ce2dc8177245561d635c8266a78f0eec2c78d528c1b1b2c306521f875e3fbc9e39875097663cc796921eb1e71d4c2a783bb1c565baebe68c71073e0b143c296eb124d61d67f793c70776394470984b92f9a316c1cf82c50f0a491449383a91192517c5e898751f415f361b283c4a78f0ebc3a883bb278e0504b4e81ab02d63fbcc7984bb31ea487cbe69896b1eb5f3463852e991721edc974975aaf9b0e7c162878512424bbc91c97cd2eb563ce7288c5b073e0b143c28927124248e41cb839b07521a145e898f1ab320d2cc3cc2ab078561961d498b2a78f1d441dd859d02825a747f798650976487c638839f278d61966ca8e5118b652de368839f296e1e62bcbc59d285957be29395ef0a5917de11485f6a85b14c425c88a71192140ca168fa0aeef4a340c343bbb1160eeab75c4b90a62) (ReplayFast.packedGroup 6 0x46841cf93c1280e4c3c6d298bb0da24a52a03cfeb0b1e353461192b12e9224d46a488c9120e191c2689406a7833a146d5922f1aa54c3e36296fc9f8f54bc959988d1f8e4f0473e8e290972241445288db316a3a0c316930f1b514f069e09519300f16ec97553c18ea662342a780f7300d15e66d5845105761ae43be824b2e320a4c9e0845d0aee15e473b97a1078a54ec0d558e9848a6082c50d2bf1a15569e36d97190496547492d8292aa336284ad3988d1f8e54646a58e23279612e4a2c5519b1d21aac31686c30f02499c95d8929124e34b414e88d3264a2324be5939d2dfe54645e38c51320b092cab558e99a9a3894c7493ca919f1a6446755a7ab4e62862dd9342ab4f161cad3858f31c554be07b871105820b1c1628c0d320a623467383bb19c25d249588cdd126a1af444f98a12a5d641607b82c70ea6153cc03d1cb198d5e5e49092110f361b4465345b79252249c99288c9300e337c9a186dd0e8e16dcbcb8cc6b00f03dc31686c31f4218243ab8cc7080614bc2db9806b16b4acc73e96b325d638a42ce85310a06102c6d44fc78ea6153c2eb8fe50a62388a406d909320a3fac4068e4f2ea224cc7e38e8b3126485a7e3c80d1f8e470e3a498869f8f1d4c714854f239520367f59905101a3f1c25d858b31f93f1e40699091ca23f1c72586c51fde5bf2406d9051fd6470c25d858b101a241c3dd8927241e167497598b4a3870eec8e1590981ee6424667590ba8b250f2c82c2c701ee641407b990999ca162c2cd91ccaba357441ce5905858e333ac80d21725f624d433e8906b1fb5f1c483892731ef0b5c6a94fc7858e393c72898c318b60d441cf98a51f8e602ac61c6b90576393c7f798c30f0224a449088d3110648443cd867f0da62f441258d3b2ad64f0472358c38d6634eac5ac4bb31861aac3c08927316a241ac61c4bb3176249c490945f25de5a8c73c58bb85ae35328e1ce4f1c96365469d859b0956470ac0cc637303162d62cd8fe8b163339ca178ca6ad4712ec9a186dd0e8e1674a1693232d45625e912839cb0e308d410a586d83ee6022c08c58724f95f1e48289071266249ca6b56eb91926114187976aab3718b430453cd901a14bc45184e4a68f1b1442a52fb8f3224d4c5d8932a4df18dc2ea8fa124ce246416288d32f96308a933c4b930d93cb62ef866920692ace16282f09437232444f84eb305a1d5a50cc7cb11362444be348bf913a236a445c3a9256120d615992fa89270b141c9c3a90da609144454391897214c43e5934685bb18dc3548937126a63fc46988c90bda0b743ac42ed9c96391c39c930c81ef124c1868a1b1e5a12ec45f86c507221754354863714320ea407b82c531fe241cba882ed0f3223f448985a30dda1bac3ab875901c214dc11482a3106a128207bc30d0926286c79688bf0722286431b86a90baa1b1425d80f731fe241cba882ed0f3223f448985a30dda1bac3ab875901c2056429b839324cd0e3e44a885081ef124c1868a1b1e5a22fc1c88a190d521b1407b838f074618dc35486c50582308c39d836527fe2154c804a198c6e4ac4b91955b2aa624dc49a893331fe08a407088d3119222e416295632f961d5c217815909b60d6cc5e839390a222542504391892622fc3628a1b1e5a4f342498ab307520e8c50d8f2d117e0e4493782c50d8a286435698c70b460e4c5d588ab1b450bb622984bb2b1e241c176439388a612ec7e7945f05db0e4c1764ab3875e566c2c3849314363cb425d88bf072249bc16292b1126a241c3418933117215ac2ce857102d61b14967889f2fee06ac44b81411565566e07b849314363cb445f86c528224f366a498c70b463682937c6c50f2a308cc4b98c68723124c45f86c514363cb4167836524de0ebc1c8526f9a92162422992cf1c42361e1d78856917f286c79684bb01ee124c6c38587279a49bcc3885d5117e35346358453058a1f2c3fc86bf319223347aec6d330222f8245fc0f70926286c7968d8724de61c42ea858709764c3438e8f5d058a5d4448989332b3612ec2ea8907117622fc22986b12efa3c8c1c987972b1d22fe45f98f6ab37175416287cb11362334483885925be566c3cd86d32dd60fbcc6194acadd72e641d696ea9ebb286c2498f2d1b0e4f3493798710baa161c25d8c2308a61ac445f8f5d16e922fe1d688beb0e339c4c20c3af07754f3607b8d870b0e286c79684bb059e1cec1b2930d060a0c0c6a6811703aa49bc9e68e70a4df286c79683af31f9361e50d8f2d097603dc24994112fe639c42ea926f18d60b143e588cd0d7e60445f083a91b0d6046155824b1a9a098c35898409b0f0b146c38d4ca4df5fcca088e7109760b3c39d836524de353418288d507de162408b88a309d1286e1d78a1aaa333884c088e6ea4df5fcca088e71059e1ceca8c83651a9a1a9cc208302943703dc2cb849314361b14c6c941124de0b14c3883a9316263fc3cc859d316a12dca9358b58c6e175448287cb122623343ab8fa12f9614bcc708d2cb16303dc2cb8bdd02ee49f47108da124d650347375871858a03dca0886c50dca4ac449b893331fe23446a486ad30f23684228849924361bac1229871316961e66a486e51b4212ac24c8fe0a4df165ca088c67184655a461a4a1b81ee165cbf998d918d60b14a088e710baa35341f786b131e6286c7124d878baa))) (q (ReplayFast.packedGroup 6 0x5e8c0bb84c50b724b040bc86a308ba547413381e52be206a40299500abbb5d9c31155d18d561e029e7c07902514bee11e9270a39322e425d85710d065d427f0c5d532153d7697185d5313d2c4e0298051034d225e35a864d16252196ab7979889a331bc16b8c22882b225c07b841509a2339c4328ccf0976470c663853107763384b899251192e161c9e78cdc90cb225c07b841509a221946734897882a494444b4a198a6228627abc2ab320939bebdd891310cd2bde916966f25b5225e16384d107761d4c44b8f570a9e3d7473b8e711c424acc29886691cde5774bdd91c911b6244c57b98089ebb3d5c44b84bb058e13441dd85d52ea21f2c46d8913119a2bec95987530cd2153cb5986372f9634b46a5853130122bdc8e44afb89760b1c2ea87cb119a2bea7abc4d11eae470c73b4f57912e12ec16385d50f96233426883bb23862bee74297cb1aa52bde189875c912f0b1c26883bb082a225c57b8e511c8e4acc2ea8e491a765f2c46688d90f965c7c66f93c917a12bde20a82c709a2165cb898e7724fa38ac25c98f0949f5de4be548979d0a392c432c5972e25134607b83bb10ca338436284d1199e325cc6385a3194d219620a8af72822161c1d38f5d256224cc49a8845113e1b1426883bb10ca225c91188b9074e0b1c25d975125f657440b6816f2fee17642ed8f570b3a05ac0db81ab100204ac3d6804d0649225e1d392b1126e1b1469d8bd10d5a09142558d9508a212647f088ea90cb0e9c7ae92b11266488c45c8935113e24dc44182c709a210543bf8afb2dfa12ecba898bd2ba205b40b797f7314e17642ed8a4f112e2192b7ec6ad1b2a0aac1258451093248c4b52c0af08e94ffe2ed93feaa5f05b40b781b895f7342cc5e8d3a95ef0b1c7ae83a7256263fc49986c509a22bec57b8e472ea21a142ec85db121e4ffe0b6816f002e201c0db8f569ebb0eec2688e4b09760b1c20a8f5d2822161cc8199009ebb0eec2688e4b082a39c435f84bb058e17543e588cd2ea224cc1d38f5d0f35134620a80f709a24ffcb738cdca87f125c23c53ff81ee0eec2688ce1082a165c16e927d287e331a16ec6370d5203dcc7f82dd0582303439d93fe89a31054b7384d0a9cf0d441d382c7314a539cc0544d1aa5e0d441d383bb09a25a9449b893511a62324b5982dd10ce39ba268c4150b2e0eec16383a72a5e0d44b7592b105ba5c8449a8625108a232418f976b0eb661e40f78e21120e5b2426984d12cde46f2b75c351058e39c42ea927d2fb63892a97d52f2dce1052a97c3a7058e0eeca9796a2ad6739c46a693e51cf15a9695892df1cf15a8e635947f18cd54bec6c8414a9bf0e9c163857d0b0616740b598970f3951fec7f92b0a7db165cbf94e2387060ade11c96bb056d384e3128fbc99bf12ec25c8e129627614c30f480d8272626a2bcc4512b1d105607b880d082a2c4c2bc8ce5199e162c7118ce10d561e04493892125de5a8c66f981d194d388e07b8ccf25d64accb59859d19be331c653845727d915e64068b13058e0e941dd857917ca3a0c9e48e292a5e2c4c9e48e290dc2105472784bb26861d1c2ce942d1b5222ec7f79322962f17642ed8f610373005c0dc4579901a0eec58984152d4a15e49e4857928fe249c711889f114e2324b7584b90a622c5cbb594df09ca16741a58351022e512c63487150e4a0c12a3fc2d728fe1aac6a64579874a2f442c58578ad4b5b749a186dd0e8e1674c7686ab28fe249c490942d310951fe7f78780a80f249c490890725de51fa58bc5312ed60c542824b13882a03dc5898ce53162333a589c415058e0e9c7458e5116262c5c25d98f7124e248448392ef0d0617642ed975b13c705b40b785b7802e3da40dcc807036f06dc03581b8882b03dc4f1841519ca601c670940701ee16daa34c6b51f7910564f18415058e601ca348e831c5216ec9a1952f9cfa4f062eb93c09c47249c4648929264a388c7129809062663aaa34c2c7300e16ec9a1952f124e229c3a9854f02ee638c0d584ab0d6604acb5284b90a625bac2839469120e368c2409008ad4b249c464892911a2388c71295a78d865a92a97c2d731c5278e20a80f713c633946638ce7280e2484908943fa57e329aa03c2d7192d278e20a83a71d1638ac1d398f709720e9c16389271192241cbb58fa10baa0d443128e770c8e31c220ac0f7082a33941d383a51d164f245f24415b11a10522bcc3a517c22f7c35587811252249c99288c9287d105607b8753082a54bc4f189e519ce33841d486ab0d8a2e14c0887811252248499288d124224bf42bc8cdf0c5a18243758481194d15e62dc874d0dbe0944a0384170af154be20a8753074e0e947428be730221aac3c08929124e4c9446888c92a5e50fc73f552f8b722c6458a874d0dbe501c20b8dab0d8e09442bcc17b25821a8c1e39743050e06b220ac0f70ea615e44f189e519ce0ea45c2841505661df40bb92c10d3a569a2bcc3a7074a2f9cc0887530db605dc93e92c11aa61a7416b892911a6220c2bc44158db60acc2dc9407082a05dc0d592c1035a04e435180c70126080c1495519a79620b495f543f90ce0c4cc04425184a260eaa03c74d0b72131429685230c3604e4b6d53c18c5a499a7e3d43f122520367e3880ca52b057c0a1522f8d6a62027e3cfc707763a0c6d4922f1aa13f1e7e3952f0776) (q (ReplayFast.packedGroup 6 0xecc1e58f6917b20a74b2d94be9ebb38747ae8c62af8f0e9c1638e191cca12e4a2087fd8b1e3502140c3a7256224cc3db828129ce116616b8c2085030e9c9588933244624d44648845126e223441586c509da0b1c5768ae918c60d44b7f83590642219c3ad831f0c4a190c72f81ef0e9a5b2430e8d9d08061b7c5ec824511ce03ec3fe8131013e11643f682810f66124296dc3a70b661cf49588935119224dc468888d0d8a0c346a286ad25b65c84376959506960a749fb52db9a8a1ab4312862d1cbe1d3496d8af71b3a100cb37868b0932114497a85ff0c3a124414e956f01760ecc14b57bb8da23662bccd28d03515e5e2ea83ef2fc15cd60d481ab076657c2418c83105455a5e3699696add71a4435195f90d320aaca8e93b503ca5ca2b68c175019206b2b52c173027e06aab51c139024e05a2af7d7e7031a125cb5242c98bb60b243e555958eae1bac2979842ab17100c2835561af9618dc7d08d38a9b35f2cab09716901b021c40654d582ca0c12937c17703152bee0ae8142882b165493e42dd8b2a05dc2d798f881ef03dc0f1841505ba0edc67342dd81ee078ca6a8c9724a233749378ccf09760b7467086b7293230341628afaa4df49bca6a42dda9aa078c20a83a305ba4ac2a6ac415076e5352974c7b725d20e2c3c254d581ee078c6738ce5082a0e8c64b979705ad529e1a894a6949f17545275459adc64c829e7c4bb27c94a86490868124724a8298fc2450e0948be36f95949ebb0d44bb54e2b8dae1d34326861a9c43008c9e741b98bb2176c0dc8f6499bf20040db4afb85762bea587c6b90e052c36133974d0e0611249b54afb8d721754bbc98cc8e0b0e5498f878885db1b5c91741e3882a0edc0f182ed161a2bec58682ed058e078c3828b0f24a210541d183b31eba4ac4c7f8e211a925364c654b0f858e10541d18e4b256263fc9288e46961b0bb416381e30e0a337c3a9854f161a2c3c7428e511c561aac2c585310f024084a2c4b0f858e10541d181e305da2c343828cdf1fde5102176c2c703c61c1466f8b0f0d6e4944a4c82ed1c5639dc63885310baa40661a894d485db5fcc2c386b724a21b941638cdf082a0ecc17699010b422f1c6968e21048a1b4c22986b10baa563a587c2c703c61c1466f87530a9e10541d18b0f1d163944715858b0a6263f42cd9018961f0b1c66f84150746629c58793e51c5216847f79900a7cb162ca204b0f9c9e0e7cc618c5a8e0b078cb518705161a2c3c57dce5115f6494473b4b0f83c65a8c3828b0d058e10541d98b0f24a24f929fbc1eb30cd4f9620a83a3058e4f947aecbe11eba39c29f2d2b131fe24cc6a488b90b1262f46d04b0f882a0e8c07b8e4b17a21b1495898ff126e391c99288d10e721aecc368e491a761d343568af70c4a63ea586c2c7082a0e8c5878b0d1d16393c74184bb25620ecc49a893317ca241c91188e71c4717642ed89e28e0b5a8c0f1841507460b1c38286b7261a4944a4c87151c46394473b8c711aa612ec2ea83512afa0fbc35896d1119a17ac0f793e50c4a401c73f4e2383c65a8c38297f30b0e4c3438d87150d6e526416386e5082a03dc3a983b305760f2c17684bb32021674af781391c450bb620a83a305da2f44ac58d3a8e0b0b1c20a83a31d16393c25d98a31cfa0ecc36b874d17ca091436992e3126e24d4415888d120e17543418e750d6a193430d87050806624c9fb8da8ad47078c20a83a30efe5a8c16396eb1ca212ec2c598fd0b3640aab75c2c70efe3fbc98794410976392ab51c1e3082a0e8c16383b32d462f9c72884bb0b163f842268e7718e2191cc7e864d0bae39fab51c77f1fde5a8c25d9441af8e19dc33e9440ad471dfc5e898c3089a316a0f1c415076e078a937c59709a31afc3c941e383c610541d19735058e5e6426885972dce1afcc6c878d0e3605dc2c186a32dd649bca5192b12d46388449a835130b95baeb758c6aaf33078cb9a841507460ecc0bb927d2582165c2558da9089e3a2c7418d5117ca1b4424c92b10d5a0914809921cae6b078c20a93ed1d160b1cb9a8e2909720ecc5f292e3126a23244838fa12ed6175431283511cea191c637573583c64fb41638e8b05761ae420a83a3076605dc2dc8be52a024b049718c6f0d4624d41a88267108a0c84af89734ad6707bc18f526f9c5663649378e7689a31d4c2a7841507463a2c7418e29256212e429889352042241a0f1c4150746078c1db83b302ee0b1cbcc86ab2f765acc2688be72e0631c2b59c7530a9e10541d196b32562354c715858f097214c481098fcaf770b1c20a83a330224b0422e930f2e3e2f9c73b844d2f4231c2bccce8517c25e646a65725b0ce5c92b8fc6ab0f023f84494892711a62324c0c50258b1e4c3a0f1c41507465c7c1db83b30d720aec0f184d117ce31c46a9858f089913463bf902509720b1cc53839f09a25d245ba579985ae5d2641692e283c705dc20a83b301ee1d4c2dc92c10d46547413395f10352014c09f813931ba078c1c183caae8720ec17554e7873e539ab8fc41507461d4c16d83b7076605dc35c82bb2a02153cb59971f1aa638ac163858f05ae12e4298892731fa227c7a18f6125065ed2b8fc77f082a0e8c971879b17322f1cc30867d058e163c25c96fd8e7a2862b59c935126623243db82d71a5a12e47d082c70c4a241c32398ceaa03) (ReplayFast.packedGroup 6 0x6dc0b5880303162044430811707420d44b7f82ef063e08840ee574185760bb46dd571dafb630ca575ce1301460e9c05f8aeb1be261e4950839f188a0aecc7b8647320a24dc312864d17724c94b6c5701926a0aec46483cb06961d64312864718392bae0518aeb1c1237849508595073e311cc78864703d65124bd089350c4a1114a19845d11921d642c194df06960914b80979a95d71d4c57592a131c60e7c49a88c905760f2c1a587590c4a191cb248c429c275c74c1380a3074e0b1c7098d1f1a4617541d382c71a4e510449b89351266234c48392230f6e50f42b09697073a090cba08b92a8834b8cbed8b929c27114cc3385d50d621ffc7098e088fff1634a4293cb28821594490921124721ffa709c2bb0d720f2c6c0834b2e7a24dc49a97b311922f047098758b0cf37ec9698d78b04f5c7405183a7058e4f3cc138d5b0baa5d4449992e33189609e9e784bb08a61624be098a502d636cc2ea83ef0d621f2c43f889b304e11dab8ec0a3017e5c74c658d1d014602fc69185d5014602fc3a982c715d61abcc718937126a24cc48387b7096e50f42c3986731da346ab8ec0a3017e0e9c16398cb0baa1ac4c758df130f2376cb8e877d05761ae462298f7126e24d449988d3120e1edc25b93cb0b0e63b45dc824b04c607542f686291bd6177cb759718b1ef1e6c3688d76b1e30e9c3cd86d11af963ae05180bf0ea62bacc7596491bc163b612297b3089e537ac75c6b10baa028c05f8753058e638c49b89351266241c3db84b72796161cc3382452f66113c22894df1ae9638e3a992e330cf5924c334aeb81462baac65c0a3017e1d4c6ee96491bd163166b497db1741528ebed8bc095d72bac6f240a3a4a2028cc6794a2aabb162481597508147494405153f78c8e07aca248625088a1d641a583012aba4fdabd9c6d3048a23aa051c0a331c6596e35f87930b323472051d65b074e0b1c22997b30baa6314c6583510d7e1e4c2c3859930f20eec1d980a2b197632c2cc9879319b311439d930cb1975fcca8d8c46ae875d0c42c58c581ee1624c6584bb0b321674bcb852f0b995ecec6280f72f6616643538792b18b37a4c618df6af67596c22983a701ee162425d8599205663148e697f307662faab2dd8cd2f660e9cb2d925131d5596eaad965b2e4563aec678e46b19b5eccc6698e381ee633e2cc84d0b19b376c6f098c38b325fcac5dc35506a65142bd9d3ed2dce164cc3c94a3874e078c958893711a61b146f48d1d2dca1754aa995630d7e1184bd994a2b16b06740c547b58f6a07729f0c093070602e40f58260a79b4f843d041b9831606e42e68117279962c62c498a99b826296b9e85a33151627e029813926dd625eb9e85a327c1624e0298051035159262ca927d2c91621635885ecb1030de49b7570b8d7e5262051ca8114fa5b941d382c717721b4c122970b0146563c2b287a0b0f3078c6f65867afb62eda48fc24b04c5164e2d78593123d618621b87c4b0bb0accae1585384961b6c1568292b087237c49d885d0f7612f42d087a10cfe15cac1dc5870ba560761d98292afcf18b4ad957e1807626f42f7864716555f1e3688dc0ae7b1b442d187a0adc71b442d287a098671b4c6195459876606aa950c2c7074e5b8c3c192a128b12bae20a973c817f02fc57580f72e7b1d4cb24c5950b5e05dc7ae85cd2a2b05940c554e79eba059c2e652db8d221a6438152b58e9a1b7c30e4f5d8b9a5b342e74aeb95d602fa12dc25504b61a92619c6d117612bae20a80f68fff5cf41ce4459afce1d62140c3cb250a0f1205fc0f7074e02fc14094e708b11856082976888b330cc368879b12661edc22c4281874e0b1c63183510502387425c85310c2a3994bed8bd90da64cdc3d08935108a229c464945f063e140c3ae8e5f03de100c312861f8dae187a30ad2b1297a3d72140cc6305023994bed8bd90d720aec2d98351074e0b1c9718935108a2324190831f2dfe1d6c09581ef03ee189429785251cbe1c0c30a9006817f03dc96d80bf0ffe5f1cbed8aeb15da189415d97a307961c241a5837906ee5dac557936e8fff0b1c1d380f70ffe5f6c2d9816915d62bb43128897057612a42538aed07960d2c1bb875b2c92545429785370a72032c2e680590b0e510426984d5230644ac86280dd04564ad44a3927095db5f843ac4aeb922624443db921105ae4b8c5cb47ff8bf62f5497189330f6e0b5c6a045fb8556040205fce6515d6387429884b915d22bb41d382c72fb62f6436982450bf6189444b84971b3a4cdc6a284510f42223c49a8933017e229c48392230a0a17642ed839d025a1ffa44bc2bb0e1117ee5ec82c7061a606472f86d7303a395c35a873d0c9a17ecab78896b03b17543e588cd25263512c0cc5d72a264e72c05d32527395f9e312936f0e11564615e936f2b2105a62a28139024e0de40b455918b6656442e8854126695f8615d8aef86960f2a575caef15d65f6c5ec92e3126e24d446988c92d4618946a282bb0d72191cc668e56afb70acc08056a38b661d643ab834b0a5e0f2c2e882bd2d464dba96dc0f725b60e9c95889330f6e0b5c35582c728fe5f6c31286471a795f6e958893711a21b14b9086ed2cb70d2ca5fc29d07954b6e1d392b1126a232449b882b058e51fc3628aed15d2395c96d8e1d09723e84bb589070c8619041a583551fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x24c425d80a3058e230c43088e891873abc6b8902b118521864938921113e241c97784e50d062184bad49978976028c16397510f96244c44d87570eb6138c312835107ca520464649318a5e16cc2e648e98f024f2c3558d6a91871ab4447c88f1b9114d62ce85352ef9223e25d890711761b1c22b97a9071a563a436d8cf03c5218e63c9797185921860b581170315208e2cc951a8f6b05dc0d44617848a0e522c8c6ad25e915a63168e368a6b05acaf74463a44622e4a2043a18d723ef21cbd8a51a290d66b5297668643035ca2841dd922624443db921129ad04b606e9345055102fe1bc93e08147028c1d38aeb256224cc3db80bf03c604b4b4c8df0825b028c05f81e31be20e9c57582c7256224d442283f5017e078c0968591261e161c355893711a21b140ee816b1bb62a0c53f8c451bd21af429a869b0d4624c20eec3a715d60b1c9588935108a0fd405f81e3025a16443558933244624dc46886c5073a090c62285351bd104b61d38aeb261e4df405fc0bf06b205b40b7816b03ba0b1c1d38aeb256224d442283f5119220ec09683512e2e5bfc190875b0c8619040f084bd0b425284c8085d90bb6161c0c5811705de00ec3da41e1829a5792096c397017e0d640b6816f058e0e9c57592b1126a21141fa80a308c61ab409698a7120e0e842ea85d90bb607844318b2b0f61118e1cb81dd0146349a096c0bf06b215a4386839703ba0e9c57592b1126e234436280a311d6090c096853518950e5e05f835902d6077416383a715d64ac449a89330f6e1aac98795550ffe161c2b0818d0316517c05c812d183a283469086472892049ca7f435988c60b1c1d38aeb256224cc911839d048e0924342867b072e5a5c0ee80bf126a21141fa88c90146241c26184c1097a0d641a896ff10ce0c8418f875b0c8619040a681fb0a7622d44114359a56224dc46983a110c622c43d88359007a1894bf04463858e0e9c57592b11266488c1ce867b0486077405f87b7126e234436295550ffe04b429a8c1c86b34ac449a88c9126e234436286eb0eae5c8421983550a75077605f82c7074e2bac9588935108a0fd4464883b12661b14051947f09764f3c0969751314e1a142ec85db121e05bc0b681e106a25bfc1ac83212ed6190c09887f50fde205c3d781dd00720bba0f0c5db0bb20e84431886110261ec440181e1137a06dc0f58f4a87eb01340258324825b02fc1d38aeb256224d4163812d279e4c3c3ff83f50ac2241c2ea8d1e87eb0e9c9588933244624d4464893711a60b1c1ce8685120e130425e8d1f2e46554cab1959f06aa185a096c0bf15d6028c096816f02da0fd45518a9f293e37ea1fac3a7256224d4464884512661b1405182c728fe12ecba88b2b165e629c34185d90bb61ec400b8d5b10c61fcc2c483a1259e0d441ac8131064104b61d392b11266488c05182c7073a04b4342975111d10f660db8f6882b71bacc168472825b0b1c1d392b11266488c1ce86852d2e24d4464884506a25c5cb7f94a110ce0c8418f875b17de189474784f303de4ad471840bf814602fc1d38aeb256224cc3db92352df61aac98795550b0e056c1fa816b071a06340c580af017204b468d8c1d28925e841ec83db29bd04b608b83a72df60e342f2930f0b0e1aac958893711a21b14096864728925e840938625004e0f641ed930b0dd6537c32984632dda377a096c3a72df60e340b5930f0b0e1aac95889330f6e555449a88a7126e234444192110d8a310c4cb899b2b3a31040968c2e87eb0e9c9588933244624dc46889350d8a0b1c1ce82430d0a241c25b83f50a6b191cab9956a87eb5f74621415ba46a2bac1d3930f0b0e028c05f92b1126e1b14461816b031a062c05781172e020e9cb7d838d02d64c3c2c386ab256224d4453893711a2220c90886c51bba2a1c5428d1f2b3a373c6bc812d8b4a384c24c92f508a21c342ec85db0dd6223c23986430c82027c06983f510da21bc3d688030f8204b40db93330a6a056a461d23515d60e9c9878587256224cc05180bf244624d449b86c5058e0e74342890711865c06b958a0b0b21230e25b97dd1bb9164698792b1126a232449b88d30d8a556cb9195532ac6567cb9580e106aa0d4cb0c88c30b21528e25b97dca46b028c05f83a715d64ac449b88d10d8a379491a8c4b1a4e360435684992aa61bacbdc8dfa91d3028c62583a7256224cc911893711a60b1cb4b8397073a2f041d0867b048e3d5c43188e91bf548d62ca83a7256224cc91189351192211449b888d0d8a028c163835110ce0c8418f875b1c0607bca51816b2b3a349c6eb8d81093211442d29234a9470e9c1639697073a2f0412182ab0dbe6072a4fc3a7256224d4464893711a60b1c2ea955b2e46554cab1959f120e03841aa8353085e12f430c48e99026556c31b88e90bd95106a4f85729c271accc11445986960ddc1bc845895d7028c1d382c715d65d047098e090ffe348a709d74115d6384c05183a7058e528c950839f0ffe5c04a2047ff8d661ffaa51c3a7058e5c7415d893505da211470194a315de0c7aa51c1f72945609e2ec85db0b6d5e6e40281b6ae3b0e9cb8e879aae832bac05183a7058e4f3cba08d69097662c2ba0c3a7058e2bac25d98a7279e628c70985e501465d04b9e85a308ae629449a89330b0e20ec42288c9120e22e42ed8f690ae6) (q (ReplayFast.packedGroup 6 0x24a4468888310c216dc3ac48618c4a191c7168ab91a5e190c53f480981ba600a353c907120a249c48993cb0f021a9c3558d330db24d4c3128aec8d071b6490c42c9817e0b2436c921901ed0b2616481e28a6b0edc3d242c9859202fc29a86830bae40ac81085c128624f545f983a5076e3faa341c2c7017e0b2448289130eb616de1a58569876e0f1229ac1b90d1648621c8c59928210b2605f8061058e14bc29880f705920e4471e925518ae16541a88e1d1cde38dc1ecc3b725650e462cc92548593208c71e8d370d5a0edc90c86c1256615a4b8340bf8146018416484b9150e12dc2db8753061a4fb4722839102d2316469c82d70d66249c464875b31a602fc719439189722a1c9f68e450a5e134c07b8d390b2a0b5c35985d31252364c24b88832d610b262db86e5058e0e447f082c90a6a175c33b8781124e227c46484e30eb61d5c21883530c8a231440483d88a6b028c03085b707220b1c7f082c902d214d43bf8907124e4f2c3c08d5d10ca1a9cb7e45359a7238cc62c82d70d6a1cf4493945d14360d2c08b81eb06010b26163839100c2028c29880f715a22b3c69c82d7124e248448392ef05921a0c2ec899b1ed2387ca97975a872316dc030875310c214c41c8854f10c640842db80a30a620b1c6b897971d3a1ad44828a1912261cf429a48638ea601841c8854f0b6e218429880a3058e1adca4c925120424064431439180c216dc430853101460b1cc618d712f2e3a741c885d7204240ac75485c72b250e462db98c3014601844308531058e35c4bcb8e9d0d6a265c7368595072121860518e450d6e06e40f145b783c616dc051859512a623a449394a30b2a0b1c4304a4f809e012c283499b8b2a3d9405185950ab206dc2d7899a92a716dc03080a312a612e47228e3f1a725b9c71995691b25254e2db859500c2028c163895320560e461638391022e49ba4a9ce451c7e34e4b738a4f1c6516de0518061150e0b1c4a98fe111d2249c4648aeb1c3e39642988fa102d216da575c2c7014623a449389070d06227cbfb892125de5d6c57585312f6a05a4579d2831ed12bae05188e912424bbc341975b02da05bc0308ad1304d2a1e25d84b91c3d254ec67806101460b1c7368eaf16d62d9c72284bb1ae22a1c57588bb12a52bae29882c7113e232448384e32ed640847b483eb0b8e62ec24f9012950f1ab425d902b226e55749338391120e23ec3218641029e220453fd4512c3a600a4a9d8251b91230e3638dc890db1aecc3447b98f72239a32fc3b7311902febd080270d6a1cf4c3482bb2f42512432381eb07ee197c05f972490cb028c6b88169185905e60bb92c108ba1a6435186910b7213140bc82bb2bf254049da943b07665a9401a480b89b643120bec45102f9193604384ae80c3078c20a80608b530e945be4459876e4cfa030c06103c50fd61db96dc80c30c8c03043598e920edcc4343238e9216c41db87a6837316643c9406180c2078a0b4c351073e531c3ad4061814621b41ac806109da16cc0b490310b523da20b4c0a310da0d640308e6d15ea2bcc1638d4705ae249c464816918ca0d441cf959882d305a4ac88459079501860f180a3118612ec37280a3058e19347f081b90bae19dc34185d90bb61e044938921113e211446492ef2fee5d6c0b7816d1ed206dc40088050f5a21e4023805f00c2254c19186452d4506e625d82c71fc2028cba889070f96210c48988bb124e226c90787810f0a4f2cbfb859d0cf20e7cbad816b02de05b41c383f5037230b451e8a3927ee3572326c0a3061a202c2ea85d71d3a3aa435a874d0c9a401c7158fbd10c9202e05184bb0b6635c42298b6d16d20b1cba889071086244c45d857102d605bc0b6880b14fe1ac474e93f705760eecbed8c8d05da0e8c600835128ee3aa253fc2c709761f2c41b890711025d4448980a30b6635c42298b6d16d229fc74e86b5132e14bc2e8849708de0f9426f8a87191a0d44b7f82ef0c4a615a543c6b50e7a05a4adf936e94ff5e5c1f7852f08de223e24b85d09017028c5b38b6b058e06e229ac75b06a232321acc1e3014621b429a8e6d309e028c29a888f10da39b473386ab0f0224a4493892111a2232491c8a7f0146175c730874d0cfa1a143558af3058e16cc4058c65073e5bfc49883950c4a2f6c1d1922f2da209441ac480b8baa396457a8af327ed16a62d4880b036d29fe0518f6509da06dc2d9899b9002409c43585a8911f028c29a886d1cda613c16380a310da14d47368e670d561e044938907119224a4441971f1cb2351c44784d32fea367a447c0a30eb61d5c1a885b78c4a191c632453590da078c25d80a3058e14d42c3888f11d2249c490889f120e4bbc16497f70d065d6c0b7816d0b6e3f62191c04d009627141a883228b6f1764051858711d2249c42282c7070e0fd42db488f8a6a161c05182c71d5e2da45b68d710d5a223c2eb867d1d521d344cd91c92f8223ec48983a3074a30042d986df04a25b44b5284c92ece148ca14861a9337176c2ec8b6716d6278a447c6ad08a6028c25d82c72ea21f2c48388fb10fe216445d857102de223c4988dc90d8e126497a86eb08ea08ac4174931858e4e0a430d02b120d14d605188c310c212ec05182c71fa61f2c483887f1136248445d87851d5e35c422986ad0a6a3c8a430c0a310c2230e2c5935890c3) (ReplayFast.packedGroup 6 0x1845f583af19a12fae03083a31c5a2fac9e792df1b5a24ca716c3af19d12fae1d79234891303dc90c84890b6a03da244c73d0e6e1b6433486c10d321c542828e990e361e9c1d8935917d64f84355878112524c942eb862d24164ccc95d81f704de32a447584890c112fae2c3858b0afa2fa60308cd097374fe416b45058e7a03dc2828b9b17d22fc438a873d280e2eb41d898e70f4e2fac2d8940d17912e6e7168b9b2f9938b65cd85050e7a48d438a8daf8dc21e925cdc5050e7a0eb41da92348a0b2e6c28283a30e7a36bc96f89330f6e3a6416b873d075a05a26d7c061075a33a26d6c58b25d1141674c80f70e7a141492a8e532872168c6d6450581ee3a6439e871b0a0a162c03089312f9a3342282cb9b1b5e3a6439e85051c5a5f6c9ac4e2d8d961aac31697068a0b3a6439e871d0e2a5a541b2885703de4ccc99c8e2d097214c42d292bf0a0a24d26d7cb9b1d321cf438a806119525a541b281ef26664ce46d74b9b81ee1cf45f4871b0e7a3a645cd852f0a622f24485940697374fdc5cd82d7124e23242c786b325c20e8c38e875b06962eb42d28bc910ae501e0308b86a7ef4c4c49987b705ae2e6a9f6c3ad06ca4ce29f0c06119d14f06289854ea7071aac31695aaa6b3018467553338d566024ad28780a6470d946c345058e2a229c464850530ee1d6a97ac5b50f4d4a962da8e6e9d331cf439b873b1d3237ec97a83af25494bd639e87370e763a646fd97cd254b01846775267926e24d446988c93159495638d893082d305a464c491b92364bf291ac06119e1485636386c91765381e6fb8e070c5237fa907d6072bd1409e31686271d31408615d90198cba1c22324d5470c913fde791958729593fae21e841c9fa70aecc3a4fc7890643ca7e0c4492cc13d9636292ce9e97165c3c94f35876e4e4a796c3b728e939be1de964c9c6f167c45b4e2b826e0dbc1a14e138d6e1e32698c2c3120934be3cf9331126531fe355858b1f8e3e82627c21b1e6931063f8881d2a5130be04b80c097df5a0c0944b7b8e661e32597c1b51e5e5802576d1892162137c8c14aeba5260fbcac04abd9fee4e7255cc0f909ae4a0253fc4bd0b3e4c8a50dd73b135250f250cc59f28cd267e4988e6c89e713cc3ae499b88a623aa4cbc5dd1e5926462189838931b08b4b65495381a65afa498c5952fb922ae1d688aa923f1de4a4848e98d565e72087c10f2d9d02fe1bb80be918b1894314861b1d5121ce155891e90cb18a474b4863b13603940d74861848a4a9449848298b6a4f523e4d45f0f91208e1e5870706ee62023fec58b0ff91d560a180290216032c0d6464d876e601a322c7a70f521c54345878e86ab0be40c342c98976162ca0387890cee19e448388bb2429080e3a3986e83c7080c95a40bf84760c02030c1e3061a0b1c030816906aa0b241a898cf017d0b2629884b90ea60b2205fc355097205a405f858700c2028c3a982c7061a1914326858b0b1e30844c8898d0b5a50c49ea8f5d184a2dbc0468145308a4f04c0c83a5048a1b3c0fb8215105218cc31a827f2bae445a326c4b90b0e0b1c1868c2b0b12318c2d6943127aa17347ae8c7f16f602340b2945f074a09140fb821510b20e7488b9283215d1916646858f18590d560f180a300c202fc1aa858b0b1e34e469583b72f4d0d560518061017e05a432283510b0e1d4c186864d319e0d542d6943127aa539c7ae8e37179a02340fb821522c519360518061017e05a432285871a723914bf994111c7e5364719464598b2307c2c4858f189e03dcb868c56856f0aec15b42c9aed6244c4828fc12042059cbb1838282d3078c3a98061017e161c164816886ab38742c48d3685930edc2da94e7078905a60f187532c9202fc0b480a3309d05a63a996490146208c9bf80bf82d212e41aa84bb00c20b2462784b7017e078c2ca85ad0afa1a6490c42c9817e01843a982c90c8a1b640f185ad0b2a1e8c7ae94e70b9a1c5439294d48c8b0b2405f80610ea6078c2d685950c3b173c7ae85b7811e1932164c1e3059205a425c84bb017e018416385b70d0638622dbc30d0d565c7c3c08e15125251247ab97a1264a59bc5e2803330da5bbc70b4355859205a43868351073e603a164c1e302d212e425d80bf00c20b243a998cf1c3a315c2d6859506a2539c8ce42c980c202fc0b484b909761d4c4118e1d0b5a1654a7385cd0b9e3d741e58447010e0aec257416980c21d4c16485b702d219dc3c08927113e229c46497f709c61d6c3ab843106aa0d4c3228a4f204240ac2a785c70c39191633b8781124e23243ad835306aa1d5c21885d7017e01843a990212056153c2e085c728623da48098abd28a505a616485b702d20b1c7f080bf00c2241c48287cb10b2249c452891311364f2c3c0875b0eae1394271867b0cea1aac1aa83530c891a9e1db92ea8c8b10c41a582c7078a0e8c1da839d01ea04743f388cb10e619141f983cf2c820c5c0fb8507172918767b49453202516de05f80f70d060b241638061017e14c407b86a70cee1e04493889f2fee2484977867d0bae14e429b8fe120563da42ca85b710c218741a983510eaa267cb0e92ba8c3b1e0449388c9108a02fc16387590c4a190c43186dd0e8e4acc30e83a32d65218e3c0892911a2220c0308d31157a29fa430ce351a66622470c45b79ed219dc3c089271192))) (q (ReplayFast.packedGroup 6 0x163c1f782bb02f22fb43c486251252234c44194ad077f075447a96bb015e50fc1f841798e6e4e6c0bc8e4d0e6e4e6c2a986b902d219246f78d4f0b1e0e166d384530da262f4c6488bc82f3154c35c86490e6e4e6c6f78d4f0b1e0efc0b485d502f2369c71386d108a212e4b7198c9070a1fe29cdc55305f71cf439b871b0e321c5c38a86b905765e8c1e582fb06ee0de490b96bb26de129c38198150cdd2e2e1d38b8a877f24cc3db86490e6e0efc6fccdf91bdd0efe324816912661edca1e9429077e192449987b705ae1cdc92a8d42877f154c39b871b0e321c5c38a82bb077e4e6aa14c6490e6e4f92a06d83f0a1505f61f7817ca813091478f54078ffe154a9f2c58b0b1a3492411c6b910454e6e35c8a9d1532208e15d8822a67f4e3c2c593dc8c931cdc39d87150aa619247588e8725ef16d497b52f58cde1c22924c4bb07de162427452178d725aec3834e8d81e6051ca5a46498e6e1cec3248dc50b4616947348e41082a3a1a324c73b0e6e35b40b48e0d242e2d745ac85530dca1c6c74684530b1212ec35883ef0baa3fdc79193fb117a22ec469888311d6227c949847708de1b2c2748227086a036c0a98648a46b0fbcac094aca42f1a0433d873b0e6e38342a981690e321c5c1228bfd2e320ab46b6921719fe0e9ca8e81d5291653b446652178e761cdc2a9824527da2ff274cc363102a2142749c5950b9d154e39b8e930aa6378c38d89311bdd3a4e74c85530e6e366c2a987371d3205a47318e931a1a350a74cce990e6e49546d34e998e6e1c6c74c89311a9d3a660b48e930e6e1c6c68689311d013a4e2a987370e761c6c746ce6912623a1a6fcc2d71a9d37d638e93229a1b1aa42c783ef1a1a0b5a2a9c5530e6e1cec6fa8e0d1afe4b4c6924df58aa605a46fa86af0b164b442a981690e6e1c746df86c5287a248490888551b1e4c8c6578df7874e4c3a6fac5530e6e1cec7558dc502d21aa42ea87370e76115c2d186c71bea3c8c6b64df5917a1eec47597b31272090c5fe921726260ecc1558cff2a863a926e7c6c50f3d361e25d8d869b6312f4ad64d878b1656b26bcc6272b65343695e97f499db1a1cbad4bed8b1e4a4c4d4878897771cf439b83b92e9e2faa3dcc92928791eaec0d86ea8aa71cdc39d87150aa63ac41c58e868aa71cdc38a85530f560e2c6f787370e2a0e2c72687b91d01233ebf288bc8f731c541c587371b4e162c0b4943d125212ec35785d50e6e1c5422b86c72b5a23ac2ce944b048a2f8a3d5c55302d21abc39b8e6b1c1e12ec2c5943d1252249c441889f1ade0fbc90c94ab2fe213a22a9c7370aa6495474445538e361c541db85bb119e1eaa1dfc3cb05f65aea1c5c3b725e905a639b873d02d237e474c871d077e33b41c58e9b06ca639c74986ab1b0e36c471784b90f7239542c585528f731cdc39e8169077e33b41c58e9b07621c54b48438b82d21cdc39e83bf19da1c741b2838b124248446c38e2f257e36c21c5c73702d21cf46fc838b1d310efe39b873d02d237e474c82c7077e395425d87b91d360e9c9f247b982d21cf439b87b917da0efc72a8df91d320ecc2c584bb0e2a512c99f859d1b623a4c35595ac8f731cdc0b4873d048a0e9474c8df9077e39542c584bb058e1c549e78e9b076e4cfc6d88e930daa115c355958f2b5a175c2ce93431d190efe39e81690e6e0efc74d8e991bf20e9c1c5892124221e6c3688db0877f1cf40b487370e2a0efc2828bec877f1cdc0b4873d1d321c6c38a83a5048a0edc2dd864d1b621eac9a18e930d323a34355858503ee05ac3dc438b85ae35620b4c1690e7a0e2c65d83bf014637f21dfce990e7a05a43ff8df70d560efc5dd8245076e34346ee8d791b9e347a686c1690e7a0e2c65d83bf17763a6438d87150b761eac9a186991bea15f40fb858726651ffe38a8458871734340b4873d077e2eec74c871b246a501c6fe83a927360e2c3ff92491bb91ffe3ff8d1ea80f05a439e92a51bd1373e2c68e370f02373c49096dd2faa37d29fbd88f0b765d8291ac1690e7a48d46ee871b249324c46f452358e7a05a468f8e99077e2eec68682450b1a114c3c08921246a4bbc91c9708a46b0e8cbe64d0d82d21cf474c86b31a3d2fa649388c912524c9438e87150c165ef43ac43bf877e2f261b29248877f05a439e83bf197514162dd944a877f05a439e8715014637f437083bf0f5616d46f4416981ee14145f48921242261940b44bad87521e6a0b4cbe9124248440b485050e7a2f243cd86d117592f261d18be9124e229c0b485050e7a1c7438a8061170e0d94b4e885702562f24c3185a517592fa638d89311d32141416b873d17d250bc6864be98e7a34f20b4c169252e141474c873d0e3624c45f4942f24694f860b59218a52f0d941d68bea8a0b05a4282929728614d6638a9409285a19e44938780a52f03dc2da8504a46b018465445058e7a48d41d78504a4335eb4674d29705ad2fae38e87152f911bf61228bf08aa7167cad645058e7a4862275c6fd0d49122601c803d09d505a624485050e7a1c545f581691d221b4c1d48061048a1e6c67489372d2a0d9441581ef0aa609fa974c365079105a639e8169091248d45f597cc82d314145f58e990e7a0ea496f89330f6e0b5cbe68168a4335f3491a4e2d853a4aaa5f5cbeb01ed36b6771835a97d749542448e990e7a) (q (ReplayFast.packedGroup 6 0x3da462d3231049221e2ca929e89231cec0bc81690c6e002c75786291d521244655482580c2340a3d1c589133d1246005873b02f205a431b8eaf1ae237242288e1107de1ac424b87150c4a18a475490070dae2da45b686b907421c0c14e823126de1244c1784730b0e02bc09381908923051439d800b18021b54228871502f205a431b8eaf0c4a18a4754900703de1e8c2018e1116ce2dac31f863d05b61c74440887f118e209444394ad092202f43e1881703b606fc0e1820f04fe04dc1b483a306851e8e31486371d5e3aa436b88c48e7b163c0b486af287a24a4441982f02d20fbc39e871b092e16548f2977507fe10049d585d28bef0c34ab744a180161284694817900c2327c1d7871b02d205e400584a11a521cec6b8856b00c2327c38e8715264617da2b5c283287a15ac6a345f79a7212e42988929124e234c45388c92ac23e84bb58d6b0c4a0d2c36b861b13aa49da250c1690e76128435785f7076e4d0cb6e859d0b6a16ec68c8d051fde36c468d45f7894217dc2c581690d5e1b740bc94310b3a16f46c393591a0d17de0bc80f70dba05e438a87a300c20bfc64a44a182f21cec6938061193a0bfe1d892b2801705e438d85f705fe002a1e8c62911fd0c3e0518ca48507162ca1e400b8bee05e438e80a309422a94005932305062e0c0bc8169192a163c55083d119a90a0e38e8aa52646002c0bc8169014617dc16d86d3048a0ea41418cd505f603da005c169094205e42fb84bb0b1650f449489212422619449388c911a2234c7f0800b0b462a9405182db0e3a4c8c1878cad2fb62dfa552c179094205a42fb800b05b62a945d684bb0b46162ca1e8fe11252249c49088d311a22324908830f1b1a5f6cc328ba6975b05e455280a321823312552c179094205a42fb800b0a6216842d28d0907de0b5ca1294448943002c39d93370e3a4c8c0bc800b0942168c051873b196112860bc800b0e761c740518cd926464cda1f6c1ef1c590e3e5e285a517510c3e35786c50c6e2a84ab186ed0dd6567c958973b0eb20fb411180e10a720c3c250838f06b52a86be58a8d93520b5a4eac12b2b1517de4ea8aa10bee002c2ce81690e362a345528bb8951b49544eac9d5061a05e40b485f700160b6c38e8a8d0da62eb46ed824507520a0c80e4bad93aa002c38e85a126461c7400585f713aa2a34369830d02f205a416d8dcd048a0ea414182fb1ba52a365db93230b422ed24eac179001627545464aa58da62eb435785d5126e24cc3db943d0b0e15f422797b2954305e439d87b30e76002c38e93231bae16946c045f7801616740bc873b0e3a1c542fb8aa1154a37c40518cc106ca0eb41a0820717d65cdc6f24beb8b4636022fbc715001617dc5f592970e3a0eb438a8365068207bc186817902d21abc136800b0b3a5f6c9d2942d1bc218a436592912e8e4ccc47e93250b0e2464aca53a58e3a4c8c00585a30b4235ca94bcddb06ca0eb42d09277028237325f5c5f702f2002c546c0a3287d17de2fb89d582f249543cbc0a3197117de2fb800b0b3a1c7438a8365075a4a5c1a093a5040e1e5c54697371bd51e5e9ef92de8bef05e4051800b0f2e05a416d945d1252249c46988d111922fac4ea89d119225f6c65e972b0d5e18dc95d95632b3e1d64375842f02b2127c2fb4beb87465174493800b04da4a5c9488beb0b4a35eaa2ec00b0b3a05a438d943d0b0e549aa20c6372f8950fe65b85a3194137461d4955a97d71c7499183651ba22fac5da542d976e32dc94b8ddea8530894b9d47f5ac561fd2a03c5b30a4515b638e871b0ad94b260518cb099eb028c67a526781463362655c6d72e992a8e0518cfa90631b4496493708adb215c1a5875b0a5e242c07b456b82ee161c2bf85af01ed0bfe49880f685fb0ea4418400b80160bec0bc81690e761c742b582ff26461ecc17e8fef287a2484908856c8f67028c66042ff8ad60bfc39bc73b1be10bfe2b5873b05fa3fbc6ed95bb1b990bf60b4856b001615b449987b7287a161c38d926f05fa0bfc15d97248adb05e498987990da21b4c6bd8ba501464a5c650456b81ee05e2269c0a31955116e9fd8d9c801705e400580f708b6002c6f6445b82f205a497e86a90d8a18dc48d893706960fa646894bf0dd9002e0bc81690e764954a0392fd0d521b1431b8737123624dc499815911a6234445c95630bda1bac376803d044a002c55198ff24ce4a4c1f484d3038a28cc6a2856b0ada1ecc22d80ff0f592a8e36286a90c6e234437586ed01c2234cab1842f007a349c5518de50c32114cb9592ce801705e40b486370d8a1aa497e893711a21bb414e89330f6e246c1a582db287a499c1e183a30015501ea0394291a4637849698d7ca85305a4a1c87fd287a248490897bb0f31501e39d8e651c1235a4be398c6a7e70f043845267a4ce4bf29efc93525232324956817902d21c7438a97472f7a4fca6d6c1551b5920c6122929087a30fbc35886b90e321c5cb8c82ad0496113ca8e826703aa02bcac294ac80171e7449b88d30d5e521405185d50e6e556cb9195532e56558c0ac822901c210cc00583d110614e6e1b283caa03b0bec6f048f58d8a1b4c5de4737a5fa52f4acf43d1af660d6c1e893df1099192680e81fe8aa720b43cf41798e6e501c0bc939b1d110fc61d387a082f305a432486af0aa61cdc9cd8def1a9e) (ReplayFast.packedGroup 6 0x33e46df8e3b03ee2eb447187bd10920e9416392ab25ca0c7a2c2d2df258a243222fc43b08390efe1628704870b002c3be869d08be611a09dc77d309a161205fc0bf1c9a0e14636813b31b23a1a09dc13b017e39342dd988b27aa50c46718da717c639ec16386d503ee0efc32f8e26877f102cb2084b91bdd0e166f780bf1c9a05dc1c28e87017e39341cf83bf1c4e0b140bb8d4f0f72163c92243858b2e3d2c34898310f2102fe6f787931d1202fc74383850f7613442c398bd1b4d1efe25d89068f2702fc74386bf0f251e6e2ea98ee8f27369c3c983591c4d1e4e05f8e87070a1eec53f85870f2518063df839a88f31c343879242817f353c09d8479073e02fc63644798b1a1acc3c4892108f2389c9e483f517c6369c73d85d731d111e61c287bb14fe369a05fc58d0d66114c1c2888516162c1c23c8e73289207ac32380bf07ca11140938477263261f223cc58d0d660e143dd85d51b4e29fc71393c917c663a4978447188f219e423845b98bbe177433744a18d661634c0640bf83d651243238301017e11141bc8093263202e413043bfb02216e45858b0702ee353c96086b30d3a1e244909239077e31b400592cd118a1d2409d43bf82ee1ee4a4e8be3279204ee09d86b31a9d04ee744813b073e31b43cd8ce3077e3d5c6fc974917c50efe7398def0c023a0415d8385110a353c2c783ef09420b2c31283be8f370e7c636800b2dc25abc6f78e7303aa353c165c2d7135252b209dc6011d023a2416583a9074e2f8c67188ab1cf61e0c1d48be30db60acc1d38ce3074624a44909325242248e409d8243052607bc6d3860d122a4afc2018be882770ea45f183a702750b2e7448beb26423a2209dcda72626338c5848b05122a0b2c726839b02d604ea300ce890f36338c355891718da5a641cf892912424e84992921117c6092c15588ab075a39ec6d38915257e3934713929b028263842018611087a23fc306841b0c4a07bc019852b0c4e0a4c19f871d1ce61a2c1b696750c01245e744879b2182338a3cdc6c5074e1e6c49987b71bf11a261d392b0870b0e14743892b1bf11166959821082772c2c58384591c4e638494d85b9258210f448b820d256a183c351813a88b34afc6d3438588b23a2435f84d11bde49442c385971a9e39cc1c28e4c88b3116474088d524a2353c6f78e730d5a4a4c2ea86271cf61d1c929891f17c609143648688961b1aac3c1491f88a2369a22cc4590566247c73986b5106a3ef4224824b1619247e22c82b3123e1a4435188351f7a11246278e8726d648c2627c45911aa636a48fc4590db6235448f98db1d0d2c369b5826688b323845f1984119c61ae415d8b0d1d121b643818625273a39ec3a38458961b2f8cc208ce3074a2174473816b12721b4c3d0859d1962393462782bb0d7213145864cb19272610467183a52e7a369a586c5850d461a645864c4f9c4e5b8c6d34beb8da2369a5f4ce4d2536389a5ddc2c5293a0e7cba148fb849623ea5d6c6cd25512a3625e94dc91f71b8499740a7814e00d2462c77d2fb104ee1d68293056204ec1b7833e8fff1c441d4885f246d1ee61628d4f0d6655541d1892124221ee474483a719c6369c95f8e270b7248aa3dcc92707461ee45f183a519c616ec9fb9343096e517c73d47b9924e0e8cc6a8e270b764d0c73d98451bdd1d7e005804300820c1a39dc2cf264519ae1b2969502ee19aa17dc6bd2c4105e685b84e12345002e005817905f603da248c06119f505a60268c4e8017002c0b482fb1bd9002e3ff800a82d30bec3dc800b0e761c540b485051fdd05a617d8d1d092205e40b486af287a24a4468875f1aed1ee60b4817909220bec3dc8d1d0d5e1cdc5dc47b985f635da3d1c8eb0f711cde2ea98e911f21d7a248c73705f7002c38a838a81ff03ac931400b8922002c69480ff05f62eb23afc6c7288103fe005873b092238440bc8e0b02d21abc07f85d50e36360c363944111fa23ec47c88c711921edcc4293cb03aa16346f398e917860aacba297248e7b1b5ca09456b8d72524a29cc53930521d7a248c179092203da250ca8d2525124617d800b02f212444cf817900c205a40bc84a1154212440058c9e892305a4250849101fe002c0bc8df51c7e15ac49488d10e7a2f3c1dc8bbb1c721b0c5f4473d8d5e1b24376829d273515ae0b4817909422a84005871b0ad51286248800b02f21cec38e88c51c89124607f800b02f205a439d871b1f42124448987b7094118f60308cda894315ac6b8449181fe05a494988d511460fbc00581790e761c6c29884b9288a4f443d18e8a81ff05e40b486370016128416d84911ad6382c07f8e671b861cf407b44a180160b6c0b4817909222fac31e84a101fe32c42ea86af0b1a50f449497db28122f0a658c16902f2002c2488beb0c7a128416d8d8301ff163435784bb07de0b5c90c8929124e220c44f98592d6a52ac92484e301fe036c04c8153023a2d1e3f387d3016118f631f86290c7a0b6c6b28b47168638141f784bb0b121abc16b92191252249c441889f30b25ad4a55924909c603fc06d8153277d2fae0b481790c52002c5f58e7f02d205e4314800b17d636f4248816902f218a40058beb1aca381439e8e6097d71b5c3128bb58d724d4a5d6c00b02f22a9607b8df293ab460c2f49142933f018467e449182f2002c39d8e110922)))) (q (q (ReplayFast.packedGroup 6 0x177c2ee82bb26f13b8e13681ed0bbe3b8c9d2806126713b8e2ef85e303da09b410b8f9a9d573b8c1b14825904a3842089c113206a044c34a869f0d1a46949188eab069607b42ef829d05763a8c67e86cf074a4e32918ceab265e059c08986950e5a1a3438c9231047a4d641bd98d710ca1c047de82bf088e26240495359847a4cbc0b381ed07064d641558bfaa6b31a3499781130d2a1c047de82bf11ba111c4c4924ca4631a3408986950d3e46962ee85e30e0621941bf837b23493aae918837b1fa21c64346878f1d560e7c7ed4fed9f364d647f64f0b83ee3c2a9b6c5dd0bbe2fd45fd862717e14cbe08987210e321db49b6932ea74b3a9c68081f717fd4db6089868d0d2a4d4a997c86520693d6e9978f5a90cb48c42ee85df0cbe2194751532f9e9e181c7b35005a00a40d2991c6af2d4250f298bc5df0bc65712802cf9b0c0e40127acca03169207dc4c44eab8bba177c7554ef19eb23bc292ad0351fea17a47bf4f499e1a57b47a44f77abda3cea089c11326463a5e1bd95cf0b531a7c3468262822749549dd927704822a6c985932306f6573c7bb85dd0bbe4fd4980844908464cbc3b5875303da178c109868d0e320f043c78e9702263e1c7c282ab1ee616a41cf936c9ee7340c1cf8c1882271c64346878f03da17742ef804d262e33c467b8d0318321aa4162839f1ee63f2c10d8112a62f1c64346878f0bba177c9d28e911d3a07cc3559316a74b1aa438c868d0f1e4e940f99316a74b177c7548c81073e3f2415583a517e94c5e02687190d1a1e3c0fb93a5262e3fe47fd8f5b02ae514a9d2c2ab18014c5e0fb931705564cf61cf8b7ca62f01347e4831902253a5e38c868d0f1e07b42ee85df1d462d5474b8cfd190e0b1c757839f0d5e3e147e581f302254956991876b0d1a495498b8381057e554298bc7210e56177c0298057169214a4539931715a54ce670281f71985495699186650ed6177c0f685e30482084c92a9339267a07b42ef805314062d244c495d503ee2b4c7c88f1509f23e2a99ed32307024cbc34a868d0e0e12a4aa85339a65e1a5434693230e0e12a434f93b507025542997d3390d2a4cf434f85df03da178c1208213265d4cf62ef81ed0bc60904109933926794d661388faea67b07b42ef8e7f17ce339c0fb83a51f0d4ce6991869f0d1a0dec1e095cf04c54c8e2ef85dd0cd2090474386952e9935be64f8d2900c235ba990c44b06814a8e1208e86868308fc2dc41ed868207b49908fff0d3e1a34951532186ca0d02972c6950d1a1c1a1ffc5dd0bc20ffa5f6c6af17d94916ae68f0c9e333c647454ff3846a08427d5c5df0bc63eaa1a0c1ed0e421cb42ef85e3075e0d041e48fab857a0acc1084f89875a4ce27bec7210e321dc2154c22901ba0aa27a2c5df0bc2145420e4f0b9ede17a47c44ead8e421cb42ef85e3068623c4a754eabaebe3a725f5c72d0ebe1a7c346871921711fa614e959683db07b41b885df0bba19a492241ed9d5a0c34b078beb25ca3aac99093231f7e3c2c0f6940f1efa0894aa080f101ea4b0c0ba8f4483db17742f185e1190607b47d580911fae1fa417283fd185a3fcc63c53239d5a3aac38c8fb724613f462ee85df1fa14c862ee85df0086270c59a946316893aae2ef85dd0cd21cb475591e2a5e30b9caa052e58e5a1c6418252459d5a1c647db9244a59b0894a284f199e3239425f5cbeb0e421cb494683af06852fae75692450e321cb418181270e421a542ee8fb70ee23aac93b823b17d6112ca39417b8bc617840bd52a98d921b0c5fa4fd198f2189c64041139f9a3f442e98f550b0e037c0ab87890226249c278945ea5370b141cf82eaa52f0b143e55291846a4b6293bc5dd0bbe498e04580890cd949562ef85e12cf149164cb92318bbe48c20bdc17b262148c691886370c4e3a9a918c5dd0bbe5d7474d51ad9bb2360c2cf8de69d5b177434f868d0bc63ab41e5836d06ca46960f68262a173099c85bd55f016e4b0a756d0b70bba3a5c2ef8ea30e421c6415590b907823ab28d1c629132d42e685b85dd1d2e177c75187210e5a582415a8eaf25b20d04b4a8371190e197c1cf86291fad42de2ef85dd0cd20dc42ef85dd0cd21c8438c83cb203b1dc42259378a00f042cb084ead8ede197c31490349d571c842ee85df0e3219a411a8771089619b274fc2c3063d3a2622384b2954b2a9405f4e87889216e2740c5b10f4d39ee06b8e73829e06ca731c5b30a49393629385290b3a100c7164e3b888e4cf271cc6ab25a138b698992c50c1938ae07b80be9c4f00cc105841a9bf31af432780b49beb1acc31695a3279537be3328667012536fe38a871b17c536c625785c71c25369e02880530f69359e84b8d4f891a47b267cd1fd23e6120c84e4ce38e86155a658c07900fa1542636c07900fa1552627c6dd0e8e60525fbc65530552fae021965097d310f4b40805c97c7014c02b852c9617298452f8034961305dc9604b0789ea13e487c4b0580ae5a1a4d4d1a52172137c8d6491f916214fa32fc0bf123e197c756491f817e633c755861d1cc6247c6b3465f8b6a0edc32f491fa5a636fa48bc58d279518762ca85af0c391ee61d3984a8f531c8c3978793875e38aa30ed27d0c391a0622b8a7f278a1252231c5a1097a610c231839d12661a043d0465fa6863a7c9ea87a90f4e59345fb86c10e92) (q (ReplayFast.packedGroup 6 0xffc1e78051019a1cb42ef87191d6a025427c8ecf088e4cec3af8ec3060e3ab475e82e7062e3042153c3ff08be3b241e782a703363ad47698501012b59fc480406b81ae006c7d795f51f0e3b540688eb31f3e3afc22f8ec90c0e016c028900700d5016e1ff85dd0bbe010c02d8b1c80d7006c06b80d11d663ae47628387033e3b1a02dc5e91d79006e7d780df007e096400d8ee51ef601440528f9f1f9a3e3c02d80951e8201ac7d98f0105d24a0a04ac2591ef62c9caff8f0080d7037c00d8f2719be037c00d8faf1dca014401f80a5258603c47cf8f8f00d604bc18e935880b7037c00d8faf04b23dec7728f9f1f1e014401f80a5258603c4035880f102a1f9c04a8f272a72016c18b8fe307823ee204acfcd007e3ecc7438f0080b701ac18e953880370344775801b00a200fc05281732585006e028803f014a4b0c7d78f9f1f0e096402d80cd0036032c1368fb508be1ebc04a8f7e8f5f03c41ff869d0e561cb478781151e263c547908f31030a07041e7953f0b061ebc40d445f8bbe1784b55409587fe3ed42f480a5019a032c7d78051007e4b0c7cf87210e561cb42ee85df0e323ecc0d0813f0276512c22f80951e723c2477a8f951dfd3ce60528721019a032ca2580950e5a1c64395813b07fe17a4028803f258603c47cf85dd0bbe3ce41748fd51f0a3f2c7cad3490c0e394a79cc06b00da177408e87e10fce1fec40a962303be3ce47ca800f269205c27dacfaf1f0e40d23d7c3ff007a17742ef81c10bd21ebc0b78e529f0f11248d1401b814a033400d80ca85170f3c206401b9f5e0294028803f25861cac396812b022a0a2c66f80f11f5e3e7c028806b019a576c09784ed08be006c18e83171fbe3ed4b18823d02c638ec7f3401b81e23e1c7c583152c623e0c7c8823d0035207e40f812e9f5f03747d753a5a6a6540a9d1c4272a794e3607a9280a6f3109c982536d88564c129accfe3051657c29a9c7e3267b200c0db4123acae048a7c0cf8104b24d0299cc69f0d1a099a85cc2ab2be13fd698b90b92bb10ffe1ff8ff486571a5434f85df0bc608cc108821324d20cac0769422a65f17742ef86370c5a2c7a7d9c0531f653ca60ab81491e514c5e027804d1f153cae7958ffc9f7705547dd52d984324b649a04ee581be3b92954c0bf01ee311280fd01f2c26400263ec5df2bee31f4089863718f5078607d81e0a5230b6c9464c7d8bbe31f4afb43418d2a177434685df0cd20d043835231a01e120c8004f7182e63dc28d1c5dd0bbe1bfc9bc50b9865e4c5a795d01b09f23caa274c4b909d142de18b89da9ddb3bb485b84f509ee3c8285bcffb0a023ca23ecc7d901613d1621e8f4499bf1fb466f501d81ae59927f6c7210e563f5e02980570a513f4606b96248f1b1a3438c878c9f9302fc2ee85df2bbd3ece08192c29f574d9466f42a780a20a9a22fc5df0bc2117a29dc53b01ee14f2053c5e30bc200fc0534f9f84620a1c96c4f3d92261d5a78ec6b12b053b8e04b80b09d0f0ba408e4c2f8b8a15425f5c0cf185d2d1606f81b490cb013411087c08ebf1cb438c830519050a8e21183411fe10a5606e934505450a3634a868d1f560a349488702851b0a343468fbd106a08d4743428d85661c8438c81ed0ede4e8c14641ed86e24c5a089c6290c4e197a04ac5dd012a219414a85df0bc607b410b8113074a1d7c5a28f1d05763cf23afc2950d2a1a34312935326d90a5604a83a3052a07b43af869f0d1a0aac1314b4980a2015414d475f8d2a1a7c2ef925b19060a4a14ac2950bbe178c0f68217012a21943af8313062a3c5402990b71dc621923afc75f03aa025443283a51692177c0f682950bc6085c0898f831eb22faa3afc1130e5a1c641814295812a0e8c08981ed0d2a1a7c39685df0e320a54149925b06050a5608982b30ebe0a544cb4f558dda4ae45864f3d8ebe19a25a2cfbf06263e62432cb4503da02541d185df0bc6219410b8fed171d21960898095074607b439086950d3e1a3438c8293051a1dbc3818864812b025478ec1130795025604a8b4582262d1476fc2bb0ebd2d1615d886583da177c67b85dd19e2468c680475f8e4217742ef8719203a1dba315c5df0bc608c410942a78082178c2f080a9020a00d214ac1130e421a3438c86251f7a1dbc432428d8bbe178c11a8212812b3b8c5a282951f92044c7d990b90e5a1c641468f1d054e1d7c1828103033e4b0c7aa8edf012a05541a7c0d12ffe0302153c34f07662df2146c34f02263ecc0f6872d0bba177c2f1871900960c5c0a58f850426085c146925924b6086411a8edf1f3e0c0c7eb80d3138231e47e8862b054d0d3e0f685df0bc60d3c7c283b3042d0d3e0898fb3069e0c5c78e8195033e3cf47aa8edf234b0344bff9614a173014c02a91a4852b0a5477181ed0d3e1a342ef960924620aac131925b217148c699e8c00852b3b8c089872d0e320c0c14a90b69e633c5479886071e4142e634a869f303942de38c81130e5a0c0c0ea869f0d1a2d24133872d0ebe1c6485b4b49ac1217742ef829d05560aec5f88c0117f64db435792a916910a560f685df24b61a5434f805113120aac14a4b49aef65cea5a2c5df2c123aa47718bf5168a0ecc7e44b458bbe2d145a481130d3e1a3438c839f19020aac85c51a59e3a0c5c7c24ee382260f2c38c872102263b8c3b787710896) (ReplayFast.packedGroup 6 0x1cfc1c540818086011404180851d8a1af433885fc803f21b446e809512f21264363808113061acc228807f010a12bc39b82df003a010c041801f0b3a16c420d8929111a234424786eb0806189413c8203042225cc303913c8b6301148ef441b8d661e0c3c0846d0e7109e64368043008a18942f49812803f21b446e809512f2126403f8085095e1cdc00f9431083609e46a791fc84f321b400c807f0196425a04ac73711ba020449d8b4d04f22c0c4b083a312ca02542d885ad158638dc570409580fe021446e84af0e6e006443680cb007e007c0229343083602542349039090240da4b2c3a30e6e21b400e801f01060214243848304f616d49a18211083645aa4b0c93b12c109e646e807f010a12bc00c886d0196425c49d88dd01022d3435982df00fe0214257896104f2404cc1089212aa9258646e8081169a1accb8182de927701fc04288dd095e1cdc00c886d0196010c24c893b1ef241dc4aa83b722912556356827504f21644c1088f89277010486482df05d246aa39cc041007e010c81e82e9208d1cde0c4808116d22aa439b858f14711cde0c488dd16a629c455487370e722d8c51c808103122da46868ec516691ce60c48043008a189431b980516691cde040818916d221b44c386c913324aea339c6ab0a6b0e94b8142ff8e7e1e9216fc9a505be23744da886d12aa06244e1801d010602143a3873f0e9608444d889b90ce24ef44c542df83120e2c4e1418f90da007400f808505fe063cb77408185be020400598d729321c9429a408181023afc4d2408185be1ce4436808100fe006400e8043008a020c04282db1276258439b9147234e0b9c8c8838331ce0ec433992b3234246e410885e922ca032c4b7827b21151cde49d82db05be0204041873692c324ec16d82df0102010404190bd0e6f1cdc1c1874b07621e94345869b2bf124ee16f873f0e661e3c29ac68b0a691cde4b2896088fb1aa439b42df83123afc58a4095812a423c84884812119063ea1885b1083106260c484d9031e1afc0dc80be831f11f40c789991275063e0c4873911ba0b7c020803f164226d42ea83a9058a62cc4999223246e2a4c0b59751031e165c570493b83121ce435f893b03722be249dcdd105bd11f6b85818983120104021847d1d0e27e4051935f16b511f60c489bf031211f45ad899911ba2d3416f86d3008601141d48dd125622cb449b86bd11a217f431286ed0d5a28c223ec97d0082010c23e89a3215911f616f88dd075206245a68ec5165a1aa44cc86d3048a4884a7494ed11be23e449d86f11b9e11f453549a3934625f416f818900860b944b08371078227e41d5914a934726644be8043228525f64be8999853a5e8a4bec97d031201040219361031223745a6897d1d8a2cb43548041008a266447c8ef50bd2431417491a693330b7c4c7c6d3075253b24bec18916b6062446e8b4d05be25f46e88b2c92fb23740c48b4d05be010c02286bd289217f44df86250752124c171972092cb010402182e305ca42b24b0c0410086451417490b285bf21b40c489832e160624436898305be25e498697f30e662584436897d0b3203da16fc86d12c221b416f8954870f14bc27342df90da06244c1873912de1aa436286e5008200fc0218083010a098414e84d912fa19cc16f86372b2e0b8c1c344d98e66529216fc86d0312260c39c896f0d521b942ea804100860114041808512fa19cc31b95650bda42ac8a688cd09b20b7a4abc39f274106264f8886d0312256c4b082d7124248443448957131e0e8ca4d8964931f27c4436902512c106260c489f10d560ea4b8189991392263c051937b145526664cc89a313a64dec0518a98934740944f8499993e240944cc418993e21aac020803f1e023a1c1d49703133226940c4818727c2268a780c9f10d560ea4b818e87131d27c646e89f097ef1b5c5fb49f1952623744f849698b464cfa4b2c3a307520b5c49092ef10da3c044b49439316e5eb42ce896502d648aa780cf010b2a38aa4f8cf31124248e443689791e7227c474389b51e830ea4a4e4f3990da23744bc92e312661edc798c2d7144d237635c88dc9e430b14c2c4f0f85866162674cce91e453c262c586b327ba3c8a780c177306d0626020803f03113bfe0a0833e9127189400588929deb1b143764eeb8d6e2dea772d211106d3b1602180451d893afe2cc8ebe9dab16642ab4ed38b42519a767c4530b1a4b3a764c03f008a3b1e83091e908d247fa2b7c6b30add1e4639987909d8b1cd4a234ec3a22244d275fc041007e064275ec829017d3ae6205929c93ff27fc554806116c53ade2cc87909d6b1cbcbf441898b2a05dc0c44b9b97363e82759c75100160b3c462486d85565e8a39cc73910d93a1e00582cf31ad304602a80530e5e1c8c1a4429b80aa0144351869905352c9e0739274963b039c257481baa9653ccb1741e38c22078ca0e47af81aa5a221c3c2e721750c1e3129818854f52f4bb541dd8d6256d204ac09523b6120c8ea4095891a121c8e9406b83ba1d6202dcf6b003701bc1ff80d701a23ebc00d95f51d663e1c7cf8ed51d7e117c76483cf0c0e01ac75b82a71d7203ec02d8095082254b4aed409588be3b24276850109f23b4c76785c5088e05942a8405b8036035c0358eb700de57d40688eb31f5e3e7c75f8f871daa117c764860700b6))) (q (ReplayFast.packedGroup 6 0x22cc44a961f0946189c30449098b0e163c53a8a790a861d0c94f85ab2b424edc2e444738d623b2446a88a3110a233446c8581006e00f4420890908a23cc46bc95b308e6161c31284970ba615342a589430e162a42484c6b11d9223544518841147d235e01b803d08a6163423b4841807a00e42c784e889f7018c032806900ce00dc01e858f08ee3cc4244867f0a5e14f43ba88b30c4a587c30443d387222bfc4fb86b1007600f42f788d511460f4c56e8a9e87a72a7c358803d007617bc01b8a1f15d20f4c5b385af119a236446b8841137a1dd431288ff08061b2c46a88a3242200f401c83a712121e8456584f509f6139a4dec03b00720d2c1bd8a5713790f4e01d85ad24ae5ba44c083d316952bfe1c8803700762a7c50f94ad15d2233446a88d911462b7457f8b670b5a0ec4a3a4aff86e21dd431287450ee21c74365860b03de478a56ec03d007214bc2a184e709722b2a4f5c39113d628ba559c09516cd2a2eb718a6894af0b0c1774a218ed60f2a4f5c6af1d92235445189eb141226bc2ca8a1293d71abc76488d5114600f401c8a09135e284c2d785cd0a5e139c25b8930935f162c4a5497186f60f2a2c9c03b00720e7c5594391a49e28a492783910b262b921c8c391164a00dc01d8a1f152d16064d78add0b022cfc4b88b432e1a2bfa4b8c581167e26bc56e85972fe62cdc01e96e716361e4459d9563118e23f446692110d5218dc01d86c52562559437683a906960a74ae18970935f160459f8a21006e00ec9288b1b143e2a2a4a5c4bb2fed160601d80390b0226bc1cf82c505e220ec49395550d6628822c0c58114ae00f41ff803700763d5c58d86af26463b242c388d5110a2884228858d08e62b7424c877d2dd65c6459b458195fe16045a183b70b6a0254b268b3b13d60184545458194421acc52b897112964b4c56e85af12ae26bc2ca82dd02ee2c841d78581049a0794b97869124b2098a798c037007a5e52041c2bb010619740f4870912462c0c1c087749e03162c25d97f71142220c01b803d0d6652aa764c03b007a17ba762c27513e13afeaff82e9102a3a1e3f3897286570b94aa0401980320caa740c0191ee138ee00c8fb29bdf006471d417b803205ea6e8c0191bdd0e1600c8384960b0064582470b80321c2a411c0191045353e00c989e97170064c394b698032577216ac01905a92d8e00c973696b70064bf64b5380325d9a5a6c01925fd2cd600c9732965b0064b964b2180325ce258ac0192e512c0e00c936e95f30064b934aeb80325ada570c01926752b0e00c924695530064a6244c980321322158c01905612a6600c93b89527006498c4a7180324eb21bac01906e91ca600c8728924700644914a6b80324cd2532c0192585297e00c926894b300649304035803200d2049c019012528e60fb8a38949b0ea45c54911adfe55f44884a39975a4b14b7145538aa62c32108c6e10dba084222cc90308b123ce00c844711e528c60a5812e90131ab4404496f809e25ba13cc2c504f128ae06b96f88d03167c34043bf873e0efa0b4c03b02d1289e358982e8f2f03dc3cb4787ab821e1a20ec49908391ebe02487ae8fff1b4c3ff4a238d622baa50fc6b1246925ce0a3897293ff03d4b01428b884a0a2a022c43d008927e610d968a93e30344b0a49d38e923a0247dc3b511f5272636292149387002cb5749bf801658a24dcc00b2abd26d600595768607002c181430980160c22182c00b060926c60059508934b1c5c38c871b0e2a58fa4d1c0d72c95266607b8dda93171a44c6e41b182ee06c24c3d5eb07fd260e1eb967692fb1ab4bfa4979affe58ea4b9c0f3023925be06f93788bfb11a42fe43958f6e488c16295550cf60e524b2d7492795258615595c292b71d34c0a4529939e5a5c4af44c580ae014c26287430a5124ee0ab81550eb524b679195872525237e0e0881a91bb4d8c29d487b80164a32436c5b3255d217632b93868fbb0064926471380323f022b3c5012cc90e7625d86c5074e5d44389958f1266237c3d0856707390cc622183308be703449c640118fba21ec061801108190bd617a85f287b7059422185550ec60fe41ed963e8f0f059422185570aa21d8cb41963f098e0fe239cc0d701be416239bc37329c51c9e3a287728d2f022c04486708cdb182434b848e86870cfca4b83428bfb035cb3445b1885a10d48eb441d88a21b1c247441b807652ba169c00b05a60c2216fc14d0261063e42e88df0f7624b42b886790f0d062600c8093267608fc3b74085803203b4923933b0edd020e35a865d016902061a188f1068901fe00c80530e4d011628a805d00621072021c3152c0101062c593dd2eb500fe01b80d72d09006600c8e87008a06244ff80410032002cc6b8725007e010cbd183c10f4a1a2c34d8268808300640208043060101169bd8018803f120c8fa401d831e427a00cc01f0e6e21b420d8081003a01fc00c895a803b010c02285ff2e2217f200cc081003a020c436873708364acc108818f0031020639b841b256623740418085010219b20c7d1d104f645e203fc73708364acc0c7801f1446189c50f401990da006403f80cb05be0104021907920ca0ba4844441b876e1cda13cc39f263d063e00f88dd144d007e00f88dd14be293403f8085095e1cdc041818f14b209e453286710c5a3b2213cc737012b) (q (ReplayFast.packedGroup 6 0x22fe1d2827885ab0b54819489d8b42393a443c0f525e12216365830305a2083a43cc0f32c0521060678efa907f053421484f90a7506ee18a81bb1e5e28c241ec14d0a7a3b6c16f467f8bae102c4774395873e0e5233ec67f0cfa641a41cd66b08d254aa40fc0fb02e11f662ee87350e611e4e1169428816b1af405a46cb859e0c0a007c21d18821f6c060800d001e207a340c1652cd919b61d494b28cd71d0432786578e6a1dba325c43b24fd16b61b88593875e0f1229fc5d505d20b84bbc85ee89cf139c2ce85590b465d5473f853f319e3aa229fc3af1c0a162c0a084570e7632040d582c5073e05ac02097a90cf64b1a27dc39f02d60102273c59d1cdd122622989170b1a56ba239c4e50eb6045c1a5830488e3597c04b87d8882f081432b98ae85ab1e4c535425387720504906820d0dbe52a420b82d50192094a1f8c3172c490f4e8af91510c0e45021c8c73f0ee10bbe2c5894b284a574214bc0eb095d020e22084ae80d312a42e940658b323baa031d5b3258a4afa000c39108e2019455984710b020e441e980651656020c56580010a5e2a7c25c80630c4a29a4033c6cb081616944544063953e12e42978735007a00e47db89f700c6226c2734063a4220e9c545400188e216041c8806507a62cac177877507021cd47db89f701062b2c365894f07e229a420584c513020ecc00087dd0562031c14b829124b602d2000cb2b0002018c0348067007a28bc23985d10ba616bc2c38ae914fe1a0445e80c111061f6c4be88790c9511ce01b803d088210ec2ff905304be48b21f8c73505de3edc4fb8083159628bc53486cb081616942628451130219b424c946916950bbe0418acb0e6a198417787710e8a27dc53484c512c22602177c371070227dc4a78a69098a2604158810081071cd42a187431f8a4ecc3b88b4b06e20e044fb8625129e00f42d985cd0ba229a42c38ac3145e25f444092ad273a04044c0406588e20f4c2c0803d00ca020c04a8b3312a21cd41f88acf0a861d0ca4185b30ee227042e6831b14de161c4fe82c3146e0bbc41f897c87e31cd41f88625012a11cc553809514de00f401c95b311b622e444e983d09d22bc42c385af0b9911ce312803d007214bc5538a6f097256cc45f84e687e302542eb8fb713fa3f145678aa7058e12e401e80390f9620dc44d82ef27ae139a177c03b00720d2c1bd82ef13810fa693c976881070254599895101062d42032c47100ca0fa450283f114923c0451f43f1940a0fc42ce943687e316742c085d7007a14bc2a18a3f148612e4a22889b0f960b1c16289cd13261d141d7866a87d30f4c238806514a628144a083e9010629721f4d2fd12661edc16b8a3e86371d141b887710e3a1dd4819879315861742032c47107a61604032831b0b4a168c55b841515a90c6e23983e913ce1b2c1f88935150a0c6c365803b007220ec95686090c4a1dd41a5837b14ae269a239c3e913ce175c201840b156e150ca418473134e2b5416185a3150a12ec9fe938e87d32a1424483e90806102c55b854308e616b456a44898b4a168c55b971b15a90fa61b88a850d960c6c3ba94950c4a269c30488db1072164a18dc03d007214bc2a18ab709724a74a3d84e680cb160436584710e6a0fa420592bf126e4c9430486251f6e01944e887350d9624dc99286090c4a3edc49987b705ae271a032c58108e20fa420586cb257e24dc9928609126a229c44685a51c5a12241e984c50a7e019420e8a09114e12e418d984480cb018c032806900ce192c4bb88791196201445984fb063a06ec1d991268a7f11c42c0840b0d964afc49b93250c1218941e9800100c601a403380370dca17e435a8fbd0c9644a4472905726ca57c406090948a130d2c3ba431b8636142a27dc06500d2142c28484b90a7d13161d58a3887d312241f4883d15810fa624484c514ea251439a86cb09f60dc47db86250cc61ca41f492df07460ae41e444fb93b213ec4ce8689126a20ec2c944fb93b21aac1bd8689126e24d44419325113e13ec50743e98d560fa449b44c5891213141bd94950eea2764312865d15821a2449b9325273a3d5c4b144c589121cd401d8039133a20f456084c50c4a3edc3ba89d906960b0c3448ee505dd20f64a28082898b12244a286cb098a1d144ec883d0d11131639a86cb0ee21db41bf83810cc22102244c5430912250c262942f128d12262a1874329064ecc39a877106960dc43b68625091219841c0837f0d962106049883d25be4c4c1d1859d2b7a174241ec6ab126e24cc46887b70dd61e0424b983a89131b2c2eb803b007227bc4d982c305de20f441b93250f96182425b8403280d11c62c08471158e0c8c2448b608b5b26bc96e938e89132a5c1c88b590b5a019403489af14521acc2c793cb091224a4490853d110648444568f31262621ac2d3447187222d6454b8a6308e22d8495f8935113e2104514447188e216b644f892705ae28a2238c4b9007a00e44d784e909ce2b942c3852f0b5a17321e9c581072227ac35883d316b23b2446a88a308e2210454b44718d620e445ac8ec911aa228c44288cd11b200dc01e8a970b1e11dc2388f310cfe26f2239c7432fad0f4e4f5858107a611cc3588ec911aa221446b88a3119a236401b803d121211dc2388f31089e19fc4de8a75110e29e24dec06300ca01a403384890a7a) (ReplayFast.packedGroup 6 0x2c762238b1c9567108ca2847559566359c67c400f9d86003a200cbef08024f547379081076e626c0b087549fab089410f91408e671ccc8b64657aee6544432b4fb988a601027b8c14f0292428a5f7cf2d0803434c5f7819d08022fbc0828165128e04a2761d0f322de0c5c8cb4def81a25952200c5b50a9e16d42004cb187fe51447ca84251ff1100620086e5247a3a225a4c0d101ae40ea399c31721e118e65f28bd10b1a2e62200c4010ed62fbc0ce83c488032fbc850818309b22fbc850819703360674959905316921cfc3d2868b24a616ec658897708021ccc7f783431ee2096410a83c521da42a41bd84231bde3ee431c91f89bdf37bc8328fdf1faa3b0c0a494510c7607648ac50a18b7613642cd81908e6742ac399878e9fc716c4a2890371fc541f688e90d5062e445a00fc01f23fd41ae37491de8de71bcc8c75063829205548714b81a1f6438437490f28de74584303918481a71bcc5c0400fa30e45bc8cb90f3212e034c0a5800e97df2fbc8694f7184b260125f7c5b517dd2b1e1bd83028c733dc431c814928a203448318ac720f918e687390dd214241ac86b827b029e034431c4bef89b21dec2dd83b70b360bfc1e2818b0d2a059c1bd8bee86870dc41d88342a1eb1dbc93c963e8803110c20085510e6a4d32855c59b215543b61e383c501d22b820c4c0e90311436682690610dd241621a1c9030685433e86790b0a1a716d42a750cfa19e1ba486450bb847a27da855cfef214b47ec8c586e9241142461db83c8a11f462c85884e1230527564ea918ea11b4c240b8508981ca062232dc65b0125421e92f911a822b1cb4395811495f7040c57d4b4980962d2281bc5b1206e514283cc09120f1420604580870aa941e60468554a0ef058459b421183960842839c167070541a611f89f68617055494442698d1a1a7c134425d846e543418594e284af095c12e86a4a0cb368424c8d48a0bb0edc0d544558d16115279ec9051e79355631b862d1aa9414e21e841ea08f17542eb8e90a07b00e481cc14f28a140de218842b23a5409e54983c2a04b409cbc38e8ea00f0554ae54fafacea54347d74fe3a3d610948ee4b49809e2d227efc6e531a13f5687690f50bd2436218ac3152c490d0e3a583429f9b027cc004115822a29927e5c5e127093ea606f804b02925a247d445b181be06d440288070f8a25bc2d84f95807a037c7ca46f381ba1bca5c0cb810de53f060a493c703652e060708b809f73434c852911f221e3afc88a4fb5a4f64d9cb2f4fb3acea00cc20c4faf8bc61cc27cac42d28a13e3e2338d489f0b4614276941c9ef7489c39294649ef3065c8814f71844e088489e4f5581b6033c84b4f3981b6037c8224f31812e58ea37ac0df0de93b9682c8ee3212d3b6eb0280b1012e424a4fbc05113ed3b26881904d0bfa460a73fd18d09ee43821afc31706bd39d673a91ff085647b273ac435084e47d26f7c49f093a342a4a2c745128935e602880e301251bd606890968de7446483890808ceb1bd433a86f2970b1aac7aa45f3a106446c85885f3220527364e68b989703034c839443980ae10e40494b618052050a5a8c14f2cad2d2e0af8b4a95d701545754b4b865e050a5a4c04920d12d0e0af8b42826703cc0994b4380fe0d9c0a14aeb95d600d40e58308967f053c07995c69677013c9b64123829e048a25ac0e709692cde085814296671af4595c735245927464e88c70964b1fb42a884ed12010c3e1878d9a8ef31de42cd4b1b874e0ea45c1433b86765b4a57fc00b05ee1cc2578d163043a45ea574c1cb25092b96196929495bb05845824acf845a60ca107c2870462083a565ce2b1bd920e671596e51bb635dcc2d8dea801f09cc0074015915e137c006801510712b1e83b8ebf210d2b065608ac720ba119c82a4ac788d211ac8f24ac1a3be416423691fa956f420c2419184956733e4243848121292a5e8338483218d2a46112822922852a2e2de8e6e91df091447746cd8d9a55e225ac441096928fe2a58a3e950b12f49f58a7e9297150c96a49239296129c25489230fba0af41e44a798c5a2e6a53ac4d9017d29be73a84d91c5637a2222d46125c50beea24864727c60bec2228379152529a60288dee907b03ec21981e101ee20f2531c22d00720544a904a5d81d611042564a5782ae54da43ec87d0fa9294e07686ff089212ba524c1cb051211142fa964304b5290e07995da947f153415895c29473102c48288a5253928a62d08f22943f0b141638c18941f0b1c6014a05874a0ea464f49f781ca024a4f7c05300aa0cfa4dec3a9137927ae3128fb693cf015411a809289d312e4bef84e8873b0b1c1ce49d983320f1a4e8cc5b0b4231424e6cbe109322eaa4e3c6e9221926f61d38b809367329c1d38daa935f1a4c3458b48934f269c67383a517cd269e1d483a71709186e10a8a5f0e821964943861a933b4ddc9b94993884a5a124c0c1a928b2032a4bbc091011a15424b1c5e9086253224a8c39f2541253e3df88ba929712a425387dd0eea1bfc1e4494786f60f124a2c00b06d61dba4a1c22928a10e6612283a907310e1622e838489e34ab4464945f0c1213c43ab49418d9e62fa484c8c7119217b43ac81d506960c0a472c8e5041d23be36488ec91cb08cc11a876e91b343cc234904091af40fc23490c8919741148958469225d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219c18884f0975b50345d644bf8bb212fc483513d8e4a1dc2899c457254e29fa890c12b29711efe49a893331721efa332d1b121ca13dc8db415b88a2056a16ac745075e0dc43b8877513de1c7433282d4a2230aec97450ed85662eb4ad981ef0c4a3ef60e88fbca16b1b6c159965c91ff1aac3628b0d284e24a44939325119218b447f84f50ead3c9625c95129e3f50745994f19858e241a63bc7dd0795312636d82ad2e9530a61d490ed244126763369225246d0bd617a905091cb26748db41cf839e23925ddd1111d152c56392876e8dd31ba48fa4acb8e361c8c3b74aa5843e08a48b049d19692033c83a443f887e58b44f34087811e021a4d4c4412865266663b8c61189224b4614489d8e8a4982419c7450ee21c741a246ff859e0c122b9c6ab28f1154e07684638dfe559a1c9c153023904b6096839309b202fc07b8aa51b9a16946bb4393825a5fcc26c9411159504b6096818d03160e4c05b80b913022bec1d781ad2512032a1aec2bb12e10aa678f8d76825b04b40bb83931fde267416d91332402055c0db8999100a1d4c1bd884f12c2466c1ae8363061a087c11291732ade455a152c4f5085214f2096c17702d60e4c2b9899d236646bc8908f19216a055c09685fb0aa504b60db880710661b9415d917d01ba0aa409682a504462eec2314573962a15cc4e8839f113915ce9038b151e3242d41cf8d511c9e12f422985730f7624e448a8da893332a94715913d13322a346e6417982f226a258ace29073e314214ac22905291136c68839f31c90e4e226859d07252b2e05f80f70f2e2a9456596e51bd20ebc4e6c6370d8a4bf448d893706962344ab883c28727136405f80f72fe65044a8d8797154a2b2c6e696e51bd2311436292fd0c6e0b1449b893509e248ec4698deb0bda22ac1718393177111362df8177031a062c05b9267089a04943cb837b16b60e142c181e5245511360bb818b24ce485458a85fb0b3a2bec4d38f25095647ecc68844d13993c967928e8aa4cf05dc933528985560eb41e3521582ee48549338796a0131abcc3d4ff98146333a58ac5bf253a4adc2ce818b0f2e48540c68ff920120dec1c2825904be2c52804cafb2012069c99495f0a0130e8c1d9989920113c967148da91e4a5b8a804d0090f3e24cc1ca8f24a0134a246224f25926e223449984ab1c5237c46d48e831aa2339463784b91a62107424c900909f23c9290ac18d031602e415d92150796160c1c08dd125b54ade94e9267875e06340c583c705560964af889c324cd4a7e39196ad28ca0e0409451d386ca07943654bbb87522eea231cc6f1d160b141d484628aa73c6485a863923a60b141d48463073e154a231ce4f08c638a285acc6f18b61634611417982f2136c26e90b4a53b05dc2df5295858a18028ddd7852375432e27090caa51331bc2c78c22810f021c259528781a203cc93fc2e52ff126664cc8de2a4d3034417297faa407480c87b84f923e11c7e07d96308e2f1c5c38f8772a46f0ea491b499f933e197a933d28d034d027604e809b11d549860059574a4bf0344c005259873e124a660cd8119822f021c2c3032ada1cbc1c28582962b063405b943b13722c5401a84cb0b052c56a1d8b149983375c66084c51c05493e37f83ca81df02e40774825904a3ac2926c36f06da024a923cd6d0146327291dd5570eb12e764ab8b9ca46b05dc2c1522d8f6e0b5a915c4cb0069489e38d87230ed9258e1138962a42b1c8c38d96ad0eda0adc33292708e4f0ca43934fcd81a23f3244ec89d1d15267e4cf8e0aa417028c0308e0aa3f31a4434c87069f933f244cb51eb87fe0f947bf8f9b1de64954b1151e9a6ba30028eec0a319290aa615480dd2689452e8a58e8a8e7b1d3439e513f8456088c10e913ea3b728145d151d78dae47568a692f49d970ffc23684671d95474e7418e4b0b1a35321a0c6950d1a0d0438051a39c5644f4b728df327422ee287dd0f121f6181c86f5179a3e6482c3039176a2d739a49338e6ca2b3111c93f514d8896111c384500187fe10c4212900084030504100833ea297028c6725149875e0db41e4513d9c5637c289ac7513155447e5418afd07de287288cc4bb31e944362c5910ca22b5004989511197ca5a5c672510fa4761abca048928a21b1e144909211122943b6912866ca1cf1efc49350dd874e33ea844c3a917f140168028b1e92ab014484440b381662554b2f50d7817e03dc68e50d3813e25e2208c3cf084a1042797cf2f148542ae826901d2205428e40088030fda4d54a7c8130a14303ecb31508181f6576a3c6c78d1f6b40b40bd8fee92f3037c4bc45538d8a154a1edd5c107b50bd60a78fb4820f041c17a4875843653c2099c1470265198e10d8874816b198c05a4211845e08420adc6ad02b502162238084969b0ee45a64df58d8637d25c5c74d17152d6e0058b5a96d31d345b4506b8c4e391a832cfef20593fe67458d530b1e37ca77ad4332cde14b2761c4e11ab11e5e05f87971549359e0738e889ac31fb44008e729ab347a48359182903f027c40f4d558452401a3b0c44b0ec2155267cd1fd2a464632526ca4d19f20e946804cf9949a2ffa5f7cd5517dd0b66bac82d90b4616846c742d99b36169470d4293814633420f4d2b1256e3bd20e8c68b0d260a4a0e6c1cd05b2074413140b583d202d25f7cd611ab1) (q (ReplayFast.packedGroup 6 0xf417f4e078ba20f1c05b81a3022932c65f78d568d3b00542ee85df1c0d02b634e869f1c76068405648219dda3c422f0c4db204516a6800830b1e363d4c4108f4c86170c2c11682211f050c2e7df821f1f3107b674081868033089418540158b523b7c2d480150e421c640b3876b047a07b4af985e1088e03b400c8085160a0ffc1f285dd0bbe495480245e186f61c64346878f03da32c42f08e211f69178600a876b07fe0f940f695f3007a177c2f185e10a863fac7fa8ec106d6571457d93411ed6016c7778fe29d8300542a58cb103da059c2d487210e325da4710810503120632658c1ed18f757cc5bbc18504d107b61bd85a91906005411e876b02ce09a40748b051fea40040f68447003201fc9a08ee11ed507b600a85a9047a320c13480e90d1a1dac34a870103da0dc415593411ed62ddc00d8167160a3fd41ff803d0a9632c403f8ec096ef40d480a8c751fbe2dda63acfdb1e1a0ba47bf4b7787fe0f942ee85df18ea31ec6098f0b16ed2dee1ff803d16f53bc6740818a8b533bc439087190ede16a41bd8ffe9de3288400a4eef82923cca770c05b07fe00f4a288ec1829e052477749adabe626b274bc3ff007a006c81c4b7ba8a22a6e0a781551df126b634f868d04c9005600a8f7c814f3b847cf9316802b00540b18ec1014e0054070d5f304d1029e00a8e970d1a06149888b7b20c9005600a80e11d2e029c0c848af80fa01dc25640158e421c643b680151f0e03840c1933885ff006ca2840e1830e005474b83ff0bba03ac88f89ad0fb9005674b83ff20160bfc07080a7002a3b2c68e84db09c23c12053c3ff0bba447c0bd87530d1a029c5bd80f11fde22bc80d42ff81c20dec0c1960c81c33a5c34a80e106e20f0417f8efd0556269a070c0e125ca402c3a987210e321db41208a9b24ee51940f68a591ffe3fd477b8ef081c3006c7af80e11ea13a5e74b8f7c9d830decbd84e979d821c8438c876d1f0e3a5a788c3ff0bba284453b83ef15753c1e7fd83fe9d831c8438c87711e0e3b040c085d29d833cfc783837b0e421c643b695f302c6402c2ef85e3251a04a402d8f1101e20dc4ae2937304d63ca40de8ec110020f043f681a720d24c04789812f1e2a086c18e8f749e2b3e2cb188f909e273c4c10d8f1484d70ffc01e87c128a24d547af8f3704d63aea79fcf07030a174a79dc5b315f53ca67a6821b1e9d3b061ff803d037a51444018f6f26aa3b047d185fd1e753c1e7948f3e915f22bc7834f298ba6060c3a983ff1e92408a778ced10ea60ffc01e930528a222cc7b18ef11e2d3bde1ff8f6f1f4e3ddc77b4f119e523c427ddd3771f763d8a770c04f00923b82805c3ff085a10bc8054fe789b63c5a768d5fd2c1500563a983ff2036403478380151da13cfe1ff9023085e1d4c1ff9023202a3c3400a8ed69de30ffc1f28ef09dfb1d4c1ff8fe71dfa57b479f537782b2055c7a94f119ec605347885373809a012c78a4f6f844608747b74f5b8c0e2afa57ec4372d8921d605f8afd0c522c0237cc6950d1a1be438145b980fa01ec2dc48219e9e3c4402d83ff007a57643e188211eb621d278dcf1b1ea6052c7884f1b8292055478d46f9a5461c1a275c6f909d54dbe0a5815521a92bc628f8afa954b2a945784869884e103c43484a2a6db10ec9b54e27811e02441c1408b8116389a98cc0bf01ee347498c8d771bda11f46f4445987620db43a58458a6cf1c24a9987069ff710942178ffaa48f491c6b8445988b20d229b1d58d0eb54d866b583a9173d4d7e1108b3aa6bb0ebc1c1515f844a08b48af5359932e3bcc63e535196922744822534d8d264d429a4c5cd0f2d3fce3098ff29553149402b8aa8a68b035499dc487299d4cd607b8deca5eb4bd4630469782820ebc0d7443f887e184c34b4217842e0854015808901954c8e3a893228cb715242a380928cb3196432d53238282530442b460f8c1e1b8a248c4911c114c7e5de806117114c6605f80f7177118662198618a61b10cc29e53098b3e30ea97fc1670aa113be277890691cb16fc47252f598860184605494f929e4dc242fc6250669185e1d4885f0c2d43b61d990ec8ee71cd43308b3308861dca978d2f10b4616846c652f19b32169470c438f871e16842d18ba6a5bf175c367899aa5bb05ac24447ab8d8e18b43d544f1881624a42788926a5ab4afc65252cb8d8a4a9a964ccc51b96018470d463d8c7a39aa963cde3014632da962cd9b00c23292961cd130146323a88ac5d722294adea05886682fb17540be52a78b424f3294ed0252f112e365c691e8966f06bc59b81aca4cf34640308c92a47f2a4c4b8523782be55228d9c3a92365489625c9224a243483489094a89cab028c651429385263952915c27b290d0b5616a837120660ebc2a6854b13de29aa60bcc17014632223d9c7b31c194896162923ea4434b246e252159b8e360c0308cb2970b024c535885c8c132ecc5d780a316fd11ee39a876c83f3175c355862d161a2e144948927264a234446498090c121bac4338757043a101c24e847b02b21f0c475861910420914123806103f1480625c96929e7b0b1479e44d389a636e28d9c3a717113c7e3278f1f285546be69a80a31925466e3db95d09bf307ac6fc517d88a21ab49655173801651c4a0c89710a9a2a4a8abc4b91e412eb62ea910e89e34c944538bac8623) (ReplayFast.packedGroup 6 0x20c600a9548905b005452443e9802a0fa212dc01504b50ca600a832890430054759478f802a23123c6c0152e31044600a81108ebf0054b1f4731802a5a0a396c0151369043600a810c8e57005493c46a5802a1a92393c0150e611c861bb837916051c6612293d28e07168c41846ff975e2dfc0308ba48a134e740fb86250a120c7a37cc5e30cbd1a76c4193328d2b0f043ba42038e8e1b7492e86230406494ca0a44918922197a346c8cf14fd18ae1cf8bec8c3720b4c5946198c4a2e6a30bc0a31935178e73380a319a9178667a8ea882b3574449388c9125223443559383266637d4bc58867009a087424f81588bbf114c35595d10912515c49444ada56e12b2188d5d1124e2324361862d06224cca0acc1590c3117766a384991b3d16e6575972e8b53482c65e44ad8d86566a238c5d70c5a3cf222fc74d04a22d4c91743ff8c6e286a1afc0150e4d0d06bdf865e86174ae4be7430986ca1bfa17fceb12f223842151c71d22790a561cf9294851b1b4c30b410982124a7a0ddc149037509ae05789d0819f033c238420187720802134c1412269016e0a5805a83db17148ac4107864e041a0bdd2f325f904ee119861a822b055c46e41138076258a070c4471b6102b606e8d54814f055414a40698b3e2a1202dc21f06bd006e1128886802b016c00a801b0bba177c43a8068810317a458f4069802a016c2dc807700fa006c0569029095a01a202dc0ad0f1a006e00a87210e56006c02d80810b8a029a040c0150b72015c02980ad07fe177438c8fed022603840408f11203e04542c783ef1c262cc208ac023004200542ee8b2d153a18a454441139fda00542dc805700aa014c05685df20523e4c7fe8f2b1eb5016e00a801b0b721a54346870100b5029e5f18c6c8103015c02980150b723fb4788901f00aa177c5168a2502f614c4a66405b80360ffc1f2805300b600542dc805700aa011c01e813b00d2044c76584671f023d7c7938149206d01a6028805707fe00542dc900f1dd2119c9188a068037582408a80a700d204ec0f6868d0d2a1c0c34f844714d61c8439685df0bc605940b0875f010218ac00d41ed888e0ffc0f6846d052e3b5a0f6c0150226265a08ac269014d044e00a85df0bba2fbc6ab81131abd029e0f686950d1a1c0409d8015014e04544cb41ed80d20054990899882f700542ee85df2bcd04f623384a4822b00542ee85df253a1a744c3858f0b1634f2053c0ad02f501a60f680ad0ba604f425380690dca117c78386950d1a3a040c681150e06029c97d8259051907b60568ef0827b0ffc09d85e1002a299209dc0ad2059045600a811481c3014c02b80150b723fb4788901f0bba04ec07040ad815a04f400a807900fa155c056813d002a16e402b80530bba177c7f68ab510ea407a09ec0ad00ae014c00a87210e5604f45f18c6d104104f600a80ad0b72015c029807d0bba17042e183411fda0384788901f02774cbc4c38b2881c33fb400a85b900ae014c2ee85df158a2c8c59c8113203d02b634687190f1e1cb438c872b01c21c8409e8181027602b42cd413d827a07b200dc3ff007a3dac81a8f9b23d6006c54d84311022219209ec0ad027a09643968309002a31d4954413d815a1a54346813d04d21c0c99c80eb1d12381a134c0150bba177c08a8668827b1a543468707002a3f22070c0e104d604f40c28181078a09a464189b905fd04f613580e1027a3e1c2f185df078a23c4185875f08be400405381a30b510a36ae98fbb07fe00f41f28f6b1f8640d492a801b22be5322135cc7b01c204f434f8f8708be400405381ed1f0e096437c828d26820a8c7b5413d81c202b4135813d030a06044d68c8313722a640d283c4935b02b4070826b16ee04f22d4c05b16f616a209ec0150e5a1d7c182813c84d703841358c7b0d2a1a3438086f904b207b237cd035002a0ffc1f2872d0bba177c92a830918ea31ca34fc0ed088e2b8217fc1a51531038634f80e0822b4a8c92740e181c202b400a9339016e060c9e0811485473b4417f413d9de64aa2070c6950d1a038400a85df0bba19a437c86950d1a493c38340e18e06381a056c0ad027a0a8c7c385c70bbe178c0c280e11f760f14478830b1ed6117c78380a705fd04f605682a3057604f2151c2a30d3f06144d683ca854702b400a813d0df20f2a09ec5c71c0d02b609e8695015a00541ff85dd0d1a177c15193210e0240d480a8ed7130e11a465842a3a67204f60c280ad0d1a1a5400a872d027a096499083090e024d64056813d04b21cb4184801526423f6c07483ff07ca0a8c11e83c102ce2c1405393291efe1a543468701002a4b6478682e91d2e31f47b3413d815a1a3434a85c12a62060c1e580150bbe177433483ff07ca3fc4346869f016e098c08a926d1e8a3e047fa8db71d2e3daa056d00b002a0ffc2ee85df027a389c0c08e3b04d603840568f5f1d763cdc7b3846901322fbc9ab40ad84d6006c056426b802a1a542ee85df2e9a19a2056cfbb201617440568ead0c560c2c9b9826a9c7704f499c4e27827a07b2703c01507fe0f949228a658d3a265a4ccc0150d2a177434685df0e0e19a234ec0150bba177c907869c827b16540c281830ba21674703872d0bba096418480e9002a1a542ef80b72e9a0ad453281150cd204f477995d318fa266209ec01500fe04f471342ff87fe))) (q (ReplayFast.packedGroup 6 0x1cbc264834912ae081c5db418faba2248490892bf1ae905ee1d785950b0e351c6f382d7124e23240bd85b30d2e242c0a087512fa60c6c054872f09920d24735869d041639820bdc5951a8e379c16b8927119224a44688883075e1aac2c38e1f0bba367c686897d1cb20f940bd85fb17b505ee36486f10dd60a743128b331cd65fac1e1409d81b21aac2ca858702f657444909211013a1a2464a409d8b0e1654355817b031e16cc0e383b32d4a5b4413695d11242484449488d111061b143448ca508a212642c897cf08ea08ac312845f19a6175c04e882e838f5744490921116364ac20c7c6ab02f6161cae889212422165434492d5198905ee2ca85871bce336c31e85fb17b622fc0bd8c6529062a1a0bdc2c7117e31941bd94710eea0c1c73040d98b0e03640bd81c7071e348c25d83af151a34cc2d9873b0d2e242c0a087512fa6309c054872f069205ac1cf8aa9031e0e641038b9e871f1acc1d7838f316e4b4490c816b2fa636321c7c539151a374a0e3cd6b0d66114c70581c71c7e38dc6e141c7875e1cecbe984fb190d05ee06c84a102f61aac2c381c70f0224849088927119224a499298b71c720ebc1c785a90b66242c0a0875106361cbca548d130d3a343a2d4c5871c72341a1c7c3af0d560e3c2d9873b0d2e242c0a087512fa602a439784c90a4a0d2420181ef041618345ce8c24871f222c5ca41c79c7234120bdc4a10b0e38e436280d90b2a114c0bd8ecf0b5212ec780921902d60b5c49092110b3a0c341d7831b2fa606ac0d6813711160e3c0638d8f148a2a840e38d891b164834a8f865314b116a63628ecf1c7235cc29cc3af12162924be944a18d5603642c383af094214e4694878112424bbc2d496d10e1e34e448581410ea21cbc377c4c9040e0d2229cc3af0d560c342ca858708a614e425d82ef19d2486416b859d02d624a418d97d311a20b643778ad11b26071cbe7981709cd1bbe16b892724320c340b6816f0ddd14e62ca8587154e14e418d8e0f0f9a37640ac890b02823ad470247cd89da46b445b44a18b0e03641d786ab09422e8c122870f1a721cecbe98c2d02d60a52387c6ab0f0224849778a7f1a2d16a62ce93711a2d128606c84a10b511bbe46488a7113e0bbc25d97b50a625dac63f8a4f162e08b4a21954089430b5c494888319d216741d7921902d606ac86085d1251a125cbf784a08b53114c2c3859501b20ebc3558bc32e2a09143c085df125224840b588eb25de5f4c38691ad273114e62ce85b32182313429c8dd88a6f1cd432786bd15ed0d560308ea681b316542c380d90a6e17ec1aa865f133e4c7c1d480a331664f3c64d89370e1e114c35997b286ab12ec1aa85a926c2629468845a98d6646cc2d48b890da609e49538c132906332a2d4c4bb058e265c92198a525e20e7ca378c3886ab35ac67e8bfb08a61acc1d288bf048a321ca3883551d4514de2c38e0b0b5232f4691865f08a61acc1d385fb177a14dc12294711bfe0d564b8829d104d03662cc8587137a17ec06c429f8c4a5f3a06cc6ef01b238e437f95d11242484444540d993921aac6b79215111e3c0424c83551402340490c82d702da05bc494888311a2502425086f1162e3da406c829f30a90d563558499048a05f41638061074a274474d97b702d605b40b787cd0c8e17442248a53052e0f2c130c35504c11f365b28f01097616742d98f2327024a6472188bb108244cc25f87cc93a3018445f8c8a911f258c5ff46ef8d562724377888f1c722e44502930e911f2e8c68b8aff048a520ca388d391aca175c89946ef8d561bbc71c817b05ae167449085d1242229943448b7f12ae3012377c45313921aac3778a1f164612644478c191ee62e3c13c878b1e1201045d68245074624a42ce816b19e206b4c2d85d1164e50ac67b488f89762cb41d28245117e223c3ba834b2f0632043a0876d0e6a05f463c488f8976189444789d0965b12ec5be839f0f1628644948927179e220ca588a2717ea2fc439a864f1f892c8e5d98cb3117e30fa377c9c928e229941bd83cb0ba21dd414e859d0c4a3c8c45e932511a21bbc24c8bb319664e746de4affa3b62e8c13c8c2c93a3189445f981918f2193c64049bd8b0e17ec4e889bd1a523494575c0a3192126f635589bd1c722f0c7078ab51c6e11f46ec8dfd0b660beca24966f24e5274635589d11c7226f255eca650ba127466618bc3156a0e94122947106f60f2c14e89d0937b360c4de930e956b330c5e188bf18992a6e312864f03ba395a53ccd9b14f2365a433cb8300c22f5a2cfc59f1b0d14e61cf94668a6f2ef413c8c4684df229c66c94712842318c7878e56838f4f2c49388c9113e24a446889210d6618b4999938328be219c6fa96a72f1614e40e3821f0a6e127c13793ee95330dc43ba4a859ae238443a283710eea1dc431287351d3a223e22983ef111d29961bd8f7b12e21dd40938ac2949312dc96e49d19a522f0c6618e0508a6209a4dac6872efd26b61db8b3711e25ae45b0905c933312f4c524997897619f49e649878b52197a47ac8f5259d223e4968f1d0b3a223a4b1cbc300c22e3a478c0a92d711a56529869491bb1c849a748cf8dae208a3e6c5db0f991bde2eb82451579005600a86f689d7005427548c5802a48da12bc01504ad227600a8afe910f005444e4875802a4982432c01521e9) (q (ReplayFast.packedGroup 6 0x286465943558d5609e491f8c18859b15342a183b3059a2cda183c5430d8a0c1c6488cb71d9e32d2183d5d1124248441838cc51c72328a183d8b725a90bfe2a6854b0a8614bc17f83070a8638fc705854d0a960d541d183a5166e0b345fd4355b0960e7c91f8c86860f0bfc1838de1289e0e9cc528d7c860f0c1ca2782c7074e490c1cf835525e2265a1aad23f184d0c1e70c87b9073e48fc62f42ff99fa32f46658c9b19aa168476993fb25f20e7c67583e52892304a166c54b147e031c3ee4069881601a20e3c831035103be077854d0a96171c5358a210e15046e66c80611cd101ae04586830b3201ac08d82ff1049046e035811b0b32022c07787b28237022c03585950b32161c17f916b244212ecbed8b8d314901ae035811b1986022c17f82c7038e5f6c44783a50576208c9a788dd0dae0d2c38486250599071e69486b30b0e5f6c55a411b81160e3c17f806b0b32161c6b7811b060e5f6c0e343079ade1acc22992150976287c60c8f730f164cfc50c80411252249c2ce8ccd02d6220ca2f85d1060e33dc24b84a9094e223c513827919e20e8c35a880d1709046e030811a838f0aec41188dd0d361b5c2e8956b0b3a071a08dc2ff00d6022c6b786b3071e114c90a84bb0b0e5f6c68082c7111e091436a89d10236208c36b8354871f165403582ff0c7a379a184c2c7279d01ae04582ff0b2a161c1dd83a32fb601ac96383091afe34945df84570da26294b9e86b3048a1c3490e406bafb60aec1e5834b07760e8c2c3838f09760aec1cb806b014662949e78625058a1c2446e8c04872f12ec1cb8609258632bc35982c7117e5e0c61d88cf1b710e5e25d98a4871f0eec1d185950b0e0e3cbed8866871f0c3c368838f3166028c499922d19290e3e15d8d4319ae1acc22888bf25ea237441187090dae189437b8e5c8613028c64892d319410c1e15983b330ba16cc2e881ab1a9e54ec1208fbc85ff03bc045420b8416345c5d18d5d08f2443a105c6b30f1624a444196b507de2fc46da84792811071e82386b908a61acc791820b117a1894380869b0d825dfc37e88ea81df0aec1dd81c707961c249d4838101de3742166ccc317864c9c702426faeee06aa105cf23125a22f47488bf1301633c20e3c9230952129c34a8c768117022c0bed2a5013905ee6f0865f00c2335208dc5d70f9102762da8323105217442db89ac811716542cc809d011639b4732811b0d8a16542cc8d451bca161c0be8e1d02f64a245ec417d875e16cc39d8697121605043a897d318c602a425b872f099214941a482c5080607bc10596411cbd05ee1d483af097216b473492b10a6224dc49a91251fca220c468889f1012510c48397b5059a5fe208dc5950b3239b48b585990b2a33646a286ad0d8a37942c3811b02f6252c24b82451b3a11440be8e570e6a3f143128a9b0dee397a08dc5990b2a35146f2811b02f717ec5ec411b9c3a12e466c83a7048a367499b96e30cfe24d41378e5e8117046c2cc809d0116382425d8d6908a63abc2c383af02f61cec0c797d3190a42240b582c5118215c20bdc11b0b3202740458e091ad23abc71e85a114521eec49c866d25122fe208dc599011602742c38eaf21ba382425d98a881b30794181408b82364a2408d83af01b216cc34b890b02821d44be980a90e5e132429283490116032a06cc11b075e036404e85950b32161c2d6817b038e2e8469b8d6d0752472a0e3c6c508a6071c99b93cc838f1b1496783a9179905ee6938dd708a623d208dc5fb01b202742cc8587171a05ec25d83970b0e166404e80d902361b145c6817b0d5a071c25d98a52441071ea41874308a612ecc528bb1048a4da47e7958f1b761754a368db282f7349c5e086ad1b026294b9e870d281224da08dcb8d023612ec1cb811b09762e3496598a51b21046e6938bc11bae12f42d09399096219b206cc09d0b32161c70884bb01b205ec722811b038e32345428eb105fe11c4754920d1b92100c03441c78b3239141d78d7108a638442c3894706120bfc08b935b223105ee1d78d711c2216cc34b890b02821d44be9831b01521c6c39784c90a4a0d240b58eb12cde10fc0e597712f01046e2cc8c012182323416285991c22391412286c91ae21ab422984bb16d62d9c2c38a851d620bfcac78f61036e200440287ed02363d0c0b6816f162d046e18684bb0b0e05ac0c081832392164c7818ecd114a244c1a5811b2c02035c283875d0c86548206cc5fb0b32340c1638d710d5a114c70884bb16d62d9c8f48c010d920914bdb8e232b1d027604e80d90b2a399c6a086b31bc2161c0bd81c717aa0b5c4909211060e063e2d9818f12150c1e2ca8e19257e36620e3c3a90c360b5a0bdc6f919aa0b1c2fd8bd5117e317ca41837b28e238643ba8e5b09720c1a04ec0d902f602720c7c72f0ea205041dc96d10ddd05ee2ca8587075e05ecae8892912424c94908818f0b661a5c48581410ea25f4c054872f099214941a4840303de081c105860d11162f4a0c7c5870b2a063cae889212422071c69592bf1a11071e2c385ad2ba22484908892911a24c943558595038e0e3c70d92fd1b0a5f3c3d586252a3e385a1c7c5870b5a574449092110b2a4afc53c8d9b0c32547a0e3c1c711162f120e3d2bf25620ea45d4418f875e1aac0c78dcb0b661cec34b890b02821d44be98c430152) (ReplayFast.packedGroup 6 0x344841828f2be108d611f824122f608ec8a1823522c215ec408933c8af745fc17194ba8af33d547728f551db515362e0806a8a73163c3c542d18a861d0c1688fc50e363f5c3ba85390e12129c25487dc8a73150c1688775047a1d0c7e2871b1fae2a641c0806b1606174a168c5b305a2199c32a85430ba2249458142d18a8616cc168450788d61f3a037c06f03691416995857e89f7200440193650fda1f8cb0a890112e64894a8744f3a4b6072c947982a89cb03ec18e812e8963025c06b95e08943200c9aa80b0891309d41a74479a0fe0c5c8364475a63e197a232c06b0b990b3611882cc887f02fc1dec0f703c90cf6203863329850c4607984e1023d0bee1e283cb07464e2a168c05327610aa607b8a7483cb0b4462282fb1bda0cf465c82a91be61e5c26c8df10d1224cc3db83111eae37a4a1e858703ca3fba188c2a91be60bec6f6833d19721a2449987b724461b143cb84d91be224dc1688c451772091447383111bd250f43cd85870ac607946ed4311855237cc17d8ded067a32e43448937264a1e5c1688c450c8e37e431296d885530bec6f682d1188a0aa41ac840128d50aa617d8ded017e0aa49e483f5177237ac31683bc85530bec6f6843f1be20c446ed8d1d0552245c95e8474877b0bec6f686c3067a32e416383a503ee4e7499388e306961ef4955829d21210cf616890c118890bee17d8df331ce32e416383b706b219349598dcd1bb635dcbed8deb097a102c5dc81f70d9e590217dc2fb05a20d7462242fb8f2a0bec1688c452dca1e5c4e181d5067a2ee41d498b3126e24ccb7088d30f6e37a42f7943d0baa5ecc2328d1c867b1e543cb82d127da311217dcdf1319a0b4616882fb1bda0cf46f884d930821e5a19ec2d10efe0e7c19e87972512468a19ec33d05a237cc1de8cb9074e0e7c17d8ded2dca1b4c1228279293a30a42c3885b10b216741ec8deb0bae52c447584b70ab6113c2be8dda87b31b5c32a8bb4877b0becc208dec85f70b446f996e505f637c44ab833d8bf62ee217dcdf30d8a5b9426c80bf0f2e164c92883af069637a41e386370fd10b461688ded076e0eea168d6e505a2136492b8df117725c0c168925717721b2412284d91be20e7c16283a3256651d46f5859d0b7616f46bb8ddb071e3732168c2c505a20e8c9598deb0bae128465c83a517724f549e485bb08f210fc6e68839091237c2168c2d1094232e2168c0bf05a22ee4162835107b237ac316932685a30b1492993c912061d1c6e68cb91bd6175c316833d2b6635da0f2ca8306f626e45ad81e51be651acb4f840106ba37b20f2ca8306f626e45ad8af90efa1e540f282d119721d1443a857b09965eac01a42d195060dec4dc8b5b05a21cbc91a42d1858e2a0c1bd89b916b65b9417d8de90baa05dc4b0858331322ee46bb84b71a3a09142bc41e5a3a60b440f28ac70f2d0c466e685bb02ee0c4479680be862316ec3a9831119720ef425092eb26690c462dd83b70d4e4d0c98d8311266911e605f80f7048a2ee49e48dcd08f237c447d896103de0d2c6bb975321ae37ac71b87470a0a376a244d6e512521e043fc8587097a607c6ed42a9817e03dc21f8df1017e03dc86b84890e1a12f41548dcd27922ee223ac0bf01ee10fc6f8816b0ab25b9486b937d0b36114c0c680af08ea12646bb42a9848a02fc07b84a119725b9447382a910b5128605f80f72dca1b9423c8df10942555462282cf06ca25849f19318894302fc07b84a11b9a11e46f88d77077a24a499297e71bd61b749a1988f0b3a376c45b90d6894302fc07b84791be235dc3638a7d150213b41fa873b1bd64aa41cf81f888f302fc07b843f8dca0edc1ec971324a219a49078d77095610fc24c91fe8623161c1888dea88e31ab4be7445f92c20aac12586bd0696098c0ea929a831f150c0c7443f8b32435a1dac5991c55071e0e38d37319e34b2184c1c71a6e136469a8d2d0b325c4c1d8926683a70ed499441c79a5a071c68385af1a5616740e98d330d56361c68c41d3b08234b421f8d39038e341c36885af1a56167464983a70f4224cc45c938f1a31071e696843f1a7228440e381d3235e03bc2e685cf0a9615342548a6b18ed074ec2081c7838e34b41d781d31a5634b421f8d391a3250bc68341c79a5a10fc69c8c9312a2307c8d78a11157a324c696843f1a720e9c0e38d2b19260c2468c41c78efa24c40bb8e930e361c8c58e85b7038d10fe2da86a71cde34cc200809c873316d4a3a41d38b5e05dc2ca81ab03164a345088b2103a60b721cbc9310b2a13343d4812924dd0e3e20585d7097a115c48296412b1e2224915924086ab175c79295b2867b4c9448c88e31092236c1a894a709e62412183c2c5129d0bfe19e8af081b30b4406c42cdaade2212159d2b3034650c2106c8550b4212f4884414d829a03cc48084dd29f507461598835075a08340e840ef8b5a02542c380ef011617042ca82ff060e1aac2a6854b059a37dc1aa923f15690d562c380ef011616542e082ff060e150c2a5854d05fe0b346fb8a870d560d541c78bcf117e48fc62c438f859a15342a5838f07460e948ed894716fa0e7c50c8bb2871f0b1c355852f30960e7c1c797c12ba2249c44f890715e613921c7d23f15fd0d565ed88bf247e3192183c307193e336c2a18ccd0a9a152c3bf82cd171e0d541d189471ee6)))) (q (q (ReplayFast.packedGroup 6 0x3f34841918b0abe05ac08090e106ae150cace8141258a35d214bc0cf231608d48c4823f0b8a46342af844702d60404870816100a63ec47d68297033e039c8c0833706ae145c2a1850f2b3a04fc0a083c906961c4c52f875f0de65b248b090b119a639746ef83190eb6135ca694357820243840678235231208fc2e2918d2316157c19b819f2302039c223816100a60d5c0a1802f00522cd4b5c882907921c4c52f86f32dae334c1d3975486af04048708235231208fc0b0914914d10cde0b08a6922922fa214bc0cf231608d48c4823f0b8a46342af816b223604048709083035a027caa6848d100246143fd88190a2a414c5f481710c060c3419b832d0026458455281fc847f033c88d82352312462c08090e1230e173c06f8b450a262004401880726ca21bc44a823f034606848c09083156e5854b2c941d04da09ec01983cd2306458423387af085a0fcc7f984a50c76463a11fc0cf2236461c5a2880126ca037c2e7810121c2533c2be4235a236033c08090e10a5e17342bf81b5100a213c11a90b11e760c342e9815d032e068c0d091032302420c28f91a5209a09ec0759161065e45ec4c6918f0892279a11ac52f019e462c08090e109ba446c2e6857f250203d47bc41e3900a0d5c48f40cfa236040487080cf03c3067c1e340cf82024384029908301a2078488181e302ba4a3416d80cf230e170c2e381ad011601ac581830d065a08646d6917a819f061482682350b82463424380ce846b4134af1918883c7420c0f0910301a242c42f9814f036a20049b294cf03c6461c2438ab7231a59bc2e08aec83c7040487080530b86171c8c6806b15da12340a0869483c3040433f414d829e434a080c101029a461c2e391890b86463427b911b046a06040c290aa829b05340808185209a053488d80df029204040da880110061fb49aa81e32cd6460cb379185047e46342b381e0847f04040c085c122061c7c8c441e3820202640f0c1812205053688d80df0202161c0a48fad216203cc0a6904d036a4a0440088030fda4d543f195db2c0225cc25c830d05861f2c44d8ee321060144035852f2c0a138a0a6d0b101e6446c06f81010b0e3eb40f091890b8246340f196f92ff62004b3285672c4a4a049b284fd230a0b0c21e87cb1136138c7d48219069a45ec0b38d790299078e0f1810083c3446c08081e103c7060c88141e18a5e42c407980df2cca4a0427684f90d2a2bb20a6d33b210504068c5911b03c608fc2e281012312460c2d9941d03c2461485884f9029908fe14b85d2820300f40f1911b0292012c8c585c52312136c217810121060344b2a81b514ae51448588803100a13e410c86eb116246148268f1700ae10ec075817f24e2440c8bd83532c4904060f185c52312446c0cd91030a3e413408095f083c7446c8c5918d0b9a173c11f81e323061584858817f209a28ac236880326aa523a2b0c14926a60c420f1c61b03c608d60db8f2f216102a605496b90c2250740cc81732a8a2d4a0f1c2e1210602a40a4816502fe29a48268219006e035c515880703c6461459d8235231d078e30896b91376194c0f142e18292462c068954d1002200c9b293550ac2413404b965f2c8e123417091828ac30524aa688010fda03440bf90b12caa2404847850105c359bc8c24297a23605248c58fad230e173c06f8b451002200c40387ed26aa1f8c14b91030336420cb47904d02fe42c48bf803901e62ae4b2a897312025804b01908f05c213b48bd96731a62210c1e383a30bba0c7a14bd11b2316461c2e7859d02d60a5c2b085a901be5994b128149168a20049b2852f1f5a58dc28188a5058e24122d4d0830b9e15ee0d283c6852f446c0a4918b047e461c5a288010ff6440c283904d0b9e207c84195f1034a4ca211fd10301f6446c8c585c5231a157c11f904d14560264846423fa236440c22385c5231a0a5c2bd80eb047e16a42b39625230a015c582941d083e14143948165211e50c48d680a305b116a688d95150b5108fe2e29103223604ac0d585c5231a1ae442e9053230a159c11f8235161d15ee2768cdf21010786220918b0af641340bf9103283a461421484f903c2071c2c7858928665dbcc3f8583282238722bdc15701ae147c0da91031006066c9aa8ee32105147e8c5815701ae06d440186eb23061f8c40087ed006e532c04c90b10a3e438407d96652c623e1228fcfb11e76040c0ae857b0dde146428f86dc8ddf040c0ab81b510024d9440281a32302068402c908328a258e48b08b4b22f621c454894e1231d1bae21784db2c9d1b7643a81288957462c8c484ab02fe42c4375908301a21b72375c19b0326463487084f702991b768c4918b095605fc85884dd2caa19fe870864d832a0f1a255d18b2312055c82680d7036a2004401936526aa193436e918d0b9a19fc84180972cbe591c2469183095646144dd82ed0c211b760ce83c68d3b13b427c8695a83a461233fc8051162064c8708667907e192c8c2464da312055c8c580d7036a200c9aa91870ba610ccb4781152106066c0c98e7e8c3713b4280898323091866739860d964a2002304c4f3228517768c78221283a2cec8c245a981be03448c38a6921050a3eb69828e8a2310cc213842d231246148c18511283915fe068857d8342420a2bdc42f0852460c8c283d729f90a3e2878726847f) (q (ReplayFast.packedGroup 6 0x463427b911b021e413406b80cf06ae46120a6c071210602348c3911b021e413406b80452312030c8708149019e03ec32591851f1a58c2046c10f011a4d5402291890186438488d80cf029a440c764869d1079053602291890866446c087904d01ae030c87080712106033c0cd918d09ee0452087c10f00e2420c02291890186438427b814c821f446c06190e1029205c43f68801021e01c484181710fee22d4022918901864384067866682e3030c87081bb2235023606190e122361fbc04681710377240484081fb216105c606190e1100601148c4911b029201c484180cf09f24614325810f968a461a046d11b209a035c40180c30631011606190e100e2420c02280cf011a461c534816502ce42c48bd810f008646043258901034a4614280918c821f030c87090b101e645ec3f787e32c0645fa046d11b018643840a480df021e42c404680c321c2043c85880f32236037c038908303c206648c081bb22f6059c0b8918d0292033c2809185036a10f430641e182e2463406190e1021e42c401c911b01be052402580cf22065be4b1285672cca2014186918509da10f497f917b159e0fc48c7926522c105c606190e1021e42c488d80df0292012c0389083008a033c0cd81a50a22440c8c097fb2df20c54b12966505b6201c8bd830d063a13b4839967b247a059c8b0918f160a106c304410f80e2420c087814d8af64632087c0712106043c4ec9102821f059488d80c321c20524067810f209a40743e784ed08d21a048c1410f818643840389083223601140718d79160a110c8c291830a02594ca969080820f13d408a40c380e207848414071a23601c488183c7032a43840a4819d231a030c06880cf020e06040c190b1209a03cc04b8979230e111c08781670c31043e8bf911b01a249fc8bd4107a23601c488183c7032a43840ce82e12319040607996f28187446c8c481572a9a200c9aa8071220612ac06881831dc64132038d11b00e243840a4816b017606a406180d1019e04041db81b30b7e20042ac87fb103d040603890e12236052406884ed214101c6061807122363ec4081810102ae05548c4917b067608d4572410180e204040c2904d0962446a080c071251a027c88d80c3034646344bc918702d6033c8c5951b1f9a12348c2843b0a0a3fba061c071020e05ac05d8fb1230206b40d3827b22c20f2417f8103094901c688d80d121622d44858911b029e3f3488d90b101a239cc858911b2a0605ac06190e101ea027c05d880110061fec9aa81710ab2043c1d181ad029a2adc8c3963d15da01c4080414d819e14742df941d0566414c576410fa162200c9aa80c321c2446c0679181034646340a6848d230e46149b68100818742c407a911b029e00e40b58107013e034402480bb1f5a04ac0d383a303ea2004401880726ca1fb43f180c3210208fc36a84fb058e043c12289ff108d07d6858911b01a239ca087c4ed03e207d49828017084610141e684192309041e88d89f1020e43840a4936510025532083c32d223627c49b288011f620cdc14b84d722f6041c087918902ae5532087c103134a043c19d872689af4d9440096f722350a5e19b832d223627c49b2880102d6034405d81ad052e0bfc0818fb1094b041c5a5851910f61c9a19bd11b13e24d9440080d1066d0d5e214811486630c5c11f432da23603444f891610662450c3ed835726ca2004409832d05b652ea1abd36510020cdc88d4331a23627c49b2880101a20cc419bce7321610cc688d89f126ca2004068832d05f25bdc8bd432da2364a3418cd6f921c10a5e8bd8155036508fe0a494d0811b3e34521404595de0112044c04f007a01762129450808b45ec88d8045047e461c06f824100ba08e48a1803b011202440468a5f22c2013410c80cf1f620a5c8c594510292055c0a790e1231242c40818787134a460c4ea85ff1f1d0a5e10c8297029e0614858429781be00ec02687c11022061485895ff22fd08fe0228091019e4daa0fdc17f220501c60678a5c80bb463c06784350862461c52e9182808b45ec120918f008a10c42159183230a0f5c04883f8808b08648bd8241011202440468a5f22c2013411c91430076446c82680d7008a514488d80710292055c0a790e1231242c40d18195065a067c081918d22062bec02e908309da46143798101091a21f42094045a236413406b8239228600ec0448091011a297c8b081c1009a09048c78219019e3ec48c08045210607ec8708193220608fc8c48319052e053c858878713aa04043e888132522588a18cc4310856460c1989184852f035c9839160847f055c21b945083f708640448091011a297c1208239228645840e0803b223641348c080452106035c8c78149063a07ec8c496270fe604d427284f72206066c8c641fb8292413406b8241231e0224048808d14be458411c8219019e07ec858860d036507ee8a1803b009a033c7d88787230610c43e088112d850406a72904c808b035c8b0804d231e025c13d96390fb62074aa781fb061a0c7430186f321c201148c4815730c1033e06781012312055c88d4101819e04048708fb1223605540a7917b2162040c11f80cf223605548bd810121c2053c8588103028a050c57297cd251908fe28b82358a1e1d7a067c10121c2033c3269102819f446c0678235231208fc2e2918d052e) (ReplayFast.packedGroup 6 0x180c19e93db0cde43ec0a5832d12920c6419b91ed01aa2b3c3e187d1102e014402d805723da035402a916d0e12198c1e982591dc6415a19bc4830c0e45ba18cc31929850cb631483d10633120c8ff40bd80c6003c17f83a325da24cc3db893711a62d7c594939506322cf435c80bc86330d2c02b80550c3e1b5c31186250e4a5cec0ea82e30606053217fc6d100a2016c02b820d05fe0c646558b3c863301ec03e86030cde4fca17fc2ff2475003eac98063001e2cf41d780a313d9003e35a83a325da24dc992806300a2016c02b800f017a083441a897f07820ebc384947d13e902f603180bd106a25fa05ec3a325da24dc99293db0696253402b805100b6011c02980bd282e418ca289007080e250217fc62527e50b2eb1194f513f1003e1d192ed126a232418c800e841b465c2419194801f014402d805500a61d64a61834b09060aec007411380a2016c1d18a6714da1e7449b89351266234c46487b7041a2954ac98a5b02261614624895f04e60aec0224113ab26296c4998a5100ae0154312917914ce01e403e8a41022616ac52385550a6245c2106c05700aa50f410686250c52187c52d420d8d5e1d5c2f584db1481044e5258a6d26622902031c063022656c4588411380c6019453682d100c6015c5fb8065159a2d041d1832d126e4c9418c95b280c7015c5fb83a3065a24cc3db88b9126a229c49b932500f201dc013807b00fa0bfc19b80630b0e50f41fc85f915ae2954c5e8a8880c70b4402b8bf70ea61b9402a80270ba614bcbd785f90676018c312834522d2044c525858d140d044e312805700a6015487d804700a2505c37a820d0292044c53b81c705962aea1a2cadf0b1a2892106c6d11d72102c1068a7a8677015c19d433785a2015c5fb83a3065a24cc3db802700fa16541fc85f9066e0ceea1e91f115764d2c58f433780ae2fdc1d1832d126e4c9403183198c4a225a031c3190b1e2a3c520806314ed0c660e38a252b66281a17fc2ff0f2a0e8c02b8bf7004e01f41fc85f906310cb698992ed14b50c6658c8b0120124b8217fca1d05e7163c0f242e793c25a5c4b542e180aa0144aac42b395ea0ea44b54235846a2ab214bc6330c5e197a135c58b14ed08fe2058b40846b028c4eb421d8d5227320fdc05700aa1b5cb6f41f5831a18540c841e1af4a51220b8c245071d053605f8171029a32220b8c17118c2592405f41bb858e26720b8d2e7191605c475e8b7882e34b9c645817106b24c2462a4171a5ce322c05f92a50b6a0edc60a83a5239d05361c481b88267022c2e5410f845208b437640738d663ee202ec10302865b4c11a405ba11641d402b909500aa41fc099817120f64e9c2f2805d20762d2471090670322078484983cf00b6088410e8073213e01142349097029a154c2e3909880b7015c84a9093084a014c836814900b6421403c807d00b23b9c37d846909be425c84c810f0b8e2ccc2ab405d826605c483d805520fe0964022821d01ba06ec029906d0292015c84a80590072078402e909283c3009c03e83f882e305c483381331c4105c602a907f00a63afc836413380aa41fc029906d0266419c0b88b4901ba011412c8ebf20f505c616d805320da04cc83389730fce1f4c3f180390292016c8428057212a015483f802700b24d7c84f817120f60bcc0f087c12a22522402a907f043a011402d908500ae425412c903b0af20534b6a876b2131078602b9095004e10940fd417185b6014c836813320ce25cc3f3881500aa52ec83f41338266015483f805b210a0be483d821b0076014c836814900ae425401380592746425cb0b8993212504ce5a480dd02fe011402d908507822c4a02dc05500a641b423c805b02e20784099906683c305c402d805500a611e483f821f20da052c0f0817f20ea41bc3fa908082e30d2c0b8907b03c209641e541e1a0ea016c02a805308f241b45a48fc082e30b8c845405b80a641b402b909500f201f427684f90a02426484e8c2f00b6014c8368057212a13e484c84ed00aa11e483f821f029601e403e81f510a215543a9836080b7014c8368057212a13e484c84ed18da05c402d82db00a60d2c02a80270ea61d141a28e210e3a419c3b782e703c241ec0fdd5112125016e0b881fb00a641b402b909509f24264276805520fe05c40fa885100b61d4c63641f580ae425484b805500a611e449f906d20fe087c0a581f483f7014c8368057212a13e484c84ed212e31b402b909500a601541a5906d20fe087c0a587530e8a016c1a28851059e24f40fa41e1a12e014c02a906d00ae425483f821f029600f40f0805b10a207d64b7907483c300f402b9095212e109c029906d00aa11e483f821f0296016484582e320f64a2c7aa907104b240ea0ddce2120cd05c602b909500a641b427c909900fa01e42768501185e4272099ce8d026505362248219029a087410d9085008a41ec076807f20da13e40b884df29c2424a0b8c44901da01fca7b906c829b10a483a814f04d600dc02c821f0f8220440a684df2126538483d82e72c461794abf414d80b209ac83a814f006e1f049aa95070f8d043e26f84e12132426c0b3876b0b8e5b6a067c04d27d1030eb4b80c4811b119c7ce40718fbe533a037c7f70fda22d4400806f0a7501160678071210602348c3864b008a462406190e100e2420c0a691030336))) (q (ReplayFast.packedGroup 6 0x14e02983a3099d014e00f8025017a014c5338a2d2dc624cc45c93c31b4e2b9a029c01f004a02f402b805500a2014c3ce805b018244e487c917723e640c449a80d12df214bc27f88c910021d6c48387ed062e03f4518406380aa014c0314077b19e008a012c023319e009401180d5148e16bc557801f159a03844b383b305c22b1403b8e3881c3003c01180d50b8a009405e801f00a2014c1d480e102d6069c1d789db01460b1c3368ac9126e24d44999325108a488c284949d157e51c44d040e1804a091400f83a9004603542d78aaf148e115c05e87ff03764cb44ed839f2182268206ac025017a007cc4984cf02d60ebc1d989db0376259a05ec025003e167405e85a1312605ac26783af0766276cb4b8966817b167400f805100a602f40d484cf02d60ebc1d982e680c70dc4419402581c2018c02b805301aa149400f800f00a25b042e380250d2e030a031c05700a60354292801f0f2a003c02880e12d82171c08986970352133c0b583b305ce018c2c582351539044e20a80e180a6035400f80510d2e06a426789e502d60eccb4b896c81ab16cc01140c393f6028c5af40c180ae014c9028b0723e502f62ce8da68103015c1688bf7159a01ee11f8a6c80ef2abc1358acc80c7007c028805300b644dc90390f701a2168c0a481b510024d9406196a8804b01dc03d806301c1007e0128081003d02868b2831723210206341807880fb16342c58a0c80f3003c03b807d095d018e03c807d0b8a018a00fc025319e003c01280810b8a170c5b68aad147a163c2d9801f15a502065b68aad00a2014c6d381a915ea05ac90c8a3c80f701dc03e8eeb095d009e1cf9242804b003c03b807d163212cc79a843e804722bc007402195be102c525401f80ae014c901400f803e003c0408b5700460084012802716161b4403d4081817a1b1c03dc1130102007c03d859d00a2016c02b94170dea05240d9880126ca1fb40b880d5075e0ecc10d8317041a0f04022827312a603044c480a1121d086e0a481b310021fb4b12812f1406256407e899c82e30c7414c9638817b007c03d859d00a2016c02b805500a629cc36280bd162605ac0b889cf13de0d2c1b88a671236189431697d114b505c61d3890f21d6449c124814924bd02f6028805b00aa014c1d783b3139e257c0dd80a314ce136453686ab0a6a26541bd907d20c63f3203dc07700ae008402880530eaa29cc2678981075e0ecc0b58528803f007c03d8a50803f003c00f805700a2016c1db80d480f70edc4e983990179007e627805700a201ec03e827704361d4c338801f12f625d4316805b23ea47fc241895e803f01ec627807d04361d4c338801f00a205c4154805b04f602020b8c3a3189e00940298b390d9e0e944f989ef18221cb4c4584591cde2a2c4db8ae3058216745628a61073e05c210dc2770746086c4bf839912d9086e1d283a32386086c1d18399189e014c03d834313c9007e00f82ff053629b217fc01f04ee313c0118021004a009c03d807d0ea619c44af8b0b0553313c154862d14b50aa61d1805500a2007200fc277189e014c03d801f053626145af83a5068627ea14dc4d90d7e2a740dc82a8803f0e8c627829b0bae007c5a786bf09a25c2c3228a951e96161c4db859d060e2b8a00fcc4f053601ec03e87530ce2007a14dc753168213441da8a8e803f015c028862d003e016a13bc3a305361b843bd89af04961a9210dc0bd017d044e028805b00ae014c089400f801e0eea089cfc721e103568e28483238102f603c807d0b6a0352023c5d510c1003e02b8051001e16743aa804714a21674b748a7305a2291c2d08da71495011e02880570b3a1d540238a6d017a29042e7859d00a2014c2ca8a0714964f840d440d58aaa174205ec05700a216743aa8a6701ee2902023c05700a216743aa8a41008e299c07b807900fa16642e48e1300c736fc2aa404780ca2942007c00f00c60edc5b68a73008e019458c406380c63cd4031800f14e60ecc040805717ee0ebc7ac408180a2016c02b805522da120c8b74063801e01e402b802500f601f41db83b3075e018c35c82bb0e7a1c249a68263079619bc0f5935c80c72b4c0318af5116e28f2031c05700a229cc3aa85af1631003e03183a3001e011c520879d126622e4bf98597140e3c8c52540478d6e526492893a700fa009c1fe802300f204a4028805b00ae01540238053010203542418a9721e245b48ec9151028e03cc216821b0f8e137c27091ef1daa47c2040c0bd004e01f41fe93a723be02048a940bd80a2016c03c805700f601f40fd86d712b60e0c2aa820d067a47da040c05723da014402d805500f601f433791ff066e0202007c06300a2016c1d1805500a601ec03e811325da24dc49a8933264a232400782ff017a09dc5988319090643cc8b7831713f607ec337832d16810c6602b805500a61ccc1e889fb03f62d0213bc8d30da2014402d83a300ae0154029807b00fa0c6413b86250cde1d5c0fd86d712b60cf42418433200645b4399821f13d224fc357833a867b015c02a805323da43cc8b784f9216d09de368805100b6015c02a8e750c3e160458f85d50d5e1e4c19d91ed22de122c90d827731b625d219dc05100b6015c02a804700a60354241847f21e245b4399921b029609dc3244319a64a014402d805700aa011c029807b00fa) (q (ReplayFast.packedGroup 6 0x1ac444194ab08a6162423780db092e0a0c4e089c50baa266c37386c1090a321c2518f97063a2244646935502a6226c9778efb2eb5054e25d858907de49240a984e285071ac4626858907de114c4e089c50baa3c8c49693fb1fee22f445d87bb0c4a089c21b8883113e24ac23794ab2492125c06d81530f8220440e1899b0dce1b04643831d0506323218ec6b70e01070e0e181da86370f9442f4319aed64fc451442d585aa16bc49880c302ee3a4c2e684cd005612a4c1a8980861312f42d0911485ff0b14acc42fb8a6212e42eb8a3885db1c54b4d42bf8e76385215ed2110d1104463958111030d06e635f84d9037210fa159d5b1318610fa13bcbb508925d32101c72b0251074e3a08536817b02f469481d306b20c220e9c1d3017a34a427684010dca05f40f241e98696258205ec0bd0bf62e4a0f0c7351f6e50643358fc52eda50ac1bf966f1f6502f60e981e91a4e1aac10181e104ee34943a08893017909de0e980bd0c4a18dc68f864703a607a469386ab0407255c60e41e9817a074c26c8d250c6e347c35d8202817b09dc0f48c91059e0d9412283a903a61b9436581d5017a349c26c8d25256224d4b708d1f2e1e242205ec36503a61b1435596e11a3e1754b9d8a1b119a161c90888ed0f3e113c2ce855d017a02520f4c245075209dc0f081d30d8a028c97196971a4a24dc49984d906f61edc69386ab056607a40ea8df9053a2b1c68f872f0f3650f4b92856301290ace3a0830d25c624dc469973b0a6e347a13bc1d3183a09dc648970525c6349449984d90f6e5a646934277983a078413b8d270d7e080e0dc81e483c3074c1018d270d5634844ab8c1d0566189431381e08567074c1018d271a420ea4c59893711a61aac4ab8c1d088a3244b7089c32e7e347a101cd2103a61364692862d088a32441d781d309b23494690862d0dca0ea415991d083a70afc69482bd17260ea469181d31a420af45c982bf1a52080c69282ed0d9e282450598b3126a232415d9127127601141e480dd06964d8c3ac843705fd0bb615f8d29040634941d78aea857f348c34181e4857b5f6c691420383ca348c1688d1903a6348479a82d51a52324468283a72dc6131449b8b93264a43b20f0c6471a3d074e69181d3040634a40f08c1d03ca0f6469298c31a4e0e7c05184931922094c5c9420387ea07860f0965b1a4e080c68c4277915649645c94203983a34141ec8d250dae169436892bf126e24cc46987b705762ed417686251a3e5cec91d82e32729074e69183d903a60786694874725ee07920e9cd2521822baa0ddc7090ba60afc15e8056812b07940dd8095196d06ee13b92a51bcd025613b8de7063a0c3418c800b012a378c0dd8de10ad2074c68d834b1aea2edcbc6847d1bbe37740f094492cde080a0ddc31d063209dc6f386d90375025613b80951bcd09de18e831b196e4b1c18c827706ba378213bc33d176e1b4c122831d03ca0c6c65b8319258e0dec1d392b1126e20ac13b832d05f50cf618e831b196e0c64963833b86f6258218ec4d103ca166418e8de706760c6c963433b81de379218ec31d066f0c8c952840100d50cb60fb8dde86374a246f28bb70636378435589572182310a18dc3af075262cc49983952222310a18ccde518860e7c18683191bce4b1c1d381e52df637841688dcb2fb62edc61485a51ae90c666218de503ca0c6c18c831d8d06378218dc3a510522eda18cc6ab058e02546f18351072a14d44218bb72d6623ea183c16104190bfe31a945085cf5874a2a86f085c3175435787a28567494433441338e56617a007c00f02650ac6007854c8553003c2324253801e094a0c7c00f031d0a7e00787208117003c045406b801e01aa077c00f01dd0a6e007869e8533003c32c4291801e196a13bc00f22e504b6007812c84e7003c926426b801e0e120c4c00f031108fe0079026846b003c51f421b801e0c6a106c00f11e50216007808483f7003c38941f9801e37420ddc00f104505c6007898a8227003c5b140fd801e2d6a070c00f169903560078b348187003c59040c1801e2c0a05ec00f15f1024e0078ae08103003c561407d801e4c2a03dc00f099101e600782b080ef003c5494063801e29c202dc00f06e9015e007872880ab003c5354053801e49c201ac00f006901460078092804b003c3ee40238d5a0a7a010c6c703f1007e27c90e8801f003c02a805107660aac148400f80ee007c0108985186601e4012807714da007c1d496e3126e223405e8023001e125c51a8451091e020403d81fb018500860298023003e009405e802112be281c36983a90b5e1e84a018a4a8043014c011801f004a00844ae85af142e0ea425e807d31490086011805300f2009405e801f00ae016cb718933004222e40fd93c30b5e27840518ae680b7014c011801f0f2a16bc96982b280af003c01180530b8a01e400f80bd00ae2fdc031805b0cda0086228801f0da2009405e8023001e125c49b8933111a22e424793c30b5e008202dc01f004a008c4ac85af12d60e9c2c6899880a7003c03c8025017a007c24b805700a62fdc26783a300b6257c4ae89750da25b8c228840b2af5016e02b8bf70046007c01280bd0da61e8449b8933111a22e402d80c1144a0b5426289ca8183009405e800f092e11449e1848f1b4e008202dc025017a281c6d393c31495) (ReplayFast.packedGroup 6 0x58dc4b7935f0456422c10c916522fe27dc143832f2d8d057e0cb910702c202947ee810303462bec0d091a1061a422c0af8b4b251a0f6c8b282db05f2469c13d9673228e46e42f482ca82bf027c891919102aa3f341a78489090609ec8bf91ab0386459203fc0a52246041c8d8815700fe05740d18afb032e06848d0830d220e06d48458801100a46949b2884f04ea09ecb1b917f22ca46ac1978081232226348dc407fa36210a4891804f020e42f40af8197220e03d40d19281312a448c08391b102ae065c88381b510024d948d081a1211658dc76291ab00fe45fa0afd0bd0072448c8d8815702be6254a288145a32208940a241c18dca022a0afd1230072055ca2891912246055c0de81e3024505161149146814b448c08380a4822b451c44e928c820f03440d0908a814b144c8d8851d235210a489184ed0b660452041c0a501c6020c06541018852041a053c08b0b99020e05386b9164e46a40e0804504be451c11180e301062c7408091a6814f092c13681c1008a038c7ee8263050a469c05391b9074208ac5938b1d235204068d8912301ba055c04440a783820114224823b1af2448c0a280dd014e06d48c8880302ce058c0af87e3217a625408090e4850b110404183a10f1a17d4b2141c181c609648a395f114a609b415682872372020c5939165234e46a40e096c329ea54fa13ec0dd01a245fc85c908a8087045c8c88155272209f48d080430fda2004b7c927b01ba414412c917e84fb09b40aa827d22ca0c5c10f8c41100a5be40688199211509f6136828504f90a0e0e5956f250a09b413ec0a7008908a68c88fdd043e08a4116916522fe20b48dc41eda83a46a200cc03b0886448c0f68fdd00960a0c13e91ab0d0205942e08555236a1d4c1599107020a0f6c094919105b60062159c149009600ec283945120a20864111805101d245fa13ec2832356448c0a4804b007607b413e96732372089ca2a427da17a075413e428383aa110c89181ed0b8a1a0497f90bd04fb46449c883471d0d07b606f80d1235607b4845424981be4e8a123cd430b1635b2118c231012a163c72f42318b121634701420bad925f4457d41ff928a4a320f4c6e5010507863a0874d0aa907661868fc081db58c4a9680ec83af338c2a840ed89f2104203fc23d088203b403f417184b605c41f041c9888e542a0e1c231041905be1ad8153909e5e6a038c48d00e1047e36288c281370c8c200809a81f319ac327837b03c1036e356830b05ad018e06f84812c3d015e02b808b00c5026e2da83370b99017e0dc8e8a802f017c0e18559002e179c07c8921013634a40dc8d71309e0e7c3c4409b81f2248444d887f00be005c2f481c303b2179c01d82c508a6082c04c84bb0b1252ac924815309c611bc06d82e9086e04643e093551df602c404d97c2823306e45b540f980be005c2f481c303ae179c01d92ef01f2114c08c8aab039202642c6839f041615bc9cc892902da05bc260811e8393046455581c300be005c07c92390bd2075c2f3803b058a17543e584c1098615942ad809908a60b141cf820b073624a4124811f91061ec423784770fa2036c058411983860b140ff40f98baa34a416281c8802f070c1628559023e19ec12280171a522e8c0dc8d71309e0e7c3c48927107607a4175401782324bbc08f824704921a1c33d81c3058a07fc5558aa7013216341cf820b1252249c469883b0bde0bc417583e702a2005c07c80f50ae1005e00b95fa83ff17540e4c4bb0f95047e0e182b3097602f408f89210505047e15984bb017a1ac42298aa71556130c26081c3058a017c2ea923911da02642c6839f077e1e241cd892702de20ec94d82f1045a054408f87e110321eb40e48605062609f40ff42b383860b142ea87cb0233070c4668921023252b4141c099041716341cf878a823334a408c81c5837235c208cc2c5073e4e5a04cc1b91c21017e04c8d2900be1aa408c8921037262746b841198132017c08c84571a2d046635485d511de17ec5d140998386175404c84bb25264a5c466409980be1aa40dc8e110b1a574449488d12f9e360a02fc1c300be382c05e81b91c220e7c2c682bb0d721ac42ea878912522484469973b03aa098c4398243178660846c1405f8132017c6b58119038635c42c586af0bca0e7c3c4892911a617b40ea82bb2fb60eec90b83a3092e082a08cd8c31ad502666a9805f8386017c94988d51146288c46692ef2f5a162425d815327a2114c0ee843301b600dc77d87d10f8a2d54159862b16d5017e0e1929311aa228c92481191446233497797ad01320fbc2c484bb125a4f4422981dd0866036c01b86b10baa017c77d87d10faa22642518485090223b41ea82470f61070e6168c4d08a616240e18a232526077406d88cd11aa4bbc45197ad2492054c04c8b472ff9070e6168283189a12ec358858907de114c2ea81c3114222f492484e302a65eb421b97fd0fce1fac40a88b5063a11bc44088c7295a089c19697cb0a7a13bc0e281da865b30b46388c87189a070c49482d73186323218ecc4d185a070c45e97ad114249240a997fd0fd622d43f388950fc60fbc25d858909c610dc4e089c5063a1f0431d863f094629fc986431d985a126c61f41c38c4a3134358858907de114c4698883295a11bca55822701b610d418e809b2a0a070a18ecc4d07de))))) (q (q (q (ReplayFast.packedGroup 6 0x448c03191b102c2001c21f923d12ee154456e84230886111c22591a9234e46ac8dc804f007a037c044907702860174883802f0b623f341158221211645fc1079164800f018c8d881610022020c8918093087a17c43a98be9061a1d14003967329de1d940739191234e46ac0aa80ad085a3e748bf846903124142003c0632362448c062809317d217c421e816123722514043928d217a00e40a781b5100620149aa87e3022a0f5c8d384e1086246d4a2880cf0b8e001c004805922ca46acb35811d065e41449c8822f1af1045600896588127448c062806323620584008808300fe46a402780932356173c213810b15f641dc0a1805d217a441c01881b51f3a00e47e68801100e51448458877112a5ebc10c84a3234e0f3c234840f20a218c4086cd79089646e2085d1a9084e013c89180c502c20044041810b0aaa5bc422591a7237200f41e7808728a205540a79191217a0cbc081887b22ca082c0c295350c0e41442ff886908d22fba043c22d0442021a085c30d224603140b080110ea6152c3a280892ce61d948c88155015a06d48bf880120d206249b2810b20a102268918945251a42f40a781b501122012049d123018a018c8d881610022171cb6680e7237210ac049814f00ba07fc85e40e782c20044b66875322463f74b398081021a46440228143061a02b2049c0632362004489181b5100a024c57d90770315024e0b080112d9a1d4c891830d011259cc0408093232102268dc8945251a42f401c8a63019e021e8c8832f22c9018e0088083224601fc8db852f02ae018c2e882a90b9a022c0e184a9094e057c09b81b5083e014440391a9043210a427a961e80c7448c0ab852f0022020c03f91b701ee10fc0439895283a46a421484f5054a22b44598877112a104c20683cd2c2e018c8d5408795f6525494640119fba021c00880892352148428d80e7022a03dcc4a928d017e040c005875f0ee1045604381e48217020cb2f908a81cf0224b3791a88113448c00891b102ae021c2768083085214ec4568877051610348d383cd03c613b40418011236210a48918157010e01fc8db853b115a21dc209840d079a0a2c8d388b3112a018e06f8063094618c4bcf91b88023022400840c581ae09f48284093815a0112044c14100b9004604381e501ee02fc2a380832246042c8d58011220e3f3484580e7033e022406e917f01260f12044c10b2356058404191230022021c28a91a90a2e143c06281e501ee441c7e6908b14d2086407380bf009e5144044842b234e46e40fc84b48023042c8d580832246064c84580d1002246d40c0818305ea42f2085c4ed0a2a042c8d440c59fba00e401d81152179021e89180c5217a053c03f80870ba214548d491ab09da042e0419123168a200443b968d2cce469c1e697ae818b021c8d5807f0ba214548d48427009e143c28b912301be173c7ee81030ebe4a340c2814123222274828805d228e00dc966408780fe021c0a082a8810f448c0e185c7236a00460b08515235213b40a0801100bb05848918fdd02aa053c8c8805d21790046041912300fe46dc0da8801100e4d9443585a70abe441c0ca81932342422c00880c5085609d48dc808122fd020e03f91b7032e021c041810b032214542e391a9091a422c0c9818a8323448c08581c3032e020c276808700fe46c415485cd01161d442539589234e62542178a568107021c8918197217a053c03f91b7010606540c991a121160344243848d235646a4a0e843b083e55348d3880126ca057c83b85c7236a5af400681912c7203ac8b2820515b9057e15485cd011604dc20b80c08107021c8918197217a01fc8db910701ea042c0e192810316171cc4a8187283a020c8d4848d2115042e043807f236e46ac2e88481090e46a484585f117d2067ca4d4087832e42f4891807f236e057c0439107030e03d408591ab01be120424392812352422ca0e80e3312a25dc56e410ba17a070c52e936b2502111cc4a408782be01fc8db81950216064c0bb908b11ca121c73792eb2356021c0a1415f828204e48918197217a053c01c807f236e079407b80bf03f614540af91a9211612048d581c301ce29a46b381b5043207e44038b3b237107ee3a1989503f626ec3089213286907ee8db91a90a46120426381e3ac2e46aa0e1c0d701a24144041908a832f0574081912300fe46dc7ee928d0016065c8d881a115f60aa421f87430ee21db43af851b2352120408091ab019a07ea0d0c07f236e05047379495087e1744b2485cd01160b6425484a701822d0c365823b31bd065e946815d00fe46dc7ee81972352120424691ab2116067c53483c506ce01720cbc5150be259645f483df110d057e03f91b7091a2fa48d44107a83a6252052c43d0ec6231476e832880ff0294891807f2352057c0cb81a3220e468408381a12116070c0a790bd15f64a341b585f08387469413d9165065e2fa2083d123014a057c0cb91070346468408391b102ae06d440093650342422c04f91a51d8a58e4136917f22ca08f419795a91695057e0d183c480ff070c8c8807f032e441c0af90bd2246053c01c8161009e041cbfd81b527222004402936514c658f48dc91ab089608ec213963700a2250c84580e522fd070e03f8197220e057c85e9123029e00e40b080a5020e06d4400880726ca58f4b3991ab2372) (q (ReplayFast.packedGroup 6 0x4b2a90bc802300248d8800721ca13e48d484ed0002041a004c00721ca000485e80f3028e3f6489180c500124a040da880110061fb43f189012c0225cc27684b905860d34abe9191106e59cc1758227237100260049123018a001c8728001217a03cc0a38011003246ac2e285c7236e46d40da96bd1002469c3f6890109da14044c191a88033448c062800721ca000485e8147084e10d48d491b9036a20043f689012c0213b402e4011a246031400390e5000242f40a380392c89002600891ab000e439400090bd001202442118443087a112c02189012c0213b42a780190022448c18691b9000e439400090bd028e00e4025806322ca13cc8a382271fc5018e01c804b044240e2021d1ab000242f43f68801003239cc891401981be448a004c0112356001c8728001217a051c89180df0032441c5a288010fda240427680088033448c00090bd002246ac06f800721ca03cc0a3801909da35840984019a24600448d580df000e439497f9625000e43948918001217a46ac06f9191062a4684186831722ca5fec141939080230004223801126d6061a008c01109da001c8728001217a03cc0a381310fda2004891844726d639ec8284011a24603142238009a5fe464400390e5000242f407997f92df24e4402188010fda580418683172ade4592000c009000e43948918149009600048d88011220e006406296652c4a06d427684f9061a200c402880723520ac49aa886f116246d42e9941d0876469c21784db1fce268cb0c835320a208648c880eb00a5006689180010022441c00c91b5030a414400396f521c9006600390e5236205240f284db234e00640379080803346c400390e509da13e40f64011a2460314004800721ca05240cd908b036a200c9aa817f1dc64142000c075234e110c00480110b8a46ac89180c502ca001c87281491fba018c8839665036a13b44028555109e1d4c00080192ce61d948c8814507d20b6c1b14019a246059400880090b8a46ac03a91a70002110c062800721ca59942768555029206d4403804b1fba46e421a841b228e020c32b8acb0062006409440018886031400390e52cca13b42aa87530292012c3b081e10ec646e4000814528a9006622181650aaa002c00390e51fba219444e94ef228e46a4213801880eb448c062800721ca01d42769665220e018e0bf806280eb002400885c5235617048da8467085a448c0628165000e43940a4806302fe441cb1281b51f3a3ea44018807043221bc44a8087027a46a41e7848307e6422c31d810c80c7002400885c5235617048da9123018a41440c6800721ca05240da880326aa5a3c0cd908a8023059400390e5224605240088181030a441c82880d7203a06d427688030d0207249aa91a70bfa46aa008c1e51c560594004800721ca448c0a4804b1fba46d400891ab01be018c38d87230a1a15443408423087a112c8d391a923721dbc01e83cf08ce020c8a3822700ea2642031c1e51c563f7403191910e621d8c3af4063802246ac0b2800721ca448c0a4804b00c61544340843d0896469c8d491b9007a08b41244063a24600448d580df236a001c87284ed2cca441c0bf905108d60222008c1e51c5603dc0b28009000e439489181491fba111c2a881d709da1434008919100c65da4082910703865992031c16505b6002c44e8085008a2a4406e8eaa80231cc43af4009a24646dc008800903ca03dc05f8063236a1e4403f927d1fdd022600390e5029206d4b3290a3220e05fc828407f80c646d40b2800721ca05242a88681084610f422391a7235246ac240808c80c7001c872814900960604883818520a200dc06b901d036a159cb1284ed100a201c8d48063010e1f12008d123018a001c87291b7029206d440088030fda4d5400884ed0a0246a403f9625025e441c006818102fe46d42e790512c8e260c8d3407f8012004427691b7000e439428091a900fe448c0a480c5036a201c025806328a2021e0b2800721ca012c7ee812100ba46e4116841b2322451c041c7312a6901fe01e8037234e41444c181850b9d018e02e91b9086210d48d3898323550176186800721ca59cc93280a08023001c8729123029203140da8805109e200c9aa88010fda00240b28fdd2cca3f04aed910701e2000c0068013030205fc8da85cf20a2591c22390a3234e5ebc09489a92e620b6c00883db0aaa46440a2875306c50046b3791a930d649442f297af0066200c4088805000e14b42a1874d04620044a9081df237259f48a34011861a08640f9821322c9002600390e52246199400482a9018a0762004c0070cca46c4891800721ca052403782df21020034883817f20a228ac06b84a0800f00440038afb02ba040c00481a12519001e02d90bd224600248d88157000e020c02e908b2a9a1f5c940405da246001c85e805b271a064c883405b818a448a004c0070022448c0048afb20ee42f49d291068013058400880090aaa00240b08007002201fc21e8447235607940858f5c8013001c004854b03c9002600891231fba0024197876b00b61da41b5916523720334052928d009a08848d490bd085640f2004c7450ea60c34003912323220554056917f0012002c39a928d217a03140919281272203d412e8195220d00260b0912300fe46dc0428955031246ac8459051012e25e2003c0110106) (ReplayFast.packedGroup 6 0x10fc9cd80f4805320a4014411b82360252014c9d30b6a1e9c97592a507324acc0be865f014e00a429785c720a611d420881d702f632b20ebc41103ee075c0308d7c83af1d5410b81d6882333cc0308dfe82f7161c39192a5199601a4498817a83af45dc8b6848122dd00a605385cf0052075c59b402991e25ae40d580292da505f64e9840102f9103634986910d1e547c2759542880f02e47e9440585765972044d6a52da202221fecd5305e6017a075c0eb088e00921fac6e5010d03169f280c51a8508360b2820c87e7112c0b38050812302440f241b9805600bc2dc40d58b5e03520a7c1b9029d00460dc8010803306e400c43e783724dfa004c1b90011047e0dc811e808706e40214231837208c21f2c1b90921091e0dc824687c706e4910411b8372046a1f0c1b90f650d060dc834087bf06e492343db837245aa1ecc1b917750f5e0dc8c1687ab06e45c643d3837220921e8c1b922950f360dc8cc0878706e4c7243bf837242221dac1b90c710e860dc9024873706e47b94393837230ca1c7c1b911d10e2e0dc8fee871306e43bb438583724eba1c1c1b9266d0de60dc8b5886ef06e45ae437583723a721b3c1b916cd0d860dc8a3286bb06e466c435983722f621abc1b917990d4e0dc8c3c86a306e46b6434f837237121a3c1b91c810d160dc8e82868706e4727433d837239a219bc1b91c390cb60dc8e5e865706e4642432983722f02191c1b919c90c760dc8c6e862b06e473e43138372340a188c1b91c510c2e0dc8cfe85f306e45fe42f583723ac2178c1b91aa10bae0dc8da885d306e45f242df837236ea16ac1b917610b460dc8c00859706e472242b383723aa2152c1b91c790a3e0dc8cfa851706e474a428583723702141c1b917f109f60dc8dc884cb06e47574263837239b212fc1b91cc909760dc8ea0849306e4646423d8372315a11dc1b918c508be0dc859a845706e468a4229837235a2111c1b9174108860dc8d44843306e464e4213837230aa108c1b91ac5083e0dc8a2e841706e472b42098372356a102c1b91c19080e0dc8dfa83ff06e470441fb8372380a0fcc1b91bad07ce0dc8c4a83db06e46c041e383722a7a0f0c1e103c646f426e90be83c7137c26d90c283c346ec8e341df8efa080a0ecc1b908990276041809b829a0ef40a681df03b21a0c04d814d03c201840ef81d91826100404e8c0c83c305340ef81d90e920e2c954409b829a077c0ec83b7087e026c2da92eb188d077e0a681df0146301a0efc1b903be053460b80a303c24bd4a178c0483c3053405184151819077e0a680a31812300c0dc814d182e028c2c795191809076660c80611899075e0b081ae81930ee4295820700f605d40649232839f013c025850a838712e40f241bb82c220c20dac4b91e310686908944d0f95066e6c78d7300c2328a0bdc73f0e9605ea048c0913182432c8f04089a56a48bc1048b5280cb019404441978a8215140284191875e164c85d83c682bf0d94167874f075a5f220a7caa31d5d051e1628906828b05d4bd5413d89ce361a098c69b0422586c132400f88961124007412f82ca01da091ce9903b504763a08620802b112400a84b2822b0a3c57d410d829e2cba083d1dd1a85040e0818cef021a3372081c10319a2041c6788cbb0b161c0c6544107822a332408388f719d5040e08a8103199104560838ceb19ba630c6778cdd022a16d467885af19a262dc65d411599ba13b40838ceb0552045466881131d2616540bb802b0952129c16a855502c2260208accdd020e33ac3538cf10b42043467788b71931043608398c319d5041e66e810719e216d419184010551041e0dc81068217150c154410799de042c66e8c0f2d322484908810719a224546544107882a041a085c10b1242484495883a90bf62e1a085c10b19de32ec16b8c988217002c75b8cdc820f332495f8ca88207105466e40f78a86021a07ac06b0ba503c61bc837700a1039e2d1923a819f162c2c680bc815b058cbd84011819a00442c480ac819b1634062c58f012902b63d98824814b0aec1e4407980f20f0a045c08b0ba5024604898c08143005c6ae408d811a12a4253802481270aec2c383cb00cf0b441c0837f00ce0304b39808c812313744054067870203040dd406580ca03bc2e096e90b8e161c29782d1012616540338e6d1c2235c472284bb27324fec45d8e9d114e564c6e48eb91d51019e168852f0b0e171c07780930b2a019c81080a080cf14bca6d8067012a02f49cc88bb114e140c2018bf71c0601a46c04067a9b614bc15d90190e12189432a809100ce345422d8db2814338740e38dd727f638c2049c09301de0b442ca9336812703bc2e096e905a239142ca935b1cd9024672f8e8f27f6358a046c5d301134e7c03540878b66029a042c73f08f5020e1cf80008103132c1f1407f81e60caa03ac71d162901be38e81ce80c7051c188405d89761efa02dc4792109010e74e80171cd900e6040820d0ee900662f08ea48023046c04a40098d921b0c5f9400782ca5bc2000c05b001246c400390e5000242f4079814700723f64008801909aa010c8d4842900ba1f943f888b12d8a0e4ca8b853d05862444abe8353044e4dd202ec001217a001c8728147100a06d489140438022000400480192cde625200cc00721ca0004a7b90bc8023448c008800721ca))) (q (ReplayFast.packedGroup 6 0xc0418189c3024e0614028826b22ea01d400880bd00c2091a034c35b109621343f6881103b652ec0098a3121bd018e0aa8fd521b643fc8a083170fea0cc200dc2bb05720aac15a800700020f041d7801b00c601bc0aa805721b643fc02580fb062e45041408215006600bc301806905ca0d3485681292ed2023c8aa83f9229e00f421780ed28a6454493a915280d30ebc15a82ab042a03ec15c800701361d4c034806d22be5fecb7c8613053242b4400915102ca1fb4b18915480d305540a9836280af001c0aa83af05760ae415a800107820b8c112809b0ea6015c1b1884d109e204440281db297649ec0d981bf01be0a048b7904b1d1201a2037c00121aa444c83e814b05c60894140809b037e1d4c0914063875e001c1e0819f251a018c87e9113214e206c46f81bf2c6a445a031c00102aa0214171822501361d4c1b1884d0fc6204403e81db037e0a0200dc0070002018c0cf928d003601bc042d0ff20f649a48564063875e00041558007010a01bc86d90ff00c63f44af8904880df0b8c0374085a1aa43f4889814b01f60b8c11288530ea6026a03ec1db2976004cb0190ae8037429c87e801b222501be112815502dd018e88990db20f6624487f40078782447403e904f000e06640ce8195210a467c83190e301a206cc40088030fda1f8c02a919500c6290c0bf90b280c713b40bf818321664674031809080ab03440d988010fda1234280925f001a576a003c3af07824474882800721c6067c0d19085233e034402a806f1f56533a037c48d17d2465202ac3c1220a001c871819f210a027c88e80d10346467c03783af00fa413c8cc82a902ae38ac0808979271a46548cb90b301fe10ec0ae8054800f0f04882806f075e447400083b707460a74095804b029202140d2908501a246947e681b32c4a1b5440088070fda1fec840881f09da1564163838d0b7e211c15881f10316001c8cc941f2c320246a0e9192800f171400391971f2a464a042c3c1025601f4b9a904e80fb0f0488e80d700fa06da037c3c1223a01bc0db911d209e035c03ec80326aa3bec0589105012e0664842406f856a03a4037805785760f0402b85b7007101be15d82590782000403782a300d20c0c0ec919680df0aec1d983c104b24514074911d075e06dc4018e891022465c03782db059a52ec8b1406f85760764000406981d20f04231877480630c9c037402d80524acc9c9873f1b5e09a400e802d08022f2c71a83c506e2332c20c81f7074a459a016d39304d2007401680291c4900b6014873f1b5e526ca32801d04d20c445e38c510ce6331a00ec029256600749c9873f28ea1674b4883151cf21aac6d18e491b0e079200ec36904d21cfc3d286c128ea16746d79393256600a4018834505d61004205801d238200b431295b311b6238495688b9125e23f403486ed0cea19e4354849d092a29bc13d873522da1dc4b489871065e44b41a1830d21e25894adc40698d1609c413a916d212a57c4098402da3ea02143138a6e803b09a49c98029068a100439f87a50d1636bc959802d0842107ca92803307321dd4bb28a6f0c4e0072018c2690e7e4acc014877b00d2161c03e9525006101f601492b3272651d42ce873f0f4a1b040348091038601f43bd81e50972162c161840b0d9a0d548fa84dd05821d9c86381090e4d0b0ea3a80290b76365203ec5d70e7e1dec15183910eea5ab43ec81e50016498c4d584b900fa102c6d28c350d565a4a03ec4b91152136c26e91d9218e26fc03e41c3812209a4a3a859d272600a429784011b4a070c366409180d2161c134873f0f4a1a649c992b300521dec312842b081600c4048840103ca02b62c78d4c812318942c3873f0eda489c3ba808523de002c0f2858b09ba431c056858320d6392a018c42120a6572489480310eea1d7c048406986d209a439f87a50d8236bc9c992b3005201a48e682c30c4a10ac20591f1005a1084829909b00661dd413d976522e90b0e904952523e2102c6d282c30c1609c495d4069805201a41da81e48587466c46d406980524e4c2b9826928ea1674312842b081601a42008627010a352498a841c80d300a49c9826908561894a3a806903860b0a034c0290a5e01a42dd8e4a858751d42ce873f272600a4042876d1ce21c74005943d1fc213c463582c319c110ae3128da50802189c0428da0876b0da439f9475272600a43bd83b51b4a57444949325273a526c65343b5ab661a3446d87b7287a0d54ae882c11c9639c42ba87d886d309a439f8daf256600a41b4840105d22f7c5d586ab085656cc46d87b70f021cfc0148daf28ea16ec1da442b8c4a189c0428bdc86d31cfc6d7939300522f82134c5bd28e90326167826902821d4429580c904660da40d7852d0a4e031c582442986120972213d84503fd109602f83a70645106e09c81aa883325dc10a441784e60f22046c76b0119104e2d981aa80eb0a8c2258074882359bc3a8852508863bd21fbc79f1a5e4bcc05e43998cc20fdc595439585ae245c04a4347818220d210dc2cf23c506d62ea81b4842f0aec39a85f90cba4ecc80c84430ede12a401241e78a86086c08541d7872a24cc3ce40db868e036c0bec083029905ee1db802881b705ec32f8dd5068e363c0e38d0d01b65ee4717417b857605ec05f829f079505ee15d86b9242e1c1c0f381eb23ae) (q (ReplayFast.packedGroup 6 0xf1200dc0290036004c2c785870ffa05ec01d80511ad6185c32f4051875e0e5c16e83650361009e1d785b30d2e080499180c7032d006e01480270cbe006c009861d02f6018402885e3285e32b2028c029004e0ebc96b865f0c3a006c8608051014e0ebc02a801300020f141cf834b18be314c18c8c2680ab1a5c2a0819080a3004c2ce94391b3252dc62f401b8c3a05ec4cf817b2182321c009839f075e399c6b580731e1205acbe9801a804f05ec00980ef01ee007401d8027190e0e7c162817b1cce004c00d82c880770074c2480d50b5e05dc1d983af005600bc74980a72d7260d40d44027803a03dc2d68013004e317c66a8e19073e1ee2013c0130976009c2d0803b18260b141cf82c88077168425d8013058e19f416485fb291a0eac02e87a0804f004c6658c53058e0e9c013402d876e00b2014c029087e00b41db80299d0a00a4009803b18d601445f08055138633844b28d4c80ab004c01481eb1ce250f44c7892080a300ec635833b087d00ee009895119c20e7c01487851242263c5f08037a49610fa014c0ad0025006e97897571b85004e0098344802b16cc1dc80c88027004c00d85450a8200542d981910d2d006e0438012802b004c2d9801307ca150c0534013854a006c132801503de00a41418013051e0ebc01b83bf0cda0bf4499829d244600ec0b5871925d20caa01dc2a500260a3c1d7801b04ca00dc0148283002a07bc48e80bb05fa0a740d3832f0791001e2d780068037004c00d828e802b004c147801504ca006e1d8801a802b0a9401b803b054a00a41418013051e01440ff821b0cda0d0449a88a700290146195803b00520a0c152866d058a109c49a403b854a00a41418013051e09743a783af2d2a0cac336893500761c7401f805105163c8425c81fe80a31944be8941d066900fe1d7803f06de01dc1e3403f875e0cfc09b823e80770a94014828300260a3c12e874f075e19b449a88a70692478c095865f30c607fa014c013051e0eb4be68013051e492c152832b00520994009828f058a197c1a28037050a00ec12f81770b2a49ac0ff82fb04b900ee1528013051e0cac0148265058a22ac214402982f60d1200dc0290689004e1a28229061a004c0a7865f04ca0a940ff8037050a0e9c18686d100364f34297825f0b5e0aa201bc5a5050900764b88003128d006e25c83a7061a5b8c49a88a7036a3ae4145942104b9005675c828480270a941db830d003a0f92006c3930f41001e0bb81ac800b0f5c1244003875e004c0058003032a001412c800d027201dc09f8187031a0bdc00385170a8204543c787788027000c0028259032a5dda006cafb030d001e00181a305520f041828afb28de10fa001c03b000a096415d82ab000e4dbc11b8001076e0f0400a935100063db400d904520ea00dc04b80b10fa21f943f88879026a429c276800d2276004ca02860f2ce20f7412d4013889604ba006c04b045a2b3c57e912f041a44c2001c04b04b20004b7c8801100620143f6881926aa1f8c4278879007e01440068ed9207e041402a8fc1146213b4001801300ae412c0e5956f06660ce402d822d20c226c414481710e4d016ea28900706b614cc16d976920b5015e276821f03fa514430184090846107c82b4055861a0c5cab7904a801b200c9aa88010fda02c4006809714620c34ab7805a80a3410c771906e807f0fc4b128efb00a1005601d800504b20aac0038199007e005406b9043075e55bc8258cdf066100560028259007e3ce403681990076095415d82b90556001c9b7823700020f047b6801b21fa44bc03f80fb214e214c0d280cb041a02ac9f380a7002900fe0cc803b000a09641558007078200fc00d904521fa03ec77d8adb146100fe01f904307e25894028c5f7209500feb7c880326aa20043f680b129ca003451883af062e55bc880403b800a0964003936f21aa410406b81b310064d5405894e5012e43440cc906c80370c34574907c800b0aac15a800700020f0400d800521aa444c0a582e3044a00ec1ad884b109a1fb440881db002628c201dc30d20fa22140374005800a0664003800102aa00fc01d830d02fe2d240de8803100a4d54427805105c608941ad4051a0f63b8c824403b807e001c0aa801b000a066402c82b905560ad400083b70782067402a803b05c6089402b888500d2016c09380d11566014202ac1550002436c83d915d01a20154b7c91511002201442780631faa450418b8fc12d520d6c2d282db0735018e0828885042a184cbb4877503024d2201fc01b000a0664003800107820c0402b90db20f64a1c856401b832a001615c82ab056a0f0400d82db2fc6270c181956d110a0c04397812700a200fc0a1819f0346001487e9113222e41d489c94bb101e4d949a2912f060e10ec2914005876e0aac00d89c3007e067c02c83c12fc60c04093814309da068c18182b50572014403a8423000e22147ea815500c6514401e803b000a453c87f907b22ba01c421c915080c72d2437a8185060e4d2201fc2ab0036001c1e082b5110a3f5416d803f21aa444c83e814b00d100fe15a82b900360f04180812700a2108c1558007110a3f5416d815500c600ec034803f009a0c5c0b4832120820344af8805a807f001c00d82db07820ad415588851faa0edc0aa806300d20ae4180812700a2108c86f803f2096) (ReplayFast.packedGroup 6 0x1c01380e71841009e041802e80430ebcbe940158016021408a800b002a16740038085005e00841cf80270b42168c0e3873b1835009e5e48c20804302940178085001600542ce80a30d5600842d085a3038e1cec01387831a26343c60d80bd0696249c2eb82fe8043002c00a859d000e00bc50a8a131a8634fc47f80211a110296455808481470eb404b812b027e029490f836d015a174408280d101f50056051800b00563424042802f022a350c914893712664c943db80bb2d3203046108015038d0306b4c97e71842057c69f40a3805e01e6a1c80bc801710fc042800b00f20dac1d4902f05562e6203cc00b0752021401780a306e200bc00583a9074602140958b0d12522484992921100f262840e340798282215c77f82ed0e5e2e6412980c10a8e152403c40c1829e352a051c371073e055a005c43f005e021405181d70016071c0958dcf12661edc611882107165742051c00b038e0214558803b1a75002e685843f005e02142d281d72dc624dc4698c2300160b3c1b593e3060635240ea89eb2e750216042802f014625446118085005e028c4a880c101fb00ac61040e78b46306a060c0a3074e00bc0428191279e02f2051c0851806325c051802b1929028e017839f191e443405e4085810a325c05e8085003a00bc0158107285e323a042c08501460e9c017801d01824ac43558933017a1edc3c0802b048d0306042813f0796040407a80f700fa018e09a8062810b0e9c163843f02264ac449a808528be241c6a585d51bf23522042c0bd010a10fc1bd89b9071603f42c384b72469021601783a7261e044c715402f85e2039c0e3810b043200ac11085a1097a063c1dc819706a200bc97e8147126a084c45388c9059e448405e812f1f4100be0cb810b0432063c1dc824b04da039c0e3802b044216843ca8085018208acaa181ef005e38b41084147858a042c10c818f0772092c07381c70056088425e85a10d8a4bf40d09115126a23e410881470cee4c720cbc10b043204540c7c22301ce071c01582210b4219b44999223126a0ea4085821906c2083c1d7818f032b12f416281470e3212fc9ff418fa182084a08ac371025600e68198235055e022c08a803881cf039c11183a9032e084c0ca810b043205041d78413111605ac0a5c93324461c62073c195082a08840a5810b0432063c013825306a20d2c108822b0c5a039a0cbc10b0e7608620cac10b043205b609f8161875e0f1a085c30d0215052e368822a821708641d3816102961b1408587a1126a21140b685fb0445042e0b082f10b3a001c08582210b42071a0b6c21905e205840a5816d03130d2c014416d848a007410983a71d3e07dc10880bd01f20e3c10485d5073a00ac11041618f2a0f7a0a5c2f100cf01940338028822704fc4b84033806606e2070cff91ca1035666683a5179d030e2a587690ec606240fa405184e601c2017c403038e088c1ef840b241a0842015c5af000f10540038113005600bc74996b90f6900be003817728b1001e3be8007018616540bb89310e361cbc39185cf0b9a058422381bb2d9a0ee407082070e6d001e003877d0b2a24c42e5871b0e4601440dd40078b2a0354015802f2d7205dc0038ae503160364bcc412f8c4a191c1d0401982f610fa004ca4d032a0bd41ed801906f20c2c00482f906ee4ac422281f72d2e09141638937126a18c4097816d1056211413f8325063e0a840a5830927b106560ca86ab149a065c7358ea71c1e0b1c2eb90e73139065e35592b1126e24cc3db8197313a38045df824525be02f20cbc09505ae350a0cac6ab149a340466b92b112661edcc4e8cbe83230b145074185827e01f20aed10b02ba0112062c0c5067a0d442c4820480f30ecc03c417f8d0e18020b8c177045d0136026804b21bd017602e8dd882df433c03e416987a202fa0aec9c700f9055e4b08b6e82a71c441608472829f1d140f7890d1c9a1894197871706bd02ce1539346811b02cc5f54013811a004a09fc2bb002504e62068012826f0d1c0094135880e004a098c217002501b6036801280e301c4009400f8dca003a032c0650025024e049801280cf019c009408b8dca022a097c6e5052d04ae9cf8012825309dc0094123a16a004a08ac6e50b6d04267c48012820b07440094101853e004a07fcc49002503ee9b3801281ef4d3400940ed880a004a074d1f90025037e37283c281af475400940d1a29a004a067d2db0025032e2b5801281930adc00940c1b0a6004a05dd7db002502c61dd8012815b030400940a5814a004a055c5f90025029e1fd8012813f197400940978db6004a048c6b90025023e35a8012810f1b943714085855a004a040c4a9002501fe253801280fb1c2400940758dd247b200bcbf1002e2f6a039c16303bd00c6392803080e30aec817406fb09e0f9a036c2bb271101a62d981e680c709041f9405b88ba020202bc77d071501562c685de80370cd47d74013803635f402a805700b6168c00d80130bf62ef41d48063289e033cc52406382f6006c07b85b3239e0ebc4c3405b82f6006c705405780b6015c186801b00aa05ec4c3405b805a016c02b801b00264a84705405b8026016c1cf801b188d016e02d837b0036036406181e480bb10540f2405b8036025202bc01b012a006c65e805100ab006c0f2403b875e63ca014c3cb0006)))) (q (q (ReplayFast.packedGroup 6 0x9c3578091087e0794095800700160bcc29c89a70e0a24a412189b4806f006400d8091004231c4628843f025601b46068c69001630d42628b748037006401080270baa079401b801b0b0e00ec188831d09720b143e5926f025a226c08b83868077006c17980068037009c0f2801b006f0fbc003401b800e079401386a9000200dc686801a806f008401385d506220c7425c82c50a7e13a2010c019004e05dc93e92c1000e161c348844f0d46079401d80212efe24a449b82d700be1a241914021889e04fc07480cf092e0082013c027006316b421f4027804e10fa017c01901c1009e017801d006e00f4021802703ca00c449987b705ae001a018c0190d8a4ac43cc803f0061009e35e87350e86009c15c80b904ce1a84126824f022201ec0e687d8804f02d4148802680871af401e8019000e31c467383fd00320e7c35588bf0f122f9c494945b110602bc8be8daa807f16944d9403d827e03b404f80ab00fa297422a4037803200740818e7718ce25440174031874e331a017ca6f087e006439a80310646017c01786c50d7a0bac01e816b0d120f6449b803728b500f600c8031064600bc02f8689126e1b141758037031a161c4688883000e037c356847108a20c6c237403791a2220c35e80af000e037c0ad4031806e0ba400c83bd017e1d141b8805f075200bc36292b1126e20ac3b9902f07da00fa017c02f003200c409181688063006402f82e90da6269c01883430712001c9e681e48063023c0178323087e03b40368699062a0bac018812305d100c600c805f098a2c24188402f825610fa00dc39f1869000e00181672ce6006c0019673030a00bc00180a70ed21d8c0b39673088e072414d8551008a02b4049837306fa08cc11c920923ca44dc46283e9009a42a42188f7130a100be3b1800302ce110c2a8813130d5006eb6681848007059cb39802f0392006c2a7907902425bc42e0800700060c3401881810306010c1d788cb036e1ce4400880310ee4d949aa803d219241648e29013021a02348798193212d00f639c8ec71cea126401e905720aa40fc02783cf207a18c4207403d88d23cc48629093021a064c8774031803600bc0b381210a9e59cc0e490790b82000c86083af035a09bc94495f08007001c2e081672de241cc16d800315f641dc0a1818705a60964843815d2506433a001c0310356000c8438b81008a057467c80dd0ace01d2018c181030600c489790f321921ce459f4031893e00c446c88d708d203ccbfc9044806344ac8628b3f21dd006e1b88167005e0724b39801b0b2a03bc2e08079002a00c400180e5166d00c61c18cf88037059c1bf923d160a0dc43b48763005e1004b39822f0efa231400d81710556000c1bd80730efa061c0d585750aee095c3938031023a021a00dc7630ed20dc4017822f0efa23141bd807325fe110c211816706fe48f40e49673210e433c5c083c7009600f467c857500365aec1d981a50276034c022913f207900f61e3802f0ec61da41b8822f0efa23141bd80730b3a05c43da83b32be2061a017c167005e155422196cd0a9e001c200803d218200ac00891fb23ca1264230819b242a3d94187403d82ce00bc2aa84432d9a153c211812120f259cc9ae85cf0b3a001c560802b007a47ec89b91e5241247c424c81b7100221dcb198049214a45d414395f08093001c8fd849f2412479489b8ac100b20f1c12c915b044e40f47d490cd251a43da01ec007069614bc0668015018a56dc97e402f86f600bc07581f4805f020c1bd83710ed21d8c0039673214a015c2e780790a9600bc6ac97af007a405c23580b921b100f6a198fca805f59cc843846d08ce43640719097005e405c46283e9170237bc0b7402f88ce425c024803d210e0fac27090cf1e7604cc5c09011005e3e9202bd67303ca4bfc02b844307d201ba041c37b06e21da43b1840102ce000c06182ab134e47341c5805707d249ba03cc54b004901be761816e808f36541a18e47199e2f4422886d52012011a021d1e720be11a48fe404194de00ac105402f82926142016c2ef154d009e3a1873500521db43308024804318940ee40158032047c00c801500be006418982c70056098c04c83d300de12ec034801d0596010c07c82b328be22ec53f827c802b001c00c805f251200542d981410822008404c82d1048a00ac13186ad02d65e4cbd685d5117a22ec03483af06ea234446482f50ada0cd4011827c802b006494482d1048a017c165801502d643041248099058a0ebc0158263000e01bcbd697c31176227c464949b05ea506cbda401580320b2c944800705a209148608249058a017c0158263097a114c1b381190d5a563c2ed85d913c63d1a003c01505e2001c00a817b0389005600a8019805a006200ac015000e354a00ac17b002a019c00380b1075e35ba00ac00702f600ac6a3801500d2071c25e8007003a30b41629699124e517c6b2801d000e03e405040158d56001c0bd802b1a8e009c1d78015073e0b1401781c72fa602f40b5817f008100be003817b004e0054b4c8927058a1aac0158d47146e28ec25e84bf120e1a142ed89e30529009e0038d6e802b001c8608c2c8017025c07f80cb02524daa003c0852182002c00a802f000e009c1cf82c5051a00ac03c8b96804f002c07e8007002a2dbc01783a90da60fda003c00b0b3a) (q (ReplayFast.packedGroup 6 0xf840048001001600ac08d800f0d8a0f8c2d18011b18e001a000c18900120064000801103f50006000800b0056003c004801a80330004007800b0056002400880190037547c12986250706246a00cc02b065a0b7c01a870280230ebc005802b001e00243169753095a246c0f784030b3a4abc1c14001801600ac00080110042006c00c809480430ebc005800f00121cecbe981f302d60ea4016401b800200240fc4019802200041d7800f001216849a384bd126a24cc4539223039e08741d481e304060654b7081f28023000400483288003002c015800900220d6400c83570e76000200cc0b3001d004600883af0016003c36283a9111609149b189370a5e070400386ad133616247f44011875e003c005802b0d8a00241d4888b2e465c849b1893500821894297853111920cdc2b681411cc616ccbe98335035e218c05485d0801f0054004c0090066003c01380190e76270c00896e103aa001c1ff8020803300640138009001600ac019800f004624a4468892711920ebc35595a7000222ac00d4019804e002c015803300462484355800708a623bc7ec8027001600ac003845300660064364802312421aac12288ef073e015403c8e22804f0024005802b0066003c011892911a2249c46483af0d56569c49090c1008a0124455839f008e3f6400398e9007d006e00d813d00ad008e35595d10022001c2c695550091008601b8e370075003e019800b005600f401383b30066002c00486ab01321b1c22b8021313a01846c3859f125224842ce804b264a234497796d12d4a1eacbad807302d61b7c044874d035a106c0078251018e279c5b440218066009c04c8007006600641d9800b005600242c68e37072a00840ac89290b66006c46880230111009e01980090016027c04c807b00561aac122804300c214d404a802f08ae0044ae882e11252009c46886470c4a11c4003404380660024005809f013200ac355806d00de010c03a989d0b1624a4490940925de388cbd4403d812e0252019c03312424844958804d122a013c01e83a90dfd00f60198921242200f431292fd0b3a4ac41d180850112016a042c04f00662484908804d268e002448a8e5480b7013c0198921242200240268915007a18b4269404f80662484908804d268e002448a803d0c5a189495883a325de002c355804f2a3e016c6c597d31af605ac61b8ced0529016e39d8d8a809f00cc4909211009a4d1c48a888b009e1cec5d3404f80662484908888b001600ac000404d809a43040268009007a18b431b86250066249c41d800b0056013ca8f8c5d08be394a027c04d009e002c01586ab27420002026c09d0066248490892b1074e002c0158095001200f431686250066248490892fd0b3a4ac41d18cd313be277458d80892592001c066804c809f013c02d839f013500f600480331242484497e859d124e232449488d10d8a002c35595950b0e00f202dc00b0d5600cc49388c9001224a4468802b1242484495883a32b4e013c1cf888b18ba22ac5b9404f801600ac0048095002200f431286370c8e2b5456c8293009a0afa01ec0090066248490892fd0b3a249c464892911a21b1400586ab2b5600f4aca404d801200cc49388c9113e14c40a984b9120e5dacbda81511252234436286ab0c82190c1738f688067002c0158395000d00c601580cc80131aac019800901b6016c02680310b3e013a019c033013a0044019800901b6002c01586ab0f022a3449082bd19ad00ce00586ab0d8a00ac00490c1029a0e7c0429426801305f4005800902ea051405b8187038205942a0802901e201dc04340098052002c1fa854101e2151439d802b00ee021c2fd80b908aa05ccbc7800900662e2a043c0b904c1016e015800a807b14bc0e04001807a001c1ca892911a2001c1d78001078e0e7c14e859116e100f61948359000e00f42c4870305a900d61c585ad018a0ebc00380cd12c202ec455834b002a08c43169753095a246c0f7840310da0e0a016c14b2561004600e802d000e4304008402d8056161c016927d02ee021c09281270d021544001818d087a036405b805b006900b62c3926e8033006401640a180320352004c0190011017600c805c802f006400b400580320012008c0190021027e00c89628133006490a4097803218f2048c01907a9023600c83d2810f0064096408580320b62041c019073501ee00c89c880f300644e240758032330a039c01919ed01be00c8a0080db00644fe405f80322f3a02cc01918b1015e00c8dbc809f00646e3404d803239aa025c0191999012600c8c64808f00645ed404580323982021c01919b500fe00c8d9e807b0064168403b803238ca01bc0191b6900c600c8e0e805f00646264027803237f2010c0191bb1006e00c8e04801b00645e1400b800e003400d830d004200bc05f8343004e1794018800b0226316c1cf80468063006400680210686006c72883a707164c3a010c1e50032008400d805f061a109425d82c7004e175448389352e7a0baa010c58b0976006c1638fe1004d006e00c800d03ca38ac0188ccf0646339c2c5801b022638e4653401b8032009c01883230d5e07940068ccf19ce30341cf8969194d0036006801d087d003600c8021004e006c01b805f06220c7421f81e50256455c212893500160e140064037803600dc162839f0032) (ReplayFast.packedGroup 4 0xe8c20b80908007000c04680098002019c005400382da0006000800900290006007800b0002007400680030d56002403485fb00b2017c0508278801b001c2c780030012017406640038006001c018800a8007000400e84ed0d56002400085fb001e002c0778029001a000c25c85cd0116167424b8007005600441d1819d031a02bc94c804904f2011a008c00100520e042768003011600240a296b900560f1cade807714a607a421d8b33002e004400c928d2f62069a00cc00902f20e940414011a38e07848df928d003d00360178075117e0032004c001001601a4015801d00121b1404a80070d5a004407780cd072a40ac89b892912422344908868900320dc48ce810f00350066605920119890046004802b012a0004034801d04760cdc162800f06ba1a2449a9157308a082c0e9832c801f16b40004009801615640008069001e0e0c00486c50021003e004800100d2007435598b7313a162c4908e39242248e461886891e82328c00c8ba680131b140008009000e3b3c969800f1ae5006e0008753036e05549814009800216b4004401980020dc401c40098bf60ca40f680912e7a24dc22b86c5000209143cd82030012003e034800a8013000478f83cc80030024000800b00560cf400786c5069e001c2d198c704090006000800f0012))) (q (ReplayFast.packedGroup 3 0x2c0018019002e020403f8353001a004411e96e3126622e40158051047600140498a7e802300040058019002e01fc040800d002100660008015001e002c03281610009005e00a8001001601f42e98029078e004c0b3824126b90046005800f000e000c20a823b03e6625c1a9400f8002004409f800f00e10056000813e801f002c0008011001e0dbc1b680ad00f9004600480010162000400582db00220aa401480c920e500460058001001e04fc03e807f0102004401480c900a50046005819d0562062a007c00b0002003c014836f02ce0aa40358163316a02c2007c02900120b6c000824126ba02c2006c001027e) (q (ReplayFast.packedGroup 2 0x26a001c00f000a00040058003000e0d2c3128013029a00ac3ac93f90729001600a800b00020012001c0150016000400180058796040407b807d2736018c07a400380160004007800300120194944800480130024007800b002a0004001800502120eb41b7836d026e02b4047813901ae174a001c00f0002) (ReplayFast.packedGroup 0 0xa400780050002002c00a800300fa020403f802504e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40582 : (runProg 6 (evenMask 217) (s40582,get4 s40582 0) p40582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h48 h58 h59 h64 h78 h79 h86 h96 h102 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u93 := (R u29 Z1447 29)
  have u94 := (R u96 (R u86 (R u78 Z1540 78) 86) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s40582 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z6646,(R u1 Z4 1)⟩,⟨Z948,Z4367,Z7843,Z948⟩,⟨(R (R Z1764 u102 102) u106 106),Z5312,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2611,(R Z5780 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z165 68),Z3674,Z6976,(R u68 Z165 68)⟩,⟨Z1153,(R (R Z4563 u48 48) u106 106),Z1153,Z1153⟩,⟨Z1982,Z5411,Z1982,Z1982⟩,⟨(R u53 Z2729 53),(R Z5847 u48 48),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3830,(R (R Z7331 u64 64) u128 128),(R u1 Z405 1)⟩,⟨(R Z1335 u94 94),(R Z4656 u48 48),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2207,Z5507,Z2207,Z2207⟩,⟨(R Z2906 u128 128),Z6146,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4245,(R (R Z7659 u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u96 Z1439 96),(R Z5212 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2345,(R (R Z5715 u103 103) u106 106),Z2345,Z2345⟩,⟨(R (R (R Z3179 u58 58) u61 61) u64 64),Z6402,(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3505,(R (R Z6685 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z4493 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1817 u103 103),(R Z5355 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,(R Z5796 u48 48),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z187 1),Z3712,Z7047,(R u1 Z187 1)⟩,⟨Z1192,(R Z4582 u106 106),Z1192,Z1192⟩,⟨(R Z2052 u48 48),(R (R Z5454 u103 103) u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2750 117),Z5864,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,Z3873,(R (R Z7450 u80 80) u94 94),Z464⟩,⟨(R Z1364 u59 59),Z4678,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2235,(R (R Z5667 u102 102) u106 106),Z2235,Z2235⟩,⟨(R u121 Z2936 121),Z6206,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4280,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u79 Z749 79)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u32 32),(R Z5256 u102 102),(R (R (R Z1526 u14 14) u22 22) u32 32),(R (R (R Z1526 u14 14) u22 22) u32 32)⟩,⟨Z2413,(R (R Z5732 u48 48) u103 103),Z2413,Z2413⟩,⟨(R (R Z3237 u59 59) u61 61),Z6468,(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,(R (R Z6763 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4516 u103 103) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R Z5373 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2683,Z5814,Z2683,Z2683⟩⟩,⟨⟨(R Z302 u15 15),Z3741,Z7140,(R Z302 u15 15)⟩,⟨Z1235,Z4605,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z5471 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2806,Z5982,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z538 79),(R Z3930 u103 103),(R (R Z7500 u64 64) u128 128),(R u79 Z538 79)⟩,⟨Z1389,Z4704,Z1389,Z1389⟩,⟨Z2273,(R Z5683 u102 102),Z2273,Z2273⟩,⟨(R u121 Z3027 121),Z6270,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4309,(R (R Z7781 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u96 Z1637 96),(R Z5275 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2481,(R Z5748 u103 103),Z2481,Z2481⟩,⟨Z3351,(R (R Z6529 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3599,(R (R Z6883 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z4540 u103 103),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1925,Z5394,Z1925,Z1925⟩,⟨Z2706,Z5831,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z353 4),Z3791,(R (R Z7237 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1294,Z4634,Z1294,Z1294⟩,⟨Z2154,(R Z5490 u48 48),Z2154,Z2154⟩,⟨(R u117 Z2847 117),Z6074,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4214 u106 106),(R (R Z7577 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),Z4725,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2302,(R Z5699 u102 102),Z2302,Z2302⟩,⟨Z3086,(R Z6329 u80 80),Z3086,Z3086⟩⟩,⟨⟨(R Z889 u22 22),Z4340,(R (R Z7811 u64 64) u128 128),(R Z889 u22 22)⟩,⟨(R u65 Z1703 65),(R Z5294 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5764 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,Z6577,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3473,Z6653,(R u1 Z9 1)⟩,⟨Z956,(R (R Z4473 u102 102) u106 106),(R (R Z7851 u64 64) u128 128),Z956⟩,⟨Z1773,Z5318,Z1773,Z1773⟩,⟨(R Z2634 u59 59),(R Z5784 u106 106),(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u68 Z169 68),Z3682,(R Z6999 u94 94),(R u68 Z169 68)⟩,⟨Z1162,(R Z4568 u106 106),Z1162,Z1162⟩,⟨Z1988,Z5415,Z1988,Z1988⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z5851 u48 48),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z3839,Z7365,(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R Z4663 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2214 u59 59),(R (R Z5655 u102 102) u103 103),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R Z2910 u128 128),Z6158,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4252,(R (R Z7681 u64 64) u128 128),(R (R u78 Z700 78) u80 80)⟩,⟨(R u29 Z1452 29),Z5218,(R u29 Z1452 29),(R u29 Z1452 29)⟩,⟨Z2353,(R Z5719 u103 103),Z2353,Z2353⟩,⟨(R (R Z3183 u58 58) u61 61),Z6418,(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,Z6694,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z4501 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),(R Z5360 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R Z5800 u48 48),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3721,Z7087,(R u65 Z212 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4586 u106 106),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2076,(R Z5458 u103 103),Z2076,Z2076⟩,⟨(R u53 Z2754 53),Z5868,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3877,(R Z7464 u80 80),(R Z490 u106 106)⟩,⟨Z1370,Z4684,Z1370,Z1370⟩,⟨Z2239,(R (R Z5671 u102 102) u106 106),Z2239,Z2239⟩,⟨(R u121 Z2941 121),Z6214,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4290,(R (R (R Z7753 u64 64) u94 94) u128 128),(R (R u79 Z753 79) u80 80)⟩,⟨(R u29 Z1568 29),(R Z5260 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2424 u15 15) u48 48),(R (R Z5736 u48 48) u103 103),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨(R Z3261 u128 128),Z6484,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3579,(R (R Z6805 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z4521 u103 103),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u68 Z1863 68),(R Z5379 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2691,(R Z5818 u48 48),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z321 79),Z3757,(R (R Z7162 u64 64) u128 128),(R u79 Z321 79)⟩,⟨(R u57 Z1250 57),Z4612,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),Z5475,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2810 53),Z6002,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3950,Z7533,(R u4 Z551 4)⟩,⟨Z1393,Z4708,Z1393,Z1393⟩,⟨Z2278,(R (R Z5687 u48 48) u102 102),Z2278,Z2278⟩,⟨(R u121 Z3037 121),(R (R Z6290 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z833,(R Z4322 u102 102),Z7789,Z833⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5279,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2501 u128 128),(R Z5752 u103 103),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3357,(R Z6534 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3620,Z6910,(R u4 Z151 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4545 u103 103),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z1937,(R Z5398 u48 48),Z1937,Z1937⟩,⟨Z2713,Z5835,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z372 68),Z3797,Z7261,(R u68 Z372 68)⟩,⟨Z1305,Z4641,Z1305,Z1305⟩,⟨(R Z2161 u58 58),Z5494,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2878,Z6094,Z2878,Z2878⟩⟩,⟨⟨(R Z595 u80 80),Z4222,(R (R Z7611 u64 64) u128 128),(R Z595 u80 80)⟩,⟨Z1423,Z4730,Z1423,Z1423⟩,⟨Z2313,(R Z5703 u102 102),Z2313,Z2313⟩,⟨Z3094,(R (R (R Z6345 u64 64) u80 80) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u86 Z903 86),Z4348,(R (R Z7817 u64 64) u128 128),(R u86 Z903 86)⟩,⟨Z1720,Z5298,Z1720,Z1720⟩,⟨Z2576,(R (R Z5768 u48 48) u106 106),Z2576,Z2576⟩,⟨Z3418,Z6585,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z6668,(R u1 Z14 1)⟩,⟨Z966,(R Z4480 u102 102),Z966,Z966⟩,⟨Z1789,Z5322,Z1789,Z1789⟩,⟨Z2646,(R Z5788 u106 106),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z173 68),Z3690,Z7013,(R u68 Z173 68)⟩,⟨Z1176,(R Z4573 u106 106),Z1176,Z1176⟩,⟨Z2000,(R (R Z5444 u102 102) u106 106),Z2000,Z2000⟩,⟨(R u117 Z2740 117),Z5856,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3858,(R Z7407 u80 80),(R u65 Z430 65)⟩,⟨Z1343,(R Z4668 u48 48),Z1343,Z1343⟩,⟨Z2220,(R (R Z5659 u102 102) u103 103),Z2220,Z2220⟩,⟨(R u57 Z2928 57),(R Z6174 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4267 u102 102),(R (R (R Z7696 u64 64) u94 94) u128 128),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u29 Z1459 29),(R (R Z5247 u102 102) u103 103),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z5723 u103 103),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6430,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R (R Z6705 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z4506 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5364 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,Z5805,Z2673,Z2673⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3727,(R (R Z7117 u64 64) u128 128),(R (R Z249 u14 14) u22 22)⟩,⟨(R u96 Z1216 96),(R Z4594 u48 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5462 u103 103),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u53 Z2759 53),Z5872,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3881,(R (R (R Z7482 u64 64) u80 80) u128 128),(R Z515 u15 15)⟩,⟨Z1377,Z4688,Z1377,Z1377⟩,⟨Z2245,(R Z5675 u102 102),Z2245,Z2245⟩,⟨(R u121 Z2945 121),Z6226,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4294,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u79 Z757 79)⟩,⟨(R u96 Z1586 96),(R Z5266 u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2433,(R Z5740 u103 103),Z2433,Z2433⟩,⟨Z3321,(R (R Z6492 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R (R (R Z6847 u64 64) u94 94) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4528 u48 48) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z5383 u48 48),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2695,(R Z5822 u48 48),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z339 4),Z3778,(R (R Z7187 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z4619,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2137,Z5482,Z2137,Z2137⟩,⟨(R u53 Z2820 53),Z6014,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3970,(R (R Z7551 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1398,Z4717,Z1398,Z1398⟩,⟨(R Z2290 u106 106),(R (R Z5691 u48 48) u102 102),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3041 121),(R Z6302 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4329 u106 106),(R (R Z7796 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R Z5285 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5756 u106 106),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3375,(R Z6550 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3635,(R Z6934 u80 80),(R u4 Z156 4)⟩,⟨Z1134,(R Z4550 u103 103),Z1134,Z1134⟩,⟨Z1946,(R Z5402 u48 48),Z1946,Z1946⟩,⟨Z2717,(R Z5839 u48 48),Z2717,Z2717⟩⟩,⟨⟨Z387,Z3805,(R (R Z7277 u64 64) u128 128),Z387⟩,⟨(R Z1313 u58 58),Z4645,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2191,Z5498,Z2191,Z2191⟩,⟨(R Z2883 u64 64),(R Z6110 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4233,(R (R Z7626 u64 64) u128 128),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1427 96),(R Z5197 u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2320 u61 61),(R Z5707 u102 102),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3101 u128 128),Z6358,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z922,Z4354,(R (R Z7829 u64 64) u128 128),Z922⟩,⟨Z1734,Z5302,Z1734,Z1734⟩,⟨Z2600,(R (R Z5772 u48 48) u106 106),Z2600,Z2600⟩,⟨Z3425,Z6606,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z6673,(R u65 Z20 65)⟩,⟨Z970,(R (R Z4485 u48 48) u102 102),Z970,Z970⟩,⟨(R Z1813 u103 103),Z5326,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2659,Z5792,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z180 1),Z3696,(R (R Z7030 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1180,(R Z4578 u106 106),Z1180,Z1180⟩,⟨Z2033,(R Z5448 u102 102),Z2033,Z2033⟩,⟨(R u117 Z2744 117),Z5860,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z450,Z3862,(R Z7428 u80 80),Z450⟩,⟨Z1352,(R Z4672 u48 48),Z1352,Z1352⟩,⟨Z2228,(R (R Z5663 u102 102) u106 106),Z2228,Z2228⟩,⟨(R u121 Z2932 121),Z6188,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4274 u106 106),(R (R Z7726 u64 64) u128 128),(R u79 Z745 79)⟩,⟨(R (R u29 Z1471 29) u61 61),(R (R Z5251 u48 48) u102 102),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u78 Z2390 78),(R Z5728 u103 103),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6442,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3564,Z6728,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4510 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),(R Z5369 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z5810,Z2678,Z2678⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3735,(R Z7133 u94 94),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4599,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u57 Z2086 57),(R (R Z5466 u48 48) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z5966,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3885,(R (R (R Z7487 u64 64) u80 80) u128 128),(R u79 Z526 79)⟩,⟨Z1385,Z4696,Z1385,Z1385⟩,⟨Z2258,(R Z5679 u102 102),Z2258,Z2258⟩,⟨(R u121 Z2977 121),Z6242,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4302,(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u79 Z1596 79),(R (R Z5270 u48 48) u106 106),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u79 Z2440 79),(R Z5744 u103 103),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3335,Z6510,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3593,(R (R Z6873 u64 64) u128 128),(R u4 Z143 4)⟩,⟨(R u86 Z1114 86),(R Z4534 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u53 Z1887 53),Z5389,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2700,Z5827,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z346 4),Z3784,Z7211,(R u4 Z346 4)⟩,⟨(R Z1282 u93 93),Z4627,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2145,Z5486,Z2145,Z2145⟩,⟨(R u117 Z2834 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4196,Z7562,(R u4 Z566 4)⟩,⟨Z1410,Z4721,Z1410,Z1410⟩,⟨Z2295,(R Z5695 u102 102),Z2295,Z2295⟩,⟨(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z6318 u80 80),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z879,Z4333,(R (R Z7802 u64 64) u128 128),Z879⟩,⟨(R u65 Z1692 65),Z5290,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5760 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3384,(R (R (R Z6565 u64 64) u94 94) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,Z6957,(R u68 Z161 68)⟩,⟨Z1143,(R Z4557 u106 106),Z1143,Z1143⟩,⟨Z1950,Z5407,Z1950,Z1950⟩,⟨(R u53 Z2724 53),(R Z5843 u48 48),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3826,(R (R Z7291 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1328,(R Z4650 u48 48),Z1328,Z1328⟩,⟨Z2198,Z5503,Z2198,Z2198⟩,⟨Z2892,Z6126,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z634 78),Z4238,(R (R Z7632 u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R u96 Z1432 96),Z5205,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2330,(R (R Z5711 u103 103) u106 106),Z2330,Z2330⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6377,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z938,Z4362,Z7838,Z938⟩,⟨(R (R Z1760 u102 102) u106 106),Z5308,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2607,(R Z5776 u106 106),Z2607,Z2607⟩,⟨Z3432,Z6630,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R (R Z6649 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z950,Z4368,(R (R Z7845 u64 64) u128 128),Z950⟩,⟨Z1765,(R Z5315 u102 102),Z1765,Z1765⟩,⟨Z2613,(R Z5781 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z166 68),Z3675,(R (R Z6981 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1155,(R (R Z4564 u48 48) u106 106),Z1155,Z1155⟩,⟨Z1984,Z5412,Z1984,Z1984⟩,⟨(R u53 Z2731 53),(R Z5848 u48 48),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3833,(R (R Z7342 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),(R Z4658 u48 48),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2210 u59 59),Z5508,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R Z2907 u128 128),Z6149,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4246,(R (R Z7666 u64 64) u128 128),(R u78 Z687 78)⟩,⟨Z1444,Z5214,Z1444,Z1444⟩,⟨Z2346,(R (R Z5716 u103 103) u106 106),Z2346,Z2346⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),Z6406,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R (R Z6686 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4494 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R (R Z5356 u48 48) u102 102),Z1818,Z1818⟩,⟨Z2665,(R Z5797 u48 48),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z193 1),Z3713,(R (R Z7052 u64 64) u128 128),(R u1 Z193 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4583 u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2055 u48 48),(R Z5455 u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2751 117),Z5865,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3874,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R Z466 u14 14)⟩,⟨(R Z1365 u59 59),Z4680,(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z2236,(R (R Z5668 u102 102) u106 106),Z2236,Z2236⟩,⟨(R u121 Z2937 121),Z6208,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4282,(R Z7743 u94 94),(R u79 Z750 79)⟩,⟨Z1553,(R Z5257 u102 102),Z1553,Z1553⟩,⟨Z2415,(R (R Z5733 u48 48) u103 103),Z2415,Z2415⟩,⟨(R Z3258 u128 128),Z6470,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3574,(R (R Z6778 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4517 u103 103),Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R Z5374 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2684,Z5815,Z2684,Z2684⟩⟩,⟨⟨(R Z303 u15 15),Z3746,Z7141,(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),Z4606,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z5472 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z5986,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z543,(R Z3934 u106 106),(R (R Z7511 u64 64) u128 128),Z543⟩,⟨Z1390,Z4705,Z1390,Z1390⟩,⟨Z2274,(R Z5684 u102 102),Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z6273,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4310,Z7783,(R u1 Z817 1)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5276 u106 106),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2482,(R Z5749 u103 103),Z2482,Z2482⟩,⟨Z3352,(R (R Z6530 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3601,Z6895,(R u4 Z148 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z4541 u103 103),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1926,Z5395,Z1926,Z1926⟩,⟨Z2707,Z5832,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z361 68),Z3792,(R (R Z7247 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1299,Z4636,Z1299,Z1299⟩,⟨(R Z2157 u58 58),(R Z5491 u48 48),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z2857 u103 103),Z6076,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z586 68),Z4217,(R (R Z7587 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),Z4726,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2304,(R Z5700 u102 102),Z2304,Z2304⟩,⟨Z3088,(R Z6330 u80 80),Z3088,Z3088⟩⟩,⟨⟨(R u86 Z891 86),(R Z4342 u48 48),Z7812,(R u86 Z891 86)⟩,⟨Z1706,(R Z5295 u48 48),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5765 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,Z6578,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,Z6654,(R u1 Z11 1)⟩,⟨Z958,(R (R Z4475 u102 102) u106 106),(R (R Z7852 u64 64) u128 128),Z958⟩,⟨Z1782,Z5319,Z1782,Z1782⟩,⟨(R Z2635 u59 59),(R Z5785 u106 106),(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u68 Z170 68),Z3683,(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 Z170 68)⟩,⟨Z1163,(R Z4569 u106 106),Z1163,Z1163⟩,⟨Z1990,Z5416,Z1990,Z1990⟩,⟨(R u117 Z2737 117),(R Z5852 u48 48),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3840,(R (R Z7387 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),(R Z4664 u48 48),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2215 u59 59),(R (R (R Z5656 u48 48) u102 102) u103 103),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R Z2911 u128 128),Z6162,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4254,(R (R Z7684 u64 64) u128 128),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u29 Z1453 29),Z5219,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2354,(R Z5720 u103 103),Z2354,Z2354⟩,⟨(R (R Z3184 u58 58) u64 64),Z6422,(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R (R Z6697 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R Z4502 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R Z5361 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,(R Z5801 u48 48),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z214 65),Z3722,Z7093,(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4587 u106 106),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5459 u103 103),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u53 Z2755 53),Z5869,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z493,Z3878,(R (R (R Z7467 u64 64) u80 80) u128 128),Z493⟩,⟨Z1372,Z4685,Z1372,Z1372⟩,⟨Z2240,(R Z5672 u102 102),Z2240,Z2240⟩,⟨(R u121 Z2942 121),Z6218,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4291,(R (R (R Z7758 u64 64) u94 94) u128 128),(R (R u79 Z754 79) u80 80)⟩,⟨Z1571,(R (R Z5261 u48 48) u103 103),Z1571,Z1571⟩,⟨Z2428,(R (R Z5737 u48 48) u103 103),Z2428,Z2428⟩,⟨Z3263,Z6486,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3581,(R (R Z6817 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4524 u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1864 68),(R Z5380 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2692,(R Z5819 u48 48),Z2692,Z2692⟩⟩,⟨⟨(R Z330 u103 103),Z3763,(R (R Z7166 u64 64) u128 128),(R Z330 u103 103)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z4613,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u121 Z2126 121),Z5477,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),Z6006,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3954,(R (R Z7538 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1394,Z4713,Z1394,Z1394⟩,⟨Z2285,(R (R Z5688 u48 48) u102 102),Z2285,Z2285⟩,⟨(R u121 Z3038 121),(R Z6293 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4324 u102 102),(R (R Z7790 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z5281,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R Z2502 u80 80),(R Z5753 u106 106),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3359,(R Z6542 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3629,Z6911,(R u4 Z152 4)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z4546 u103 103),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1939,(R Z5399 u48 48),Z1939,Z1939⟩,⟨Z2714,Z5836,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z373 68),Z3799,(R (R Z7264 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1310 u58 58),Z4642,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2162 u58 58),Z5495,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z2880 u64 64),(R (R Z6098 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z599,Z4224,Z7615,Z599⟩,⟨Z1424,Z4731,Z1424,Z1424⟩,⟨(R Z2316 u61 61),(R Z5704 u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3098,(R (R (R Z6346 u64 64) u80 80) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u86 Z908 86),Z4349,Z7821,(R u86 Z908 86)⟩,⟨Z1723,Z5299,Z1723,Z1723⟩,⟨(R Z2581 u58 58),(R (R Z5769 u48 48) u106 106),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3420,(R (R Z6597 u64 64) u128 128),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R (R Z6669 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z967,(R Z4481 u102 102),Z967,Z967⟩,⟨Z1790,Z5323,Z1790,Z1790⟩,⟨Z2649,(R Z5789 u48 48),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z174 68),Z3691,(R (R Z7015 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1177,(R Z4574 u106 106),Z1177,Z1177⟩,⟨Z2001,(R Z5445 u102 102),Z2001,Z2001⟩,⟨(R u117 Z2741 117),Z5857,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3859,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u65 Z431 65)⟩,⟨Z1346,(R Z4669 u48 48),Z1346,Z1346⟩,⟨Z2222,(R (R Z5660 u102 102) u103 103),Z2222,Z2222⟩,⟨(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z6178,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4269 u103 103),(R (R Z7711 u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R u29 Z1461 29),(R (R Z5248 u102 102) u106 106),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2377,(R Z5724 u103 103),Z2377,Z2377⟩,⟨(R (R Z3208 u94 94) u128 128),Z6434,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R (R Z6708 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4507 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R Z5365 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z5806,Z2674,Z2674⟩⟩,⟨⟨(R Z250 u14 14),Z3729,(R (R Z7127 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R u96 Z1217 96),(R Z4595 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2081 u103 103),(R Z5463 u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2761 53),Z5954,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z517,Z3882,(R Z7483 u80 80),Z517⟩,⟨Z1378,Z4689,Z1378,Z1378⟩,⟨Z2250,(R Z5676 u102 102),Z2250,Z2250⟩,⟨(R u121 Z2973 121),(R (R Z6230 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4297,(R Z7763 u94 94),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5267 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u79 Z2434 79),(R Z5741 u103 103),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3323,(R Z6494 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,Z6856,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4529 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),Z5386,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2696,Z5823,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z340 4),Z3780,(R Z7196 u80 80),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z4620,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,Z5483,Z2138,Z2138⟩,⟨(R u53 Z2821 53),Z6018,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3971,(R (R Z7556 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1403,Z4718,Z1403,Z1403⟩,⟨(R Z2291 u106 106),(R (R Z5692 u48 48) u102 102),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R Z6306 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z859,(R Z4330 u106 106),Z7797,Z859⟩,⟨(R u1 Z1677 1),Z5287,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5757 u106 106),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3376,(R Z6553 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,(R Z6940 u80 80),(R u4 Z157 4)⟩,⟨Z1135,(R Z4552 u103 103),Z1135,Z1135⟩,⟨Z1947,Z5403,Z1947,Z1947⟩,⟨Z2718,(R Z5840 u48 48),Z2718,Z2718⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R (R Z7282 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1316,Z4646,Z1316,Z1316⟩,⟨Z2193,Z5499,Z2193,Z2193⟩,⟨(R Z2884 u64 64),Z6114,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4234,Z7627,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1429,Z5200,Z1429,Z1429⟩,⟨(R Z2321 u61 61),(R (R Z5708 u103 103) u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3102,(R Z6362 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z926,Z4356,(R (R Z7831 u64 64) u128 128),Z926⟩,⟨Z1735,Z5305,Z1735,Z1735⟩,⟨Z2601,(R (R Z5773 u48 48) u106 106),Z2601,Z2601⟩,⟨Z3427,Z6622,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z6674,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4487 u48 48) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1814 u103 103),(R (R Z5352 u102 102) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,Z5793,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z181 1),Z3707,(R (R Z7033 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1181,(R Z4579 u106 106),Z1181,Z1181⟩,⟨Z2034,(R Z5450 u102 102),Z2034,Z2034⟩,⟨(R u117 Z2745 117),Z5861,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z456,Z3863,(R (R (R Z7433 u64 64) u80 80) u128 128),Z456⟩,⟨Z1355,Z4673,Z1355,Z1355⟩,⟨Z2230,(R (R Z5664 u102 102) u106 106),Z2230,Z2230⟩,⟨(R u121 Z2933 121),Z6190,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4275 u106 106),Z7727,(R u79 Z746 79)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5252 u102 102),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5729 u103 103),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,(R (R Z6730 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4511 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),(R Z5370 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2679,Z5811,Z2679,Z2679⟩⟩,⟨⟨Z281,Z3737,(R Z7135 u94 94),Z281⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4600,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u57 Z2089 57),(R Z5467 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2784 117),(R Z5970 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z529,Z3886,(R (R (R Z7488 u64 64) u80 80) u128 128),Z529⟩,⟨Z1386,Z4697,Z1386,Z1386⟩,⟨(R Z2264 u48 48),(R (R Z5680 u48 48) u102 102),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z2979 121),Z6246,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4303,Z7771,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1597,(R Z5271 u106 106),Z1597,Z1597⟩,⟨(R u79 Z2443 79),(R Z5745 u103 103),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3337,Z6514,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3594,(R (R Z6877 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1115 86),(R Z4536 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u53 Z1891 53),(R Z5390 u48 48),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2701,Z5828,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z347 4),Z3786,(R (R Z7214 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1288,Z4628,Z1288,Z1288⟩,⟨Z2147,Z5487,Z2147,Z2147⟩,⟨(R u117 Z2836 117),Z6036,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z569,(R Z4206 u102 102),(R (R Z7563 u64 64) u128 128),Z569⟩,⟨(R Z1415 u32 32),Z4722,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2296,(R Z5696 u102 102),Z2296,Z2296⟩,⟨(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z6322 u80 80),(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4336,Z7805,(R Z885 u22 22)⟩,⟨(R u65 Z1694 65),Z5291,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5761 u48 48) u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,(R (R (R Z6566 u64 64) u94 94) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,(R (R Z6958 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1146,(R Z4560 u106 106),Z1146,Z1146⟩,⟨Z1978,Z5408,Z1978,Z1978⟩,⟨(R u53 Z2725 53),(R Z5844 u48 48),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3827,(R (R Z7292 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1329,(R Z4651 u48 48),Z1329,Z1329⟩,⟨Z2200,Z5504,Z2200,Z2200⟩,⟨Z2897,(R Z6130 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z638 79),Z4240,(R (R Z7642 u64 64) u128 128),(R u79 Z638 79)⟩,⟨(R u96 Z1433 96),Z5206,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2334,(R (R Z5712 u103 103) u106 106),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6378,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z940,Z4364,(R (R Z7839 u64 64) u128 128),Z940⟩,⟨(R Z1761 u102 102),Z5309,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2608,(R Z5777 u106 106),Z2608,Z2608⟩,⟨Z3441,Z6634,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R (R Z6650 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z952,(R (R Z4469 u102 102) u103 103),(R (R Z7847 u64 64) u128 128),Z952⟩,⟨Z1770,(R Z5316 u103 103),Z1770,Z1770⟩,⟨Z2620,(R Z5782 u106 106),Z2620,Z2620⟩⟩,⟨⟨(R u68 Z167 68),Z3677,(R (R Z6991 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1160,(R Z4565 u106 106),Z1160,Z1160⟩,⟨Z1985,Z5413,Z1985,Z1985⟩,⟨(R u53 Z2732 53),(R Z5849 u48 48),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3835,(R (R Z7352 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),(R Z4661 u48 48),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2212 u59 59),(R (R (R Z5653 u102 102) u103 103) u106 106),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2908,Z6150,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z696 78),Z4248,(R (R Z7672 u64 64) u128 128),(R u78 Z696 78)⟩,⟨(R u29 Z1448 29),(R Z5215 u48 48),(R u29 Z1448 29),(R u29 Z1448 29)⟩,⟨Z2347,(R Z5717 u103 103),Z2347,Z2347⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z6410 u94 94),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z6688 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z4496 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R Z5358 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R Z5798 u48 48),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3718,(R Z7076 u80 80),(R u65 Z202 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z4584 u106 106),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2056 u48 48),(R Z5456 u103 103),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2752 117),Z5866,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3875,(R Z7456 u80 80),(R u78 Z472 78)⟩,⟨(R Z1367 u59 59),Z4681,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2237,(R (R Z5669 u102 102) u106 106),Z2237,Z2237⟩,⟨(R u121 Z2938 121),Z6209,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4286 u48 48),(R Z7744 u94 94),(R u79 Z751 79)⟩,⟨(R u29 Z1564 29),(R (R Z5258 u103 103) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2418,(R (R Z5734 u48 48) u103 103),Z2418,Z2418⟩,⟨(R Z3259 u128 128),Z6472,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,(R (R (R Z6792 u64 64) u80 80) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z4519 u103 103),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u68 Z1860 68),(R (R Z5375 u48 48) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2689,Z5816,Z2689,Z2689⟩⟩,⟨⟨(R Z306 u15 15),Z3750,(R (R Z7151 u64 64) u128 128),(R Z306 u15 15)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z4608,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u121 Z2121 121),Z5473,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2808 53),(R Z5990 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,Z3938,(R (R Z7521 u64 64) u128 128),Z546⟩,⟨Z1391,Z4706,Z1391,Z1391⟩,⟨Z2275,(R Z5685 u102 102),Z2275,Z2275⟩,⟨(R u121 Z3029 121),Z6286,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4311,(R (R Z7786 u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5277,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2485,(R Z5750 u103 103),Z2485,Z2485⟩,⟨Z3353,(R (R Z6532 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3603,Z6899,(R u4 Z149 4)⟩,⟨(R u86 Z1125 86),(R Z4542 u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1929,Z5396,Z1929,Z1929⟩,⟨Z2709,Z5833,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z366 68),Z3793,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u68 Z366 68)⟩,⟨Z1300,Z4637,Z1300,Z1300⟩,⟨(R Z2159 u58 58),(R Z5492 u48 48),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2859,Z6078,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z587 68),Z4218,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z587 68)⟩,⟨(R u96 Z1421 96),Z4727,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2308,(R Z5701 u102 102),Z2308,Z2308⟩,⟨Z3092,(R Z6333 u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u86 Z895 86),(R Z4344 u48 48),(R (R Z7814 u64 64) u128 128),(R u86 Z895 86)⟩,⟨Z1712,(R Z5296 u48 48),Z1712,Z1712⟩,⟨Z2560,(R Z5766 u106 106),Z2560,Z2560⟩,⟨Z3415,Z6581,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3477,Z6658,(R u1 Z12 1)⟩,⟨Z961,(R (R Z4476 u102 102) u106 106),Z961,Z961⟩,⟨Z1787,(R Z5320 u48 48),Z1787,Z1787⟩,⟨(R Z2639 u59 59),(R Z5786 u106 106),(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u68 Z171 68),Z3684,Z7009,(R u68 Z171 68)⟩,⟨Z1172,(R Z4570 u106 106),Z1172,Z1172⟩,⟨Z1995,Z5417,Z1995,Z1995⟩,⟨(R u117 Z2738 117),Z5854,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3841,(R (R Z7397 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1341,(R Z4665 u48 48),Z1341,Z1341⟩,⟨Z2216,(R (R Z5657 u102 102) u103 103),Z2216,Z2216⟩,⟨(R u57 Z2926 57),(R (R Z6166 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z4265 u102 102),(R (R Z7686 u64 64) u128 128),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u29 Z1455 29),Z5220,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2356,(R Z5721 u103 103),Z2356,Z2356⟩,⟨(R Z3205 u128 128),Z6424,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,(R (R Z6698 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z4504 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),(R Z5362 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,Z5803,Z2671,Z2671⟩⟩,⟨⟨Z225,Z3725,(R (R Z7094 u64 64) u128 128),Z225⟩,⟨(R u86 Z1212 86),(R Z4588 u106 106),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5460 u103 103),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u53 Z2756 53),Z5870,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z509,Z3879,(R (R (R Z7473 u64 64) u80 80) u128 128),Z509⟩,⟨Z1373,Z4686,Z1373,Z1373⟩,⟨Z2241,(R (R Z5673 u48 48) u102 102),Z2241,Z2241⟩,⟨(R u121 Z2943 121),Z6222,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4292,(R Z7759 u94 94),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1584 96),(R Z5262 u103 103),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2430,(R Z5738 u103 103),Z2430,Z2430⟩,⟨Z3317,(R (R Z6489 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3582,(R (R Z6828 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4526 u48 48) u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1865,(R Z5381 u106 106),Z1865,Z1865⟩,⟨Z2693,(R Z5820 u48 48),Z2693,Z2693⟩⟩,⟨⟨Z334,Z3775,(R (R Z7169 u64 64) u128 128),Z334⟩,⟨(R u57 (R u29 Z1254 29) 57),Z4616,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u121 Z2128 121),Z5480,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2818 53),Z6009,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3962,Z7544,(R u4 Z555 4)⟩,⟨Z1396,Z4714,Z1396,Z1396⟩,⟨Z2287,(R (R Z5689 u48 48) u102 102),Z2287,Z2287⟩,⟨(R u121 Z3039 121),(R Z6294 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4325 u103 103),(R (R Z7793 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5754 u48 48) u106 106),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3372,(R Z6546 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R (R Z6916 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1129,(R Z4548 u103 103),Z1129,Z1129⟩,⟨Z1942,(R Z5400 u48 48),Z1942,Z1942⟩,⟨Z2715,Z5837,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z379 68),Z3801,Z7268,(R u68 Z379 68)⟩,⟨(R Z1311 u58 58),Z4643,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2189,Z5496,Z2189,Z2189⟩,⟨(R Z2881 u64 64),(R (R Z6100 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4228 u48 48),(R (R Z7617 u64 64) u128 128),(R u29 Z618 29)⟩,⟨(R u96 Z1425 96),Z4732,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2318 u61 61),(R Z5705 u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3099 u128 128),(R (R (R Z6348 u64 64) u80 80) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z914,Z4352,(R (R Z7822 u64 64) u128 128),Z914⟩,⟨Z1726,Z5300,Z1726,Z1726⟩,⟨(R Z2582 u58 58),(R (R Z5770 u48 48) u106 106),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3422,(R (R Z6598 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R (R Z6670 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z968,(R Z4483 u102 102),Z968,Z968⟩,⟨Z1799,Z5324,Z1799,Z1799⟩,⟨Z2656,Z5790,Z2656,Z2656⟩⟩,⟨⟨Z175,Z3692,(R (R Z7021 u64 64) u128 128),Z175⟩,⟨Z1178,(R Z4576 u106 106),Z1178,Z1178⟩,⟨Z2003,(R Z5446 u102 102),Z2003,Z2003⟩,⟨(R u117 Z2742 117),Z5858,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,Z3860,(R Z7417 u80 80),Z436⟩,⟨Z1347,(R Z4670 u48 48),Z1347,Z1347⟩,⟨Z2224,(R (R Z5661 u102 102) u103 103),Z2224,Z2224⟩,⟨(R u121 Z2930 121),Z6182,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4272 u103 103),(R (R Z7717 u64 64) u128 128),(R u79 Z743 79)⟩,⟨(R (R u29 Z1469 29) u61 61),(R Z5249 u102 102),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u78 Z2378 78),(R (R Z5725 u48 48) u103 103),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3211,Z6438,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R (R Z6710 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R Z4508 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),(R (R Z5366 u48 48) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,Z5807,Z2675,Z2675⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3732,(R Z7129 u94 94),(R (R Z254 u14 14) u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4596 u48 48),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R Z2082 u102 102),(R Z5464 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2780 117),Z5958,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3883,(R Z7484 u80 80),(R Z518 u15 15)⟩,⟨Z1381,Z4690,Z1381,Z1381⟩,⟨Z2252,(R Z5677 u102 102),Z2252,Z2252⟩,⟨(R u121 Z2974 121),(R (R Z6232 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4298,(R (R (R Z7765 u64 64) u94 94) u128 128),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 Z1588 96),(R Z5268 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u79 Z2437 79),(R Z5742 u103 103),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3325,Z6498,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3589,(R (R Z6862 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1103 86),(R Z4532 u103 103),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 Z1883 53),Z5387,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2697,Z5825,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z341 4),Z3782,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),Z4625,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2140,Z5484,Z2140,Z2140⟩,⟨(R u53 Z2822 53),Z6022,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4190,(R (R Z7560 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1404,Z4719,Z1404,Z1404⟩,⟨(R Z2292 u106 106),(R Z5693 u102 102),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3072,(R (R Z6310 u80 80) u94 94),Z3072,Z3072⟩⟩,⟨⟨Z864,(R Z4331 u106 106),Z7800,Z864⟩,⟨Z1680,Z5288,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5758 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z6558 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,(R (R (R Z6945 u64 64) u80 80) u128 128),(R u4 Z158 4)⟩,⟨Z1137,(R Z4553 u106 106),Z1137,Z1137⟩,⟨Z1948,Z5404,Z1948,Z1948⟩,⟨(R u53 Z2721 53),(R Z5841 u48 48),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3808,Z7288,(R u1 Z392 1)⟩,⟨Z1317,Z4648,Z1317,Z1317⟩,⟨Z2194,Z5501,Z2194,Z2194⟩,⟨(R Z2885 u64 64),Z6118,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4236,(R (R Z7629 u64 64) u128 128),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1430,(R Z5201 u48 48),Z1430,Z1430⟩,⟨Z2322,(R (R Z5709 u103 103) u106 106),Z2322,Z2322⟩,⟨(R Z3103 u128 128),Z6366,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z928,Z4360,(R (R Z7832 u64 64) u128 128),Z928⟩,⟨Z1736,Z5306,Z1736,Z1736⟩,⟨Z2602,(R Z5774 u106 106),Z2602,Z2602⟩,⟨Z3428,(R (R Z6626 u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z6678,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z4488 u48 48) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R (R Z5353 u102 102) u106 106),Z1815,Z1815⟩,⟨Z2661,Z5794,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z182 1),Z3708,(R (R Z7035 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1182,(R Z4580 u106 106),Z1182,Z1182⟩,⟨Z2040,(R Z5452 u102 102),Z2040,Z2040⟩,⟨(R u117 Z2747 117),Z5862,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,(R (R (R Z7443 u64 64) u80 80) u128 128),(R Z461 u14 14)⟩,⟨Z1358,Z4674,Z1358,Z1358⟩,⟨Z2233,(R (R (R Z5665 u48 48) u102 102) u106 106),Z2233,Z2233⟩,⟨(R u121 Z2934 121),(R Z6194 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4277,(R (R Z7729 u64 64) u128 128),(R u79 Z747 79)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5253 u102 102),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2401,(R Z5730 u103 103),Z2401,Z2401⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z6448 u64 64) u128 128),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3568,Z6742,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4512 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z5371 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,Z5812,Z2680,Z2680⟩⟩,⟨⟨Z291,Z3738,(R (R (R Z7136 u64 64) u94 94) u128 128),Z291⟩,⟨(R u96 Z1226 96),Z4603,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2095 57),(R Z5469 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z5974,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3910,Z7495,(R u79 Z531 79)⟩,⟨Z1387,Z4700,Z1387,Z1387⟩,⟨(R Z2267 u48 48),(R Z5681 u102 102),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2981 121),(R Z6254 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4305,Z7772,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u79 Z1598 79),(R Z5273 u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2446 79),(R Z5746 u103 103),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3339,Z6524,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3595,(R (R Z6880 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1118 86),(R Z4537 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u117 Z1914 117),Z5392,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2703,Z5829,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z351 4),Z3787,Z7221,(R u4 Z351 4)⟩,⟨Z1290,Z4629,Z1290,Z1290⟩,⟨Z2149,(R Z5488 u48 48),Z2149,Z2149⟩,⟨(R u117 Z2843 117),Z6052,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4208 u102 102),(R (R Z7565 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R Z1417 u32 32),Z4723,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2297,(R Z5697 u102 102),Z2297,Z2297⟩,⟨(R (R Z3076 u58 58) u59 59),(R Z6325 u80 80),(R (R Z3076 u58 58) u59 59),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨(R Z887 u22 22),Z4337,Z7806,(R Z887 u22 22)⟩,⟨(R u65 Z1698 65),(R Z5292 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5762 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R (R (R Z6568 u64 64) u94 94) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,Z6965,(R u68 Z163 68)⟩,⟨Z1147,(R (R Z4561 u48 48) u106 106),Z1147,Z1147⟩,⟨Z1979,Z5409,Z1979,Z1979⟩,⟨(R u53 Z2726 53),(R Z5845 u48 48),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3828,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u1 Z401 1)⟩,⟨Z1330,(R Z4652 u48 48),Z1330,Z1330⟩,⟨Z2202,Z5505,Z2202,Z2202⟩,⟨Z2898,Z6134,Z2898,Z2898⟩⟩,⟨⟨(R u79 Z640 79),Z4242,(R Z7649 u94 94),(R u79 Z640 79)⟩,⟨Z1435,Z5207,Z1435,Z1435⟩,⟨Z2342,(R (R Z5713 u103 103) u106 106),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6394,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z941,Z4365,(R (R Z7841 u64 64) u128 128),Z941⟩,⟨(R Z1762 u106 106),Z5310,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,(R Z5778 u106 106),Z2609,Z2609⟩,⟨Z3445,Z6638,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,(R (R Z6652 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z954,(R (R Z4472 u102 102) u103 103),(R (R Z7850 u64 64) u128 128),Z954⟩,⟨Z1771,(R Z5317 u106 106),Z1771,Z1771⟩,⟨Z2623,(R Z5783 u106 106),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z168 68),Z3680,(R Z6995 u94 94),(R u68 Z168 68)⟩,⟨Z1161,(R Z4567 u106 106),Z1161,Z1161⟩,⟨Z1986,Z5414,Z1986,Z1986⟩,⟨(R u53 Z2735 53),(R Z5850 u48 48),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u65 Z421 65)⟩,⟨Z1338,(R Z4662 u48 48),Z1338,Z1338⟩,⟨(R Z2213 u59 59),(R (R Z5654 u102 102) u103 103),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R Z2909 u128 128),Z6154,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4250,(R (R Z7677 u64 64) u128 128),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u29 Z1450 29),Z5216,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2348,(R (R Z5718 u48 48) u103 103),Z2348,Z2348⟩,⟨(R (R Z3182 u61 61) u64 64),Z6414,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,Z6689,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z4498 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z5359 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,(R Z5799 u48 48),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z3719,(R (R (R Z7081 u64 64) u80 80) u128 128),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),(R Z4585 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2073,(R (R Z5457 u48 48) u103 103),Z2073,Z2073⟩,⟨Z2753,Z5867,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),Z3876,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u78 Z478 78)⟩,⟨Z1369,Z4683,Z1369,Z1369⟩,⟨Z2238,(R (R Z5670 u102 102) u106 106),Z2238,Z2238⟩,⟨(R u121 Z2940 121),Z6210,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4289,(R (R (R Z7747 u64 64) u94 94) u128 128),(R (R u79 Z752 79) u80 80)⟩,⟨(R u29 Z1566 29),(R Z5259 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5735 u48 48) u103 103),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R Z3260 u128 128),Z6474,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3577,Z6800,Z88⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z4520 u103 103),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨(R u68 Z1862 68),(R Z5378 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2690,(R Z5817 u48 48),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z315 79),Z3756,(R (R Z7157 u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z4609,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 Z2123 121),(R Z5474 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2809 53),Z5994,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3942,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z548 4)⟩,⟨Z1392,Z4707,Z1392,Z1392⟩,⟨Z2276,(R Z5686 u102 102),Z2276,Z2276⟩,⟨(R u121 Z3036 121),(R (R Z6289 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4321 u102 102),Z7787,(R u1 Z825 1)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5278 u48 48),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2491,(R Z5751 u103 103),Z2491,Z2491⟩,⟨Z3355,(R Z6533 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3613,(R (R Z6900 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4544 u103 103),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1935,(R Z5397 u48 48),Z1935,Z1935⟩,⟨Z2710,Z5834,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z367 68),Z3795,Z7259,(R u68 Z367 68)⟩,⟨Z1302,Z4640,Z1302,Z1302⟩,⟨(R Z2160 u58 58),(R Z5493 u48 48),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2865,Z6092,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z592 68),Z4220,(R (R Z7604 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1422,Z4729,Z1422,Z1422⟩,⟨Z2310,(R Z5702 u102 102),Z2310,Z2310⟩,⟨Z3093,(R Z6342 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z901 86),Z4345,(R (R Z7816 u64 64) u128 128),(R u86 Z901 86)⟩,⟨Z1718,(R Z5297 u48 48),Z1718,Z1718⟩,⟨Z2573,(R Z5767 u106 106),Z2573,Z2573⟩,⟨Z3417,Z6582,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,Z6666,(R u1 Z13 1)⟩,⟨Z964,(R Z4477 u102 102),Z964,Z964⟩,⟨Z1788,Z5321,Z1788,Z1788⟩,⟨Z2645,(R Z5787 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z172 68),Z3686,Z7010,(R u68 Z172 68)⟩,⟨Z1175,(R Z4572 u106 106),Z1175,Z1175⟩,⟨Z1998,(R (R Z5443 u102 102) u103 103),Z1998,Z1998⟩,⟨(R u117 Z2739 117),Z5855,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R Z7405 u80 80),(R u65 Z428 65)⟩,⟨Z1342,(R Z4667 u48 48),Z1342,Z1342⟩,⟨Z2219,(R (R Z5658 u102 102) u103 103),Z2219,Z2219⟩,⟨(R u57 Z2927 57),Z6170,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4266 u102 102),(R (R Z7687 u64 64) u128 128),(R (R u78 Z703 78) u94 94)⟩,⟨(R u29 Z1458 29),Z5221,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2365,(R Z5722 u103 103),Z2365,Z2365⟩,⟨(R (R Z3206 u94 94) u128 128),Z6426,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R (R Z6700 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z4505 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R (R Z5363 u103 103) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,Z5804,Z2672,Z2672⟩⟩,⟨⟨Z228,Z3726,(R (R Z7106 u64 64) u128 128),Z228⟩,⟨(R u96 Z1213 96),Z4592,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5461 u103 103),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2758 53),Z5871,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3880,(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z514 u15 15)⟩,⟨Z1375,Z4687,Z1375,Z1375⟩,⟨Z2242,(R Z5674 u102 102),Z2242,Z2242⟩,⟨(R u121 Z2944 121),Z6224,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4293,(R Z7760 u94 94),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5265 u103 103),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u79 Z2431 79),(R Z5739 u103 103),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3319,(R (R Z6490 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3583,(R (R Z6838 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4527 u48 48) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1871,Z5382,Z1871,Z1871⟩,⟨Z2694,(R Z5821 u48 48),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z335 4),Z3776,(R (R Z7172 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),Z4617,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2131 u106 106),(R Z5481 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2819 53),Z6010,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3966,(R (R Z7545 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1397,Z4716,Z1397,Z1397⟩,⟨(R Z2289 u106 106),(R (R Z5690 u48 48) u102 102),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3040 121),(R Z6298 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4328 u103 103),(R (R Z7795 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5284,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5755 u106 106),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3373,(R Z6549 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R (R Z6931 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1130,(R Z4549 u103 103),Z1130,Z1130⟩,⟨Z1945,(R Z5401 u48 48),Z1945,Z1945⟩,⟨Z2716,(R Z5838 u48 48),Z2716,Z2716⟩⟩,⟨⟨(R Z384 u80 80),Z3803,(R (R Z7271 u64 64) u128 128),(R Z384 u80 80)⟩,⟨(R Z1312 u58 58),Z4644,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2190,Z5497,Z2190,Z2190⟩,⟨Z2882,Z6102,Z2882,Z2882⟩⟩,⟨⟨(R u29 Z619 29),Z4230,(R (R Z7622 u64 64) u128 128),(R u29 Z619 29)⟩,⟨(R u96 Z1426 96),(R Z5196 u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2319 u61 61),(R Z5706 u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R Z3100 u128 128),Z6350,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z917,Z4353,(R (R Z7826 u64 64) u128 128),Z917⟩,⟨Z1729,Z5301,Z1729,Z1729⟩,⟨(R Z2585 u58 58),(R (R Z5771 u48 48) u106 106),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3424,(R (R Z6600 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z6672 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z969,(R Z4484 u102 102),Z969,Z969⟩,⟨Z1805,Z5325,Z1805,Z1805⟩,⟨Z2658,Z5791,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3694,(R (R Z7026 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1179,(R Z4577 u106 106),Z1179,Z1179⟩,⟨Z2030,(R (R Z5447 u48 48) u102 102),Z2030,Z2030⟩,⟨(R u117 Z2743 117),Z5859,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z440,Z3861,(R (R (R Z7422 u64 64) u80 80) u128 128),Z440⟩,⟨Z1349,(R Z4671 u48 48),Z1349,Z1349⟩,⟨Z2225,(R (R Z5662 u102 102) u103 103),Z2225,Z2225⟩,⟨(R u121 Z2931 121),Z6184,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4273 u106 106),(R (R Z7722 u64 64) u128 128),(R u79 Z744 79)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z5250 u102 102),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u78 Z2384 78),(R Z5727 u103 103),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3231,Z6440,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,Z6724,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4509 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z5368 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z5809,Z2677,Z2677⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3733,(R Z7132 u94 94),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1221 86),Z4597,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2083,(R Z5465 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2781 117),Z5962,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3884,(R (R (R Z7485 u64 64) u80 80) u128 128),(R u79 Z525 79)⟩,⟨Z1384,Z4693,Z1384,Z1384⟩,⟨Z2256,(R Z5678 u102 102),Z2256,Z2256⟩,⟨(R u121 Z2976 121),(R Z6234 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z4300,(R (R (R Z7767 u64 64) u94 94) u128 128),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5269 u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2439,(R Z5743 u103 103),Z2439,Z2439⟩,⟨Z3331,Z6508,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3591,(R (R Z6868 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4533 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1885 53),Z5388,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2699,Z5826,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z345 4),Z3783,Z7209,(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),Z4626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2143,Z5485,Z2143,Z2143⟩,⟨(R u117 Z2833 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4194,Z7561,(R u4 Z564 4)⟩,⟨Z1409,Z4720,Z1409,Z1409⟩,⟨(R Z2294 u106 106),(R Z5694 u102 102),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z6313 u80 80),(R (R (R Z3073 u58 58) u59 59) u64 64),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z873,(R Z4332 u106 106),Z7801,Z873⟩,⟨(R u65 Z1689 65),Z5289,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5759 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R Z6562 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,Z6953,(R u68 Z160 68)⟩,⟨Z1141,(R Z4556 u106 106),Z1141,Z1141⟩,⟨Z1949,Z5405,Z1949,Z1949⟩,⟨(R u53 Z2722 53),(R Z5842 u48 48),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3823,(R (R Z7289 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1322,(R Z4649 u48 48),Z1322,Z1322⟩,⟨Z2196,Z5502,Z2196,Z2196⟩,⟨Z2891,Z6122,Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4237,(R (R Z7631 u64 64) u128 128),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 Z1431 96),Z5204,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2323,(R (R (R Z5710 u48 48) u103 103) u106 106),Z2323,Z2323⟩,⟨(R Z3104 u128 128),Z6370,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z935,Z4361,(R (R Z7836 u64 64) u128 128),Z935⟩,⟨Z1741,Z5307,Z1741,Z1741⟩,⟨Z2606,(R Z5775 u106 106),Z2606,Z2606⟩,⟨Z3430,(R (R Z6628 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,Z6682,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z4490 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1816 u103 103),(R Z5354 u102 102),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2662,Z5795,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z186 1),Z3710,(R (R Z7036 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1189,(R Z4581 u106 106),Z1189,Z1189⟩,⟨Z2046,(R Z5453 u102 102),Z2046,Z2046⟩,⟨(R u117 Z2748 117),Z5863,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3868,(R (R Z7447 u80 80) u94 94),(R Z462 u14 14)⟩,⟨(R Z1363 u59 59),Z4676,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2234,(R (R Z5666 u102 102) u106 106),Z2234,Z2234⟩,⟨(R u121 Z2935 121),Z6197,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4279,(R (R Z7731 u64 64) u128 128),(R u79 Z748 79)⟩,⟨(R u29 Z1507 29),(R Z5254 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2412,(R Z5731 u103 103),Z2412,Z2412⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6454 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3569,(R (R Z6747 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4513 u103 103) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R Z5372 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z5813,Z2681,Z2681⟩⟩,⟨⟨Z297,Z3739,Z7137,Z297⟩,⟨(R u96 Z1228 96),Z4604,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2097 57),(R Z5470 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z5978,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3914,Z7499,(R u79 Z532 79)⟩,⟨Z1388,Z4701,Z1388,Z1388⟩,⟨(R Z2268 u48 48),(R Z5682 u102 102),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z3026 121),Z6258,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z811,Z4306,Z7778,Z811⟩,⟨(R u79 Z1599 79),(R Z5274 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2448 u103 103),(R Z5747 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3341,Z6526,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3596,(R (R Z6882 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u86 Z1121 86),(R Z4538 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u117 Z1917 117),Z5393,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z5830,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z352 4),Z3789,(R (R Z7226 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1291,Z4632,Z1291,Z1291⟩,⟨Z2151,(R Z5489 u48 48),Z2151,Z2151⟩,⟨(R u117 Z2845 117),(R Z6062 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4212 u103 103),(R (R Z7566 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1418,Z4724,Z1418,Z1418⟩,⟨Z2299,(R Z5698 u102 102),Z2299,Z2299⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z6326 u80 80),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z888,Z4339,(R (R Z7807 u64 64) u128 128),Z888⟩,⟨(R u65 Z1700 65),(R Z5293 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5763 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,Z6574,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R (R Z6970 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1151,(R (R Z4562 u48 48) u106 106),Z1151,Z1151⟩,⟨Z1981,Z5410,Z1981,Z1981⟩,⟨(R u53 Z2728 53),(R Z5846 u48 48),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3829,(R (R Z7319 u64 64) u128 128),(R u1 Z404 1)⟩,⟨Z1334,(R Z4653 u48 48),Z1334,Z1334⟩,⟨Z2204,Z5506,Z2204,Z2204⟩,⟨Z2904,Z6142,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z683 78),Z4244,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u78 Z683 78)⟩,⟨(R u96 Z1438 96),(R Z5211 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2344,(R (R Z5714 u103 103) u106 106),Z2344,Z2344⟩,⟨Z3158,(R (R Z6398 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z942,Z4366,(R (R Z7842 u64 64) u128 128),Z942⟩,⟨(R (R Z1763 u102 102) u106 106),Z5311,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2610,(R Z5779 u106 106),Z2610,Z2610⟩,⟨Z3446,Z6642,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40582 ok40582)
