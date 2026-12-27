import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33552 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3260721) (lf 8117423161029972967450) (lf 548875)) (node (lf 8412490009117514285188) (lf 1026915281094344748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 1022408384273760268) (lf 6107553867) (lf 6107553867)) (node (lf 134705812644005) (lf 6789068429939049660430) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3490145) (lf 8117396144929766834212) (lf 10403045515)) (node (lf 1062946280693907596) (lf 1144013269855010868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898653896) (lf 137999044542490) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1859755) (lf 891790796243042318) (lf 1859755) (lf 1859755))) (node (node (lf 5704458261) (lf 98965107179572) (lf 936856480001851452) (lf 5704458261)) (node (lf 16577405079) (lf 8855401037858544992332) (lf 16577405079) (lf 16577405079)) (node (lf 103972048137830297584074776) (lf 124809334456380) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056437) (lf 792714902304587796) (lf 2056437) (lf 2056437))) (node (node (lf 6241394701) (lf 1144037459110920197) (lf 6241394701) (lf 6241394701)) (node (lf 12752126112) (lf 1144037459110920276) (lf 12752126112) (lf 12752126112)) (node (lf 8523604059) (lf 8191029985643268849676) (lf 8523604059) (lf 8523604059)) (node (lf 1148555359906676926) (lf 7674638250666331865110) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597587) (lf 3178821) (lf 738678303845810208) (lf 1597587)) (node (lf 3288670247) (lf 1080966172666970158) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301387) (lf 1022407284896333838) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608413863) (lf 7010438366023221690382) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918813498284261508) (lf 3457387) (lf 8117423167627042734118) (lf 918813498284261508)) (node (lf 11216124826914660876304) (lf 1080962874669400116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369477) (lf 124805307662368) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177933) (lf 8117450176030667472910) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429642899) (lf 1080976068271767559) (lf 7969876249829001691198) (lf 14429642899)) (node (lf 1405189058262892568) (lf 1080976068808933452) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 12765561280206010400794) (lf 1022431477910601798) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 991349) (lf 990873288056471572) (lf 991349) (lf 991349))) (node (node (lf 4228128791) (lf 1080990363466727526) (lf 4228128791) (lf 4228128791)) (node (lf 97926681115943860034904068) (lf 1008923972329013334) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510338141) (lf 7674566187574735667212) (lf 6510338141) (lf 6510338141)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3490125) (lf 990879885126238240) (lf 1171591)) (node (lf 12416589993) (lf 1026938369496236078) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 1022407285298987028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608659657) (lf 7674539167076483022862) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473615) (lf 3416479) (lf 8117459201921619902512) (lf 3288473615)) (node (lf 1466531) (lf 8043744288718243676218) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 1022424878559035428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718439) (lf 8117243013746342936596) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877015) (lf 117656804573268) (lf 8191327254005001420868) (lf 14563877015)) (node (lf 11584834533905444192282) (lf 1026940568519524430) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321755) (lf 5460875833932270125068) (lf 6510321755) (lf 6510321755)) (node (lf 8523800679) (lf 8191291198819703324692) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613844508686) (lf 139646903238776) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 127008023060679) (lf 9371972930014716657754) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510223393) (lf 7231952416195958210572) (lf 6510223393) (lf 6510223393)) (node (lf 3162391) (lf 7305631313796454940698) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3424599) (lf 8191291205416773091360) (lf 1253509)) (node (lf 24741897609229) (lf 1144046255204073518) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 1022408384944848918) (lf 62127843434573) (lf 62127843434573)) (node (lf 909387) (lf 6493992582353198022670) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 94566053412869) (lf 8117450199120411656248) (lf 14027071633)) (node (lf 134702591025301) (lf 9371981919621785370682) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 1022431476434206768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8892402629997261095088) (lf 7231844334202947633172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119859250946194) (lf 1035945571099918422) (lf 8560289168072744091736) (lf 119859250946194)) (node (lf 499757) (lf 139646433427534) (lf 499757) (lf 499757)) (node (lf 123709890977997) (lf 6789068428839538032652) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056411) (lf 6493974572352735019030) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 963864884029276204) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 1144037459111116896) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976446263456) (lf 8117459182130410602508) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309861) (lf 8560081968405024210970) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 8117459189826991996954) (lf 1138821)) (node (lf 1368103) (lf 1080958476622889004) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 8707908163813707907236) (lf 7305577264003856629774) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624369291) (lf 3424613) (lf 990882084149493796) (lf 13624369291)) (node (lf 26941189316623) (lf 981883682867068980) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898621072) (lf 1022431474957811738) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9224444023323630321834) (lf 999877188910546958) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 810731505810817156) (lf 1080966174076698682) (lf 990900775847247932) (lf 810731505810817156)) (node (lf 16577454231) (lf 8412697194487219961932) (lf 16577454231) (lf 16577454231)) (node (lf 123159866687688) (lf 1022424880303865918) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056439) (lf 8560081965106489327636) (lf 2056439) (lf 2056439))) (node (node (lf 6241624085) (lf 1035953267547095140) (lf 6241624085) (lf 6241624085)) (node (lf 13356277955) (lf 1144039658134208596) (lf 13356277955) (lf 13356277955)) (node (lf 8523604047) (lf 693631312455745548) (lf 8523604047) (lf 8523604047)) (node (lf 1040481) (lf 7969822184643240591382) (lf 1040481) (lf 1040481)))) (node (node (node (lf 172037) (lf 3293509) (lf 7674638256163890004000) (lf 172037)) (node (lf 3825541157) (lf 112158239719470) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849485) (lf 882783598934523918) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870067985174806694) (lf 7969669057857863204878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3482023) (lf 882802288551755824) (lf 1171471)) (node (lf 16174686381) (lf 918836586618650682) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 1022425977802244128) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906480301) (lf 8117504219226196017166) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 112159246712908) (lf 8191246185913173721150) (lf 2214797335)) (node (lf 12416622745) (lf 123151745450062) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 1044959921408114758) (lf 122610379350171) (lf 122610379350171)) (node (lf 958565) (lf 7969849205141493235732) (lf 958565) (lf 958565))) (node (node (lf 6375858209) (lf 1144040757645852677) (lf 6375858209) (lf 6375858209)) (node (lf 8412634141899923931268) (lf 1026938370838528086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338129) (lf 8560009903114404757516) (lf 6510338129) (lf 6510338129)) (node (lf 3211529) (lf 8117504223624242528278) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204817) (lf 3457359) (lf 7969849211738563002400) (lf 204817)) (node (lf 3154485291) (lf 119854821228590) (lf 3154485291) (lf 3154485291)) (node (lf 44535523139655) (lf 124804502355988) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388489) (lf 8559982882616152113166) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957261) (lf 3539325) (lf 8560280138883256778800) (lf 5435957261)) (node (lf 1482805) (lf 8265123232001670463546) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 1022413883576811558) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584161841) (lf 693635710502256660) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416458905) (lf 123154362794068) (lf 8117540278809540624454) (lf 12416458905)) (node (lf 1126004372998013082) (lf 1144034160575987790) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869901) (lf 6493893502061884063756) (lf 6241869901) (lf 6241869901)) (node (lf 17114783959) (lf 8191345242015231868948) (lf 17114783959) (lf 17114783959))) (node (node (lf 270361) (lf 94566053429292) (lf 270361) (lf 270361)) (node (lf 1035945575462789254) (lf 1080983765390327898) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 123710025212065) (lf 8560117989505461846028) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326231) (lf 8191075029336124031002) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384593) (lf 3211609) (lf 8560262115688654241824) (lf 1384593)) (node (lf 33538124849165) (lf 8043618184630142189620) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 1022435872735952918) (lf 62127843434513) (lf 62127843434513)) (node (lf 614443) (lf 747675607495917582) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 1144008872412823596) (lf 8117504242315940200504) (lf 1543675923)) (node (lf 1098979476296319124) (lf 1008918473160114252) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 124806918275128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974965) (lf 8117288049742616723476) (lf 974965) (lf 974965))) (node (node (lf 4093911067) (lf 117656804851798) (lf 4093911067) (lf 4093911067)) (node (lf 8523341883) (lf 1035945568885194836) (lf 8523341883) (lf 8523341883)) (node (lf 15034196172) (lf 7305577262904345001996) (lf 15034196172) (lf 15034196172)) (node (lf 892989) (lf 7231844335302459260950) (lf 892989) (lf 892989))) (node (node (lf 55528894308389) (lf 1008900880974118956) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 9372026978707803340900) (lf 15638012103) (lf 15638012103)) (node (lf 1876195) (lf 8191291194421656813580) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 8117396139432208695322) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 8191291202118238208026) (lf 1138823)) (node (lf 10847144904496058220550) (lf 963869282075574318) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140421) (lf 1022438071088152588) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273252903) (lf 8191020979543525720078) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3020038157) (lf 3408231) (lf 792724797909237798) (lf 3020038157)) (node (lf 91277957880799342247591950) (lf 9371954894725486215220) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5704933443) (lf 1130524463084568602) (lf 5704933443) (lf 5704933443)) (node (lf 7584194605) (lf 7674701296663068655630) (lf 7584194605) (lf 7584194605))) (node (node (lf 98966248267908) (lf 1144016568860000314) (lf 999913472794427452) (lf 98966248267908)) (node (lf 1107989974287270038) (lf 1008918474770874444) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008925627905540248) (lf 1130525565012131902) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056419) (lf 7674674278363839266836) (lf 2056419) (lf 2056419))) (node (node (lf 10478164998020239933452) (lf 1080989263955099748) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 14161600707) (lf 131949449314388) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612375) (lf 8191048000041778364428) (lf 140202699612375) (lf 140202699612375)) (node (lf 991329) (lf 936831191234347030) (lf 991329) (lf 991329)))) (node (node (node (lf 1220741) (lf 3227975) (lf 7231952427191074488352) (lf 1220741)) (node (lf 7046897705) (lf 139646433083438) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 1022435872199081998) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498665) (lf 5903651735997144842254) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723237347941498886) (lf 3473779) (lf 990888681219260464) (lf 81605370723237347941498886)) (node (lf 1080961228892078224) (lf 1080966172667134010) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974726248130400632852) (lf 1130524463487221792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735143) (lf 8191345238716696985614) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410069) (lf 119855827861582) (lf 8191345265104976052286) (lf 3825410069)) (node (lf 12416622745) (lf 981902372551442510) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 1044959922079203408) (lf 122610245001371) (lf 122610245001371)) (node (lf 7852564533) (lf 8117450179329202356244) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228079631) (lf 131949449314309) (lf 4228079631) (lf 4228079631)) (node (lf 1630279) (lf 1080981566367072342) (lf 1630279) (lf 1630279)) (node (lf 6510321753) (lf 7674584201973245181964) (lf 6510321753) (lf 6510321753)) (node (lf 3326217) (lf 8191345243114743496726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598041) (lf 3244369) (lf 7674728328156437577760) (lf 598041)) (node (lf 11611234467) (lf 1144037459110920238) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 1022431474555158548) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855486620552901755048) (lf 7010483402019495477262) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3473791) (lf 936849882932019256) (lf 9731956877)) (node (lf 33538661720085) (lf 8855446063959214129210) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 1022425978204897318) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 7969687075554907602964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 483355) (lf 8053751813) (lf 8560280150977884684358) (lf 483355)) (node (lf 4094124085) (lf 1035953265466703950) (lf 4094124085) (lf 4094124085)) (node (lf 6510321749) (lf 7305550241306580729868) (lf 6510321749) (lf 6510321749)) (node (lf 2023639) (lf 6789095455934860443670) (lf 2023639) (lf 2023639))) (node (node (lf 15100813457) (lf 8855247897879028072492) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 8855464099248444571744) (lf 5436416071) (lf 5436416071)) (node (lf 123709890961617) (lf 990868890009960460) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 747682204565684250) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646761) (lf 3342681) (lf 6789194542823244169252) (lf 1646761)) (node (lf 97318390292621) (lf 9371783757939645825076) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461164236816) (lf 1044959918186889238) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056429) (lf 8117360104038119899150) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 8053440517) (lf 8560289150480558047288) (lf 14161191059)) (node (lf 12819308723) (lf 981896874993287244) (lf 12819308723) (lf 12819308723)) (node (lf 66526426882133) (lf 1022435875017654328) (lf 66526426882133) (lf 66526426882133)) (node (lf 974947) (lf 738671706776043540) (lf 974947) (lf 974947))) (node (node (lf 6241345557) (lf 119855693889626) (lf 6241345557) (lf 6241345557)) (node (lf 2089151) (lf 1008926169741606996) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 8559955859918876213260) (lf 6510338135) (lf 6510338135)) (node (lf 8523604031) (lf 8191075027137100775446) (lf 8523604031) (lf 8523604031))) (node (node (lf 88255274414894044227608580) (lf 963864886311043116) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 1144040757646000230) (lf 14564335817) (lf 14564335817)) (node (lf 1876069) (lf 8560262104693537964044) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 936833390257602586) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 8560262112390119358490) (lf 1204363)) (node (lf 15503515811) (lf 102260219002926) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939109294114947140) (lf 1022399588314824718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407277777095) (lf 6124994650483552600078) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112709673787531) (lf 3309929) (lf 990883183661121574) (lf 112709673787531)) (node (lf 1450033) (lf 9371972909123995729972) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 893005) (lf 8560145012202737745934) (lf 893005) (lf 893005))) (node (node (lf 10256777027746147745798) (lf 963882479503720524) (lf 1044953867785797692) (lf 10256777027746147745798)) (node (lf 1515577) (lf 9371972922318135263308) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 1022435875822960708) (lf 51133398212635) (lf 51133398212635)) (node (lf 1859763) (lf 855765297222090772) (lf 1859763) (lf 1859763))) (node (node (lf 2214813711) (lf 1144039658604183652) (lf 2214813711) (lf 2214813711)) (node (lf 55531042086981) (lf 8855419057754612645974) (lf 55531042086981) (lf 55531042086981)) (node (lf 139653010940118) (lf 720652910220017676) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195139) (lf 7674701301061115166742) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3375437) (lf 882793492458733600) (lf 122887)) (node (lf 15637749927) (lf 131948912214062) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1044959917650018318) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738601) (lf 693632411967373326) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597698182) (lf 3187075) (lf 7674701315354766327856) (lf 9597698182)) (node (lf 12550840499) (lf 1008908577555513402) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1022408385884373028) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735087) (lf 5903633724897170210836) (lf 8523735087) (lf 8523735087))) (node (node (lf 5973155865) (lf 8053702661) (lf 7969930296323065118788) (lf 5973155865)) (node (lf 11584834534455804051498) (lf 1080981565829988430) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224362949183415074970) (lf 1022439175968505948) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023543) (lf 8191246162823429537812) (lf 2023543) (lf 2023543))) (node (node (lf 6375530511) (lf 1144046255673950320) (lf 6375530511) (lf 6375530511)) (node (lf 98530627489893313900199942) (lf 1008926171352268890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510321697) (lf 7674638245168773726220) (lf 6510321697) (lf 6510321697)) (node (lf 3178773) (lf 6789122479731647971354) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253511) (lf 3473749) (lf 8117459193125526880288) (lf 1253511)) (node (lf 12550758539) (lf 1080990361923141678) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929432590) (lf 1044959918052671508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909421) (lf 7969714093854136991758) (lf 909421) (lf 909421))) (node (node (lf 10805715085) (lf 9060679685) (lf 1044936275599523896) (lf 10805715085)) (node (lf 101716973740197) (lf 1026922977675739194) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1022418282294476848) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057660081) (lf 6493974571253223391252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073868947) (lf 139647037456468) (lf 8560280156475442823248) (lf 120409073868947)) (node (lf 499771) (lf 126451891093582) (lf 499771) (lf 499771)) (node (lf 6241820749) (lf 8190993956846249820172) (lf 6241820749) (lf 6241820749)) (node (lf 8121032761) (lf 7674539171474529533974) (lf 8121032761) (lf 8121032761))) (node (node (lf 11208532131) (lf 8855274919476792344620) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 1035951067651424352) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976714764496) (lf 8191210129628363997196) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490079) (lf 7010555466210603302938) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3473755) (lf 828752495416639524) (lf 9597722763)) (node (lf 130303739076749) (lf 98964100202548) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 1022408385213284378) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056431) (lf 8117396132835138928654) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 139647037456430) (lf 972881979022753852) (lf 12013756563)) (node (lf 12819308695) (lf 1080976068271833164) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769417) (lf 124807723647036) (lf 66526963769417) (lf 66526963769417)) (node (lf 811059) (lf 747678906030800916) (lf 811059) (lf 811059))) (node (node (lf 2214764557) (lf 1026943869403299936) (lf 2214764557) (lf 2214764557)) (node (lf 12819243169) (lf 1026943867054456916) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451415) (lf 7010438364923710062604) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203773386943) (lf 7305658333195195957270) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 8855446056262632734764) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1022399588180606988) (lf 1663051) (lf 1663051)) (node (lf 107598678076771388835266596) (lf 5682263785514463297550) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 1044919782925107226) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286739) (lf 3309873) (lf 8191210137324945391642) (lf 286739)) (node (lf 8412526037914533249156) (lf 9371972904725949218860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214667) (lf 1022413881831981068) (lf 5302214667) (lf 5302214667)) (node (lf 128108474179749) (lf 666610814203101198) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3514795) (lf 855774093315112996) (lf 11476787339)) (node (lf 1062944631225090188) (lf 963869284357554228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229187940496) (lf 1130507970409906202) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056395) (lf 936826793187835918) (lf 2056395) (lf 2056395))) (node (node (lf 5704687637) (lf 1144013270325116980) (lf 972885277557686332) (lf 5704687637)) (node (lf 12819259543) (lf 963882478497087564) (lf 12819259543) (lf 12819259543)) (node (lf 103972048137830297449857048) (lf 138003473989692) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007267) (lf 7674638249566820237332) (lf 2007267) (lf 2007267))) (node (node (lf 6241624097) (lf 1144037459580928096) (lf 6241624097) (lf 6241624097)) (node (lf 104465954111648) (lf 1035953265466703956) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364418639) (lf 5903651734897633214476) (lf 69825364418639) (lf 69825364418639)) (node (lf 9408965512754617893054) (lf 8191147084731138834454) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3195205) (lf 8560027928508030550048) (lf 1597603)) (node (lf 3825541159) (lf 102262634922030) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 1022408384407977998) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143297191) (lf 7231799294908138962958) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 3506539) (lf 828759092486406192) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 9372026952319524274228) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 137999447195680) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177901) (lf 8191237152325639897102) (lf 16175177901) (lf 16175177901))) (node (node (lf 963853893275631750) (lf 1080976069815566412) (lf 8117450202418946539582) (lf 963853893275631750)) (node (lf 1405189058262794264) (lf 9372026965513663807564) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12765570287405265141786) (lf 1022435875957178438) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121131109) (lf 999880487445430292) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375612439) (lf 126451891093509) (lf 6375612439) (lf 6375612439)) (node (lf 125907840311491) (lf 9371954913417183887446) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 7969714092754625363980) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 8117450180428713984022) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3359055) (lf 999887084515196960) (lf 1237127)) (node (lf 15637815465) (lf 1080981565829988398) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 1022408384810631188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108608659625) (lf 7969687072256372719630) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3441021) (lf 8117504237917893689392) (lf 5435957263)) (node (lf 1466515) (lf 8855401027962940342330) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 1022435873675477028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654084813030) (lf 8191029990041315360788) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 10805780629) (lf 123151745449989) (lf 8191345268403510935620) (lf 10805780629)) (node (lf 105015911211163) (lf 1035947767908483150) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398294605) (lf 5903597691702104670220) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523800663) (lf 8560226080294565445652) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613844475918) (lf 139646433427463) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 963880284776317062) (lf 8855473103149164445786) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 106389051217826615441096736) (lf 7674674273965792755724) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3211543) (lf 7674566195271317061658) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384581) (lf 3473751) (lf 8560226086891635212320) (lf 1384581)) (node (lf 33538393350181) (lf 139646433427502) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412361) (lf 1022424877619511318) (lf 53331750412361) (lf 53331750412361)) (node (lf 909355) (lf 738668408241160206) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 94566926450732) (lf 7969885253729721565240) (lf 14027202705)) (node (lf 134702322458773) (lf 1080966173204283450) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1022435874480783408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919390896) (lf 7305631310497920057364) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 119859250946186) (lf 1080981567239487574) (lf 119859250946186) (lf 119859250946186)) (node (lf 1564735) (lf 981902372551442516) (lf 1564735) (lf 1564735)) (node (lf 15034196186) (lf 666609714691473420) (lf 15034196186) (lf 15034196186)) (node (lf 2056379) (lf 6789122477532624715798) (lf 2056379) (lf 2056379))) (node (node (lf 8338730055520019054755) (lf 1080958476085739564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 1035953266674679908) (lf 13490512069) (lf 13490512069)) (node (lf 1013430876934635680) (lf 8560181039900245147660) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162407) (lf 828746997858500634) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 8191246166121964421146) (lf 1204357)) (node (lf 56628003282983) (lf 9372026947921477763116) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504387) (lf 1022425976460066828) (lf 14698504387) (lf 14698504387)) (node (lf 9003056068993060733092) (lf 7674512145478718750734) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 8117423166527531106340) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 9371927873127721943092) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855446076609772716176) (lf 1022435873004388378) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1941613) (lf 1044913185855340558) (lf 1941613) (lf 1941613))) (node (node (lf 83572884127876) (lf 102262634921989) (lf 999907975236206652) (lf 83572884127876)) (node (lf 16577257623) (lf 8855419052257054507084) (lf 16577257623) (lf 16577257623)) (node (lf 1008925627905540248) (lf 1022431477373730878) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023651) (lf 828743699323617300) (lf 2023651) (lf 2023651))) (node (node (lf 6241624077) (lf 1035953267681312868) (lf 6241624077) (lf 6241624077)) (node (lf 13624713411) (lf 1080990361923141716) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 7010456379322219577356) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523817073) (lf 8191183113528157863958) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 303109) (lf 3342661) (lf 8117360113933724549152) (lf 303109)) (node (lf 7046766629) (lf 1144026463994478638) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 1022424877082640398) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 8117243010447808053262) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 3359091) (lf 891809487940714544) (lf 3154255887)) (node (lf 132503030833297) (lf 9371864826031473524794) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995510293) (lf 1022431475360464928) (lf 51132995510293) (lf 51132995510293)) (node (lf 1957999) (lf 8191291195521168441358) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 1144026464464650316) (lf 8117504245614475083838) (lf 3825410071)) (node (lf 1515689) (lf 131948912214094) (lf 1515689) (lf 1515689)) (node (lf 121510733439131) (lf 1022435876628267088) (lf 121510733439131) (lf 121510733439131)) (node (lf 958549) (lf 8117423157731438084116) (lf 958549) (lf 958549))) (node (node (lf 1812127759) (lf 1144040758115811430) (lf 1812127759) (lf 1812127759)) (node (lf 1026930679425286276) (lf 8855473100950141190230) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332689952801) (lf 738667308729532428) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 8191291199919214952470) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335889) (lf 3490127) (lf 8117423164328507850784) (lf 335889)) (node (lf 3959791659) (lf 1144034160575987758) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 1022421578950361108) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789388457) (lf 6493974567954688507918) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288604689) (lf 3359103) (lf 8560289146082511536176) (lf 3288604689)) (node (lf 33538930286629) (lf 8855419042361449857082) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 1022418281623388198) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129454063665) (lf 7010456383720266088468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942553) (lf 125353386082388) (lf 8191327255104513048646) (lf 14563942553)) (node (lf 1126002723126591642) (lf 1080987063388209230) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241869901) (lf 6789041407241773760524) (lf 6241869901) (lf 6241869901)) (node (lf 2089207) (lf 8560280123490093989908) (lf 2089207) (lf 2089207))) (node (node (lf 270353) (lf 1144008871808188460) (lf 270353) (lf 270353)) (node (lf 1035945575395639430) (lf 9372026973210245202010) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025179345) (lf 855760899175579660) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 8560009910810986151962) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646737) (lf 3227993) (lf 8191345248612301635616) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 8264979113515059462196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553310987325458780586000) (lf 1022438071759241238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13355938164704931299370) (lf 8117315068041846112270) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10134659219) (lf 9060335662) (lf 8117540271112959230008) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1080976068271784012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1022424879901212728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958563) (lf 8191075026037589147668) (lf 958563) (lf 958563))) (node (node (lf 6241394715) (lf 1144031962157006934) (lf 6241394715) (lf 6241394715)) (node (lf 8523341871) (lf 1080981565829988436) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (node (lf 761917) (lf 7674566193072293806102) (lf 761917) (lf 761917))) (node (node (lf 55528894341157) (lf 1080958476085788716) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 1144039658134372452) (lf 14027399365) (lf 14027399365)) (node (lf 1892579) (lf 8560226075896518934540) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 8191183115727181119514) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 8560226083593100328986) (lf 1204359)) (node (lf 10847144907794660253702) (lf 98964099989550) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388872717) (lf 1022439170599796748) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798918) (lf 8559955861018387841038) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5167521805) (lf 3424615) (lf 8117360117232259432486) (lf 5167521805)) (node (lf 91277957943850287122169870) (lf 8486529193584326639668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933395) (lf 1022439171539320858) (lf 5704933395) (lf 5704933395)) (node (lf 893029) (lf 7969849201842958352398) (lf 893029) (lf 893029))) (node (node (lf 1237015) (lf 1144016568994218042) (lf 1044949469739221052) (lf 1237015)) (node (lf 1107986675349635222) (lf 8486529206778466173004) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123159866572952) (lf 1044959920871243838) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056403) (lf 7969822183543728963604) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998019837231116) (lf 125352379449349) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8338874188302428700867) (lf 1144046255204073556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269373654) (lf 8559982881516640485388) (lf 123160269373654) (lf 123160269373654)) (node (lf 925793) (lf 972859988790181910) (lf 925793) (lf 925793)))) (node (node (node (lf 1351813) (lf 3260743) (lf 7969822190140798730272) (lf 1351813)) (node (lf 11342766245) (lf 117653516222510) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 1022438071222370318) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 6125012664882062114830) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79174434898054) (lf 3506547) (lf 999895880608219184) (lf 79174434898054)) (node (lf 1466419) (lf 102262635085882) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 1022439171941974048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449927759) (lf 8560280120191559106574) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893717) (lf 123154362794062) (lf 8560280146579838173246) (lf 5972893717)) (node (lf 1531963) (lf 1008923970718318670) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1022438076188426328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7852433461) (lf 8191237155624174780436) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375563279) (lf 131950321795184) (lf 6375563279) (lf 6375563279)) (node (lf 56630687899719) (lf 9372026971011221946454) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332555800609) (lf 7010510422517748121612) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 8560289131788860375062) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598057) (lf 3342673) (lf 7969876233336327274528) (lf 598057)) (node (lf 12550774955) (lf 1080989262411497518) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465414) (lf 1022435872601735188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1049465172316979368) (lf 7231844330904412749838) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715087) (lf 3506559) (lf 972878680487854136) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 1008908579166224442) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 1022435873809694758) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 8117261028144852451348) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 745499) (lf 8926462036) (lf 8117540284307098763344) (lf 745499)) (node (lf 4094124085) (lf 1080989262411497550) (lf 4094124085) (lf 4094124085)) (node (lf 6510321741) (lf 7674485122781442850828) (lf 6510321741) (lf 6510321741)) (node (lf 8121147497) (lf 693636810013884438) (lf 8121147497) (lf 8121147497))) (node (node (lf 123156108083344) (lf 810742498980167724) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286983) (lf 1026943868396666976) (lf 5973286983) (lf 5973286983)) (node (lf 123709890961569) (lf 999876089398919180) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408159) (lf 7010510430214329516058) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7379454317793767374980) (lf 3359067) (lf 792723698397610020) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 8265060178308352278580) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 1022405086678351898) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941707) (lf 8191147080333092323342) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 8926461998) (lf 882809985133166652) (lf 10403111059)) (node (lf 12416606375) (lf 1008918473160163404) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769431) (lf 1022438074040942648) (lf 66526963769431) (lf 66526963769431)) (node (lf 974931) (lf 7010501419716539875348) (lf 974931) (lf 974931))) (node (node (lf 4093861901) (lf 119854821228551) (lf 4093861901) (lf 4093861901)) (node (lf 17114325179) (lf 1080983764853276756) (lf 17114325179) (lf 17114325179)) (node (lf 6510338127) (lf 5682272791614206427148) (lf 6510338127) (lf 6510338127)) (node (lf 14093884494345342271550) (lf 8560009908611962896406) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 125905424130211) (lf 8855419034664868462636) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638077641) (lf 1144046255204139120) (lf 15638077641) (lf 15638077641)) (node (lf 57731139018789) (lf 8191345237617185357836) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 972862187813437466) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 8191345245313766752282) (lf 1335435)) (node (lf 1035920284480454790) (lf 963872580610506798) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947084) (lf 1022401787338113038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 6493929531958414721038) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835723) (lf 3359083) (lf 999890383050080294) (lf 112711552835723)) (node (lf 62125695688749) (lf 8855473082258443518004) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1022408385615937568) (lf 14430134419) (lf 14430134419)) (node (lf 892973) (lf 7305793436785970806798) (lf 892973) (lf 892973))) (node (node (lf 10268893331) (lf 1026932871938015239) (lf 999920069864292412) (lf 10268893331)) (node (lf 66524279119913) (lf 8855473095452583051340) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765570287955625001034) (lf 1022438074846249028) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1728691) (lf 882786895388966932) (lf 1728691) (lf 1728691))) (node (node (lf 4228128795) (lf 1144039658738401380) (lf 4228128795) (lf 4228128795)) (node (lf 97926090784102505085681668) (lf 981902374564741206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139652943790294) (lf 7010483400919983849484) (lf 139652943790294) (lf 139652943790294)) (node (lf 3416479) (lf 7969849206241004863510) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3391821) (lf 891800691847692320) (lf 188423)) (node (lf 11879653541) (lf 8053751854) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 1022399588717477908) (lf 130306960629901) (lf 130306960629901)) (node (lf 108807751488355205487591464) (lf 7010456380421731205134) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1187857) (lf 3219847) (lf 8117423173124600873008) (lf 1187857)) (node (lf 12148170915) (lf 1080966172667183162) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 1022413883442593828) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449731119) (lf 6789077440436839301140) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893333) (lf 8926462030) (lf 8117504248913009967172) (lf 10268893333)) (node (lf 11584834534455804051482) (lf 117655797940302) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956382669815962) (lf 1130525567025397852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523817079) (lf 8560181044298291658772) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375858199) (lf 1144046255204073479) (lf 6375858199) (lf 6375858199)) (node (lf 98531217785703672605851654) (lf 9371954915616207143002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 7969786150348663422988) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 720660606801412122) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384583) (lf 3490133) (lf 8191246169420499304480) (lf 1384583)) (node (lf 837764100167843978) (lf 126451891093550) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644899552838074382) (lf 1022401787874983958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893027) (lf 8117288046444081840142) (lf 893027) (lf 893027))) (node (node (lf 11879456909) (lf 918828887084204039) (lf 8117423177522647384120) (lf 11879456909)) (node (lf 99517816152213) (lf 9371972912422530613306) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 124806381404208) (lf 122609976631447) (lf 122609976631447)) (node (lf 132506789224625) (lf 6789122476433113088020) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 120409073868939) (lf 981902375571374166) (lf 8560289163674697580624) (lf 120409073868939)) (node (lf 4094074925) (lf 1144040757645852750) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 5682263784414951669772) (lf 6241820749) (lf 6241820749)) (node (lf 8120901689) (lf 7969687076654419230742) (lf 8120901689) (lf 8120901689))) (node (node (lf 11476967587) (lf 837764096744439852) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 9371981940512506298464) (lf 7047028805) (lf 7047028805)) (node (lf 8302034753247350751392) (lf 7969876222341210996748) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522847) (lf 7674638252865355120666) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10403029131) (lf 3490139) (lf 7010591500505180471332) (lf 10403029131)) (node (lf 792728653582860428) (lf 1008905279020630068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 1022413882771505178) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958091) (lf 8191183109130111352846) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 1080962875541815348) (lf 990896377800671292) (lf 14161240211)) (node (lf 16577454265) (lf 112158239785036) (lf 16577454265) (lf 16577454265)) (node (lf 103971162662587912732344344) (lf 124807857881148) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 679987) (lf 7010510426915794632724) (lf 679987) (lf 679987))) (node (node (lf 4093911061) (lf 1035951068658057312) (lf 4093911061) (lf 4093911061)) (node (lf 12416589985) (lf 1035951066443415636) (lf 12416589985) (lf 12416589985)) (node (lf 6376087639) (lf 7231799293808627335180) (lf 6376087639) (lf 6376087639)) (node (lf 1148555360443678942) (lf 8191102048734865047574) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413531813) (lf 1008900882584829996) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302231115) (lf 1022401787203895308) (lf 5302231115) (lf 5302231115)) (node (lf 130307766132933) (lf 5903624714399380570126) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522863) (lf 7305766421785276301338) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 548899) (lf 3424565) (lf 8560145018799807512602) (lf 548899)) (node (lf 8412526040113556504708) (lf 1035922480349102124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980291) (lf 1022418279878557708) (lf 13758980291) (lf 13758980291)) (node (lf 9003074085041039229124) (lf 7010429358823966933006) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3539297) (lf 936838887815741476) (lf 13624270987)) (node (lf 1062946280693858444) (lf 9371909858729212428340) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080978823225868432) (lf 1022424877887946778) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056363) (lf 972855590743670798) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 1144013269854748679) (lf 990899676335603772) (lf 83418980840614172431630340)) (node (lf 12819161239) (lf 9371909871923351961676) (lf 12819161239) (lf 12819161239)) (node (lf 123709622509769) (lf 124809468690492) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007251) (lf 7969786154746709934100) (lf 2007251) (lf 2007251))) (node (node (lf 4093812749) (lf 1144037459110920199) (lf 4093812749) (lf 4093812749)) (node (lf 12349472928) (lf 1080989262411497556) (lf 12349472928) (lf 12349472928)) (node (lf 6376054863) (lf 6493947545257412608012) (lf 6376054863) (lf 6376054863)) (node (lf 1040505) (lf 8560081966206000955414) (lf 1040505) (lf 1040505)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 747685503100567584) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1144016568389681198) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849541) (lf 1022413881966198798) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870068535266394310) (lf 7305586271203111387150) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891447050372) (lf 3539307) (lf 8117396151526836600880) (lf 918828891447050372)) (node (lf 132503030833321) (lf 1144013269855305780) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133264076869) (lf 1130507970812559392) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906676941) (lf 8117459183229922230286) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 112158239719429) (lf 7969885257028256448574) (lf 1253401)) (node (lf 11511308765289616048152) (lf 1144026463994839116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 1022438074980466758) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121131093) (lf 1044916484390223892) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228128783) (lf 126452763656294) (lf 4228128783) (lf 4228128783)) (node (lf 125907840344261) (lf 8486529212276024311894) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338137) (lf 8117288045344570212364) (lf 6510338137) (lf 6510338137)) (node (lf 3383707) (lf 8191237156723686408214) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3408207) (lf 1044923081459990560) (lf 1368199)) (node (lf 15637881001) (lf 117655797940270) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1022413882368851988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 8117261024846317568014) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731789) (lf 3473789) (lf 8191291214212866113584) (lf 2214731789)) (node (lf 12550824099) (lf 963872582892437562) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 1022438072698765348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1974385) (lf 5903651739295679725588) (lf 1974385) (lf 1974385))) (node (node (lf 12416393365) (lf 123154228576340) (lf 8560280149878373056580) (lf 12416393365)) (node (lf 1126004372998078634) (lf 1080983764853276750) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869909) (lf 6051171644292049518604) (lf 6241869909) (lf 6241869909)) (node (lf 7986798679) (lf 8117540251321749930004) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551960982613441822734) (lf 139647037456504) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1035937878814244998) (lf 1035947769116541018) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025212121) (lf 7969822179145682452492) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 7969714100451206758426) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3490135) (lf 8117540257918819696672) (lf 1646725)) (node (lf 26941055082509) (lf 837768491972378676) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 1022425977131155478) (lf 62127843434569) (lf 62127843434569)) (node (lf 811083) (lf 7674584203072756809742) (lf 811083) (lf 811083))) (node (node (lf 7674638256168252850316) (lf 94566053412871) (lf 8117459206319666413624) (lf 7674638256168252850316)) (node (lf 828761849185206420) (lf 9372026955618059157562) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 1022438073504071728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367650955440) (lf 7674566191972782178324) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214813717) (lf 1080981567373705302) (lf 2214813717) (lf 2214813717)) (node (lf 4228341807) (lf 1008923970718318676) (lf 4228341807) (lf 4228341807)) (node (lf 123160135155916) (lf 7010429357724455305228) (lf 123160135155916) (lf 123160135155916)) (node (lf 958557) (lf 720658407778156566) (lf 958557) (lf 958557))) (node (node (lf 1351717) (lf 94566053691436) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 9371981942711529554020) (lf 14027399367) (lf 14027399367)) (node (lf 827491) (lf 7969930265536739541004) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 7231952423892539605018) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 7969930273233320935450) (lf 1335429)) (node (lf 56628003266595) (lf 1144008871808794668) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698504331) (lf 1022431474018287628) (lf 14698504331) (lf 14698504331)) (node (lf 9003074083391570215076) (lf 7969660050658608447502) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3506533) (lf 8560181053094384680996) (lf 1155085)) (node (lf 34637770711055) (lf 8855446060660679245876) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 1130522264061280282) (lf 5839167571) (lf 5839167571)) (node (lf 7584194661) (lf 7231979438893234110478) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 102262634921991) (lf 972891874627551292) (lf 810731505810817156)) (node (lf 855785096216887446) (lf 981896877006602316) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123159866687640) (lf 1022435875420307518) (lf 123159866687640) (lf 123159866687640)) (node (lf 2023635) (lf 7010591491709087449108) (lf 2023635) (lf 2023635))) (node (node (lf 10478164982626674442252) (lf 1080989263820882020) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 14161584323) (lf 126451891093588) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 7969687071156861091852) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523817057) (lf 855766396733718550) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 565253) (lf 3162439) (lf 8560081971703559094304) (lf 565253)) (node (lf 3825606697) (lf 131948912164910) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323589) (lf 1022425976594284558) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454243941) (lf 8191029986742780477454) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5301739535) (lf 3391859) (lf 936845484885508144) (lf 5301739535)) (node (lf 16174686377) (lf 963872580610670650) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632900) (lf 1022435873407041568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211023) (lf 8117540248023215046670) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893719) (lf 1144026464598868044) (lf 8117540274411494113342) (lf 5972893719)) (node (lf 1515673) (lf 8053751886) (lf 1515673) (lf 1515673)) (node (lf 121510733373595) (lf 1022438075651555408) (lf 121510733373595) (lf 121510733373595)) (node (lf 958517) (lf 8191210134026410508308) (lf 958517) (lf 958517))) (node (node (lf 4228079639) (lf 1144040757645852679) (lf 4228079639) (lf 4228079639)) (node (lf 1026932878448541828) (lf 1035945570093285462) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338081) (lf 7010501415318493364236) (lf 6510338081) (lf 6510338081)) (node (lf 3260681) (lf 8560226081394077073430) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598033) (lf 3178833) (lf 8191210140623480274976) (lf 598033)) (node (lf 3959808043) (lf 1080987063388209198) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1022424877485293588) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110461640) (lf 6789122473134578204686) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5436088337) (lf 3383707) (lf 855785088431390776) (lf 5436088337)) (node (lf 33538930286613) (lf 981886981401952314) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 124805710315558) (lf 119311441748119) (lf 119311441748119)) (node (lf 7583965233) (lf 7231817312605183361044) (lf 7583965233) (lf 7583965233))) (node (node (lf 14564139161) (lf 126452897726548) (lf 8560262136579375169606) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 123153356161102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761947) (lf 639588116927201292) (lf 761947) (lf 761947)) (node (lf 16577781975) (lf 5903651740395191353366) (lf 16577781975) (lf 16577781975))) (node (node (lf 794657) (lf 6862999537914772619308) (lf 794657) (lf 794657)) (node (lf 1646665) (lf 1144034160576233562) (lf 1646665) (lf 1646665)) (node (lf 123710025179297) (lf 936825693676208140) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391773) (lf 738675005310926874) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384601) (lf 3277145) (lf 8560280130087163756576) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 8855274923874838855732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901283135817486237712) (lf 1022439171270885398) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958125) (lf 792711603769704462) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 117656804573230) (lf 8191327247407931654200) (lf 10403094675)) (node (lf 1098977826827436180) (lf 112158239735884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 1022425979412856888) (lf 1777753) (lf 1777753)) (node (lf 958547) (lf 8560009907512451268628) (lf 958547) (lf 958547))) (node (node (lf 1812111373) (lf 1080983766262743130) (lf 1812111373) (lf 1812111373)) (node (lf 1564859) (lf 117655797940308) (lf 1564859) (lf 1564859)) (node (lf 53332690034767) (lf 8117234002149041668108) (lf 53332690034767) (lf 53332690034767)) (node (lf 1711431637323710524) (lf 7969714098252183502870) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 88253503491431971867082756) (lf 94566053740588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 1080990362460094566) (lf 14564270277) (lf 14564270277)) (node (lf 1859779) (lf 8117540246923703418892) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 8560117997202043240474) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 8117540254620284813338) (lf 1335431)) (node (lf 11342766243) (lf 1144013269854748718) (lf 11342766243) (lf 11342766243)) (node (lf 51132727140365) (lf 1044959917515800588) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798886) (lf 5682272792713718054926) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5167751181) (lf 3457383) (lf 855775192826740774) (lf 5167751181)) (node (lf 91277957943850287122137102) (lf 8855464075059188760628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (node (lf 7315693645) (lf 8117423154432903200782) (lf 7315693645) (lf 7315693645))) (node (node (lf 5838675991) (lf 112159246368844) (lf 990910671452045372) (lf 5838675991)) (node (lf 1107989974287171734) (lf 8855464088253328293964) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1794139) (lf 1022425980218163268) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 8117396136133673811988) (lf 2056371) (lf 2056371))) (node (node (lf 10478164998020239884300) (lf 125353252028516) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1613893) (lf 139646433427540) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479638) (lf 6493974566855176880140) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1729451534196801632) (lf 990874387568099350) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 1613957) (lf 3293511) (lf 8191183119025716002848) (lf 1613957)) (node (lf 11879653543) (lf 119852807913518) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629957) (lf 1130524462279262222) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642341) (lf 6493947546356924235790) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 79174434898054) (lf 3252619) (lf 1044931877553012784) (lf 79174434898054)) (node (lf 3959857203) (lf 1144016568389845050) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400518164) (lf 1130525562998865952) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449927727) (lf 8560289127390813863950) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 131950321729614) (lf 7674737355146901635140) (lf 3825475609)) (node (lf 34638710399003) (lf 1026938369496236110) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675162) (lf 1022439175700070488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 7969885233938512265236) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375858203) (lf 131950456012912) (lf 6375858203) (lf 6375858203)) (node (lf 47834057990211) (lf 1144031961552978006) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510321745) (lf 792710504258076684) (lf 6510321745) (lf 6510321745)) (node (lf 3244301) (lf 6051252716781923729434) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 8117450185926272122912) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 125352379449390) (lf 11611234443) (lf 11611234443)) (node (lf 100949364581849158054887438) (lf 1022438071625023508) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1080992019110232232) (lf 7305631307199385174030) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11879456911) (lf 3539327) (lf 990893079265771576) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 9371954898024021098554) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 1022438072832983078) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 8191048004439824875540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6107389979) (lf 9060679764) (lf 8191327260602071187536) (lf 6107389979)) (node (lf 4094124077) (lf 125352379449422) (lf 4094124077) (lf 4094124077)) (node (lf 6510321741) (lf 7969633027961332547596) (lf 6510321741) (lf 6510321741)) (node (lf 8121131065) (lf 7010456384819777716246) (lf 8121131065) (lf 8121131065))) (node (node (lf 2617548835) (lf 9371756731943835041836) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 9371972933313251541088) (lf 7047028807) (lf 7047028807)) (node (lf 123709890896033) (lf 1044912086343712780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440927) (lf 8191102050933888303130) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 7010555471708161441828) (lf 1006739467)) (node (lf 97318390243469) (lf 918833288083767348) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579145) (lf 1130491477735243802) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941675) (lf 828740400788733966) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 9060679726) (lf 891817184522125372) (lf 12013723795)) (node (lf 12416606359) (lf 1026932871938080844) (lf 12416606359) (lf 12416606359)) (node (lf 53332287332425) (lf 1044959920468590648) (lf 53332287332425) (lf 53332287332425)) (node (lf 974899) (lf 7674584206371291693076) (lf 974899) (lf 974899))) (node (node (lf 6241345549) (lf 119855828107354) (lf 6241345549) (lf 6241345549)) (node (lf 12819308721) (lf 119854821228628) (lf 12819308721) (lf 12819308721)) (node (lf 8523620447) (lf 5903633720499123699724) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388927) (lf 8191093041535610290198) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99517413499043) (lf 981879284820557868) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638143177) (lf 1022395190134030348) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076773038304280644) (lf 8560280119092047478796) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 990876586591354906) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 8560280126788628873242) (lf 1597579)) (node (lf 1384489) (lf 981886979388424238) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 1130488178395004942) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805324288199) (lf 6789077437138304417806) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552868493) (lf 3391851) (lf 1044926379994873894) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 1035926878395613236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1022413883174158368) (lf 14698569923) (lf 14698569923)) (node (lf 7315497005) (lf 7674728318260832927758) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879251) (lf 1035940073541779532) (lf 1044956066809086012) (lf 118207768879251)) (node (lf 66524279119897) (lf 1035940072535146572) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765570287955625000986) (lf 1022439174357893188) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9224480056518695862450) (lf 936830091722719252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375612443) (lf 1080990361923141637) (lf 6375612443) (lf 6375612443)) (node (lf 97926681079912863791333380) (lf 9371927891819419615318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 7231844329804901122060) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 8117423158830949711894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 3440973) (lf 936836688792485920) (lf 319495)) (node (lf 12416524453) (lf 139646433132590) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 1022401787740766228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205353373736) (lf 7231817309306648477710) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140973581) (lf 3375485) (lf 7969876242132420296752) (lf 1140973581)) (node (lf 12148170899) (lf 102262635135034) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1022418281489170468) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194343) (lf 675621311992741908) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 9060679758) (lf 8191291225207982391364) (lf 10805780631)) (node (lf 11584834534455803985946) (lf 1144031961552699470) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1810525) (lf 1044959922884509788) (lf 1810525) (lf 1810525)) (node (lf 8121147495) (lf 7969930269934786052116) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858191) (lf 1144046255808168048) (lf 6375858191) (lf 6375858191)) (node (lf 98531217821732469624815622) (lf 8855464095949909688410) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332287299617) (lf 8560081960708442816524) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 7010483408616565243930) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646727) (lf 3359063) (lf 7969930276531855818784) (lf 1646727)) (node (lf 1417261) (lf 1144040757645852718) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1022405086409916438) (lf 1712209) (lf 1712209)) (node (lf 893003) (lf 8191075022739054264334) (lf 893003) (lf 893003))) (node (node (lf 14026940557) (lf 1026915279751708679) (lf 7674728341350577111096) (lf 14026940557)) (node (lf 101716973625493) (lf 8855473085556978401338) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 138000520937520) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587536) (lf 720657308266528788) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 102264984453258) (lf 1008923973335646294) (lf 8191345279398627213400) (lf 102264984453258)) (node (lf 4094074925) (lf 131949449314382) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 5903624713299868942348) (lf 761941) (lf 761941)) (node (lf 66527500640313) (lf 8117261029244364079126) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 9371783753541599313964) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 1080987063925211232) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976714764448) (lf 8191237151226128269324) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195173) (lf 8117360110635189665818) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3539291) (lf 7674674287159932289060) (lf 11476770955)) (node (lf 1062946280693907620) (lf 1080962874132299828) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353737) (lf 1130504671874973722) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958059) (lf 855761998687207438) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 98964099989509) (lf 999903577189630012) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 1144026463994544204) (lf 12416508055) (lf 12416508055)) (node (lf 103972048137830297584173080) (lf 124808529051708) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 13651122103079349665842) (lf 7969741118750436147220) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6241394709) (lf 1080987064797626464) (lf 6241394709) (lf 6241394709)) (node (lf 12752191664) (lf 1080987063388209236) (lf 12752191664) (lf 12752191664)) (node (lf 69825364451407) (lf 7674521151578461880332) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678910) (lf 792716001816215574) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125906229502117) (lf 9371954890327439704108) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107537483) (lf 1022405085738827788) (lf 6107537483) (lf 6107537483)) (node (lf 130307766132901) (lf 6124985643284297842702) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211569) (lf 7674701303260138422298) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 8117450182627737239578) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 9371981911925203976236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698520779) (lf 124803965485068) (lf 14698520779) (lf 14698520779)) (node (lf 9003074085041039229092) (lf 7231790287708884205582) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3375461) (lf 972867685371576356) (lf 11476885643)) (node (lf 34637904994343) (lf 8855419039062914973748) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080987069898653840) (lf 1022425977399590938) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1663147) (lf 990869989521588238) (lf 1663147) (lf 1663147))) (node (node (lf 99516071190675) (lf 981886982408585274) (lf 972886377069330492) (lf 99516071190675)) (node (lf 16577454247) (lf 8265123241897275113548) (lf 16577454247) (lf 16577454247)) (node (lf 123709622509721) (lf 127558583386172) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007219) (lf 8117360107336654782484) (lf 2007219) (lf 2007219))) (node (node (lf 6241296397) (lf 1144037459715145824) (lf 6241296397) (lf 6241296397)) (node (lf 4765294659) (lf 125352379449428) (lf 4765294659) (lf 4765294659)) (node (lf 8523604055) (lf 6789095450437302304780) (lf 8523604055) (lf 8523604055)) (node (lf 1040497) (lf 828744798835245078) (lf 1040497) (lf 1040497)))) (node (node (node (lf 106501) (lf 3260741) (lf 792721499374354464) (lf 106501)) (node (lf 3288670245) (lf 1080976068271767598) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 124804099702798) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394278) (lf 7674521152677973508110) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891648401540) (lf 3285391) (lf 855780690384879664) (lf 918828891648401540)) (node (lf 11879686289) (lf 8855355991966666555450) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076821) (lf 1022424878290599968) (lf 51133264076821) (lf 51133264076821)) (node (lf 15906676909) (lf 8191246159524894654478) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 112159112495180) (lf 8117459209618201296958) (lf 1677910037)) (node (lf 1515701) (lf 119852807913550) (lf 1515701) (lf 1515701)) (node (lf 122610379350219) (lf 1022439174492110918) (lf 122610379350219) (lf 122610379350219)) (node (lf 8121131061) (lf 7231979442191768993812) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612431) (lf 126452897874022) (lf 6375612431) (lf 6375612431)) (node (lf 918844288368394372) (lf 8855464093750886432854) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018337) (lf 8191075021639542636556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 8191246163922941165590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3440975) (lf 7674701306558673305632) (lf 1630343)) (node (lf 1400875) (lf 1080983764853276718) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1022418280415428628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404841) (lf 8191048001141289992206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 3506557) (lf 8117540266714912718896) (lf 3288473613)) (node (lf 12550824083) (lf 9371909862027747311674) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 1044959919126413348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584161873) (lf 6789095454835348815892) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877013) (lf 123151745449991) (lf 8117504250012521594950) (lf 14563877013)) (node (lf 1126004372998078618) (lf 119854821228622) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869909) (lf 6124958620587021942796) (lf 6241869909) (lf 6241869909)) (node (lf 17114783975) (lf 8191327227616722354196) (lf 17114783975) (lf 17114783975))) (node (node (lf 1318945) (lf 810742494416715820) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 9371981937213971415130) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212113) (lf 8117396131735627300876) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 8117288053041151606810) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3178841) (lf 8191327234213792120864) (lf 1253521)) (node (lf 33538393350157) (lf 7896044232040197341236) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412305) (lf 1022431474689376278) (lf 53331750412305) (lf 53331750412305)) (node (lf 811051) (lf 8560027918612425900046) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 1144008872278605868) (lf 8191246182614638837816) (lf 1204243)) (node (lf 1098979476296319140) (lf 1144016568390189114) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 1044959919931719728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085497268139327664) (lf 7969714097152671875092) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214813709) (lf 117655797940229) (lf 2214813709) (lf 2214813709)) (node (lf 69823216705583) (lf 1026938369496236116) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832845004) (lf 7231790286609372577804) (lf 14832845004) (lf 14832845004)) (node (lf 893021) (lf 7010483406417541988374) (lf 893021) (lf 893021))) (node (node (lf 55528894275619) (lf 1144008871808450604) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270279) (lf 1080989262948466788) (lf 14564270279) (lf 14564270279)) (node (lf 843875) (lf 8117504218126684389388) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 7969822186842263846938) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 8117504225823265783834) (lf 1597573)) (node (lf 10846892702916925472774) (lf 837768490630152238) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 8117234003248553295886) (lf 1892455) (lf 1892455))) (node (node (lf 5167489035) (lf 3539301) (lf 8117540260117842952228) (lf 5167489035)) (node (lf 91277957943850287122169894) (lf 1008905280631341108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107603027) (lf 1022438072027676698) (lf 6107603027) (lf 6107603027)) (node (lf 925805) (lf 7305766415188206534670) (lf 925805) (lf 925805))) (node (node (lf 98966046916740) (lf 102263642062906) (lf 990906273405468732) (lf 98966046916740)) (node (lf 1107989974287270054) (lf 9371927886321861476428) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311374549144) (lf 1130524465500487742) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023603) (lf 7231952420594004721684) (lf 2023603) (lf 2023603))) (node (node (lf 10478164998020239933460) (lf 1080989262411497479) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 13624729795) (lf 1144040757645852756) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 8117261023746805940236) (lf 140202833862871) (lf 140202833862871)) (node (lf 991345) (lf 891795194289553430) (lf 991345) (lf 991345)))) (node (node (node (lf 1155205) (lf 3211591) (lf 828750296393383968) (lf 1155205)) (node (lf 7046832169) (lf 8053702702) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 1022431474152505358) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755045) (lf 8559964868217642598414) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5301985295) (lf 3424627) (lf 972874282441343024) (lf 5301985295)) (node (lf 16174686353) (lf 1008908577555464250) (lf 16174686353) (lf 16174686353)) (node (lf 102762089264516544363790356) (lf 1022438072430329888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210991) (lf 8191327224318187470862) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797333) (lf 117656804573262) (lf 8191327250706466537534) (lf 2214797333)) (node (lf 12416622761) (lf 139646433132622) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1022439175163199568) (lf 122610245066907) (lf 122610245066907)) (node (lf 7852564565) (lf 7674728321559367811092) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375563287) (lf 1144040758250029158) (lf 6375563287) (lf 6375563287)) (node (lf 1026932878649892996) (lf 9371981935014948159574) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555800657) (lf 7231862344203410636812) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 8191327228716233981974) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335897) (lf 3211601) (lf 8560145022098342395936) (lf 335897)) (node (lf 3154468875) (lf 123153356161070) (lf 3154468875) (lf 3154468875)) (node (lf 52232238784527) (lf 1022425976996937748) (lf 52232238784527) (lf 52232238784527)) (node (lf 1080992019110461608) (lf 720654009731645454) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5436219409) (lf 3408255) (lf 882806686598266936) (lf 5436219409)) (node (lf 31339638464533) (lf 9371927876426256826426) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1022424878693253158) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074449) (lf 7674539170375017906196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 131950455947348) (lf 8191345269503022563398) (lf 1269787)) (node (lf 33539064504365) (lf 1144037459110920270) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321749) (lf 7010402336126691033100) (lf 6510321749) (lf 6510321749)) (node (lf 2023655) (lf 6493947550754970746902) (lf 2023655) (lf 2023655))) (node (node (lf 15100813465) (lf 8264952087519248678956) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 8486529217773582450784) (lf 4899528773) (lf 4899528773)) (node (lf 123710025113761) (lf 972854491232043020) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490077) (lf 6494001596149522546714) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3293529) (lf 8560289137286418513952) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 837768494790950964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 1130525562327777302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941731) (lf 7010555459613533536270) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 131950321729582) (lf 8560280143281303289912) (lf 12013707411)) (node (lf 1098979476296204436) (lf 963882476215369804) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 1022431476971077688) (lf 53332287348821) (lf 53332287348821)) (node (lf 958515) (lf 6493992585651732906004) (lf 958515) (lf 958515))) (node (node (lf 4093861909) (lf 119854821228549) (lf 4093861909) (lf 4093861909)) (node (lf 17114325179) (lf 1144031961552699476) (lf 17114325179) (lf 17114325179)) (node (lf 6510338139) (lf 8191020978444014092300) (lf 6510338139) (lf 6510338139)) (node (lf 2089087) (lf 8117288050842128351254) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 1144008871808499756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 9372026979807314968678) (lf 15638012101) (lf 15638012101)) (node (lf 1859747) (lf 8191327223218675843084) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 855768595756974106) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 8191327230915257237530) (lf 1597575)) (node (lf 15503532199) (lf 102259816349742) (lf 15503532199) (lf 15503532199)) (node (lf 51132458639373) (lf 1022398488803180558) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563297027211302) (lf 5903633721598635327502) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3506535) (lf 936839987327369254) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 1026919679140855860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 1044959918455324698) (lf 14698602707) (lf 14698602707)) (node (lf 7315693613) (lf 8191210130727875624974) (lf 7315693613) (lf 7315693613))) (node (node (lf 5838659603) (lf 112159246417996) (lf 999917870841004092) (lf 5838659603)) (node (lf 1107989973884518550) (lf 1026932873280389196) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52233044189211) (lf 1022431477776384068) (lf 52233044189211) (lf 52233044189211)) (node (lf 1859795) (lf 8560117993903508357140) (lf 1859795) (lf 1859795))) (node (node (lf 2214813719) (lf 125353386246244) (lf 2214813719) (lf 2214813719)) (node (lf 46734412161093) (lf 8265123247394833252438) (lf 46734412161093) (lf 46734412161093)) (node (lf 139653010940122) (lf 6789122472035066576908) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162371) (lf 999881586957058070) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3342663) (lf 855771894291857440) (lf 1105927)) (node (lf 12416524455) (lf 123151745450030) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 1022439170734014478) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 6789095451536813932558) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9664848006) (lf 3449251) (lf 7305766433879904206896) (lf 9664848006)) (node (lf 1482931) (lf 981886979388637242) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1044959918857977888) (lf 1761367) (lf 1761367)) (node (lf 8523735119) (lf 5682272796012252938260) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972959257) (lf 131950455947342) (lf 8191246189211708604484) (lf 5972959257)) (node (lf 34638576115755) (lf 1035945568885194830) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 1044959922616074328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16443539636) (lf 8117459186528457113620) (lf 16443539636) (lf 16443539636))) (node (node (lf 4228046863) (lf 1144046255204073477) (lf 4228046863) (lf 4228046863)) (node (lf 56630687948871) (lf 8855446081551400173658) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332555735073) (lf 7010555458514021908492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162383) (lf 6493974574551758274586) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3424597) (lf 8191237162221244547104) (lf 1187975)) (node (lf 12550758563) (lf 1144039658134208558) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465358) (lf 1022439171136667668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992018976014504) (lf 7674566188674247294990) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14026940559) (lf 3342721) (lf 999900278654730296) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 8855464078357723643962) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 8559982885914686996500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107389979) (lf 139646903238740) (lf 8191345275000580702288) (lf 6107389979)) (node (lf 4094124077) (lf 1080990361923141710) (lf 4094124077) (lf 4094124077)) (node (lf 794717) (lf 8117206980551277395980) (lf 794717) (lf 794717)) (node (lf 8121032793) (lf 7231817313704694988822) (lf 8121032793) (lf 8121032793))) (node (node (lf 3422855203) (lf 8264979109117012951084) (lf 3422855203) (lf 3422855203)) (node (lf 5436416069) (lf 8855473106447699329120) (lf 5436416069) (lf 5436416069)) (node (lf 123709622460577) (lf 8117423153333391573004) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473695) (lf 792718200839471130) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1812062219) (lf 3440987) (lf 8117360116132747804708) (lf 1812062219)) (node (lf 130304007577741) (lf 1080962874132250676) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 1022407285701640218) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958115) (lf 7010591488410552565774) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 139646903238702) (lf 936853181466918972) (lf 14161207443)) (node (lf 12819308711) (lf 1035940071327039564) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769429) (lf 124807320944700) (lf 66526963769429) (lf 66526963769429)) (node (lf 811091) (lf 7969732111551181389844) (lf 811091) (lf 811091))) (node (node (lf 6241624091) (lf 1144034161180262490) (lf 6241624091) (lf 6241624091)) (node (lf 12819308705) (lf 1144034160575987796) (lf 12819308705) (lf 12819308705)) (node (lf 52232909938767) (lf 675616913946230796) (lf 52232909938767) (lf 52232909938767)) (node (lf 140204310257855) (lf 747680005542428694) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125905692565667) (lf 9371927868729675431980) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769540) (lf 1022398488668962828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 107598678076773038304280612) (lf 5534689832924518449166) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 999883785980313626) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 8560289133987883630618) (lf 1335443)) (node (lf 2751782949) (lf 1008908577555300398) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114897932) (lf 1022405085873045518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805324288167) (lf 675618013457858574) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 774698310208405636) (lf 3441003) (lf 7674701309857208188966) (lf 774698310208405636)) (node (lf 11216124826914795094032) (lf 9371981916323250487348) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 1022418281220735008) (lf 14698569875) (lf 14698569875)) (node (lf 16175177957) (lf 7969876223440722624526) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429659287) (lf 1080976069681348684) (lf 1044957166320730172) (lf 14429659287)) (node (lf 1405154423310975000) (lf 9371981929517390020684) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12765570287955624935450) (lf 1044959921273897028) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2007157) (lf 972858889278554132) (lf 2007157) (lf 2007157))) (node (node (lf 2214780943) (lf 1080990363332509798) (lf 2214780943) (lf 2214780943)) (node (lf 97926681115941660810297348) (lf 8855446079352376918102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051153) (lf 7305631306099873546252) (lf 53332690051153) (lf 53332690051153)) (node (lf 3482023) (lf 8191210135125922136086) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 3457357) (lf 972865486348320800) (lf 581639)) (node (lf 15637749925) (lf 981902372551442478) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 1022405086275698708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404901) (lf 7305604285601620901902) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731791) (lf 3391869) (lf 8117450194722365145136) (lf 2214731791)) (node (lf 1532083) (lf 1144016568389894202) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 124805576097828) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114734831) (lf 7010438369321756573716) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 139647037456462) (lf 8117540277710028996676) (lf 12416393367)) (node (lf 11584825526706189451290) (lf 1008926169741606990) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332555817045) (lf 1044959923018727518) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121147479) (lf 8117504222524730900500) (lf 8121147479) (lf 8121147479))) (node (node (lf 10551960966120767406094) (lf 139646433427461) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 98531217821735768226848774) (lf 1026940569861783642) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510288929) (lf 828739301277106188) (lf 6510288929) (lf 6510288929)) (node (lf 3326229) (lf 7231844337501482516506) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187973) (lf 3408215) (lf 8117504229121800667168) (lf 1187973)) (node (lf 33538124898341) (lf 131949449314350) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 1022407285433204758) (lf 53331750412365) (lf 53331750412365)) (node (lf 892971) (lf 8560009904213916385294) (lf 892971) (lf 892971))) (node (node (lf 11879587985) (lf 1080958476085460999) (lf 7969876246530466807864) (lf 11879587985)) (node (lf 134702591025317) (lf 1035930176930496570) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 1022424879364341808) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587504) (lf 7010483405318030360596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 119857170497674) (lf 1026938371845161046) (lf 8560280160873489334360) (lf 119857170497674)) (node (lf 499765) (lf 1144046255204073550) (lf 499765) (lf 499765)) (node (lf 761933) (lf 6051198665889813790732) (lf 761933) (lf 761933)) (node (lf 2089211) (lf 8191048005539336503318) (lf 2089211) (lf 2089211))) (node (node (lf 11476983971) (lf 918828890037256236) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 9372026976508780085344) (lf 7047094345) (lf 7047094345)) (node (lf 1013431976714698912) (lf 7969885229540465754124) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260709) (lf 8191147086930162090010) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624254603) (lf 3318163) (lf 7969822192339821985828) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 98964100251700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353681) (lf 124804905009178) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859787) (lf 882783596854083598) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 98964972961844) (lf 1044939574134423612) (lf 1220629)) (node (lf 16577405095) (lf 8486466156383682871372) (lf 16577405095) (lf 16577405095)) (node (lf 103972048106303450790821912) (lf 124809065988156) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023669) (lf 6789194534027151147028) (lf 2023669) (lf 2023669))) (node (node (lf 4093911053) (lf 1080987064931844192) (lf 4093911053) (lf 4093911053)) (node (lf 12752191648) (lf 123153356161108) (lf 12752191648) (lf 12752191648)) (node (lf 6376087631) (lf 8117243009348296425484) (lf 6376087631) (lf 6376087631)) (node (lf 1148555360443547838) (lf 7010555464011580047382) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6641602578041397330052) (lf 8855464070661142249516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302214723) (lf 1022407284762116108) (lf 5302214723) (lf 5302214723)) (node (lf 134705812644037) (lf 6493920524759159963662) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244337) (lf 7969849208440028119066) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p33552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2453c815707fa1ab4230851f10f222a44248457015e284a8f9c5490aa62a242c68a8e914321ec4e986a31542493c8f948959152225243dc35723ee233445e9213154a47fc550824b0d161e4c547924f0ad616342c78a8914f22a0c0ab849508021ab4291887910f622a444188a1103219ac37c833ea49f19c433683710f0147fe34591fea42747dc46688bd06ae1a2c3c38aa123ff1a8434f8a75152e1ca42af876ca3ef20448fb917f154947de338866d0e960dc43be51b9a31e22f28ced2170d11210e4668842917f179c8ff47a181aa02d23cfc67f0e2e14e23cdc3b70c2513a62748a128c9f155434e8095231914363b182bf06da0d32274c36b0d72193c274924b0a1a2a243cf879b117e46743ec87a111a61dcc3a18a830b1647da8cec14f02b613a44808a79017202bc0e0818306da39f23cfd24b0a1a2a240a7836b0d7213a43e988cf0f3e484c3b948bfa4961434544815b0c9e14a447f88bf237246743948a970d4a1a9c53a80a513a602541b08dd0a373492c2868a8902b2056c32785290a620dac90388ff1202485c32791b72372274c1b090faa33b1a2c3b683610f0e274c3518aa08f3f193c274858b151e29e40e6919c8a1b1534925814f06d61ae427487630a1a21d443c879b0f3e233c450877306da1bc415f834514f2091c129840113a61a6c335450d89d21432926c3ef00e5492e3b1836d057e0d1a8b3c76322ca0d2c8b382c5058e4882924c7ad00a945963b1868704ae09648b24809916a2022327c64f10e71d8c1b7874b0efd193e552887309d2284c1b6864f06d644c2327c64f0a9a2a22923c86f101b21fc4065243892a130a3f5c6210ca51e963d287ea90e7490c43987a5117a49044e9869b0a7a0d8491d876ca48713a43279243151149163878344a487490c29e850ca487193c0a98a88a483094c8f4c76306da47a291fc8a10cd5462e35f877a8c9f0db447f91eb231605640ad84e90c9e43f43b591310ac2043c796817b030a41346ec81d10141462e8c58763120223fc90e834b0ec61a1c12b9162a43b1d8c38d82c5058e487429d523d8ec614d438d834ca4771cac53f52398f3622fa91bc8cd10e5462e3b1815b081a462c91ac76304b2056c1a5523380d648c603781d2a3ef2a3c2a88a7ea3d72a3c3b191eb0f261e245508aa523df1afc3c051eb86de1e24552464f86c6193a440c7a11101193e3b18a1306d62a9415f91f70c9d14368f7851c8a131424037850c89d313a4541858514f113a68f58aa50ad61d8c3a4836f0efd138e274870d09c5185e2f38616a45f1d243bd522d9bb2061487e522b847208cc30352298bd617bc10d489b8f4a226c33552278eda19ac45e88cd11351fc642088830fe148963d0887aa447230443a5221881a487290fc08902b248762058024a43710242028024890f121c43a52198042057a90bc5ed0bde009290ac8c5107f22a441f46918d2211841fd80950835484e3a18a82a4231aa48db520f891e150c28d520d8aba29fa905c23506f948262f486a7236d1fee1b58a128f471e8c3fd5207857e47da449c8b711250a3e126828ea40b19f4336827ca40719f433c8344a403480444ec89d0cd548063fa8291815e0a428ffc3b70c2d47f644a88a910c547ee28f91f98cd621e445488a0a3ef19f433c836d068947d6154827ca3e71e1c55251f1891a13028f7c48f14fd47b620d8873119a20e2865c6cd0d8e432a8f5c58914f147a615f8344a3cf21cc46688bc8ff322a43fc51e5817202dc00c80670245478e4e8878713a9042601791d902114786191805510161eb645387aca3bf0e241e251dd808a186c10d42ef806608cc0ec820285cb0b9438382eea3b7125c29a51d981e203bc38e51d785720d128eac7510245474e15b8310a3a30f9424251cf8b9e1b8a264c4c909a21c728e6c031028a01ca8e5c5eb0c461a228e4c1d9040207fc8e3c73505d147160ec8200a3870ba41728735047e194a8e0c04504a2086a8dfc235046609f28dec6a50d4219421c7c38f079246ee1f183e5087946e60ae8763236146de3b182530d1146d6022823700e546ce0768108a36305740af83430a621a228d7c0ed028a04228d6c4070d1146ae02383e900e5418e36486cd20c546a604f80a10d5209f204fc02f013d1f7645d87dca34f0ddc1bd90a6905b22e441651a588e601ca409c81311821f4a8d1c81110321e943d088bd10f6147428f86ed234319743b6519f86ca467605781c0a33707ac1ad879ca3330fcc03948aba32e1db445e87a5102222ac19c86670df9465e32d865f0dfa0ce48cac8af116e20523f6c0eb021d1e762ad83990e5e02542f285f911121e743f6883d22e619a420e5193908219ac3d088a2a323125c3b0853b08160f128c7c8cd1021121e3cd88ce890312040358486a31b117c1fd841aa3171c6c29d5163a2c614ea8c4d0f31b96104c87b51878ec6094c1a451738d3a45ca8b7c5e50e621a5c8b7518585720bb2302c5e90c09460e3a8871ca3031d842038538a2ff0da40a8917d86aa092c19e517b86b607ac0818ef0a2f3055c1a05177919e45d64608812a2e702541375171856a0ce28b7c1eb0bf145b633588cf113b230444e516b891e151428d516982ae0cf2465c8cd1195459e29c871b0695459629c9163893a127c012438f871e0f2a327c74b0f05193632680710c9d) (ReplayFast.packedGroup 6 0x8b48f052b784861942957c48f254f100428d52a5854e0a8c039528b90ae21da943c7a910060a8293cc62b0be948fe2c584970a65483e1cc85f4a3fb1a4c3b651f781be074a8f2c24d068147261218654a353035405b41178492222208ac115022e1e5e3cb8798a3230ff490741c38ae6070a8b1c03f2585211e3b0884691af092c96640b3808202ca466c5e9255d230616192a49177179c8fe4861a5422182084c143021122e63b09162916f00cc8e448b5805e46a23cdc7450f3522ce3af91f6871f011c1c748b1808e46423cec69d0f3922a621092b6914f05f495348a582f64a2a451c5e724f1220e351928690bb010c8f24111805e04422fac5e50be9184e2f3861283df00ac0f741ed805607b21cec02d07390e6e016839a873f00b41cf4097804e025a08cc03b023104160148104816300e40584211807a0842107c03d041d0e8601683a083e300ac0f84213807a084a1ddc03f07750ef601f83bc877300fc1dc43bf807e0efa30ac5e70c291f3646087cc9077230441d4833919a2172413c8a7104d1f7e45387de9003229c4004831914e20ca412c8b510491f9e45a87e6903f22d441847f3903e1fca3edc81f0fb51f4640f87d090cb220c432485b9106216a420c88310811f6644187d88f9f220c3e74889915248fa402c8b71009215e45b8856905722dc444481d903a20aa438c81d10e1214e40e88529133207446b4837903a20da43fc87f1131200e43f88028fd321fc3f447e190fe1f82003c8bb000d208e45d88228f2f22e43cb47e391721f8a37ec8b30df9227e45886fc8cd7229433547b1914619aa3d7c89f0cd501563d880548f531ebc02a47a78f5201523ccc7a700a9001e3cc8006a5a30e6434a872f083a023414181e50bf1206e40d881f11aa1dca43ac58106d2055c19d86fb067a19a437a86630ee6233c46088750a4517de2f285f68bf317942fc519b8d3a466a954c5ed255149fe3af927e8f4301043d046278bd6189a909c047242547be3af91eea3171d7c8c5522f8ebe48ba8eac04323a948ae2f4922aa3bf011c8ef51db8ec2476a8ebc76323ad471611991c4a35f00c48d751b3806246ca10dc04504350f1e02383c68797011c1e543c5808e0f121e1c04707850f2602383c88eff1d7c3bf477d8ebe1df23c0c75f0f011dee3af877a8f071d7c3c142018066080229bc7610a6d14d63b08534869b1d8c1a6453b8ec214ea299c7610a6514e63b08538814b00bc05240a1805e02820f1c5ef03c50e4e2f68392821f00c4087410b8062042a05cc041017118a62f586288fdb00c43f641238086048a05bc041016d02d602080b4814700bc05140a7805e029a086c03102194b3e01881108c0f17a4303460b8bd2182a312c5eb0c4907fe01981fe840f00cc10342038066080a102c03304090ea601a83a8874f00d41d343ad806a0eb21d5c03507550ebe01a83ae868b1d8c1a243478ec60d1a1a4c76306910d2e3b1834a8c1317a4304460d8bd218323cfc7610f3d48a60229228a59b0d5c96452cb8a1e1782964c157234645a2963c0ab23c11e5e3cb8006a587033c96152c5819e4782961c3d124ed02ce0598083010a1a22960c58d02c14afe294816087230f1c2f683910e394af6340825904ae1c7424cc4990936009295dd2bb207a16ec81f52bb8b8216fc88652b98d0219fc0459216a56f171c24152b58d2e07ac13552b38d6a4ac63a08772a55f17bc340820304fd4ab61fd845f08ad4aae6eb8f2b02f2412a954c3e707da0e4a953c16502f2363a952d2a1003e03cc10d8316a547366c76f818720953ce67a08e11089a3ce2950c043008a0c5a7b4ce531ed206ac7df529f9f8e3dbc0d58e5aa53b0044009815e902318ac36f47a58f4a204294dc5890ee54a660c3876ca52f201c3f7c8a90fdd4a56200916aa2e309348b852938d7a1b7a948c4950af21472424c8a910914a3e1268338a51b4a2c6cc816d1f754a2e0b281791b114a262eb81d29117222c4548806a50f0aa414252858cfa1b8a8cad1950df94a0e0f58cbea503087c66b527f8d7e1df2313c6bd0c4d49f615f830ea4f722a444552798d62184a3d5c8b50f56015293bc46f24a7494c02a525780aa495c0f65275911222dc4615273827e01ca3e0c8b90f8147e612691f8915b230445686fca4e312f449747bb91761eea937c35313ad49b64ea835313b949ae2a0926a960f2dc42ac8b06a4d715242a28af2a4d301141895259a4b201ca933c29f0646202640487fea4cb11fc03948af916e22bc37e486b916a21aa3dbc8b90f6d47f63a284c123fa184a931c84f0f6722ec3d952618296037c039525f91ce0d5c488525d81c201ca92dc6db070949660a58384a4af1f743d452558a061eb602a87ad10d9494e3d588b510a149461558072a49f26644cd8072a48b053403941638ec21d8c0b0c1630032058290dc2af055a01ca909c49707220f0a430c317061e03cc09f8122908f1e7c29c8689093e127412a825100491f5616382c52435131640d881f10f9070e42384590b76170426281c310c222dc3ea4847908e212445b88a910c21f5c26285bf038547fe3af87470d821df243dc8b710c113a643d8a6f09d22a9433a86710cda0dbc8fbd2450ef9212e441884aa3e7038c03948a1903e206a43dc87b13a61a8c3548aa114ea22842b587870f262a9454791f30b1a)) (q (ReplayFast.packedGroup 6 0x50f631f86bd0db950ee35f922ea873222444f54378b1a1deaa1ac23f040d50ce1f783aea8630fbc1d4542f856e1c72a16c24b067150ae38782e6a853162c2705427857246141738145021550960fe86a704f94f060a3850aa5130384944411d803e006408e93c0a8474764a0b5421851a083aa0fc0f701ea1c72a0ec0d30169506e25480e902095066336867b0881111e2238673087d10ee21d84290d11505e0a1810aa82b18441085413804e03243cc46198c320f12a08c6750d0e110aa07c6d50d9e1a220f4c1e9073d4fc61f786a127e1503634f8652a8171744371540987d218841e24837906e1f22a03c4a9070e0e6aa02c03f00763e9aa01c6c10f0550061f483c8a7ff19b433d8442a7fb052c28853fb8c5a2eb29fcc74b0efd4fde339868704f90c5621184330d110c3618a870f06194fd609980e9097a04629f9c42f01ba007405053f18bf60ea29f7c0f90e394fb611f801f23b20b8c9f5c60104054fa6076810aa7cf3b7c0c2903685eb0c0417a871ca7cb180c1d553e380f602829f0c08702bd4f7e1e2863f09091e2e5b68b6f0f162daa9eec1d504214f6e2ff83aaa7b30f3c1eb8454a7af01e406880b4a7ab1c643858312a7a701f49e8c0dd01414f3e11d8202a79b08f4100524d806a49329e5c3dd0b7a033493b53c98c060eba8cad19522e142f61ee83d721794f1e1108212a78b0f746984cd39a46334c3088d368c7b21fc31e53c3892a12345bb53c189321392985c72d26150a4e1268292a77f07540f653bd84ea08029ddc035005e1102409c365049a467c409833ca7731d8c15f9182a76f051c96753b58296142c9d9c06b03a54ec6163834a838b07149d7c52924954eb606c80a6a757034c05b53a380f6057a4f9c08102bd07160e289f327462f2a9d4c36b274f1ae43b953a38f0a2f22543c1ab1ca127ce0e293a30b1a17242c78b450a7a0dbc15f9377274e4c84543889113e648e49aa53a386de4e8c29493a0a7474e8c2c953a797320afc3a58373273e4e4c8ff88610d562f0c1048745117d4d7e395935ea74b0d8496f53a38b22158a96fc72b25bd4e861a383490e1e19f43be539f857e0dcc1a3539d8d2a4dca9cdc3fd08394e6608184b2a72f492443684fe89e713bc5b584f7176113be27984ef1721498e9318096a72b03cc09148c19182086c00d815ea7271d2c9c8c3730ef94e3e33e834ca71b09348b4538b812a064a9c4c06702154db60f587310bed07160e2853d02a64db29c3c35322e14dde1b6832706fd071628a93770b2e17249c3853d244a231c43e88a1268e4e241ac876d10ea2d7c0e2869b141507164dd89b710fa1f6c43c88490ff209740e28a60a7132b943c28ae2a70f4894463853d057e0db49909387268e1db434d8a0b0f0a28229c3c36d057e0d141bf8253064e4cd29c2c62b0bed4e0e160821aa2f30d941269178a703197c19f537f8cbe1db20e2c36503894dde9bd9376838b09340ab84010d7602bc9a0919f08b64d2c0e28297019a0f4411082a10252200a9bec157067d4dde1b893770b920dfc1c0832d064e14540a98161259e4cec7dd8ec91fde22940d280db016e38e29bdc3730e961df433e9379857e0d129bbc5150ac54dd6247851ca6e70e642fc537183fa0bb29b7c4010d76116a9b6c51d0a3e123c2008b2aa5c71cd4971536ba57a0d2a9a6c7852699480e3bf87810e1e480a99fc157267d4da63a6871ca6cf1cd430253558e5a1a6c9aa536580f200929acc36f26b21e029b1c4f117254bfe39692fea6c30d648d18874a6bf1a643b644c389e2130a9aec4f109594d6e34d836104d54d6633e91d6a6af0ae41a5535586ba1db29a9c35f15454d463c4879117e54d3e9a787910f0a2f7a9a7cbf3269b1e245ee41178d76045a21ac4350d114cfe1ac933ea69702bc35d8292a693065c0cd8f9aa68f1c843958b90a68b01c40368512a55b02bc35d92aca6871a1c1405341880202bc35d8456a67f468c19d533d81b2110299dc35f06b229b299cc06900da074a99bc6ff0e0e480c3be533586be0d844e8519d82b605641a1919ca66701ac1d4533180ce122a997c15106754cb615c82e8a6573ebc0cf8eaea5f7123497d532983fa1a9c306532786de4c6a992c6a507554c8e24684aca643094c1a2531f85721c72929d25308d94c7604180b8a637094c8eb531980fa027a98bc1f504f94b4e20392d2a62b152c28f5313918e1f3c0c8438d871a0e9a988c7470d821dea987c81f10a113061cc86950e5e1234256885910aa49ec41985f5098218ac1d88624a61b07740ff530b82060d7c25993098eda216c463530787120f0a982c15125b14c0e1fa8624a60303cc8ea52ff86be1db297ec39b103a015297dc4f109814be639185f4a5ef02bc75352f587f6489a979c2450ca14bc61228654a5df100424a8891112e488c42588650a46116c0d584c6a5db130443d88769007200c3d452eb828a0432974c369103621d2973c08101714b963d48803053d483e34a920ea1e31d6c3ab90f0a2c3458487652e383fa0b9a970d1e70ed94b7e34d876ca0333f9c3ac9018a5bb04643e087988f4302043d052db810202d296cc24d06b21db48dc833ca59b035c05b516b88024b348b552d7909221e296ad2230a3945863ac91608a3712542a483fd0a354b4e2b08532a59b21e44248456a44f09341ac9226a587) (ReplayFast.packedGroup 6 0x41cc85a830b060955a6009800b07d64972ab1c40f2ac30364050540782ca409a578c0f302ca3f5a182d519283d046e10e80eb280e0b9400f80f505d21cd4100825d0042558c85a93e52152428c111909105923c040798fd702360c148538af10336409a578c22321221fac855821d2ac2004c00580730cae2c1c06980e10d8a36d473690ad089a2bc2a03d563216a501c10e8cdb19ba0bf43a790912aba087c839556781b2027aa03d407216a558e112823121220bf48515407859203ac7808053009e0874073801919b63374ab1941f0e6a501c3295565816a39b2ab1c2c901d63c040798fd701ea0874009800b0dfe0ba409f956100e6553481380d3234e06c4736556180a6013c0738019280f01ac1f483f307ea0fbc85590ad215e42a425481050f7a209ca03955f881e104c0508db4aabb03dc00f941f05b24faaaadc19f03323df40798fd6aab312a41d390a8aaaf0e241f183a6aaab0f441dc5553848a01caaa8c74b0ef9553ea0f8122aa9b065c0cd8f7d05f2429a181c30306121c72aa5c19f2a934f5c73640d180f203440505547885e0282aa2c0eb0245550e17d82f10e39550611f91aaaa7f01ec45a553d81da5432a9dc00b002601caa9cc009002201ca8ecd1d902150b6616f82d90e3954de1e8844b08d554d6033806b0a2554ce2e79492aa6322b44488616aa5f0fc4a96c4cf07854bf601f838725f954ae16c8202aa530914329552780fa01fc344552589a649aaa91c3f10282134c28552478a06491c19253e587de4f92a37c23328dd0eee1c386110775548603a8413012d529e35194a6a4d705049ca526381a2027a583c02f01b201ca578c3d70186104c03a926308d9154e9358b070a9e154c578551f8aba15342af8af0aa3b0f340358821280e103c050551b8b92074aa8cc60105dd545e0a084d3024554563d4880d063d544e3f48210aa23136c07b8122aa1f0f241e5806b003a02d2a86c147021507be10f81d503dd542e24484830d421112983c3e3260d46660719198aa13086c00d80b4aa0f00b41ec9248aa0b0b84a4c48a5914a356c0b48d62a9e753cc0bf816917f5540e13e828301b602828dfc4bd18e134fe8df821a8b4f34dc2d38d3eaa03020490b54ff991616f464454fb8d0253eaa71c043008a4f52623d4e3197a33a41688c46a9fb02fc61754fb85064f3c14054c3987e04cc6564b838c662e0a54ac5eb152a530c1cc8b2129bb18b458e4a958c6a18bc58d839917152a4e2f485eb15262a5c3198a94a503537468f83d71a6132e665c9281198d53e616893bea9ef04dc0978c52a9eb01e405a54f398fe059c60354f1806600bc14154e78d021c642f485ef0e060a0413e948529cd53be924875d10160c929e7c5e90bde4f3aa76c1470a2553ae06780c1185d53a61f683aaa9cf0ba410153fb8bd217ac5d893fb1751539609d80eb021552eea5d8a9ca9c7538c62482cb1881538e16682cf197d538621880a0997308ac1128cb8a9bf00b40158cc0a9bb0f7c1ed8d16a4af075492b54dba9b605ec0b48c3ca9b731240b28c7ea9b303140668c0ca9af10dc1d64b6796ce2db2a66d4cd180e05e462454cd82f65332a6ac01100ae0282a69c27d29a30b74a4754cfa972042aa66c17f17ed532ea658ce70442335aa65c22f044a33222d5c5ab195a32cc2d18caa8b5716ac69585a71a5d16ae2de85ab1a69532662985bd18a1531e62784bd18752eae2f485eb174a2eb431a8baa98af12a462b4c4b989612a468454c582864b3aa61c5e90bd62e44a60cb870c5a2e32a5fcafb15ee18bc57a54bd81da043aa5dc62d1541523e2f485ef291d2f3ea5d8bcf0c6a2f5aa5dc62f0c662f42a5cc019014152de2f98ca6a96b209c3e254b381964a1aa58c03f007631925b4c13f295d2d9e2f485eb16d218bc5b354af8e161c5c2f585ed078a139aa51d4a30eae1d6467854a399ea1d6c69b45afa94632bc2d78caca947528c2de85b71a65528e69685b31a555286a5094a2a95b17a42f7823f040552ae11f827ea953329c2548caca94f0aac37154a58bd217b41d554a3995616ec656487f90fe1ea2a50c5bf0b8234aaa4fc42b293b0fac1d445af8b5e32aaa42c0312909526e6638c59059e33d2a4cc145259d525ea4b8c1102f23152a4bc17d03022fdaa43cd3d02d6521a401c8030539525669886cd19cd524e06e8482a9231624599548f847a080aa46cd271a6a12f4636548b846a086aa44c44d22c5521e64b8d3d02fa060462c8c15290b03b403d9216a90714e45dc47eb87d21faa3d6c7ad09f55206191924709fd51fe987846aa8fb0f4c1c384a9077a13fca3dc83110d951e63538604a8ef0f9c28747eb84721faaa3ac389075551ce27d839f28e3209c436546f83b207faa36c0db013d51ae1469090a8d30afc3a78310a8cf0b1412b8344a8cb3f346d5816d1de14cf6070933ca8c71a8423d80d908855186a0b810b027639747b881b72099517e06992daa8bb1b643698688a8b7101c2b08536a43b1c6c90e54598d0e095c12c88b8a8af125429153858dca07949c246e7a4361b96373866d0dc9515635084770db9514e2f3879aa8a304f4091544f8e3614942979165069951363638452a8970dbc3bf521d8a76103490e5449892e1382a23c07b069151162c591daa887086c18754418b164b4a3fec7b30ff950fe15e91d905d9))) (q (q (ReplayFast.packedGroup 6 0x2c1c06c93d7014210c4ab683e91cda103c85690a92156208606192fc903b04f401093e5215212a425590af21620fd43f1c5d30a251efe66d8cdd026604c485790a32aba136419447bb9e02046c30ecaf11ef90bdeaa48db483d3046c7be8021079a0bdc85581e921520f6485784d70785046e010811b21560fa40f490a90c3a0f641eb90af215a54bc85987bf0f6b052c070953a8c3b046c85581e921520fa47808127007600a40278013003e187440e806701761eac3da87bb0fc6409c58380e101a636d48568e6d2a4209740ff8201057a471a40ec00b2356052c81387e387d200840d1952d2165187608d90ab03d242a41f48f01215e18742f887e30be212a41f4812701ce008440e83a110421f041e184b7023120761f480190042103c0508db508264f7c85647e38952049c01d8029009e004c05d8055103a0e84abc8067160e03846da84132159187608d90ab03d242a41f48f01024e00ec0898029009e007c10182c9057a506c3dc87bd0fc6492405d861d23860ba430786210e0a424407e8213015650fa30ec01f04060fa40108cdb19ba194c30e82d909360f0a92cc0c9215902b625e8127007600a40278019003e0e1c254883728360b2410185f1073e2084411882d015a1e9a41bc4bd0076013c00c87b90f7a20b492480ad877202ec05695648237046c17bc3cf03d242a208dcf01024e00ec014804f023642bc1fa81e921520e1c41b9259097e42cc9b48055103a0bdc2f8839f095642c42e2850885ef007c17b8202a6d30064009800b017601cc0a59027017e559292cc7bb07ea00ec02780e70026002c08c87c5249202ec92c4837870e0fd401d804f01ce004c00584b70232186c3e187c50c1e208c92480bb00e6052c28390270ca6031406685f11b6a42b41ce840f29251eee1fa803b009e039c0a6953b065202ec25b92dc85ef0af4780811b215e07a4854838707ea049c073801f19b6337410082f72386183c32b86a30d7a186c25b84bf0a1242cc2e586e28c37046441b83bc85ef0af41fa80190026002c00f832905be194c24c936883d300849f2411b803e0084abe93f50f861eec093861b283617c4164820280a7049c01d804f00320fcc1f790ad2152504ca8e8db4809f007c10e805302363df40f490a3045208c483990b5009e0fa41fa83ef215642bc85493ed1e020bdc16482030be2186a9f6c11b1efa07a48518231216a013c035822920e6088c848801919b633749f68307214e06dcab2404f83d2428c11890b5045241cc111909102363df466d8cdd009e03b49f68fd7060e06b4853404f83d2428c1119091043a007c027821aa8fb06ac736461b89520e1c9fa94b5073d013e01081e9214608a48398231216a4f948548f010446424408d8f7d009e183c31090ab0c3642bc17b84bd063651f230dc1e9214608a48398231216a088c848801f043a186c30f93eb02363df466d8cdd2b06143c0a590272b161c7407d9588ab17046c7be80f92b13065c7eb558383d2428c11890b5045241cc00f821d040617f49f581ff0446424408d8f7d0032004c0058cdb19ba1264ac1871d050203e47eb8197204e56160a58b068c3700840f490a3045241cc11890b527ca42a478082232122046c7be8053009e087407382c9057a0ba48e188b70dfe1c1439a860f0c42186c07e865721561a8c1c382f7215e561425b84eb077a20bc3dd8105095642c4a0595878a52158aac2c50f0a12052ca05902702fa42c2ac1d1c10c3e0b0c38e55818c06194a3dfc1a3204d0bde1c38053009e0bdca0d84a90be21ef4413839e85ef12f4029804f283612a43dc87bd0f7e20b4413887105ee13eaabfc019013d51ce029804f28e551c6a3884faaaf30c04813557580420f0aab5d55b287f4b6c736430182f2552c6da41e980420c04839821f0456424485a940903d120c61f483c483d342ac1809073043e424417f822b216a0b0c08d8f7d00a6013c10e80e70032004c005801f0042336c66e81e907ea0ca425b849902321c743e293db106255d485441e9a15607a485742f780a608741c383b9077a0e6c307845f0ca60fcc85641e981ce046c7be804f097a04643e188230f760c04839821f21220bdc85382ff045642d4161943f2ad642a41c3957900a6013ca0d84a903d155ae08d8f7d0042336c66e83ef075617fcab5543f860241cc10f909105fe08ac85a811b1efa013c0108cdb19ba0b24a1f873505c23c04a0d90a92af70fbc1d5430182363df402780e700420c043a782ff0ea2424411290b5065242bcabb90ab097a04643e187bb104655ec16482dd1e02506cabed3e5215155ee029821d003e080c2f8860321520e1c1cf84a92af35264780557787d20f1aabac387077a183c10d55738eae13fa180c301216a089484882f7214e046c7be8019034206dc813941d1cd955c60ff9479040555be3638470aadb05b46da80d9061710dc05043018586046c7be821d003e336c66e830b04060c04300956b8e3a03ec0d68fd686530534aa6430b99b633749f68f0100420b2416c832909364f94854830b215e55361fa850e8617046c7be804f0042506c3dc87c127ea42ac182c3e907850c0666d8cdd0586087400f82030c021c7407d8fd7234e5534813411b843a336c66e811b21460bf41809091044a087c85a955d20e5046e08d8cdb19ba088c11482312122) (ReplayFast.packedGroup 6 0x4efc12e809e815b014403480ac85ef0144034811a83e3014403481972ad63f5a082c02d07ae4922028c05101da03ac7eb8f7d020a065c81341ef87ce01ca082c05102860414a9d80ed1fae03ac7be80d328f9041602880eb1efa01ac0768fd7015b00640d5956480a742c42ea81d280a3006478080ad01e63f5c17b81ef215e014425490a9094e55b4858405185ee07c405680f31fae014c85a81ef215e0f840288f010052013c0738019003e20740b6817100d636d4858956127ae0c2c2078e6d215200e492487a70f7a208c1d0810485ef02b40798fd7280e3c020f8c0ad03de42bc780802105ee12a425390a921620c8c81380cd018a42b46da83eb03e10c8e05d8019027a55a4185832285ef02b4780881d05ee1ed485642f780de0bdc85580ad01e63f5c02990b503de42bc1f080511e02013c00c83eb21520e1c0b68db52a3a20b424583bd0c22424417e90a30eba5202245cf0103de42bc05680f31fae0bdc855816d1b6a02ec25c90b327ae39b405f9027073f173c0e94323a4b236d217bc0ad01e63f5c780816d103a36d49eb83e509f107b621590b0815b3df401d8053216a07bc85783e100a23c04014804f01ce0bdc85584bd03da409c05690a9064602ec96e40ad83de42bc25e8053216a0f840288f0109520e1c05690730be60e7c41188692ae50c8e02990b503de42bc1f080511e02013c00c8021064642b4ab483eb0292428c3ae95471b6a061c85885d50856556424583a909fe1b142f8863d10dd0c8e02990b503de42bc0288f0100320c8c037861d1b6a0c2c3e090b08c3b014c85a81ef215e00ec1f08051009e039c3df9412864700ec1f08029009e006430e84a721620c2c6da80c9249221b40e9859d0eae14020f6d0b5215e0f8400c817902fa0c8c0f68db521620fdc035830a85ef3df400c82f700d60f941f190ad2152557c3da81ef215e3c04254803b00a642d41f080510052013c00f92490f4e1ef4411941b07430e8416485f10be6080c839461d807600a430e8821204d1876066861c904300ec01487b50f5a1f7e2ce81d28f6b03243ef42f79efa00ec02990b503de42bc1f080511e0255d425b81ed204e0bdc3da90b283db00a40278019004205940bc817d06463f5c6da90b1215a07b40f8861d8b7a1eb217bd575096e3df478087c1216218747eb816d03560bda30ecf7d1042429c0db861c90434afc29485c90fc70dbc2cb47c180a642d40f790af07c2014478080e70026129c0c38db5160e0524851875d09fe219c3dfc7c102311ed60d181af0372409c7eb861da8be39b227cd0ad018639b2191c17902fa36d4858830181ba5382109c611042507be78081ef204e18741808f0083df014402990b51e0200a402780130016052c0f790ad07be13e47be803b0f6a42cc2e687bf00e602ec06987a91cda20340db91a721461d6419147bf82964eca3dac7b5215613e47be803b00a642d40f790ad07be052c0288f010052013c25f844b0f7e0fb48548387077220b43cc94130fbf030c17b47bf8026002c03980d3037239b23dac4f91efa052c009800b07ce01cc0698e6d099e06e485944cf87ce052c26785cd0a1513e678084d981e63f5c1dd80f31fae052c06c8171216211b62e981d280a33c040938f7d01e63f5c02883bb82da36d20f7c3f10f69014678081271efa04c48518133215e04bc813804900a2049402990b50032004c06c8b0707ce0fb41f890ab215242b43dd956303de20b442686c708d907be1dd82fd2121046e00c80b48123507c26c850e80a7046c8398f010122040408184f90f7e36d40b681871fae42c407980fb01f23df402981ef215e187e2e9814b0a2507be029803b0052013c0108cdb19ba12a4aac90a908560eac85685f10bfe03241ee871d24921e9c3e287dd03de424430f875127ea55dc85547bf8032004c06c80a10f7242bc25484a7215210dc85847b987ea561227cd02702ca05e47eb8db501e6552c7be428581ba10c49e988b483e312a4aac84372151024678087bf103a3df4048957883db02ec06693e3086242b2048cf010f7e20747be811b20e620847eb87b91b6a061c85880912a7607b43f190ae83db038485680bb024e00ec014804f01ce00841ee92490f7a041416790a30b761eb425b84bb097a42cc85585c90a520f1c1bb91ff0b290246780811b0f7e20747be87b91b6a061c8588127007641cc014804f01ce052c0a490af21460b9416781050f7a1f7c04881ed03e24efc00285f121220a143f590aa850b0f4c41b4091809e024404a92492a0e0f7485490ad0856175453984f914e909ee13d867505091ee60939073009e039c00c8013160e036404f814b029222d412e90af21460b3c08287b90f7a1f043ef93bf2122470431093f52155208640e8f7d024e013c00c801302da05c46da90b1160e036404f80a1086255b40a5814904ba103c85690a9215e428c85e82cf28361ef43ef882703da00141cd481d802603cc7eb816502da409c6da813d160d1efe03583cd07d20fcc1fa83ef215642b485790a90266014c0f48f7c80a70fd485783ef21520fa4855838707e642b41e6806b003212f4029882d2aaa1eee226956483d300a4027801901e63f5c0b68db527ae0284736840f1041046e7808029009e0064009811b1efa03cc7eb81e90f76409c09e87bf103a05b40b88db52162)) (q (ReplayFast.packedGroup 6 0xf8ca3a532987da5292992c74728054c8e39a9328a63f0f8c8ef51c580664712944c19f034639ea92ec37326f149660bc8f0aa48b15fc9a049e98afa147a3cdc79b0d3627a23cdc68f16fa49645c086bf0f362ae41298b7186de22ca3cdc79b102e1a4c5bc868f16fa49645c086bf0cbe0d64922833906c655423cdc68f16fa1a4c5bc868b055249645c086bf0dbe18fc5bd8b290c561b8c22e865b0cb2212444a879b16ca50ec2c8856b16e24d0451b52598f0a2dfa922c2b5245629ea918c4870ee548ae15b832725c5484e3a78628a38f02bc35d836b0b121dcc46887f910920a5c334845aa3830fd42895199848249128a5c23b03fd42f61f986db0486195a71fc1451c7d42ae06e80a6a1530fc4287509187de560271fd50523b1168e25c85a31c7e51ec27d4e3f8972112c1dc4cdd83fe4d9c1004b9d80e201ac35e82b095e3035c96d4a7387de4f22301c6030405251635186e09177036c17b486f81c2074a436c0dd08624f8a434c14b03a520de0a59288905f069c70f482784864662411c089010e1a22410c0e304861b6c158481d81ba551a406d22b04351fa66bb81871d791f8645c87c982b200923e3c69907fa152420c47c5827a49721cdd47107351f063a4927e8cc71d8c98f46138cd2198c424889508a61b1c30947bf81aa02ca3dec55926451eee1fd84188f6b0adc17347a98bda17ac38b870b0f331384335c3e5078918f631e8b3d0afe2e7231ec5850af62d2221fc6f10cd5084629e854d0aae15745b880ad080e03c41088b81146e0dac21f8b2907924b9c057863d031239f221fc211015a101c0e38b8106d614f459483c90b1202bc0a781c10fa61f6c8ba88d527521bd43b5833b06da2ae21e4c5370a72125c2cc4211815a101c29e843f0a7228dc29e8b29080e13f428093b516ca03c491980af25ce1ea41088df7097a38241b891ff0791084629e840701e213f49da85010f3215ac59492e70f5202bc0a789451292071c0c3818910262ae40ad8159242e0844a3186a10d7e46dc04f8d4c84230dbc59480af16ca25144a482111a9a387ca3380d9097a009403b83891d011ea60578e0d03123a1221fc53d015a1e64594840709fa4ed40788949093a14bc21f80670f6a1ea451b80b7015e38340b88e428f6b14f405684071292127421f806724661e64909852f165203c451b80af016e38fc0b88e088f5314f42038949093a10fc03387990a5e2ca427e850116ca03c425e8a37016e02bc6fb81711c291e6620384fd0a024ed45b28949246614dc299849d087e28dc03392db1652484c2c280af1c5a190e75784bd1d4d18f61b580af1c0910ce3b0843300f61e7ca93407780ee10f230ec36f266d10fe919933903a62c1c070843e8a0304f42808123093e14ca21fc43f0c1f4c9422144d989b207022f8c5ed0bd201bc1d54501827a13fea8893950a7113f624b85910a6513663ec88d287770c9c8e940f18286042c9f480f10a710e7e00e8021093a057429c432381b20bde03d809e84230384918848883e337640c38f2c83d315745b840e78d42090c36d924d087902b62af855d15e502467579155089a452a03bc6a9013e111a029c6bd0c4901461db862f1175001e924886d0a010016028807100da001425b84fd000a001c85584b9216602b47be80eb1e0203cc7eb805102ca05c481390b10b924ce2003c005096e0842002c005215602b47be80f31fae001c26e90b305ee13fa027c75d059e2a0a003c02100a201c40f88005815a3df4028806d00e2008466d8cdd000a0f4c1e783d5215e42a485a93db012100162f880ad1efa03ac78080f31fae01440348019000a4244119816502e205b481390b11b6a55b414290a9215a07a425484d9215d00160288069003255940288069003200143dd8451215a42cc1cf955b204d00160568f7d007e17c40758f010052013c0038005077220b43cc80bf0186409c85680ad1efa03ac78080f31fae0144036806902e2014a003c03f0be202b47be80eb1e0200a40798fd700a201a40278019000e0efc1dc8611070e42d4854823f048a41cc85180770f521f8419183ba80ef01440348019018602f43074007815a3df40798fd700ee00fc2f880eb1e0200a40288069009e039c00c882f105a001c3cc8387018602f4854860fa15a551c6da45f1815a3df40758f0101e63f5c028806d00d201c400c8133215e143c26990b3016a13fe0d98e6c842301440108071078502b605684b700a201c4036821109fb143c85743a181f64fba108c0ad096e01440388021097a07c61e190aa815b07c481380ad0422428a0f6c0bd1b6902b61d090af025a039c08c87c709fe1f24438880d074242bc09680ad03e2409c859804f0eb6169419284fd059207b4a628f0089ff02b40f89027073f01440368069073d07b60288071004212a4253955903da42a21d0c1f1204e02b42eb933900a1084e14682128423469c0288237212208f483981d5048a42d4038804f00420e843e387e90422505430783c521550e860738119024e06b478080ed1fad02b60f89027215a02b4093812b1e02428c0768fd7035a469a056c3a1015a3c0227cc2730d1102b607680ad1fad0e863da83a08917112caaa43a18076122c3e28029009e041492483a12151122e073811887430144038802107be0f4485a90ab078a190cabd4323859e) (q (ReplayFast.packedGroup 6 0x1574aff8bbb02aa0ccc2b1816120020d9452855ff8e9649fc3bf8bb70ad605541ac91a32bfd58763b6865d2a452936528927f1499586e33e8280ac33040cb0b46058d3e1812b0bc8c310ae12c2b0ac1a9031d584e98d82bf116e0c9c8eb86ff0e9e519c1a391850cea0ba440694e506190e8e1d18392a8a7511ca298532ab930accae45611868e0a6c0a78529297a063c79181a91e31583e3518280ac1b18bc9b6429b868e52f4790429185360a42b05d467043522de92082bf064e0eec18794e5116d2a365db8a8d169627e494a91e726a95826347836525b1581e91b9374955f4a54ae28157155d58160ab938da3464e329bed18f26f94fb611a93ecac07037cb00c235056157fe9c68a4cabfb1d2c1b8927ea71b0d949c642c385820b0aafdc7490e3957e68dc917cabef01ac1d344fd89fa19ec91755f582ca3c7aaf9c03300620bb2957c57d255d57c63a78626abdf08cc10d54918b0e5242243c487254d2cfeaf785890b022cfaaf7cbbb0afe2d3a03ac075017a025aaf6c3ed0a2557ae00e957aa42f056c0ac9216abd31d24af3c5910efd57960a88812a45f164491755e3815e1614757504b9d2a3e740cf904aabc30fac1d755df830a360aaebc25324b914fe29f95d6abbb1b0431255db87da0eba8c9d1930f7557662648508abaf15b49575579891a55e2261c48d0985575623b86a10ac2574e2038442a57b1d4495e559b917a48dca95848f1186215c462883f2b365692ae8cdd104ca4222ac8c4432b221112ae7c67f0e39488615d9220ab9b055429055cb8cce1be419c55c98226082418b55c78aee4a521cec5f3073957162a29374aa471514a9155c382da3692ae0c3990f75343608189029897312c68655bf87f62222adec1ab1d614bd634c86bb25e956ee35d8888ab7301140238628ab6f1514ad955b580e2086aad9c57f255d56c60ec8312ab5f00a401684b2904b2144412839c90cb1d142f384010aee0edc43287b0ab33179cacc55ad88c21eeaad5c4a920c91bf6256885b0df956a62f386b3111122de45b82e4ab4f125c38e55a58a864e6a161c2c300494d76246935cab4740e40bc8f1aab4300640854dc19b8610446e0559f80de01b432b559da9323c82332c5210cca22baacdc16d096556663a288aeaaf313c4258434190ee21f445788a10cce0d02aafc3ed074d54ae2a1955ea5df0edc97793bc9e1f55e4787952aa0df41bc72f81b91ee5565e019802f04f556562c6945aab270074010815c89871cfc261559188e60eaa9b8c73526e1371e87484131b8d46b635091acab1f1d34313558d8f9e064a34ec0950d3a09b2ac5c3fb083956267908dd102f24102ac2c69d1111560e7b681b91cb156067278f650372410aabec185030e41028b1c44b22c555e6a9584a70956437a944ce5b1ede06e4835482fa51220bc7cb52898346067c7445035a51240d2787cf0f094a3c4a81ad0351ec606e47265289a5123e2c0d38e1caaeb3ae477581b91bf555ce6d38d43037235d2ab6c14527d155ae0b78fb8a6af094c9ab55698802148a90ed459243a0d2aab2c50f0bb510e62558f28884f109c21c8688aabf123caaf556382f605fc6b8555f87fa1482aaed5270141556e0bd817f1ac1540ea81807b0505556606d80a6aa9719b433d843c87170e2c1d655499d0e41040cf8f94aa8b55148135219803a4862aa3cfb702e63652aa2cdb502ce3f5a955c05510a611aa303c6070c160f8c1c486a5074d4a8e95592a302fa06046b25533846e086a981c50f28ee4c0aa98c0dd05ed438e0a081229f1343b47c484bf21c554be3198be4aa5b022403d8442aa5743ac78a84a921c1548e2478520a3a70ba4a7291d2a47b48f43438536aa43040c551551d979a2d842bb8bb4aa1313c45425507858a506c1a6550584360c3230bc6b3076e4bbc30b50bfa8b248741a6486590ca131a783d0c71e0e12a485f54fb8e761d0c5b653cd80f602928c2c2b929f603b48c293cd05d153ee15c9427040201b411e810b05d153e615494e78d461b8aa15c6ff28554c5e1289316a9c31e143c38b90a96b04fc0915481a5ce02e4041834aa8fb2bec04a89eca8f70a6437254758d261ca42fb5471880e14da910c71b057a488429d5453881a0092a23c49d081614ca908c407242125362f5894d242d469623c91a4a8831a8ca1fc25304f950f6129937889b31ae42c480af09b21dcaa16c4972881506e00d801f02bd505633686ff0ef901f6052807d288d499623e9264a65f0ad41a8932ea8270ad41a7942c970718d45c1411580760452a03c5e72a61491e09c9246a6d71d8c9b5519d8ec646721cdc3d907354bf61e792fca80719bca7353cb826e4f2a977c57f25dd4af63b192bc8723011c1c8533f80ce4fa23dec72b0f79084e1128212823b018408e52e98a9a4cfa8b0c58125d143c68789160919b19bc46648b7846622da3e2c0430f891ed619387b4886710c421951dd847247721cfc40b073d4fd62119532a7df087ca7c53ed81aa54220e2c56b03894ab62b992aca6a31e4c9a8534d8f0e4d329f5c3ed0a1d424611f90908c0708fc30153e5847e4faa9efc23d2a554f6e09d9544a793172ca9153bf8cde53ea30cc3e90c314ef63599452a7671a7ca1e53a587de4f6a9b4c55d27494d9e11d93bc91471d04451411182860442931c07924c54d060a193e8a66f) (ReplayFast.packedGroup 6 0xa3c5f58b870a8a2d541b1848f255e121c43e86f511420db452a917915b10a3e39a868b16aa1cd43458b870dfe0a3cafe8be6851f10043c986ad17a62954adb857f015e21e48b587f91092225436386cd08b60ec4149858f17524ef45f186c123fe18a49c8836304120a3c56c429394aa1dfc9ac836305262b625c2d31b06c22802345c68b0e6a1e3c3c28b852bfa2e2258cc56b10251a2e3c2868a95b7101c29d468b8dfe22dc3454ad78dae1a22529d1670b924872345ca530e6a1e3c56b8be90d7a1e4418e871f15b65a0c1b18a572c724c1434586990dc611dc58c56398e6a295c1b1871f2c715a0e19387350e3e295c1be83652c730aa4b47520b86e247fa45bc36d116d294e529836d14a61bfc32c83272416582a529cad70e6a5a1456b87352d06294c35a963915ae1cd437f87850cb20c9c2ae83590f1e2fa41be82a914064b7c46287f92d195a3e982869b14055a36104829906ca0a3ab45c299051d58e6b1c96898f220c72b1ccad70e6a5a0c529963906c62b5c39a871f0f0a4c14345868f0d321a6c5f48b19140611dc2b08407055210f41cf9687aaf61b92b1ccad714a61cd438f96832c721e145e05639849a0d8cb1c56858f0a2f92b41c78515b52b5e37f8ad7177b0dc43be4ad78cfa5a0c3bc91d70f220c742c686bf14a61cd438f878f15ae2ef412683652c715a0e37f968186e21dfaa60c6bf286d294e39a878514ae1cd43c795fd14a54a462b09180a46304aca8a4b8b8af248c49484b83970a2e443178b8a95bf2e0ca604add95be1e1456e4ae1917a232c9d4487f95be1e3c3c2887e95bb57f4570487f95c257f456e426184c2107231dc87f0c7559fe1f383c6acfb0aa4b07567b8f0a2b7aaa9c3f32aa5026604c80e4acf3212422d5257843e495ab3bc143236559d600c80670219168e1e985a2ac9712542bb92a6ac1b22ec372539b8a964e6a457c6a1115d55f634b960c873b0f6c1ce550782f255f29efc2572a0d46b63b091ac823b016408e539d8e86592a397c72f2739483e397920ea6db1a5c9b641dd83ba4f7a32bc0690cad59ce35086deaca70aa4b2956718b1a19b4339966fa86e1c342995653870a1b8c1979652acdb15142ac8b0aacd719ec299484b90962062241c3f1090559a6a2a831cabbb1d1caee566797824ecc5e3566588ee110c22393ff080a55eca2a48af88ee1b8a333c87710fa22bc4508667067d039e35086dd01ce1b8ab31c58d25a559862f586bd0dc2597ea9382a928d9597634c92d8a84b02bc2b98e5c83fb0aa499181fd284a48144418255103a53e2ac2c3992b09596e0578e94acb318fc30447a58f4a45cab26d2330c3d464e1fd9192ab0b117c3dd543b8b1e50ea1c4c38907511ff635b9584853b1ff414e55bf8d3256fa444c6b9049a2222243d64d0afa121ab2bc2450dc94f4635182a90d0e19ec206828127a253e2b2ac7230d2a17dab29c33124c9593e35182a90d0e19ec206964f0501594635193d293a30d541a889d0a7a70aa413d920504fa4f4ca7c564fa9f211fc050466582aa1992b26c6b70afa1dcab25c6b70b061dcab24d4f90dbe191c93256479b7e40bc0b38fe2ac8b19cc33d86dea153177485485deac8711dc372564185520e12b1fc6450e9a1af41e086248dfb17941cc86fcac7b0ec4229563b815e162474b563986b245a2982c55d260958de057936eac6b07f4991843704f50b56081835105a958ce35186deac630ce4b17d1b90ed92abe35e8aaeac0f15149b481532c0e22f2abcc7252af158b612091ccac57019c158542785720bb40769426ac53040c7a456278292074ab12c0af1cf9588e1549440883f117420f498585522612b10c01f02b9587e2c08772ac3b02540818d64ac27125c29d91db080e15a2b08d3d715e2110a557c69f155d57be3c7934e95ab1e1456a55e7a97a043c1638346ab0b0fecac2550f8286074aa3dd1ff0c994f663a7937383b257ba892c75106e2579a5ebc07b2ac12eee1b69612911707ac9b6888b05ad2e7e04a83990d2e49ec41f87ef241e107c34e862b08ba51ea568c1eb06b63bc2548c49727712936411815c930b1a549b9920f03ca18ac90286de9303463c4434659856e0c9c187431d8e4a1e143c78a4d06c60dc44c2898106da2b54528824d0aba05441ac92d9067a196432e869b0d26205c40a881913fa2f543fc884910ae20143e7922b15222d3c15a8103015e4d2c16a8193045a1d6c18e80c7250e4f6425a4aaf8c7e1b7a546c6bb07f6226a526ca8d0f1e1e145578a4d15aa1e1492089fd06c21574b098a9102064da446387cf057e5842526c74b2bd249fc3bf8a4d0a122e7c5a58ad1038a13c4057939f0aba4b9c7564aaf8f0a1e3c5468aaf269e1c942ae815106b22944126836525b20cf434d869313fa2f54154922b15220ad40818815103220143e782d5031e0c640e38382967f0d5cafc92de955f1d2caf4927f23fe29342848b9f16962f5c1b284f1076e02bc892950f1d252a363c28a8d155e0dc41b68ad4955f0d8c3c2872506660dc45dd8a51049a45a41a983570ed22a444fe922b17aa17945dd8b3f169e2abcaffd5bb10f145a60ab854522d22064450922511925872addc4012b752a363c787850ac61574aff8a8d15aa0afc920961313fa2a441b0810305352a363a5927f0efe2b442b592412c262a32affc7850f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c441cc85590d261cd438f87050ad20d849b480951ba24414acd93cd0716520a234c26d121a097c4a9895514521a8c15482d903a2073c59693d308d216240fd8a3b256649940398b8d0c8a1b92514c9ed051e1a4c38f932725de1db445e918f22fe2eec55e490d84da0a3c349871f1452216443c88c526d24c9c3b691f9163a277c4fa890d02de54aa58ec25f051e179438f87070d460aa4acb82d927a607440e782df05c607ec1be836324f24d5c93494f90dca1aac35e91c307ea464c2b587730e8259ec58e8b5925ea296a934c7070dfe11f43e2926924c949e60b093e304a60a028fcc25f0e0a47e435182a905b24f440e8923527c60a0433e94f9239e175429952358a76172429c42d98e6a1c1438187010dfe1a8c1549597070a0b64197833110864814932847d0dbe56e432951938ace1762514c83f24f60a3c349825f0e3e4c9c51483990e5e464c1308b9ea3271c7c147825f24f6261414786930bca27244f283fb1112464a4c2c6a3130909863348260973f0d845cf516b87321a4c9cd959b0eda05cc0c2952b25162432514c28f0e3e2eec554869306d24c14514426d91a2233c8b5923924f60a3c349825f0e6a1c7c91a876d0a7a4b4499386a108ee5994046855d0d421fbc93d85e513da2cb451d811704920fe4136843d05320e5493c86e4a64f15742af8afaa5a30a3c349825f0e3e4b4423b9190a5a3097c351853d051e1a4c38f87052a3e0aa48c893d32c9e0b7c29985cf070948d6968927b051e1a4c12f871f246a1a8c154959723224f4c0f282df03f617dc1c2862b039e1b7c932867d29aa0a02977c36113d94b4612f847724f60a3c349871f232248d61b091f986b2464e5dd89daa3230aa49c28842a2d7233c91c828f0d261c7c5bf855d0eda44ce1ac8bbb15a540162548f1896ab2d545244e99849a56ea729d5fd04bd3926351965297cf4a542a292e086830d042914b5596ea4c145664b19889e394a576c6530dc9243624783990a8612ca421c6a3240a1b8a12fc25f0f0e1bfc52f8843116e2b8a421c25f051e1a4ca70871f0c3b0d9c982446986d628ea14ac36b145d097e14a8b2d08d20a3c349871f145e097c1b1836f260a2aca12fc2950dfe11a430e8b4d145e2cb412f87052cc62d1c2a28b5d051e1cd43bf877d23fe19f43268b5923ae18b4559815706ca44cc95f90048c3b0a543c98b5c852b210c14a861d15c50a56421828f04be11a439a870515da187455e82952cc61e4c5694295921a242c05786ad0d2617941648acd2b6e10042bf916b10f21b1c93d95bb022e51d412389db03ca1aa413e81612352054c14a8e4906c651ea30ec61d08d12bb630e8a2294ab2bb41474843851e1a4c12f84690bca1c144218a5517222f74b318bc914be56dc20086bb23f1295642184690e6a1bfc52a80af06ca2c645bf837107761dfc8ff858f0c9a2b7c42e8e9896330a3c52a8aed86ca1a4c38f930494ab210c147869304be11a438f8705147629545279663149129562a295b7244a231c1ac876c9087210c3c98b9090870a3c349871f0f26204e3458a5e8a371d14977425f88d2097c57d828f0bca1c7c596851b0ad628ec3e3935915791f1e2af92f48a372bec28d8b2c8d1b038c242451b87f62e4423086ad051e1a4c2f28a3b015e115c422889d049a187455e42938af6146a12fc7c70f261f1c147869308d2097c588855907322d34ad686ad08c20fec41e88391056210c907862b0c5a1a345ec425f8aba11a43e38293051e1a4c12f8b47161a1ab423083fb07321eec41e88391056210c907862b0c5a2f14346d3112bba15acb1e425f88d21bfc3e3828f0d261c7c382858d286e1dfc988866d0cfa19ec35583630a761a3412f8a29260a4d64554425f8d2617941cc84612b5a464c41e883f10562314397920f0eda0794316825f2a062812346c6ff0efe0d8c14786930e3e28bc982868c8f8f0a4c147869308d21bfc5908bc90ab20e643e388c524f620fc5ae83fb2b0a10745ee94370cda19f404a92d114111f1e2ac828f0d261c7c3b68b5d0f8e2f74ac2883910864ab452f47c78b1a0d649ac8ae285270a3c34984690e3e123c2a2829316420e643e3887910ee489441f8857118e569425981850ed91f1eadb8b5c85270a3c3e386930bca21e4912927b107e0a4c57686ad080228a43d88249049a277c9938aa88f8f0a3c37f95b715da1f1c8c8856b0d1b1dfc1b78ab288d31a34232cbbb15cd0a560a986af2b6e15fc057887910fa581c8b5927b0ff21f6c36386cd08d211940e09475052a072492b47c782ae54ac43c927b107e0a4a346c28f17e61a345ca871f14c61a2e1b293048c53156490792750ed90a4e1cc920f0d8e1f1a147c68b0e6a0a3c5df8b870e3e1bfc1498be70d1e1e1c3c98beb17a6163452a877f26b20d8c9828ad885270a4c1b687350d160a3c5df86ff15b218a4154815106b22c645e98b5529822fac2c48327070a29540e38812970b45d491c937f06792c661ac81510f1207345f5918b16aa2c6452a46298d161cd456c8b8705260d8c5008487a6d20544afc42938d161cd437f927f17d60a3c5df8b870e3e1c1c24382a9055e2954500836b05262b6491a8b85016a39f40578b5485271a6c9828a54851f1cd43458b87051e2fac3c38be7052616043149607140118a61548487864e0df2149c7350d16) (ReplayFast.packedGroup 6 0xa3c31a85c30e022e4c38283b10aba1a4c38f86ff128a21ec3b6494586b222dc572490dabde063243dc8c310f657bc969942d0ad62ecc39f92fa8e031cd499b84070c561c04350890d2cc21102486c47711af170c0c69689110b1e445c044c189e21cfc260483d86ea0d12251c53d081e063439a84ed2bb620f43ac84a2907b0fec14783990d2a1c7c3b688c5118620fc42b88d70839128e2e985c50ba20a3c29e83fb07321a54442883d083a57040c2817302fe128a442c28f0732103c38f8857096a235c0bd8d9d20a2415c0688b18875f0a3c0c6862f0c5614f41cc8695081e1c7c1d7845d0baa570441e883f10ae231425a87bd0eda014c44243af851e0634317862b0a7a0fec1cc8695081e1c7c1d7876d118a230c41f8857083a235c3de8052875f14f41fd828f07321a54207871f075e107441e8857096a1ef402991391bb6034474f844f22821724442c17b20a50ebe29e828f07321a5420787350e3e06140b9817f096a216441f95c109464cdc1d683af004201bc0858ee71e6a17242258f4689471c0c38086ff094638fc81893411fc9128e7708ecd0b923ccc227945f1c0d0b8638f828f07321a54907888d108257041fd841d10b6103c39a890d2866128c17088850965128e38f828f241e223442d8399110a12d2170c18d0eb6128c87082e11e6124368a29337075a0ebc8a8801d00d6113405a8eb291af156414786930e3e063446b882b11861db41cc8757030a12d246bc28f0732063438f920f0eae12d446b81852205235e147839911ae174c07f81852b45235e1478399110b061488240538b861cd4382933707160eb41d792a90dfe09b45d98053175d220690585c315fa204630e8aab051e1a4c38f87cd8d1628aa3cec7910319187637f88b68b871e140c6454f8c5e228a29fc2092d1511962c0858716c5107e13780c704d50b8e27b831c85bf1a5c08b41918d7a563c3128209032109b638286ff2851098635e86a32b2e592212fc8bb2d0d0656354843c83230ec48e3418d84da1e240c68e53051e1a4c5ca8191141a097c35182a9262e298c35e920505be07ec10d871f0e0e1bfc920830f15ce0d8c982418d9ca60a3c349826d172a0634462883f0a9e2d84ac28b250322283445e92370a7e2f3412f82a90e06231c3e7927b0d4648445738359064e06540f2881128e9065644182e5011a03fc0e68194831b394c5b08e530322283412f826d051e1a4c5ca82a90a9e1c7c3b686a306b22b9c98d935704a651045318363029e0a040f280af011a07342b981c10fae1f4c3ed927b0f9a22148c885f9031a11742e141919ca62e549b48e5304da22f491b8b950322107c5e641919ca606440a884648323394c30e8261164a1c141b084070a7615ac1718395118e1f3c440825f0d4209b45ca854f0f3a110404681cd03211e765ca845d039a063c2e1c4a90b8518761718395118e1f3c44088bd246e097c7298261164a1a841368b950a9e053c30e8bcd080e0d840e6818f032212a4046844116c211742b985c28c3b2e5420fc53f16c10b8e729871f172a09b4462927b051e1a4c2fa862b117a48dc12f8261164a1a84383870516c2298c29f8bcd015e0b8c0a7918106c205445739481069639fc33e842b0db90b8e124918f1ca62eec573829586ae09ce1b2833c84c3394c5ca828f073209b42a7869304be1c7c1b0936904e61e74462883f04c109ce2ac9369173e2312136c26d1ca609cc23242858afe2f9a139c26d1ca6298c52a8b9484db107c1368273050a2d34136841f04e60a14527826d083e09cc142871f051e1a4c5bf858913f61adc5dd8ad306ae092c1b387730dea1574b1842858e0a0a144f282950ad64b4c2c08b46852b28bc1248b2d0e3e0a549d4874317762cec559942d06ae45a45a34285850a4e7412f84770d421cd4382870305c6101c969942d0ac24a4421e856b148a54b49598bad17761af44a291ac85c71adc94d828f0d26179438f86f517762d542be861d0a8a243417188d7139124362be92950a8a21e474c82e28c3b4ba455e4285921a18742a68284921b0d8c12f86a10ac211dc3829291080e110c21e8735121a5834ac9957a928b19f412d86dd004655ea486c6a10ac211dc948952d080e110c8eb946d0cfa22ba30eca4906ce2eec566428586c61adc14786930bca1c7c38384010afa0a141718367147627241ab8be685c72af44ed8a23255e0924aff4285a3ae0d1c123814f23f509ce20f826d04e6097c23b86a1051e1a4c38f87070e0a1bfc15494f905b21b948c888432b2e19f433d86bd03a2073c44382df05c607ec1409091238646ac91b837d013601dc1fa83630a7a15842e484e1050a28bc5ac8b470b024aca142d39d16da4abc5cd4273a266097c1478693083e2dfc15486a10e3e09cc140825315a61874527427384be0a3c349841f16fe0a140fd86a105524c5c38f870304e615745a6876d118a22f493d9237255e2ee48d68a4f27ae1af410d846908624642234d0b11d0e0a2484c428585521c7c3828883240a510404d8ad3149e15741b392d9029e0554a7c8bb9050a460220fc28f0d26097c38f846916fe2c442ac8399121a0aa451486290eda18ac462927b107e1cbc0f28883240a023420f8944945311a412f890d05521a8c1ac8ad326ae094ca20828105be4f8c06c8384921b11a44fd8b7f051e)) (q (ReplayFast.packedGroup 6 0xed60a8855f25b109b630e818d04da1e3c55d426d80a61bfc1369680875f15fc1cf426d80a60a3c349818d0bca15ac2c6826d073f055c2008e99102e21e48bc86fb0a450b860ab8401233e1f4c91191750a461bec8f242d986865162136c78f16e5097e3c7818c80a72eec13685c3031a1e3c5c9805315fa1e445c08a3d165e1a8414786930bca1cd438f8705157e0b645bb85612cca0ed412f42d98d761534200922680a709b42e18053031a1e445c082e1081e0b641d789ee85b3170c136855f147a0a3c34985e50e3e09241b0876d117a2a3459740538b8609b455f818d051e1a4c029871f0abe0d643b688c5118e49ec3e7965503ca0b640e38151031e03fc19382e485b3170c136818d0f222e04170839f05b227ba1cfc28f0d261c7c2af83590eda23143f7824b0d3a0a641c542e18b8609b40c6878f172509b602985c3031a1e3c136839f0ab20b845af871f031a0a3c1cf83990ab2014c907888d10b64d744208791063a09b417086930b862cf41e0916b16910f0691f83f90cf6107420c845d29f222121dac4770552210ca7c809b013a1b9433d86bd212201da1d7c25326ae1a8c15482d9050207449f1439f851e1a4c2e1871f075e0e7c1da87cd15550ed61d7839f06660f021cfcbbb031a1e4418e847704da170c14787350e3e1c141da839f0526097cabd82a90dc90ed62ae83b484bf1a84b328477073e4a4412f8292875f06343c785c3051e1a4c38f8bbb075d0f062e18bbb155509b61e085c310221c7c0c6828f073214f4029920f111a216c9ae86930c522eec1e08791063a1e3c2e184c109460d645728911158e1a8c15482d927a607440e785d30baa07ec13691ab0dc91306349862906b2483c41588c326d22772251c567078306343c8831d0f1e0a3c34985c30e3e15841e08bcb16be0a141ac87aa87831c7c0c685c3051e1e4418e85610a7a2eec1dac4770d260ed45678ab5050a56cc1b0887913ba49ec8c843b58d160d64525828514610ebe572868b14c10e2e193838485bf179416f42958492054414a42938d4211dc127c4070ac210f20ebc6bd15b9014e14985c3031a0a3c31a871f0e022c8c5c98559073226dc34986390c6e17943a9875714c2014c5d9848d0f7a1bf442c885524f620fc39781d716be20cc1fd8585151a1eec20e92fb0986093c06483b50229014e14985c3031a0a3c31a862b0c5e2e4c530934f0e3e1c0459184c1179615641cc84b700a62d7c1d780af288a4b9c75042938e0218ac2e1818d051e1cd438f86ff0716128c35e86272b72189444083b1266e13044ab87910ea61d643ab8b810782073c1988e49238a0a4c5b7850721be17cc83f42938a2a4f0c2bd92ed05250f064ab8b2f0a2a15fc1e0847d08fe21ec8da85cf0bae43b21e0c6e707ce0f042cd919290f711f423f921b236a0e12260c399091e15243ab84ad10b220fc8b544a38d2618bc58f8b8f0a86123c1cc8757095a216442b927b107e230c3978985098256921c5c28f031a18bc2e184a314520a3c0c6862f0b86128c5ad828f031a18bc2e1870109462c7c5c78559073226bc4d58bc70d2618ac39a871f07f61d643ab83af071648fc5d787bd10b2215c93d883f11861cbc4c2841d09831db41348a06871719cc33d838b0dba1b7c870847d0662486a251c701051e170c2f2871f1102235c43d855909462eec5678a4b25ea2d22251c6bd0946187438088810ab20a3c1cc87350dfe1af43158625266e56e431385c3031a1c143ac875709820ebc29990e1227e19cc3438237029a1b74882926529e2497a260c61d051e1a4c2e1871f156a1a2c51844a38e0222042ac828f07321cd437f862b0c4a4cdc2e1818d0ad6162c2608b3d075e1d6419390e0875f06343ab8759051e18d425183ae910b02544f3487b8b862cbc2e186ff0d7a18ac31382090e02220414786930bca0fec43d86df05320aa451e89ef0d760924900487b8e0222041fd85c3051e1a4c2f2871f0d4627bc2af83610eda231408b8a3c8e030a3c0c6862f0c56170c380887b110a2ddc5e386bd1219221643d828f031a18bc31585c3135a2e3c35e888494571a1c21e4885a8aa22124d6c87b051e1a4c0c6862f0c56170c2f28545135a1af45ad8a5d08021e4418e84770dca0aa4503811710f256ca4d6c87b031a18ac486c7912cd121ee380828f031a18d42e18b93179615145af95b3031a0a3c31a85c30e022f2c5af86930bca21e45308e990f572eec5724701831a0a3c31c862f0c6a18dc2e18705080e1c045f78b8f0d42243451592d3285a4a442b09611175e2d6c27889a9135a103c43d87aa94570a3c0c6862f0b861c04514490d851e063431785c30e021c144869291145124360c6828f0b8618bc380890d14531e445ed490d831a0a3c31a85c30c5e1c045f786a1171e101c38292d3285a1584b088baf16b613c42ae894510f702bc52e4701851e063431a862b0b861c1437f87010c4a1af45af8a611726243443d95ef25a650b42b092e7176602bc278855d128b396c2e68eac921b1bfc31587010c4a1af43828945252224324a2c18d0dfe18ac38086250d7a57bc2e1818d051e18d437f862b0e02189435e89bb136e2e4c5308b5f0cda101c20786390c6e1c14969942d0ac258445d980af09e21eae2ce855d0392072c75687ab0b9621442388ea890f74a44af74701831a) (q (ReplayFast.packedGroup 6 0x118c2b5920288c7118caf48ac288c71614558440386d613621ffc0a1014e1a8ca9341ef808e07ba105c56f0aea2f3208ac419039a21d41ff811515c60dbc5ae856d179226cc4da90bf02b2082c52f92e7015e518408a8ae31722082c708810317762a821ffc11515c607141ff840308c62d7452f92e7015e1ffc743446397e61eac2318a5e8807100c20c446390f6045457181c507fe10645ae92e7015e3a54201c55117210ffe4d9856d179226d408a916715c5083687d8dd7030a3caa105c4190ae62d7208ac11510e9070e1169266822b297c08a920b17d904561b2824d083226c435a8b5d0ae602bc37e820b041a216c5d884ef0e8a0edc431884908b2116c231846708060ffc08a81c289df2d7420c857317621d141db8419172213bc8f8485b8ada44945e446fd8ada2f245ae80af0d6a0a5c3fb88930dfa44945d8456d8ada21f4450885b15c605541ac827314bd216e9bd88748adb106442d856d16b9216e0a9885a90f70dc443ad35108311ebe09f93948edf441479084a9222910663b7887b15c61ebc0fa841917922e4424785810a8e147443e88a106b221d243dcb9103ea10645e4876f0b024904b038a0890bf0ff498a485bab8a2e423b7c1f517e60dc43b747af83ea10643d74859a7024bfa409c69b06c21db220cc4190ac22c8434c9347172221644098ae290b310642b081c510b22e4459089b513660db45dd9241217e2a84a5e8a09279a587242cc419038a0d8c9fc87ab17e521063128103012a563446347ab86d6297a20ccb910aba1eac5f9884116ba162c5d887430ad6106457188592482282242ccb9126d222f446593a914bd10665d886b70e861064467835906d24d1c0a88b8490831eac5f98859108214dc3438b910a1a216c57148418f562fcc42f8b911642216442d8ae302b649044208a0890bf1eac5f9885925a603ec5c8855d10b62b8c5dd8aa1021e58a242dc55d06b2446a42cc58916b921062ad8095014a37ca3d5c7ab0cf61d2ca1b47ab8b1a511c91f853717624c445ae8bed07960edc52f8b5d25ce161497b476f8ede1d2c3d58879109220cc5d88b5d0efe1df48ff8a5f0ad616343558bed17920edc057840108b520ce3a5881b8b1e1dfa3ffc35906c22b8caeb8a088fcf1004b2592d708b51f660bc8dca8f9b066474b47bd8f1207d23d8c23b05611eae5f9877f0b1a1eac3d7c15317911eae2b5858f0b1a2ec45e48b5d0ea71254ab445c387ca0f1a0faca4f0f5e1eac569815106b2093413988170ff222540fa8b4d2696170c5a68bb906e257f48ff95e917ba2f645d086c9277907d63d58ad302a20d6413988a111aa205c3fc927b049a1ec44fd87af03ea1f645f08753269a1ae41548b4d273a02bc20c85892696467c5d082970e82072c104822117b20a84ac78aaf0ffe18ac5e987e727ba51d23d8c7ab15a61ebc2438b7e8dfb1d1437e46ef8ec2573c29d451f8afe147a2e1c1f5244a170a28cc6f70dd61bc437c88aa84e7093413942b38bd617a4329428f918a49ec9b641f58f562b4c1478353151e01441ab89fb05664d345f082b7064e1ed43a58371061e07d40fd833da3fe086a147ca4f067a20643d58ad3051e4a3a19ec7ab15a60d643d58ad3051e1eac56987bd17c21d2c15a8a8f0dea1be437782b317ba225c40c88c7149e0934357833d0d1e1db43d8851906e22ee48ff86592bd22d345ec8209117e2e823dec2b326990ce61ab869b04962064463854d02aa1db4377833e8567293c46988190f562b4cafe8be10d720d9c1598bb906721ef48f243398dea587a159c7ab15a657f45f083670d7209344698819118e0acc4fd83390dde1be437a87730ad61a6c1ab917d0f621db40a783f90a7a14da159c7ab15a6223415487cd0dde0acc15a8a8f00a20c9c91582e9070a2f4c349814310de46423e6c7ab15a657f45f0836710321f3494748118e86161c3b947cd8f560d6456947bd8f56055456947af8f560a3c56947ab8522492a3cec2c504ae0d32148c36d05211d4e3c38be08e6b4c4c9aa4291a48227ec1b08291149e2d3497396248de739d40cf8f868cc348dc465851f0a3a198437987728dfb1acc45f42918dfa2d34afe83630e6a2f7492089fb057e1434148936916fd0a4646288bd0ff248dc2e18bb90ea6082452786ad04920a423a9c74b2bd2218239ac67d27251c0620089e88dfb2f841b58a4e8c73043ca5e93b08c6f1afc5b846258abe1a6497f45c38a9a054c2e1851f08022d3230ec1031db9170e2bf8b4c89874d5c15c93712ada4b8a260c07b0049128e3b095a68673092c1ab8338883b1bec37983671036479220cc36925350eee35983b70bce1ebc44e8893108a51349de428f86ca293a136d1b9067d097e1b893f8831b0dc41dd4051831a097c3c880510639014e78f84ab2205014602986ff031a09b439f825f09e21e3c028861d2bfa0dc41dd877f022615ac921885f2446571cae281571561014612f826d091a06342788053051e1bfcafe837124161dfc3be856b0b1a1aac5a2805117850e7e01e925684db014c1b886ff00a6063412f879d063a49fc3bf858f0b1a09b43c78b9884db0a3c3498053031a097c3ce831d0dfe1dfc2c7856b24fe17943c78a4316722eec1cf8ac284bf06343c8805304da097c1e0d5fd16f909b602995fd031a09b43c78a3884db0634136878f1655) (ReplayFast.packedGroup 6 0x1a4c5f44add86be0d645384ad394161e3c5064a7794ee2e4a54cca9919512a8655083e107be34aa550d3c51a6d2a7e2f485ed293d2a6664d8611196d2a3e1ed83e11a312a3666184a91881297e6048c0f09522fda52ed4a9187d21c64388cb694ab297c6714a4f86c20d644ee4a07aa72027a4e1c3f505a5266e12288aa85a7090c15942058bd217bc5274105820a0b4c12282050d8a19dc34085e90cde17ac19386531156266ca47806b07d20fd4a6f89e323d2270c65f8cfd19fe33ec01f86e314ba0dec6668ca1043e4f2c22680b7184d0b4e08282d30d02281c1938d0723d2270a503c105040a1a0433783270552523c13e49c3938649b24f1c6810cde47d24e1c35d06ae29c24d5c06b08ea02824cdc5e90bd609141f786529333316c60d819f18e526061fa82b28a0708d4914432180d601a41594105840a0414190870b0e32140c45bc379061d0c8645b82050cee1a0438c866f0e0626041b686df05ce09f454687ed188e27545528a710d361c841904981840a1c2c38c830f0cee17a433785eb0dc61b7c1f982390ca524166728cc504ca3042281c5eb0bde140a45fc2390435140e156821a820b22dc10287190e060b9c1c289850552041428189d4820b1c641c289850d0247a438188b705ce140c38188b70e320b9c16982050bd22a644828a71142a1a6c39483571a0e32fc6508ce90db608a409a8cfd063e03344058105052a26042fa48b7840a17a42f788b704760aa4100451f8802147a45bc2050cee19bc4d5823f116d221621783a889af17a42f780330476494410043c78bd617b426b83c68c77184431d42d38c56081433b866f0dbe17a44428beb13320b4c31588bf04092216169862b040a17ac4cd89c3110a2fc445fc9e32945221616989c30c5e081438587190bd217ac2f78703055a0aa41009229117e0c3c1b68ae705ce0d5c941888493c726140a094e30cee19bc90d83f10db9270e3158205135719dc33786de933726ac31789c085a718ac10286770cde0b4c36f48bf941a18bc50342d3863218ac102870b0cee1c642f4866f0bd60a641208327065a0dec15482af06ea221436e88bf24524a84169899917ca266c9278a0324ca0fc41ae8bd519a616fc65042d3938618bc43f82d3140d270e5068ae705a70d74169499b8bd2266c4cc80e304821c2c38c87110bd61c0c1f2924f23322da41c849858bd617bca4593d490e352dc64c45038fda311a190ca810d162852102c32129c608144c2867f0e2e17a42f5864d14aa1ffc67a8d370f1e140c65b85d30b9a34f4299854d1799140e4e189bf138217a45f58a550cfe19bc2f78135290e4ca45ca85d11a3e4a041cc8d31292a2c94066844123c24d9c1148cc6864326142f485eb064e193452a8320840b26142f485eb15ba08141938aa08643526454f42058642081456e85e90bde52940388203151d0c8638c87030642539417443218bd617bc38193d5043608cc3da4205930a1e3c5698205064e0b2456e89e31a3e33d43ff83d902720c842ce880f10e2140c2ae8399177634f45928ae70ac205440b08c9695a726142f48ad2840b17a4102898515a71e3c5f5420595ba08145694a8d94ba4f52102c70b0e3217a42f781e5295a523c10282ef28ea347c67a9241061e0c4c4438a8d06c61fb48c78c5915022afc51e82cd22e12b7652a8984951b12a462c87ed259e52645464ad3930a17a42f58a8f154352643268a9f98b21e3c44e4a8f930a17a42f5864d10f6526c3f692cf151b4f54036922894ef1e3c5ca4a5f988a12a466f4a5d847248a2418c5eb0bda20c252ac5eb14aa18d43168bf094ab17a42f5952f17d5293e11d820090cb12544324815ab322052169c2b50e62092c0f592b5252e0b4a514ccc50be6346a504c67f0bd219bc2f683eb13f7110c1d649e9994e30240b38c8493c717ac2f4864c936b08b496249b3a94604524d8c0f32a0126b611a8382930b045434091e915ca17a45f485eb17de18bc32683591a0d260e61c8d13051a335a49bc2cd059e42223d5c7ab03e924363a883731035235ea908b9291ab27043c88982917f1a048f448b78dc622ae1f982b2913b2a940818b94911b22342e085bf22a5225e3c887930229223683285bb20bd22165528a990c5e2a7a440c6750cfa1b7a43dc78f154921d63c2885b8f0e04523ffd5ef26a207d2148d5ef26a20a423d5c31d17011e5e1f892650a251d1e3e7818e8433008c10c83c480c3018402f803100660194481924f22f6255a397c5630ace11dc9dd42c38586460a37ed1571d6211348a746b58e96462a314c749092e15ba277c6c10e8e56e226cc05900ba143a249c3750ef9119e019954088c738248ef8e068127119c2318093092613643b88751116e13ba2b7c043008e13aa2b6c937126a0092277d42d0b1215ac53b8b2b02062bac49a893724820db44f190bf012a52f49e68d6489b3024c2ba85891695124e2318467012612462c385891671024e04981e7976616145af409381262f7c2b98b5e812726e44de856b285a2c8c2af809300a22a8c1af86251726231c08187cf06da490485f8a0b029e4e2a049c9b9137a15ac24b836d2772485c85f408f8206189446387cf0326023c049818f1186215c462927b0e561a641cc86290e5e4c2c25a822b07c2079c2488493026e1e5a233c46315ca1624558446386e2)))) (q (q (ReplayFast.packedGroup 6 0x4ca43e14a098cfe1c5c2998b310a9a34e40dc8c6a8f1b03ac3c689e1941252923c6c0eb0bd62a7c98f878d02330464697844d1a4d1e3607593290bd64c7c38b870b09c217d43e184190e1619dc3bd81050f1a2cea20cc0eb153e14f420c47c38f86523220cc6810e3219bc20c835906c22ab44f0834506f20a023e1c7c3097212ec63247c39a4612fc63445f5827a4e5220cc6770bd219bc2f58b35166e1a4c394876d118a49ec2fa862b0c5a18bc36e8418875318c43e180eb0e161c5c2f58cb3187e0ea4655931f089e32a49948cad0b56138425c85e1166527a62f485ed00f610dc999830a8fbb010c0798212875317a42f683eb153e0ea4657842f0fb918c6075863113630faca5248b7987e32bc3eec18717f91e2e2e580e110d118c63e180eb0bd21f7499b878b0c6221ae91994a48c6319dc01c85e90cde17b42e485cd294a0eb4abd805d079a282420786dd042603cc61d8c7118ca319c634802902661b1c22680c30c611e2e33b870b0e2e17a433785ed022652941d6957b265201ac03783cd2466103c273951b0b3a1b7445b9437020a26c44358c511a5634b425384bd0f1521ae01c80c3089a11ac428886b13d2314c69b8029024e1b1c31849e9822604b425e85c30aba13ea4d8cc4f1a46349425394e0916f1c2c33b859b272205823eec0eb26521f723f2c5e90bda55ea3eec0eb0f071e0ca5246318bd217ac5a98b570c62494a3c1c3ef196e32b465586770cde52843c147c381d6145e07685168b8734f46358757097a4fea28bd4a500de042a08cc44f08a23482075c0eb1a360464626851701da32140bb8cf88a2f046462694e518c6505c28b8ca681d7046462694e50f86321407585c3194e172468e81af18c51f0e2e18ca702324d0462647838dba1d5c36384188a171c2c38b8043008e139a107c04126c908261f8850a81d7046462685c3194e050c07582090f0614a464281d301b2034c1078c2b0356318a3d3c0d903a51e0e08c8c4d0b86329c104867f01e1170e08c8c4d29ca170a388c4310ad11bbe43f8ac5076e2aca2e1cc630a2f04646268197033e321419a8c2a89af050c43744cf87e253b21e3c5e90bd62f3a104c3c70a9a0822260d5a1013d082610483c78ac6346a1d9c43121550e4606c809f0032505a104c55703d103ae1048d1b072232140758175181103ae68e82091a360e4464285170cfe1c5c2998119189a00c4385866f0bd617bc2f683b3008201e40688025087a03ac6318b71078e19ac27543c78aae2e5a1d9c391190a34740d98c2a872319fc38b82090a660464626839118124a74a4243918412346c08c8c4d26820604653433580822c4210fc5eb0bda170a104c119189a0824653821f2682321210fc70b0e2e1c64381814f0dde158a107c1430062010c07592b901a6074a104cd1d0412067464242098232313401881a3034e318c61580431361046610783350412337c08c8ceb0cee19bc10f8d1b031233e219acb631812036408c933903a648a445b421f8baa174c68b8d190dc61b343ad81148413046467585eb0bde083c104948b199d084e2f785ed005e130208cc1190426329a08cc11901c20ddc68496270e1619dc2e787831a39084e109811902f205f4604886d1a35084e642816f19f1046608c87dd00520cd4667803d0722084c66f82210766329c097821f051230ac9eb83c7076627a21e3c21319be0cd46678029007a04643ee839104420ecc653812f043e0a249738c2a843f345c366821f25c90ece1098cdf066a333c1bb8d09050e19dc3408d170e3219bc3718cf9068a1b341ac8a208723345c2f485ef019e030c0648cdf185630249b38b4d19f2330412e93ee843f0f3410f411982320cd611b9228843f17a42f595292501084e1bd820f994e05ec67c4119999e1c2c33b811905f234245a582f91a121f942f485eb041e04bc0998ca71a32133ca8b8d150032084c68f83f52a51084e109941d1855083e17c8d090fca00a42f485ef0722087c1078d1f078e2da426b81d5198200cca47823d04024c6c67c83351856030405e83b2866b010c2f585ed1362321419a887f0c22345426e83ca89af508405b8c2a841f0e4417c8d09027e010c01e87e5048a135c66081d52842083c6158287016a337c00480792a7230241e68b5d0f4d135e12285e90bde00cc03988ab079a345c3d380c9019e0ece604936719bd087e2f485ef043e08846608cdf26ce2d8c6044391827e010c2f485eb00d60e4410f8221044a330466f8d1f09ae4bca1c8c0bb00d600f42f485eb0f4e0f1ca948d1e8233333c01e87e50f8600a438587190e2217ac3818c63062e049c0748119096e0dd466f822116fe01ac05d8b5b07221e9c6158d1505120ecc9e34b7f96fe0ddc615819f194d2d6e38587190e2217ac381806b0176035c1c88b5b0f4d2dfe1bb8ca7032e4b6c6424b71896e17ac2f684bb097e3464b3f8d1496d300f411287a696c7061467c48b7827a4f52104c209116d2d7606480bd1a2e30ac0208826916f0c643858719116d2d6e68b83d11a292a3e03c80bb01690f1e1e68a8f07aa0f1c68a4b558e321c0c17493ce969b01e4a36478386c61e0a5a5cd1d0f071e0c3b88104964302fc0658c24963f08e44554b1d8c5e18b408a4b199632065c0cc8c18963331740d58c1e962300c42f785ed010203b40124ae38d1e) (ReplayFast.packedGroup 6 0x30e42f785e926ce30842f985eb184618445f1830b0eae30e20eac0bf151e0c64616805501620c2c61c85ef0bd24d9c61085f3005e02ec2f583f103aa0ee4611861113160eb20eac3f100aa02fc5478319185a0e1c058830b187217bc2f49367184217cc017804d01761c2c2f58043028201cc11a8c230c222d440ea8829073a103c24293c9231620d461b81050b060ef20eac1d50096544a1dcc045075b46644c243198bd617b4335430b87e61b6a075c387077102c659093d7174d0156075932901d617a42f6957b01d617c42f485ed29ae015203cc5e90bde532c9b38cb880ab015428b822500f216f4058830b00aa0874914430b8616532c630819718f2067c3d08c2286170bf46218179180101e602a85bd016253440a28cb927d20bf45b494d119720bf41158c5f032e31da02ac5bd01d617c405885e90bda015403c94d7028a303c9f48167191501e602a80eb0be217a42f68c53075a10dc5048c0e80ab03ac2f88a9f0162071ca5080eb0bd217b42cf80eb0be22a7c05880790be203ac54f8aa10b7a145c2e1846b061602c409b831913622d2c318875d00aa214c0b38b11189e55b46434b11953e2c440a2956f17712c466288c3d08e211343658c170f4231123aec30b016204dc18c863100aa214c3ae49b18be203ac54f8aa10b7a145c2e1830b016204dc2f485ed005201544298a0929ae1d760758a9f2ade3032235c30b016204dc18c80eb153e17a42f694a5075a01bc21b94d90c620154429846b181a059c0bc8bb88c6300a401580270c622fda185cb9f05fa52c203cc0bb16fe536403c830a8a2f1d7428b8c148ebb03ac58885f08b7b03ac2f885e90bda2f4c4d885bd29ae30522dec0eb0be22f4c4d880b1171e2a7c55085e90bda0eb499b840f086e302c6078c0d180a00fc3ae85bd019a2f54a728bf700522f3a5eacc0b007e303c385871709ce2fe425e8967000d2f4e34085e90cde17ac2f7821d17a608c41158225197a332c69f820097a733d4116822919ce331c5aa94e5130926c64d88517816203ac0bc816718b2145c64b49b1936202c45c780eb0be22a7c5508a090162031401380eb0bd2059c99b8a9f0bd217b4a5283ad00de103c5dc8bcf007e52c4a728c4e979f0154429956e977331449f48c88941305e405849b1816203ac2f88a9f136205e4a6445c38b8603aa4d8c0b101d617c454f94a500de4fa40b394fe8be303ac4d885f093f71d6c0fa47e5848a4932318cbff29a230122f8c0eb0bd217b433785f10cfe27ea2f8c0eb0be2529402e85e9266e1f9431880b1006a521c5048bb91793323c0b28c54977305ac0be8c3c94131c5c38587dd09ce2ee45b3855d14112ee65d694c702fa2e5a5d6cd3302fa314a2f8c5f127d22eb25d8c5e90bd618d4319898a97572eac0b581691a012ebe9b382e6975b02c407586310fca2eb40b58a08975b02c45d5cc8f030631fa2f8c5f101d51f963f280ea974f032c0628c02974312f43d64b9f807e00f46684b978fbe34925c8c78f16f92e3e09b8b81826a33c25bfc0cd29f92dc65bd862f16f129ee18e8a7a96d3325c0cb8c7096b734dc8df8d2895374fec5d586330c5e2e9a549c5e90bde4ce4101478d8bd62a4c5ad8b1d0c6a2a6a2cfc40f075902c605880eb0f1a26c42cf486b8d9221aa5a1c245239921ae3ac81148f1b03ac43580eb16861e3438586770cde17243bd81050fca2ab636e88748f1b4ca42f485ed0f1a55ec556478d81a653d43c64b638d8e52523c6c66f0cfe1e32504c66f0cee1b746968d3d141234ca5aec87502092d6e2f594bb15252d5e1bb877c96a716ec0fa43c7878e07d25a6c13d03a52d0e4d880ea955b30e433786770dba30c46178a098d8e27a63ab811493c31c2c33b83790ef9260e698844d1a51135e2e784d6910b17a42f584770c991b6e2f485eb0db64ada426c58f03a51e36221878c8fbf34cc25e8c6a8967123425947838d021c643378703277e0a041bd82e887531b8c32640b181d60ea405884190c62167e9948782883331cc5fe8173194102c61d480eb016227849948a9f0b861f7c2cf94a529ca48cc2ce85c90f86046420c459f81d6170c3db859e8fbf170c994870b0e2e13842e4886a8f6f1edc0b7816d180d1ede5fb81731891170e2f493368b3f03ac4f08a9f1912321c22694a5190e03ac9948c8b0e161c5c035806f0fbe546c2708c93097210621dfc7170e16139c69285c31a6502c607585eb263e03ac1d488850752167c07585e90bda535c99487170cfe14e44f4878d14122ab41e880c3081e19dc054870b0bd617bc3f294a500e248cc2ce846b10a221345a1881f0f6e528c1bb877d0b36086c25b83bf2aaa334c0008757130602c25a1c54d168d2ab62f485ed2af62ab25a0c13325552ab64f48c8f0e2e19fc29c81531a7a17a42f58b41168618bc5a3459f81d618c44f485e90bda2ab499494d703661c5c38584e11916321c6448c8f0972167c2ec8b32969703ac588c5e90bda535a556cc931a0a17a42f6817729ae34e24f4c5e90bda27a41d68a098c62322421b8d2d02ee33f24f4c5eb263e1134442cc870f1a10dc692817719f5207633b85e90cde17ac32682d30dc51e362f485ed075918c62f485ed07d622121d4c0eb0bd618c41d4878d00f6207498f81190e161e343ee87170bd603ac98f84eb13d228242f580eb263e)) (q (ReplayFast.packedGroup 6 0x8d41bc830c873b09c498c421f86e2206a107c56915b6158a05dc0bb227a113489b40bb88a2113c89a404d912e0f1a025c5332a3d000e001867f0e2e012c026820f01760e742e785d50bae14cc3e1821f07e61b6c44280d12a3e084a10fc0550e2e1c2c27385e929462db45d4855d07320efc23b8b028177000c026821f215610c493184fb042602ec04f8677086607a227dc20f1309087e02580bb10d2140c107804d0096000c38c85e90bde1c0c104821f042234cc69287df0a2e4d9c18582e71a7a531427d8b668a2f012c10780bb0cde1a0413e87190e06543c1748a9283d3155c2a681e88a0701343888002841f083c0258149009a000c01780bb0d0219bc281851729a2042c13e8013003209048d280a08a2f1c2c025804d0006083c28185cf0e2e175c1ce87c309ce00bc38586770b9e1dec08285d702921a04337837b06ee09f41dc823d1282499443a45038176589a107c003009a42ac21892630096083c1bd8211042733940608c32841f000c02690ab0cee012c38581d58b9e11dc232404d8096000c05d804d042607541078055072a1c5c34087190cde012406880fd2c4e0ddc12784d7868a0582109c0bb00aa0e5433f87170cde10f406893e30a72547c69680c318650756026804b00061c2c33b87190bd217bc38181d526ce0bac10985d30b921dec0828c47077a0de41dc43bd8f0a29fa1dcc70b0cee1dec0828055072a312c3b88c571a69084e02580bb03a6075402580bb0cee19bc037806d0426207436e82b08427052c03789e10552207408294a310b5075600180bb29ea0752026c04b0e321c0c02694c505ce000c025804d042602ec00c809f298a1c2c38c81fb24520c4a109c1430e3217a42f78703009204345d781d4809b012c001804d0092083e1bd81d5a9d630940618ce0809b5344025800301761a0400c837b1169012e00180b1009a02c4001804b03aa0064180804f995e013c63941d5816231cc00180491631012e00180b100aa0e542f485eb0bde012c65581d5042601240228047183e030464e9367061621c454c898a83ab02c40258cab000603b443681d5195d012e00180b10095075661f81891941013e0bb8ca0809b32ac025c0c3151e307a024c02f0bde17b41074003809e075400180c70162327405d950f018e02f461280bb188a05b496d8c7a8007140c4c284d706160ee4104821f01620124026804b00aa145c1bd8cad19362a646548387097a0ef430d88350006544a28bc98501620dec62e42098e161c5c10484e689f701542f48a8d09520b8c62c94c70be62ea226bc3b903aa013c06380c9016232ac670837b19de34ac4f081050eb61ef21dcc04f01920ee40588cab018e33841bd804f0192031c4c28ce08773075405d886907e2013c06380bd016202ec02a83950bd217ac60f8c9d00820c641858503153226148cc803310e226220eac04f018e03240588055072a19fc33785eb03aa0ee426b85d7043e17442e58c5d193a32a46578cb30616140c25f84171532111457f44d7818e0324058870b0cee32ac67085cd1a5e1dec082877106f2342a1dcc3b90e161c5c2e5831909d50ee6282870b0cee19bc6558ce10b9a0b4c1d6c77b0dba2d720eac70b0cee1c5c33781d509ce13942c7810506320cd64188aac83ab013c06380b100aa07541d684d709f60cd462e85cf0baa1f0c1dc8c6a89f701542f58cad19c6173c2ea830b0a061f0c6998cd3082e2bfa26bc055072a1c2c33b867f0cde111423b846b8b8e11963bd8b5c866b167406380bd0162012402680550bd217ac19a8c9d19520c2c2818387097a2a641de8aff174a20b41cc886709f50cd602a870b0cee19fc38b85cf0baa1f0c3bd8533020a0ee469c8c3300aa119423584a9066a3152235c055035e11942528c8e875b075402780bd019202c402a83950cfe19bc2208cab18ce34846178d2b097a11ac2e483ad1a5d11ae69580551a5a0ee620b84a515dd0eb605d81af25b632220eac5eb0bda0f2a027c0b117fa013c60581d507720e762eb821f04130f94a5741d5809e302c0588bfd0bd617b491983c4809f2fe402781d5041206e45fa42098162517c5fe41d5835e2fea027c1d500aa0e1c5fc80b117fa01241ca8c13009e30340678c03073a08242ce85c90b9a304452f8c0f082212f41cd439d82922612104c0b117fa02ec0e9404f809e2fd40ea8af10f6e2fea027cc1303aa2fdc02a8bf901622ff41ca867f0cde030c0608c0d1806173c1858c150412013c1ce844518220eb42f98bff06f62d521d6c055095617a45bc855515e9013e1858c1517ee1c64381806f0292052ca578b55180a0bac607804f17fd0e760588bfd0176546a104c0c3181a304c0588bfd0b9e12dc25e8c0f029608220eacbf901622ff40a1839d096e12fc25e8c13181e17340ea8bf50186082460641d5896e02c45fe80bb0cfe1c5c19a81d5181a0eb40678539180627842ca439d873a0ee660680cf180602c45fe837b13090eb60a1951a873b02c45fe83ad17ea0304601839d061630545fa83b10e161c5c2f485eb0ad611442758b35166e18bc59d43ad81622ff45fc833517f606bc1cec4d71825075618c8c0b096e12fc25e8c13181e172c1f893c08163031405880bf17ea4b34a6c40b181622a3c5bf40b18bde02c42f5948b017e2a3c0ea8c31063230b402a80b10616) (q (ReplayFast.packedGroup 6 0x418472e844d20b51aee2dc85b520c10bd600482570f910bae02882ea827f04fca8882f48d2f0f441ee8dde8ca302bc357845b08b219a4366934a8c5b191c949460d8012554a01ac55f0069182e2a689748c1301ac03486548b2b0c349c1831089f71cec3a08bc4896b1c843958b74895f1c84396923a88bf449c74a844d225510ce7968e0503723afa216c14708650b5e1458289214109ae7388e6b050e3a520f5cb8903d61cc434b82b504960d3c135936d1116221c447918f0fe60cfc0b6826e84d70d3c12582b5171207ac398869708be4d5413582d7095e0cfc40b87ef030e09ba135c69708be4d5429e862b069e092c0f5880724f61fbc8b7826b04de0e5414c86c9011a105c5c98afd085a1b94b2184750cf611eca8544af88be4d541a782b503d61cc40b882d688bf0d3c12582b503d61cc434b88c5118622f43f78805231e09bc16b816d067d10b61a7824b03d61a5c403880524f61fbc461916f04d609bc9aa8299082e59cc57e42e780a20b9a05dc0c1018e355a032c12d025643aa031c4b50dda12ba030c009008649ca02fd12b1bae104c89140358a9a2c32019c72b0a8a4b84a9140318d421af423a802f8c8a1b72007d559070100262168008801b19b433e8282801735240bc8dfe801313ec005800d005e00c4007800908bd00c601980350c1650543044009805e0024005402f89f600348ff806100c6019432a400980121e3c057893a801f13ec00691ff0016018436d89a50c5a2652004c00900be02d430680310066399c70982d11d1500361b884fa8017018400580bb131a13ec90587df0229002e03080bb131a1a4c00680090016003c2b684fb00c601942ca920b078a19444cf802f12c6087e3a4821e805f18343968031005e00cc9de83b71122378c79d908d24720b4494c459580c2225c4be40bb8176018448f84fb00c601949058594817702ec03089350f1e24ea05dc061017623bc22fc78f11e502ee02f806500c2103c2428009016a18340188033017602bc7328e0b05a23a0a05dc0af0176018423086990c1a1cb435d800900be02d401a881b12120ad41a9824d270e58c440b8411185256fa05dc46100c2117c4be86bb09f60d8c05791ff0176267c2b5858f0b1a258c4b683b70a921f9a05dc05f00ca0184207848509f6002405a802f001e00d499283c50176104c6ac844b1aa1206e27d800900be02d41b7802f006a3a342098d4e89f713ec03089b90f1e2702397c7910229183603088fb0f1e23fa290c4950a410a6e3a5837324f9018627d80612bfa2702030c4fb103657f414d802f0066220c27d803500c6239c39791e90cea1834030472f805e00cc44184fb11ce0d743938911056a13ec47b82490d36255c2ae83652c610a6eafe829b09f6244401780331106239c27d869b11ee1c7c3458956853700bc0198883105257f427d88e706ba1c1c018803523d20db433a868712ae34342ae8d630536025439788d5052624aa414c4fb103757f448147fd8e962ef236dc7df0db513de081855109ee3d1205dc0bb1d3a3a8c2258e9a8fbf18d4317899e8f4b0d540f587a528251ef616882cf1b7d19ae081957889f713ec43a872b005e00d421687850cd623fc3de892708ee0a4c49d941912e253e42be835f11c61a6c5f347bd91e615643de89a50bce1f7c471824906ba4b7c46287fd12751f7e017803311051ef601780330fbe26548cd87bc8fbf1a7c01980352cb11ef644188e28ebb1d6c3ac915e8e0700ec96e46db8c662622335c7850f7918c67738da302da3f12311c1b303563dc230dce5d035e385a2fec5c50ef517c67de8a871ecd170e77495c31f8d16f682a95ab1dd1167e6b18edd02ce3b222cac033006a1a9432a860886770ad439985590d320cea28bc75100a20adc251450382a25854997433b86a658bc19d44fb8f0a254a216c051056e57ca1c4c5870b1224ba10cc5810b1224c2041c03d007250147bd8e2d010616546c0859f04321a8435291c50a2e3dd47d983891f06099446f88dd09f617cc7d5842d1f490e2606a96008433020ca0285030d3e08641c48fab007a3dec2cf80830a061a7c8e28f750b2a360420988db123609942f98f830dae3eca1c4c03d1ef6167c04185030d3e47147ba85951b0250141f286d90daa0e247c18fb31f4a09942f988dc8a0700e471694050a063eac06b91d08a07140c7d984fb0b79140e281859f0b2a360404180391c5a00f47bd82390bf617f47d28f750826236c1328f8301aa0ac22dec59f0b2a360446f80951241140e2cf85951b0200f47bd9405238a145c7ba8fb309f6263c49085f30a060e247d2459f8b2a3604041803d1ef6501435486a30d4e145c7d9859f07ca140c7d584fb1241167e04186a70d461aa401c8e2d280a0e247d2859f1f56035c242459fa80a00f47bd80830d461a9c28b8fb30d5216546c084fb082624822cac03927ae38b228bc23907d21884328450387ca0f8c7d584131f4908667d283e30711020e01c8e2d010601a4035803d1ef65014637821900724c7471642198432086c8e580850171020e01c8e2d007a3deca028c6f010513ee27d86cb1f05020e05a801d0036020c04291cb2b6a0f1227dc0391c5a00f47bd940518de31b427d86c5007a3dec01c8e2d046a035415894050d521b1c8e88faa89f74fb431187be88674edc02891d8878f) (ReplayFast.packedGroup 6 0x2fc6148c268fbf1f7c72b4c298192030c6a14c279b4202f472b40bf818a033405f8d528fbf1f7c8234129826a04a475d4c25a0521b1c8164c019e121b1c7814bfb98022fec6fb4c23818a02fc6a44c218f1e1e4c0fa49e58d8a21d43c789c493bf277c23089e4983f37e4762819f1d6d13be32a84ef00e5306e1e8914c87c7011c1f180729833390460bc19f1eb1304e01c8e24966f099459b4c0b8182031c6a1491f8076247a604c1a7033e3eca602c1a7033e3b0a600c19f034a3afa5ffc3e129dd2fee0d08e0497f30a1c1458dfc97ef1b346f54bf58d8a1ffa5f9c6cd1e852fbe1bd82e726ce09d400d956697db19bc33f844097cf368c0b98fc497cb369c7e4817320852a1654290a5044e4202542c229045a41da533c2cd05a241ea508ca67150a0d9c5084995857e2652452c59f02fe22925f1c74d09cd2f867278fbb03563d925efc16f02e635722cfd28d0b3d2f767aa8fbd033e38ea5c5cb8b0362066c0d68e16971717c40cc81971c41188e30d8623032e06747164b8997122e2a30dcbdd0c46186a5eece311e9a06e47e44bdb882a104c7504bd9922239b46a482691cc12f5624a92ed2c952f4e3999398979f01442f5874f285d2ef60a480e10c19147624a857b0a391a1e343867d0b1a59ba5dcc1db03fd2ebe19180ed028646cc98d88389753507ca2846238332188a5d3c06d2c552e9671a8fb7033e3d3a5d0c01f0032096a5cfd08b21b60b3c79546139d963ef40bc8d8a8777184c1dd4b91a79a03925c7c113253e065c0cf8e4497173f242e09010971316a42d68fc296ff05ac0b28f4896f305b40b38ede959305440a98ac896d32da46f98d6f02e236425b4cb692036061c76a4b6982da05d47a44b67808a08e40394b0d8ae60734af2490992122c325b1c18502fe3baa546d22d1e591f663ec93e71b351f663ec817b15192d462e085bf22a92d2e6e98f2302f2410a59ec269166f17cc4ff4b3580d601c41584b2183763d4a588cb110d9a1b248094b119fb61b1c7f04b0da10a09946e649119222398c1328d4c95ff1b248624aef876e1f9a0f5ca8113de07ac55f4adb805a00ac0138dae95a32b4488885ad20792b462d485c120852a862b9857116792a7e2ba9490952b3d7c0cf8e4695270dac5074a0386b223fa500d083219a0b3c78c49ff93fe28023ecc7d91e3127fe4ff878514050aee15d8200951f125c47d49ff94021e3cafe89fe951b3b7c0bf8d64950f06146cb4a5f8eb24782529c06f266128de11f824505d528263c88bb4937f56e44d349a9885e0e9a4d1c027018e4922214c6730cf610a4a939560933b1a3c3454993856e0b9a4b3c367274d254611d82e68d631ac4958492582725452051d5270145085e10b86472be1242e49a86e291fb10141c948e1814a029c44dc0192711223e06e8484907301ec0ae482b8d26268c47f47f381b60ac22fcc3b70b0a3a9a259c5f9133a264c2598967043e26fc43a882b12de24e42be89510e561fcc94592949057087c4df86b10bce50b4492869912720fec4158839107e226c462862511fa28dc0fe88e0896724e44a8888f137e12cc42a92372b8e25bc478c58d04bd12ce395802d005212ca447c9510e5600b4014888f10aa12ca447c8cb273a0dac478482b8d32157c50444b38aba12ca3f9c54513511e5e1ac82728bf31e5c34985f91056230c47f855d12a11e5e34985f9111e1fcc3cb88e124820d644854797804e00ac3cb8a37849223c24d4c48f2b5d268e93a85f8933b26a44ce878f13452826013802d2b1526a64d187852bfa26a22fcc02b005a1ca42fc479786c209ba004c0090f2d07be00481ee8587002416149c1801242fa16cc00905b11b9e00486e69373002452949b1801239224d2c0092439267e0049452932b002495e498f801246924c6c00924412536004894c9317002493247c580121f123f0c0090fc126260049198904f0024413497d8012521a4b8c009289d25b6004936a8933002424c496380124672466c0091199255e00492a492a7002493047d580121f5249dc00922c9211e0048846926b002490d492b8012459a493c009243d22e600488b8924300248d5402580120092039c00900e5247e0968ba091df1ae4477491b882635fa488c26704c63512484c26704c636c2481c28104aa094c0ae48ff8e5247f247dc75f2bf51b06360821a91ef00241f891f28e6b0d7c39a426185520982432c6b310c9235602888d48f4b092c3d248f3863a2e423f3c5770fcd0b861b282e0873f00ac1cf42858e560a12477c74317151a2e395868a85eb021c17a48e78e2610b2471c45d16c5107635c841c91bf1c949ae451b8d66146a16ac73305a903ae1e780ea831b1d2c0c648dd80a24cb2331c0510cc51ed602887b485db014417642e980a20ba239bc0510e6d020e01d80828c53164431448db80a24f9246ac2b723a5224602891849117208c8d848878e5645a2442c051284d220e1b5963a85ab0ad416a4871805a4bf2433ca9500a9216e00483f504864982429c0512a3120d613a88ba90632a9444e8a0d15a22faa3cdc1f5063a2ae43cd92d9146d20b624a84c726de21244314829862e0c3c07b94b49037002490b879e84e705441394807833238aa3efc1a5036e3daa3e4c6ff0e0a139a3a0cd7b082a3e82398cfa7089a3eaa376c1a5034238b236dc0470082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfe5bf817d1da9344e80d8f4902ca41aa681cdf32036059c8354c81990205a40c18c909903340c0b58c8092fb22ec31a48a792fa32da2e1cd6903023cda15dc5c3114e0aec6c181871d890aee0ba81711ab9081e15d82069a1b383c6ab816d1c8933be0b88cee83bf006c0ef88b49a17461c98c834899c7342c671819d03463d72685cfc71ede06bc8354d099b0635d40d78da6962f537458b4cfda972505a67dc0ed2745329e62780cd02ea2c42600cc01228d322e5f98c4f02e22c42352c6a504bd318e0668bf3030e313a604cc0920dd308e3bf87810e1e4e3a065c0cb184530062288ea897f7329c0b381651ac12c66a5580728d4b1a94a9e8b1894a73a0c0cf8f90859b0b3463146a58d4a2c645298cb305ed294e284858d16321a9403d816102be03e41b793208fbf1aa48db81608d4b142458c858d2432172c3ef85c5088e53a42848b190b1a172c3ef85c5088e0e5402a83ed27fe0584a08929d19161d7c352850f0d1205343ea836f196632a4362838326420ac23efc7df16324b0428447df8d8a14242e6836f17f617145298b192a4a4b9c3ef4bfba3fe0fd48e48c008fbf0dbc3ef8bfb25452f7636386cd21691f7e5ee86c70fbd33e606480cf01863522670c2c50049325e29486349633338428485cb0b8a2c6467c87770ebe325c2164cf98a122c640a385c50b9617346708cf927ae4fac2234cf9a7b617c258cc371163133c60c48cdf02e23eea58ccce10a1217342e585c519e232cc65493d70be2545c0a0953b0e960fb458c4cf18a1217342cf4c0b83d2201a58cd54b0ef90b361668eff05963bba4cccb191331229e45385c302d606046ad40cb8196302a677c18703123622675c16d02e205bc6e84ce99dae06146c94c178d520a025c7cb8f19d2066460b4ce99c82065c7134ce78446427216bc2d71eb239040db8ffc85af339c16b8e2699cf06c40d58f9899c314242e2858d1916547c61280d11966028400c90e3100d322e2e693b498773ed41348fba984f53544ab9558984b324c6459040914b30945888197114a1b3461348a5984a30ec36488a4998305a40b28f2497ef46a42f840cd819a1b245fb451180ba01642884a5387e2172c5298510980347fc978838297e730043648bf2989f339c6704c4b9ed2312c0cc81971c4530665d28ce9189e330460c4ce78d9a339a452c8a5162133a63668ba499cf1b1c8644ce1a1861b248ac4cc18332065c3668e26989f1b345c74ba5974a313c0cc81971c35313e72581ab1ec12e3e7b58e5703563f0a452c1971f59170e45285c2900f313c5c78807253d0b5e0d68e9084d70b5c1358cc12175238ea4a88e30d923382612d0631849338e80d81971f61337e0be818302d63b2266dc621062532e67b781b71cb530266048cb91c5d183e22383ed0c1d10d69948434992f4ca4663460f888e0074204860e811710240454c939926325c6e881671fe932760bb818b1b05324e0b48183192518ce64e86329937326c76b81791b2533467fc8f2502da3752667d0b3204e068c7be4c6598ca383a663c66f0cfe10f263bc66f0cfe111215dc2bb05d10b9663b904485770aec1724cc1851a424a65ec5290ac932ee1f6824f02c10b460b78fc6859b318c16882cd20e1304e01d8c129973068c75a4ca980e232a2659c06b00ce143a654c06d0a1d313e5c78f5c8d8307643604bdf989e417a452c8a71da6059c6b6459f914a167c5ef95df1d89329e6c381791d8d3276ab18dd502f23c9264dc16502ce35c264bc18102d63622649c17f1b1d322e6d281731f8d0b5e16b826a97f72fec0d28c64991305e40be8de0850719bc340828284ef09c413b8688990f19bc3408280990b32146438dd5030637d2643c17f03024472642cda9208a062c8364c7b80ee028263ccf1d02ca3fc2637cc6f18f205ec0c18f4a98f344740be8f2498ef409c365903c98df4114776818920d931b63399342962719b4b0d463598da18d45898d5d03163ba2636cc6d02fe05ec0c18d6c98db56240be81811ac52c4e0c495071b4918d66cc95071db918ce8228eed030a36a2095c6350c662c4a094c129025531a67768da902da3f2a632c17902fa355a631d07321460b3c7804c618d96447227cc27909f10f561ed83d52269317e6308c5f1e3a0b3c8424c6198be0b341658ef498bf41f478882d121a130ae014802d004e359a179c2f324521c72062c0c518bd304e01f8c12825730ac75c812b1db5031606580c498bf031406780c71b413176014802b004e357a601c05504f6300c66d8ce7167a32ea5eece5f1ee606dc82745f197ba17c262dc029005a3cba515c6751455315e3a5859498a306b47dd4c4fa0561b2c8364c4580763112625ce3d033e3d5a624c1a71c292e2e01d8c488be317c45c58e31036e3d32097cc4b1dc904a60978128989b098c4ff4c4b9db21b2c7764c49807e00f47bc4c45807a00e470c4c43845208c48114c31807630c2620c045046a01ca61ec0391c5530ee8148fdb032e3e02614cc291fb206dc7a74c29836206ac7bf4b518b5a2d4260fcc29183d30c601c8e1697ff08c45ff4c2d9eb606847ff4c2b826204bc0938f62985330a40cc81971bed30a675c81ab1bf52f765c58bdd034a068470a4c278d8e3e12066cdbd0d8e36e2062cc27018a03346dc4c279b2a03248144c239846392c05e8d94817f) (ReplayFast.packedGroup 6 0x4964817472791ae55e45c943bb876e0eea221c4770d42110a34ec0c925551a463c28b748ccb156c34e87f10d21148615a872102aa15341ac84950e7e1c9c33291a10a413b66146936e9daf1e145a34733856a1ccc8ca4ecd8f0a276a75fc78515513aee3c28b3a8c5b01cc49a862c8a330d642af85189d731e3c5594eb5ab7e205a759d10b220e12ec7c74665917a48dc46184950a9a1992464c351119121ee43d868f25fd3ac65af878f16c13ab65e5878f179929961af835914c929a61af835914d12f5624a873f0aee0edc9538bd510f222543ab93bc8d831b0417545238cce148a750d533062d1c9e15a87270ccd3a7e5d3838297f7083c29a4b6397f62d8a3e3c5c320b1146628c87c69b37366c0b4816f1dd9366e76b817b1f9533067fc8cc120892f265e48cae9acb536c65048c986ce23248b84b7986b21a3c395876c8c27184c5bc8d9b02ca35926d3ce7f04ed2d8e76d8d9702da3ee25a5cb4b16c6369c0bd8d6e83c7095c16281e29d3b19cc33d86dc9d373fbc78c816d1b953a666df8f0b02da3f8a65acbf3196a033273fc7610ce619ec203955c9ccf3eec0d78f649ccb0aa4b194bed80aa0e545f6497192e214e2013c029004e358a731c23d03fd36ae38c820505d91ef66b187bd1b55364e6c98e951f3a06ac8004d939b2639140d68e2a985b30b47e29049035a3db272fce5f1cc63e6c0d58e929cc706b40d88e2896a32d447314e579cae38dc0d68e2c9c274044888816f1e8138162df8e0496a32d447094e6396a2419c2d4905c9cc308fc103464b8f121e4450646498c9619240394e59a21a40340b78f3c9beb37d48248df51f8a06c472c4e539ca6405a72fce431ffe06dc7ad47bf8db21b4c3df4e078b7e381a72bc1b11c6d394e7a3816f222d392e40682ee9c9306940d88fc69c8300fc01c8ea69c6f3a5c80181ab1f3d38ce589827b0d4658cc42982ef03b22abc4064d1d8e1a1c6c68e4e2f87de2d9a713c2b705d1388e7578199202d38668598e890512426a3e6ce1903361f3270cd003034a391a709c5bb0b4a4182703c5a51f9138162dd8fc281471b4c0514dff8332065c70f4c2da69230b26facdf51ffe06647494dfd8b8240326fac19b034a390a6f5cc051c2137a6129967c9bc73a5c7cf819f20992d3e35e898da1221b923b7c98d05d1014e029876e953f2a7c5d18585169d360e1af8361139d275e1b0835913ad32e66c18cb9209529ae1ac835f14d529463c28a509bc336640ba8fba9bbb52f431a4ddb80da4e521aecddb06ba49ba6edca6b06ae273a029c053094a129c78d4439887244826ebc4f914db0374855931906291c2638487150621028e36c82a90145276645d838093a327444ec835b14d904be0c48183025d349e06e93e28caf01ac32b4d039a06349a6eac051285d2ffe09c8bfe9b831c341894dbd865a0cac03949cd86c227326d8c5bf1a65351e1329020911b36c444645ad9a8e16b26dcc78503e9369623d847500e516b66d285a50b5a41926d9c251004936c62da85b90b6241726d7c0ed1499351e2d08d469b4b45742df906a814703740514d478b6216e48334c659cba06dc7b84c5798ca396a4d6c37123fe315c4d6830c9a8b36947758da702da3f22624c5ad1891340e1b48d4497f32fe468182870516351a681cd031a9d2fe65fc816d1b5336a4143828b1c6536a671d82891fa52fe65fc8efb051238126d2cda51daa059c6b74da582f205946c84aed9af62bb26d1c7910f122e52606c055082e1044606481d8cee19bc40e86dc9b3b1afca734d959f6256f480d4d93836206dc7ae4d899ea238dc0cf8fb89b07360c0d0819f1d29360e7ce81a51c5535fe0a395ec9af70fd41f886e49ad301541ed83cf1a51259e35089669acf3ac40cc901a8557581c50542a5854a0aac0394d5f8ce619ec3714d5d8d421b8a210c4210dc5259ea0c86e2919345dc4b34859803658823e5c2b5031e1f2c3e8918f119221626a2c36b1441349e572836514c125fe4bf8789137931262d4905e98534a246938fb1033e3ac2579c1b31ca12a566148d448d0719c434184408c4707d418e8af28c37188c30d8a950346312269ad6130ac532d60b68b10994b34d465a8c75036a32926a8c8f303e9352607993a290531c6c414482f905e5602311c14f0c452a862ba8aa099fb15fcb1b46bb8b421aea1e3c32b078d185e3a2861685c315fc17049a981b233f21eac3df07a9239e0a187a688530fac4d444058d0610a21d1c405074520ae38688e68d8308cc360408f9056023a0c8c74d032135167378e1b035a38d269acd35033a06a46414d359a22066c64a4d2f9a7632c40ce8c909a4f068c0d38e2a9a3f06740d38e449a3b08541894d1b807e00e4752438d871a555c2754d1981c212223d5c1f50f0a1eaa68bcd43030e37ea681c2891b6532263c38793130d2bfe8658aff22b52c9e2ae854d164d2c5e68191571be6104c8a145c39912170a095c12b162d3456a8e8d150afa15e459d4d15968e160c5cd4cdfa7ae337a689cdc1082a105c86e4d039a0637742088de89a07105420b913c99e351bc986830e99bf340c66f816b0302364266fcfc902ea369a58cc0e516310b4668982d119be3ba40b48ed299bf337c0bb8ec485a3344c678817b05a1344e6898edd19be3c82689ccf1208205947fa4b7f9a262dfc7e481711dd5)) (q (ReplayFast.packedGroup 6 0x1d6c5a94cdb939a3bb478e80cf1ac208b40138be319b600e478f8f4107ba1d6c8f04cdb939a05d4b268c9c97c7380c6a6816d1c7105d66778d6302ea3b221cec4f904da0e147be92cd139a21bc0a58f41139a3bb46b0875b03ea192c7708f3528de0e72466c211193913e658994e7070a4ce458988cd0d4609b47be82710ec2038405984f895270d9c1af8a9289f338cc1cec9670f56368c770810306be3bb477c82891c0509b6136883901f2004c1c2832301b22d3442c82710a624ce43b0940317c613e435e839c97c709c41c2826d064620e499c80f901b221a45a688590a5e48147328599073a1d4466d8be29b3f1a84ae94d8daa6a21a23e3c64b0b6a3d42136c38504e214a47be826d139a1e2e10887ab1b463c840818ee089ef014c6d187aa888b1b9435e865284db09b458994f884db0e141388531267214a47be878b04f61a8c481801f040659f41238b13029e39945579091088a1eac3c48ee11b462b7427b826c8b871f1c2e18ee3030e367a13fc27f29f1306e0218303023e37f21efc3df07ba306a5f3c22d044e41e2304c0ed10710e767c2859884e31824138837b06ea165c7b587ed25d6007c0778f9084e30e7430480df169a4ce42cb827103c12ede72f85bb05ad1f0606f950e873b0dfc138c60904e205846f883790b2e1d7c3bc839c84e318241bc816104e23d82384cba7259d154e7798be702fe05a46c642719e7618241bc870904e24f5c2cb875f0ef24edc3f681610ac61f044038999062a154a3e0c161111a07d43c78bb68e1318240b08f730e1237c42c9c5930f82165a6f8c3790b3d1c267b98f8f0c120abc0b08df106fe2d3438482a9055e027c05386a1130a549a6f8c3791ed1059e3ac90191be2059c8344f738c120abca8782a91e7605847b0c56316f918267bf8f931ec23dcc0b0859f2c4e0ddc07085930ea21ffc8ff877d0c122c4c65a811513a233443ab95351e813e4ea4c8f609f230cac2c98751062f0cf418b4f8f8d7e165a7c3ce6529f20fcc5a14a95952a1b3416b4f8584361d441894f81822a1d6c72f4f7fabfa165a7bed4c507093de68dd83c49eeb04fc2f84f738b2e3d6c7b6837107013dbe0a9815115953db606c96269ed705847b4c56305a13d862cb8f5b86e20df277ac15314d12ede5db880698c33184887439d85a20e742b18e9983d22f2207ac123003e03d4a214d619ac23a622b2c75109cd0e761ce856497bb15347fa482597ba444c36490ac850f0a1c77a447187ae20942384f5990ea2c8a528c28b12cf259c52881f498d31d5c6344f2f83be086a533ca671e5d3c263f694bd276e4b3c03788b09d8f1b9437183e90d7a0f12649cc931e1205dc0c48ec69bfb192439b4c899e323fbc0b890fa92ff094c98c4631991225fa0bcc1790c61326e2e085bf1bca059c6fe4c69993631a24fec64b1b7227f27abc8af08ee09fe35e8f4d04fd0d6e6c1864b06b63b827a6c67525093d26b2889cd0c96574485849678f221e24531427f8dca1a8c4b3909104fd361e23b856691932af453f88c91475339e1188ce69ae3036c7a44181a06606046e24d619ac205cc0c28ec69ac335840b78d8699d333a40b781731ae108ae118822b20f135d66ba817f02d235ca6bacd7502e63d327a4c39d2ab9392e3518e4b04f93cee967810f00ce55fa6f9cdcb030e3c626adcf0b1b7e061c86a4d419e9206146f94a87830205f46a0418b831605dc6ad473f8e7e556c54348b1892e138c272874d1161365e7ab8f3b1b2d3d5e0b4817f1b0d299e533817b2ad52a1e543902e9e7705cc7dc4287850e3cea2cac7510b293c7e09c81311e3d3bc606080cf1d053bbe01c828b25c9378633f8e7e993b37447778ff49927435478a816f1fd130968a98f3f095244ea5becc25192632746f04947863a2df24a1c1f5063a250c4a38f30976f155c5be8547176d3b461ee83d122913006600844b089e3a926cdc44d164d05e60bc8d6b02ce3b420bcc17902ca363263ccd9b18f13b96772903e805700a40158ef0939b0d7c4e64ef3a07e3bcc7f94f4b87ba3d2a6bbcd771ec93d4648490ac9e9f0f4c1ec91349e970f648804f43807600e470f4f419fe6373c0b68f1e9e1b0f741eb9102807b00f401c8e6898f331e481e4ee5abea3fca76dd4f319412a1e5438eda9d7b3b949904d779d7a05e46bb4ef382ce373a6e6cdcd1fe2059c81e4d479b32351c8134a679d8e05a476d42cb94ce3bcc1658f0c9e770a2c7344f1d9fe23c740b68dcc9e6b1ef413294649b4305cc6d041df83b2077a772c1dd287d3b3e11f81fe9b37366c0b4817b1d9d366e7e1816f1dc924de49b8f209983366c6604a7b94f607d2799d09921f60a347434f3187ba1eb2797cfe31e160594817411da59e043c9db811c9e4b01ec31a4f1b9e3e0b3c8434f09a1aa3f8c0b88f0a9dff18ac9de8a9c9df7445c25e8f969deb51ac736443b9fee3c8c0b68dd2873b036c1ce843a9ddf05b479041e18e960c3418881e106793bb67808db502da3f5a774d4bd021e127c8c04a098f122822770c7891dc11cd604a87349dcf0d844e949cd86b22732770c791154909b65928ae70c4a0ad41364edf830a445a59cc35f06b2283a2c1c36106be27522bec4b9097e3e4a0f8c1f1226115e62c1857d0af22ce22c1cb450b062e626c2c0a52cea029a3f8d54702d205fc6c2473f9b7e) (q (ReplayFast.packedGroup 6 0xe0a210c6a108421a223e3c69f0d424fc4a4e86e48c0b0abc33e8675126a192436e83eb0c091e6e1ee8f4e8d0b19f434286751b5d0a7e116829f10120c7a2cbc5970a2e1662215c42b0ad11b863c88ae685231d84293945c80ef0a4403b87190d0207dc1a587c72a6219dc33788bb0bd617a417b806900d6194c370879b11c607123e3c07703ee1c64340834506de1ffc3dfc67713c60aa4a5696328f3701541ca93cd2a62331a31bc79f1d3101de03b924b03ed01f68c3807c89ef1b8ca7386a1279910be3b195311a4e094c18a4077ab0e1e6c0fb82910f7e0c8c06c897f17ae588c31b85970a6246b435e832305522f5c06c807b085e263403b442f8f4e052c5eb9677085e1eac27b835f1dc11efe14881f724820db44ec47b78fe255123c5c0df05611de6589827b18da482410147099bfe3fe2148c1f70522492a379cd972c8d1b5e6c486d71c9a06ac7b146d78332065c70e41678eb6059a364d4cd17fa32840c28c3e8c3b3a841884089811214c40af4591a92e22da1adc5290fc50a46ac3835b03ee4dec148435b9bba59dc0fb8de906b6164415787a1169a0844106861d1f2a06dc743461d9b060d7c3c88ee68b230d6c6ee859103ed16561869469043516461be814910de3d348f4435b83ee37a46ee967706de0d6c3c545658da21b5c44544f58da61b64445446f8f5e3a7c09142d7a61e11ba153cc57150e345a0cdc7c7033631447b242718d461afcaae80dd294d08ae36489e883ef08ac15381f70e1209c416b822b054e3cec0fb82af2a1e2df429393b70ec2273476d810f0ad2007c00c86a104b61a24a2e86bf07c30c5c3d543c985e21d6c86c42f18eb21d5c86942a784561fb413881f705520a9ca8782d705e24f5c3b087ff133217c43bc8da685e308ac0fb82a72a1e0b5c9db82a905e2154a18bc5532576326c70285bb1b410bc6115950f0fda07dc05b85f106ea225c53581f50eb61bcc81742d7a97a08aa114c2292a2908ae17881f701be2d341bd8379267207843ff827105e207dc06f8b4d062e08ac1bd8379267248cc154955926320b5c35f89e123590b5eaac86a10ec20f241d9881d1ae2166435e8594845708ac0fb82f106f60c5c6b080df10d22d341bc933924660f848ff80b71a3219542b28ce91f021b1c16b43e18ffe08aeafe81f705520bc41bd83171ac2037c0e9812510d22d3499c923304e21d844e688cd004e15947a087b711522084a2e87bf12ce1d6c6688bb917c63d0c1f0822b258d0c5e17881f701be2d341bd8379267207840fb8317117613ce15487fe862f4afc17881f7062e07dc178839d81be2d341bd8379267207843ff431790b2037c434837b06f24ce415489cd03fe356c62d95fd18c23b8478d85b1126d0bc60fb827105860c5c1ce82d109e6120463c93d70b22142427a837505e113d65338b531dca225c53544f384e207dc16183170ffe0e761688761055255641d986a118f227346b28d710d7e1eac6d18ee10b82187218bc1f704e20b0c45d82a90f350bee18b89ac8587325c2cf41f7873a07dc7b6949905850bc661084f31be90776383947903b90b0e1c081f7065a0cac161839d04e21d841b1837105f60be417882d10a4a1f243ff82d1076614f4372894700d6207438e89cd0e3e470495d84f4952705447dd89d19ea6067c71c4947940e24846bd84e70b311f2613882c303ee0b4429282f9073a0bc417d83710ec21ffc19586a3128e1b9442194e7291e1af438e859911b618040118aed1d8e1f224a3c32d06560374180843100360044a9c96510c1a0fc41f283eb2ae21f242cc42c3873a20e407980f910b207dc161831786e20c5a161c7ff073a20e4009885904e214bc29485312b2607dc3b0807b06560cb44a386e513a20bdc9e6806b0d4210f440e8599274a0b0a4e8c6e51086523c46d8c7e928f3694693419b8342066c7a947c7a06e3e340cb8fee873b07dca4c839c862f0cac3a58316873b2a4c13887c70b2207dc1ce859f267248cc1bb93fd1a3247fc3a586550efa32d458989d109e63d021ceca9304e21f1c2c881f72b2614a44a391ff15724ce491993fd1a3219543a5877d16264ffc4e683a7042244140298dd1221e0e742098af895732ae40fb4a93abfa1f1e3e387fe94a32b745498b388f8f1f1c0fb8c452c4e0ddc07080d31e9a583ca4c89cd1d363bb45288be2988b07dca4c8c4498ff0b0c2cc4c458b3e1f1e0fb8271235e14c42948859188a1ffcb1380e1128e518c7a6960f1cc60d6c62d8c610f8e3d22630c96703ea0d9456a4c5b9be643ea622c1f7235e2ae613885290702251e1bb86348f37225c6a845659ac23d045a98f1c890310c424044f3822a13cc4a344f583ea1e6c18e815115710e7663090b083ef3d6c0fb426d8dca503437141f78ffe0e14138826d073a03645a6886918fe0f2429281f7275a559c00e86a11d8e15942cc41f784e209b41ce838501b2074c7be8c7f024a2d349eb886924664ce40fb42e39cfa3e340d58fee83ef3d3437294e710861af484886530c0207dc7258c4519b61eac7708da30b76040c27a82e318b63c0c7888e0b01824b0a66dc9670f563b846d181031e0a38341448efc87931e7c73f83c898ff48cc9fa83c909f310c4a4941c38eb604e40e1439d84da0e147be8d6109f227341ce8f1d19b6034c4348b531e811ede3db8c7e96a7) (ReplayFast.packedGroup 6 0x5141cf80490e1619dc1dc83b3062e32f46d28492877311eca68839f009204ec14182a909010e7e024807708f60ee409d87190bd217bc1cf831726ce0b9c38586770cde1b74249c4930ffd11ee02482ed02750ffe07183fe88d7012438842ed8e3217a42f780770d924d9c17643ff87e226221dcc13b00920b4c91985eb0bd204ec169806f00d60c2c326804908f60e7c15484c1062d0e4634091e9257d04ee09d83910286012443783b902760e4402483ff246653b21ffc66f0cee1b7c47181150e16528c5ab87fe877304ec1c880490bd217ac1dc864c87ef20d4664822d19950ee60a186770cde22da1cfc049290a2fb465e43918276012433b866f0722133c28485630dc648bc3ff43918cee1a042f4866f07221b7c1c294d104fa0e7c1d984c918060ffc2dc439f8d0219bc13e86770dbe17a447194a117a227e41b085f2872317a42f5839f0c990d6e33b866f0dbe0d6c1c087ff06de4afa09dc66f009201541ca867f0e3215a4ac3807706b60ba499e9626809301241dc80e307ee0e4423e962d126a04ec4c24391872201221fbc0490baa0d6c43686c887971d5c68a43bda7d214ea1dcc0490baa0e441cfc80907090e4633b870b08d50126024866f0e1619dc2fe81050722270c556439180921c2c33b85fd0cde502c5ae43358cee17a433785eb075104662f485eb15be26b207ec7850209012602494e5066901261cf833526820e7c2e48049066a1a0438c834b072203f4102837906f60b9c4e686770e161dec08c81048723321c14194d113090cd60248677073e1c2c2e4877b020a1e0c07e8dab040a0de41bd83b9188e0ef207ec6770e161dec082866f0dc621d2024c0490e2e0e7c09e86770e1617243bd81050cde03f4ab3801902460cd427041199a0a1dc467b40fd8cee1c2c3bd810529f221d2024c39f0d021c640248bd70ac2135c1bb8379128101261cf85c90e2e1c2c27280490722050c02a83950cee17a42f585ed29f2193407e895707960fda07ec6810cde534c4a040498e2e1c2c27286770ef6041438c85eb0bda03f402483cb0f86046475d439f873e2fb42f089470ac90ffe2f585e90c9a0ffc0bf822b1829159618b839f873e17a42f785650fda18449b387b48c231fb419389408acb0e7ca428565130a0e7ca4285650cee19bc30886dd0e1619dc1ba877d16b918461cf94850aca036c0a285e90cee17ac3268f8709811596340866f1282534413e926313310e7e1cf87dd06b50e7e1ad80030c221a0c33b86810e3217a433785eb0bde1784294856526ce22ec176825d0f7e1b744c68c471a7e1e344bc839e931b22ec38c8375264205823dfc71905da17a42f587bf0c99159602a83950cee17a433785eb0dc61934471898d135a159452a822b19fe05ec62949ad8bd217ac5c1498d8bd617a433b866f0dc619346838979996e05ec62c49478a52159a4a0c6770bd219bc2f586e30c9a238c4d9493780b2015c0e9491f894a247a434c5d310d123366728cd5051230ca255c4ab00a917ce02a8cbf0be6341a112c8cd0462089466548cd99ea088c66b48a9acfa0812446c6810cde09f402a83950bd234046728d3d198a28a46264847acda2be241ac22304423362264c28300aa17a426445b980aa17a46038cbf166e341a2d8c5b9195a16c465745b98b7236c2410c5bf19fd12ae25284ab18a50e6602a85e9123225041cc895e873f32fc1cf8ccc8eef1584a67442f885e2e04656468380aa0f5c1ec8d2a8c2353dca61459797921e7ca8f456580aa0e5452e404f9756013a27bcd01195e05ec62a44f5847e0b9a264cc9919422ff459e8cb687ff0ffc656447bab0e0d6a217c139026e327a211d3d70c35046608c8589186d10665d68cac87ff303c0bf8cfe86b73594a6d8c7302de30fa18bd4f308310b6e33f8717246a547c6478c1102da3152138c18100ee0144138876329ca04fc46e4271830209c415e82db030201dc02894e5027e389a15ec0f3107109c613894e50b3d09c695f94e50c6906060c0835b0d7e1d7c13880db07fe1a84b2f427186b6060415e86bf062e35743af856905a209c4470431786b61d7c0c093d7057a1afc06e831714da0ffc16886a308460f844238c0a857b01dc35f82bd085e1afc27b82a911750af603d86bf0ebe05840ae86090a620af417688351bae13da215c1f5063a2dc21f0c01311510b6e3b0856305b50d6e2cb8076862f037421883fe82d300ec01c8f43186205a470a42db990232c463a817719450a466fd81851a85076e308896083030f840c08bf7119a0604ab6837e830301dc0c683e106ea233403b805103022df4379835b05b6076c1488d7f2bb21a0c2b442918aa60c5c4fd41db855a0aa436c8821085633740ed82910ac50d6e3da807683030dd403b805101da0d6c0b1856509ea32143da82db099222340fa87590eae060487543e1870224dc5be88cd0ad2158c35084070ec21ddc23d84411afe0f8223dc8cd126e2df403b856908f611d41c2832f828a0cbca9d810a8eef1ddc71f83848b3307d44bc862f12f513262648598926f2334ab68384919b167cac3863486b70d6c95f48b790de1b8a31bc8b70fba539431b48b7a9ca1642404c6770cde202436f42b380ba016c15948a980b2042a404c99b0dc51fc650680951649198e00f810a89bf137c26d86628fc71b4456b47c99eea)))) (q (q (ReplayFast.packedGroup 6 0x12402a8395015a331c02783f10162012c33f87170e32144c0a682e903d214cc40d81f681d3013c2678cc6815b012c05880e90bd217ac2158555015903a6058804f009654d49a28981196e03a42418d3081d3015420885b70c4502c60248caf0162013c0258055072a1424a9a9345096e03a403983f1198e04aa074c0550092260469e83db005a04940a3814d028231546798c6b01d208c4381412b80960124a9a8caf060254f40248baa815b154418b404f8092012c2f585e9009e16c4215404f809e0124453404f8092012c02a83950bd217ac2f6864d009e103c66384750616266c58f83c50b6210bc1fb81f5063a2dec59480ad070e21c41db80b1073632b2056cd230eb633b2027c0490096013c4cd85b103ea02b408cc0491a661d6c679404f8092012c2d780ad009601242d786230bd617a42f68caf1a6634b40588137009e55dc1f487eb096e0b4ca948cd5106a250a027c04900aa012c0fa831d195e104c608870b0e2e013c5b284e70fba323c0cc93d71865013e02580490c6e2e5a025c70b0e2e012c02780790b9615bc26c40798566011c021859d0a16076c03c847702560e645ad8559002600442f4894d12aa18bc4a5407983b601241598047008a010c02a83950e1619dc102813b18ee01e411281191762129466989be844b35a40018055005a34dc638891f1a51076e28582b3008e011402180490bd634f466a8d25172e076a027c04b056619dc33786dd009d04d60248055072a331c15980471ad2010c0018045005a142c1cc8b970256303420880791a56348448f8c668257011c02182b30a160e645ad80450bd624a448e831709e2334a027c04b009201541ca8cc7040a010c020835b009e04ac2088cab18ce067c617404f8082011c0248055072a331c1598d31187210444c1891480970a0c0278135044a11dc02542258cee1c2c2e584648097172c33f87170092012a09ac677009e0a0c38585cb0ef604140248055005a19bc2f585ef195e21d405886c50632349401f83cf05da34f436f83ff291633cc66a8225026a1d6431d42ed80aa012418c8d25079e00fc3628caf016200b44e1899b11562c7c6728cf3043a08fc09a94b325ca24149eb88cc825717ac2f4812b162a2c7458d42838092177c19a86770cde013c36e8391009201541ca8cc705060bb46988411108e21d4082858f0d490a0e027804900aa0e54663867f0f3e48fc659953d05050cd619a804e8723013c1adc049066a34f4696870b0cee1c6433785ef0dba21d43638105022a1df43ac8cf305f20bea19ac6770bd219bc2f589c307510c5e2f485eb297d0c06024828317910bb62f4811910ce15642a28b088413012469c85eb0bd2193469e8d330e161c5c2708d2509722a6a0a2c5eb0bd2193402480551a6634f462a84a90231013e02485e30e1619dc0a28477041250dca8f82ed00923404657804f02fe33ec60842ed809213da104c0490bc6051417694e5041211f42ee8055072a19dc38c85e90cde17ac2f7859b0f3e55b49f494bd00da0b9c32989b119b90bb602485e308ee11fc2ee82ed009219fc91f951f09ed0bb6024859b0f3e0a0e9f18590828b01242f183190cfe17a433785ed05060514ac89485009d0a0e02485dd16ba1c2c33b877d286e163c340828324ba05820a2c5eb0bd2193402494e5077e547c0a2956d0f3d0a0e02485e3050611dca8f8bc88507012433f85e90cde17ac2f6864d050656449eb899905f2528c5e484ab164e2dd408c8b6d0a362e32141c0490b2d051602485e90bd619341df94a3264d0126024805700b205142368282840b010c02382b30a160e645ad85e9040a04ea141c283028a24dc0244283828a012402e870b0cee17542e4877b103a279409d41458092051414182b3008e0114021870b0e2e17a42f5856f0a221f0c4b4895d12be258431785a715310a0e024801105060c0418b4283828a0124159805d050653b4176835a85070acc02380430bd217ac28594a112ba16645ad42059762219c4cb41458092011c021870b0cee1c5c0a2856f040a17443e1877b01fa25a2102c049028a1c5c385856f00b201749654145809201742e285c7103a04ec02080430e1619dc4f29437253a266209dc50b0566011c02185e90bd625944c889a1163a2d6a024c283028a01243e083bd066a0a0c0a2813b00921a041dc846b073e528c0fa820511520e421cfd4d1040a0e7a1dec3350506051409d804906160e7c3e085aa873f1c2c33b877b1b72041219ac1450276012438587170a1253b41f394e509d50a0e19a813b00920a0a19ac0490ac619dc2f585e90c9a19bc37188ab00da04ec0a2867f0e2e0ef20a2c39f066a04ec024870b0cee1c641bd8b5505d61dec6238ee102890cd609d804905060e7c024833508f74ce4455439f873e1b221dcc6770cde11ea1cfc04902760e7c1dc86770cde11ac23dc6dd07210ee6385867713860c2c2d5877b0f550e7e09d80490e1619dc337877b073e0ee42f485eb0c9a266c92d42838cde19dc36f828287731b7c3ff439f8cee19bc37183918cee0a0e385877b0ffd081602a85e90506132441085bf1a6e303c59e8cc2828b1c645aa82e9188e29ea09dc13b009201da09dc13b028a01241bd871905ce08144f084f2828b04ec02487190bd217bc03b814505ce4d9c18bc391062d051609d824108f6) (ReplayFast.packedGroup 6 0x14f434787870f1e2e541048b6115ce2c943dd9215011d0c6608a934710ea2e4c5918ae517661a641ac930911bd04162f085670a520714082878f0f0e082463c43178f1e2c92007c00f05e717842c6856684b74f3412d42ed82ae23ba007c00f05da178208bc8c5117a045c46586f127510b7e12482df2b52599a16dc4f12bc5096e06880a5014e186c00c8067024505e6711906682cf298c5ca8b61164a2ed45f8935f015e0fec1db96791189018600191a90fc6059c36b400f8ace01842f085290a4a149c007416982f21d6c5b1400f8ec2003c15481690dc907fe1b4836b144505a600182a92ca20e141c095430c021cda007c00f249601f61798a4e801f000c2b5876100fa05a40ff800f1dca0b0c1b180d1014a029caac801900ce0e14091954305b61c7c12d94fb0f0a232212dcabf15fa2cbc28c8a3c83ff000ca728d85259e043ca4c855300de01b403381250042007c00c83850de63d2c0ff83c3016a1d6c56d8c13017e096c3f191e1188608c4384416980a201f43b0831702d2066c18c861306d20cd61b5832f8f0a288a0b4c761026e53944708168864353943ad86d70172226c05b41698aa63734786838b00060b248d48375017e05a462586f31baa0c1c0168925044640947bb819f1cd10c5e18b819b001d0c6600180d12ab21f22007c00f0585066ea72819a862f04dc47083630616154c3ad83270de50c2e5ca8ae7090e283203ed37706da01f2180c58716610bee1b487a485e70d841ac8ecc85e30bc41e4911885db162c2b342db983e12a4625407dabce01f42cf42b386de490415f82b3273d0b4e3c7878717990ace17d80f308dd0a463a283ba850737acaba406180c221d42b385e10b1a2e4c59181c50d322b94102c68b14c104aea7292cf021e52f40338019016a186a030c12b00c208142f0427784ee560c0d381a31c5109de9959066840b53942b385290b1a1e1c45281f70f1e08220fbd1a9171d04ae09b820500c2159c0fb81150bc214a4095827701a237d43ab8cc084ef31a40bc412b86da04aa102c061040a159a0edc1db1695091e531836515cd08de44e8b2527162832102c5e10a520812112d0f7089e39f2102ccc10d8e31e2030c20500c1084e733819d03463d4a102c2050ace17842c5858d0a52084c11288750aa608dc08a9363176508de3c78b2516c22b9c23083591b99089647093230cae567c3bb4213a9ca4b3c087949900ce006405080b510ea2e3c36b85530eb60454104cb2508c22d82102c5670bc21634082c5670a52539410282b926ae0d2c98e824710ea07140828b8f0f1e0a644ef8b2516c22e541b08664840b159c29494e5259e043c0338019016a041431c8253174d076e0d481bd03b507de2c685e083b70a4472741d59502542455241458b122cea09dc13b028a06d40d481bd1c61051609d87cd1f9206c472e413b827605145798fbc828b06740d38e3a82771f3482640618ace17842c68061026f0c9c71340618ace149c2948761058604d400180d102560dfc1c085f1048a556406d8277027e018436186410e6d04ae1b18875025504d69d78566825704647ac8aa317262b940a8833a82331e3c3478ae714c61a2c5ca41059832071207ec32f293103a60a78e56816325c491e40ad884a10d2047c55d16f101e62d08c4880ab1c34414404f846e0bca026c55f011d012e2bb882c809325f416840038006017402c804b0a26000c0ed80490097000c15980e90b3a000c03c81348007000c02780498422012a001c04900aa34f4001804f009619dc337804d0dba1b7c1f882ad12a5015602780ad00070124699804f0096015401683950e3217a40588c7701fa34f408294c529ca0b240018c6b00762ffc5f7888d29a233ca082c0491a66015462a84a9028a34f41ca8c770cee17a42f7967326ce1d5c5148b8681fb01541ca8049198e11ec02540b18092012c05880fd1352041460840fd809204646088d3300aa315425481451a7a03f43ab947c8233051402593ad01fb19dc73240b18092013c02583210162543c62a40b1809202c460881851a0102c62f585e90c9a1b1402a80491a660f64025802d275a03444d4825d055230cc1098c5519ca00e40999287045a2024679404f809e012c0248055072a1c2c33b81d5198d013e027870b0cee4c9ca8f943701f9013e025804900aa0e5433f866f0bd617b40588d3d01d2013c66385cf08ee3de410440e980961c2c33b866f0b9a175c1d6404f8092013c60880e9020b0124082804a81d30124699804b00aa1c2c33f871718aa05142548317082634b42e7918b0a6634e43d483ca8163012402a8395023203a466380b0823317ac2f4864d0096175c1fa881c8163012402a804f182203a469684130092013c608804b016204169a08c8f02e63402058c049182234cc025805518aa0b6c2548133030a02c2074c5eb0bd2193402580490e1619fc38b85cf177a462c2998d390f52046468a40b18bd617a4326859d0bda2bdc57a8afb0e461a4c3b688c5112a02c41d895770a9e50ec08240b1809234cc02580551a4a0e1c1cd84b70bea2e5a027c049009626a45eb8c55191e05bc0248d00809701242f5804b009e011402382b3016232bc54c855712f502c602783e1009e016402e804b0092144c0ed84ab083216cc4a440ada68a2602027c0ad009201541ca804b01d2)) (q (ReplayFast.packedGroup 6 0x4645308ae51646340c0a8965c846f2eec920836d011e160c4e088c3118e053c42b87cf046e1e3c3938bb28753405c3ad8fea8007000c26f43a78006503a1d0c00318350e7e00187e28723000c210435b80061a120c0c003030109c600182708607000c18140a38006028a190c00314d90c7e0018dd4862b000c526430b8006553a179c0030fbd0b7e0018ba88567000c54742ab8006101209fc003027d0a860018426852f000c47d427f800620aa139c0030a2d0886001842c842f000c25141ff80062a420fec003104507de001921083b7000c1d041d7800647620eac0032a850716001945c8337000ca11419380064ee209ac003062902ce00180b28213000c08441218006222a087c0030d1103f6001871c818b0314007810f08ee21d2062c00f021e10c423b847308f2171c29e80fd08ee11e428a816102a6031409a81211a8a1d4408e41358a2a18f480b813503aa2b945d985210229031606281218afe3ac2062c0c5172a066c08a40fd886214f404d80fc820b054c28f40fd8a2a18f422e8121057252045a594e501fa041413b903510f21d6c4248b61248a298a090c5150c7a04d45c992410555045e10b898a821f14542b340c5a02e1d5c3ad901f1fd60cc4306409b857e0db46de875107060c3c188811f1881023e43d8b230c4a2a8a007c0c5011e026c00785e1257e163c2b0810f2bfa0dc4090819309e2045a0c9cdf510ba30b2090ca49159a267408a4117973228fc4ce8ac0821f158429e8ab702a212d4afe8a352c122dca062c09b001e15841b993df057e0dcc3a5890d273e47fc430861d1bb6086a047c09b0bc2003c06295fd0b1e15ac0a9853d2416043c28f887910fa2124450808f022a045c3cb8a4317aa296208bc87f14422b0c1db8cfc811f054c28f9225118e21f4450887910921e3c08b8797011e28ea08bca230dde33f2087c153021e2ac451683592719043e0a98eb906b2468c3cb878f145d03162f0858f0ac20dbc9ef80c48137026c087800f0ac214f43c388750f0a1784350856b022e07fc09084b512e625bc5ba8b47159a292435b835902a22cfc12695e50d1602bc5c281c90cba1fd4422845708b64d2c14b83d1044252ca090c1530242064c55e92252c0e234c4ed86b103ae53e208bc0030ec607145ba8b4714924ddc92089f507224da434d811709f60fe40ed41c582a6064c91288d3118e4ddc92084af06b6204c47f89c913fe0dac9d986b11409064e38095c5165904860a993608137003c2b0809b1d5a000c2f0800f0ac2026c0878b49179a2ddc3508a4b015e064c5458103038a231445e927b231e1e5c567836d0ec649049ef89f70d360b7c1fc812103b74ecc35e8737132a1a22090d24113ee0db415f8751178e1874abe94e509ba136c0908bc10746009412c850d13e6382c2248e08838b15845bb8a8b02060d7c5a48a4b015e2f34092853d10264bfc47f89f70cb62f04a7c82a9276619f413f8bc7086e4f5c39e81c502c22b3c0a883650e66390c2508e3c838b18e470141938ac2292c5bb816713ee1a6c3458bbb159d059e154838a813714f42f0856b02a6003c087816726ea4894463887d11421f4443b885710f22124b03840f0b3a0714362809b03ee076c56e81fd055209fc0468193020628543cb8a7083ef17842b581672c0e054c9ba887910fa228491288c701361b143e8887710ae2124207859d03ee49040fec48f02a6160c4ea89cb11fe040c5e98cfd248a063c1c381cb08e107de92089e681371a840288bbb03ee1e5c4ee94f9055219e413f806f262e026c24c41f7939628940fe835911fe295a0edca310f2e2ad20e2c53d0ad6054c9ba887d1142066c0e28ae50f2e29820cdc15326ea48944638879109249ecb03878f026a023c5b08a0d15ce130c9ab8a6317d6221492281e50d8e51d20b3c153024a2cbc28f887d244a2284463881313de28f43cb9241157d04d60a9868f026a581c9ba9225118e023c97f8a712482478a09ac153165e2a0428f91e725fd0496390872b1729043e00785610b361782082c1532b8a14745b7400f85e6003a062d5fd056501f61ac836113b501be00183812a860e12007c00f0bc1018e00e8023081622e2030c1db0fb1003e082800f0a7a04d495f85670a4a149c03082a90dca29ccb2840618b161d842b5806105860294053801d2bed018600188e100fa066c03794e51baa0c9c5e78739060e018c03081672aae2e2c19382c9235207dc05f86d70aa6264c09c83dd0eb629cc259810e80c35394aab8b8b03360d8c03782c90d8a1aac3b988d1119e22548ba80610dca031431583ef074e007401080b902162e3c5d286d7024a08b414f831f04e6202c43f88a30c2a0f44377828913460c846aa40618cfa2e2c36891a903ee01841ef80bf0dae154c2598139021f339ca8a406380de238403e819b064e5394031810f02cf1b9437185fb2865043e1b191a90dae154c3ad830a80c701bc16494e501fe1b141ca867d0d56059c03086e5018a0fbc1d3801d004202e40858ba50dae0494116875b053e1d5418f880b10020a8440988c3117a215c8c780630f2e2afa037c10f259e00840374399a9f20aa45a79622872327d45448a4915c24d521adc35f1dcd0c665e5857b1765041608285e0841303cc9809449024501be03783a6820b041400783950a7a159c2c58319072a) (q (ReplayFast.packedGroup 6 0x141c04385dc87bf0fec2c483db14de0da42f383df0d610d5e53c83db14de2a941b4836715064e7446887f9112a0d5c53a83ef08ee284c126934b053222bc37286bd1dfd0fbe43a8aa486af21d434c83db14de0da49ce88cf22ea0fbc2f285e72b962a5c54e83570d7a18fc73289d287df0fec1ed8a6f06d24e741efc8d11112284a176c2ed06cf07d477095fd112d0bb61768aa514261ae43fd83db14de055c2c0841d06ce1bd497443678b02055c3b99161119e1dac96a42ed85da087c54142ed8a9a0f7c55283db14de284c1b382ec87bf15341ef83db14de055c28e8879241657f454e8a79022a1d14200868f07750f7e2bf8a7887b70f6c03b91ea87b70f6c9068a1306de29e40578833150647fc54e83b70d661f9c4788a8887b72a941ed8a8902a616042a683df117a284c1f788cf2446571453f43efa7521ba4409924113a50f7e2c081530ff619821edcaa510ea2a9453c858914262a9448083db038e021c480892b06da4b9c057836b241a3a521edc0af154a0dac1ed814f25ce100c3a18a830b160db474b43db920224ac19d89a487b3104c34e43d5886e26a21e8c1b5035e3e321e7c0d32a1d031666f80c48463186ca72823087973f247fb817b02fe3b546c894e508450f263ad8fc4878b074c2b0815f02c203e499043c3848a248204dc09b1f110f063988e2c877f07440e78072877b273421d43ab87560074ab343b98f2629aa1d8ca2f0ea629121d3c791143d0e8600585dc872f288c3c78a20863b07d418e831886b7002c2ed40eb87a2104ca3f80ea8677172405f43198f560c641e042778e8a09da18cc1f50d8a23ca0c6c18d0e960dc43fe8659056e0c9c9ed86c0811f2c0c04783192bfa2c1218dc00b0bc50c663c28b02862f05840aa4085a63a021405c43018d7a189c29f86de85ab262c4854277876e179c24a8401115a501ca1c88451db2465a12dc289212903160628b7e84af21d4530878f14c505561ac815517b9095612a8db2846308c47758dfb03663b12118c2311c22066476a4231834e06746fc409b897a12ec8734087816e021c00580998a0a141c49a4087801602dc2e88f4d0a0e14142e28751010e158445786bd04620afc1b6809b27be143430e921925ce03cc04c802484631d444578679044205841c0811f0c360be41c240879abe159c24b853b25ce021c9208b910135021e2b38d5f092e14ec139812b1e9a1b943a8808704621a8c58c8ec7057a13aa118c5671abe125c29d87610dca4f34180838101ca0e820d2c57f0b022d82094c15102a62b3a05bc0b704be02fe2e2800a816f002c05b8cb30b8a02fc1b6924126ee4edc09482f725b60182094c36d0a1a04ec12c80b4817f21d408c81a4816f002c2e885c5196632a405b87610ac20c6418b8277057e0db492089a505aa096c296852b25b602fc6de883d25520bd205fc0bf0b2a04a481a9469061a008c12b967f03b2557c1cf8c1318ba302411883d514bd0c5e0a093950246143c00f801907ea3a7445c4277863232cc13b92db05aa0aa4180c82f026e2732109c2131fee3e5c0cb9042816f32a465985d10b8a159c05b83010c360584a0d836d24820b542ca88bb062d0c0665981410246143c18080191af60aa404f4319828e4fa413f954d1d3a14ea18bc14d060317449f5850f28320fd4a2a42d58dca0ca41c24277816e186a0f3c579063106965728d03172629841ac868b049a1a644438b230ac22f2a0bcd61725fd05a639596190c49047e9eb859e822f12440f3410f8e0e0c3a06bc63d01ae160431e40cb8f0a292a019c1570e560ad41a9876d006622f4334937c81670c5c5914085810a043a007ceb30afa3bea005c00f0b8e097c00540a386de308a047c78f1601021eac980628017003c005808708ee159c24b847d08fe171c04788b10a7653946f0859e811f003c005808708ee159c2e3808f2b26025624b847d0ea2512427283c5023e045a047c47d08fe026a043c08f0ec2003c005847708fa11fc2e38dbd010e025496687850c3653940a280a31a890256007847d08fe36f42e3886d0a5a14ac16a878508fa564c1e1814508fa2bc423f8dbd1c822d2c578876129ca04ac1ad8277206a0b245e783a7038a12cc06540879b7a021c4d28761012a069405980a381460e12059c0b329ca05a2059d2cd046d025604a83a921e2054436a86cf158e2afc05984f102f102565ca8b2515ce1a6418d408795e214b443687610602069404a823701e6057404381c5070902564368bbb070a52f436986d901290c06180925b21e10c065ca8b250d320c04573831b8d16298a180cbbb248252f444e87f11add0b5629682d4828b161c0a240cb9812032c5ff42d5870a1b4c36c896306fd08de13b875b206906965da858516c1035e2c48300818b4f6c30d40958a5a2bc44b18060811f003c6c3800b818a0ee443a82370ace003c2e3853d07622c8c5af83fb022a1a645c989b71376117413987511e12023c55188d728922314461835f07ca20fc4028485111e1a343dd841b01ae0e5c04a8a0b24822b940a8833b0f960b540d281c900160c6ca5943b18f1e14f400785c7046e159c592845d16c20fec35682730ea2023c44e8aa528922314463835f076221243e7845308aa069c0d9818e846f031411b83b98ac20eb643a8eac846f21d400785c70a7a159c11b853d024a) (ReplayFast.packedGroup 6 0x24408580450082010c00a83f9002e38b47bd828d11d5005e0858047008206dc321401580ae05f40b880110146028408580470082010c007801502e636040d58d58802b05f40b8805706f2005c00a8011002600dc02e80a3090a02442b6836d02ba40443668fde8123042c0238013002201040218091078212f475381ab036e402c1fc836d02b905f60b8805d006e015c0518485008e010c08584e300822464497896508c208647554171808e010c08584e304be05f2051c0470086042c2718171014609ac2bd8585126109ae497857f12b5028e02180410022004c0b8815f008e042c27180a30342405c7af900b1c8e12f44978219815e23b20d0c15302a2241a051c011002605c40af80a3030300dc4f2826b137905c602380430216138c01b817112d21e3c4b24171a5a61c34a2d8013002205742b0944b02e2042c0208181127e271416d88f88303042c2ae83f682e300dc4a7878f12a9042e085805900ba144a085c10b00ba01640b8942d0a1d05c612f801100ae016402180410026057c30d81d30ba6175c0b88219127e15fc4bb417187c2010c02080110026057c0238d9502e2402c8088d9b1c8d05c6023804102a605c479c89308217016402b80110142068408581d30bae174c0c0825f0022004c0af8041008e0f845b4821912b224fc4bb85430601060602c805d030218a428741818216016402b81d30bae174c0d0818104d700dc43a410b8026004402180410c3605741b980590026042c00980110086010430d815d06664a7402b80a1006e2d2c4f28092834324a401b878f124506060208047127e157c180417d871224fc2c2896a817306dc7af409b808e010c80a9009097a3d7201bc041008e06840be809b0172173402183f103021e1447a80af006e15343b583db1d0a3a0425e8e1e806f02e40d0817d0136173c020804706f20fc40c0878511ea02bc46c85c906ee071c0228037008611a47158ea5128a39ac7548e791ce20d7c1e98223019e48c20c0c1a102fa026c05c804107e217241bb81c72bfa27141fd88f9015e25143ad8e78813702e40be8379034257f402380410136175c2e983f1060215743b58959008a01042c487851c3223d204dc01100ae068404d8477014205f42ea80470086138cafe8181001e0d641b0876b07ee244c6f488e8830357f40c0409b808e010c27180b902fa0ddcafe83f101360606150896a8137011c02080430b0a003c04d809106b21d6c1b6890e817306040d0817d017217242e6826b07de011c021836b0f0a25a41b3912d224e12f47ce436784d6068402b817d00b202e42e485cf03020dac3c286b907de25a440888cf22ea1e5c487805b00ba157c305892905260e646cf4181830209aa05cc26b017206063c288f48173004405c818084d70fbcafe88f912d609ac49f80af07be0d9c4d7426babfa05f447c81a1008a01042e483fb04d60aa4799836111d10feeafe855d12b10e661cc8a0687df06840be95fd00260044020804307de0fec2c585c902be25dc2a68d9287f706840be95fd008e0104021805d09c6256430f85d7127e157418043ef80221e1447a83ef017224f21f7c17d0f0a0fec0d080470082162c2e485cf0c16117c49e41a180b2015c0e9817d87fe4a740d0853d0aae15742af83ef0632245c0be844287df06842af855d080e245a1a1c0470086416c7b890670db649c20bec0571bc205f4a6a805900ba158491f84772ac906860be81a107fe01040218c290686101420d886d07c20a0c1f780470082010c1e086db033e05ec744441b8026016420cc10b169510162ba858912650d0e02b80110ac202841f08b4b0b1206020bec3ff0a5205f400983ff00220574020804319720d0c8f4417d834205f40c0c785127905f60c0858b034205f4150c78512d105f600983ff002206040ae80570a5214c4202844300ba016402d8a0702fa0db498d417d83421d0c00983ff002206040ae80570a5214c40208405088625fc3b0829305421af41ca814f00b20174086841911ea269c0578403076e05f423144198f0a0682202c55f080a06820c0c043030107de1108e0e834357f449f81a1130e155c1ff8041253a07342b988f9015e39742948e5a83430ffcafe805900ae011c00980110082016c02e84190d4211dc49f815d253a50b42b0896b2ba6281c47c81f7015e1af44d783b703420db47474419abfa24b42af83ff002600440ae929d127e0d9c15f89af11f202bc1b6804100864a8465c87510a520f7c4b5441383463942202c78512510ffe92595fd07fe243c3c2891287ff0104021835915250fee1b588f487f3011c02191291f3e12f489743f7808e010c2c38fb1229e12f48ae409b808e010c04d43bb8bce0eec44f43df808e01042fc43738e960dcc1ef41a1808e01040218e25034239521f8c93d0f0a0dc449f43ef8f1224ca1efc2bf25410f6e4ba858b12d1026e04d8f8a86cf011c02286bd24250d5e07c8ce102b90c0660086fc85db163429b85350cf61c34a1b40b98172220a13bc24d04ed06461b382ed151223c4552887514f20d9c1768a8906ae50b453a83fb0d322a9435b858907b629bc1b484e907be284c1268191153a179c8b686b08323093435b83690e9a064418087a3087d0f7e1b382ed15120d5ca168a750d32162c53c8aa509d224041ef8a9d2c7e1af432382d5077e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d412b820d088a00ac73e8f191402420c01c80ab219a04c4114424799123fbc16d8235836643f207ac74b01e9043e37f810e841b083412b41e1a7ae00bc1ab81cf06f201c41518235078e309c191956700322734a288833285a095c2158fd11c720a347f7402f839e0dec1bc943d057e0d1c017878b2c060efc1e3402fa3d219d41bc82bf068e519c0e7837b055a00bc1b4960b061d003608d81cf06ae4b3c06f837b06f200341548043055a57f413a82db0ba607846b089cd08763a6c7a087710eb6091a0f0c2db01164b3c0b088590ac227341b483f1043619149d981e087e30584967830d061e082438389210c0e078213ac00d2bfa0ab40e780430552046c1ab92cf06f60de44e6817510b209d41b4d3010e9e541213ac08b02c2367c42c92cf04ea086c5ce8645276658fc98181e084eb0c3418785f501e61c6c2c580a2801b046c1ab837b06f200320f0c2f106d100360e792cf03c21ff412f800d05b616344e6816102eb05d464e411b839e0d5c967837b06f208ec08d8cf1055209d492080f503c31114218825703c20836681836b0f1e091a0f0cf19219a372c0818187032208343ad85d321f103d641991ff01ea07820c5c18b05b6097c224411b86ae073c06f837b06f21d443a7874b26e60c3498094512496007c08d914b055209d422482db03170fc4677818b02e911262198e9b088b21d456e443394a210ec0de81b51c710d5e1bd83790f6a235409b93d906ad10162028433030a37646a781b91af110fe028876103360b6221bc15302a22b32215c42b025110d62118ff503623a1a1b4c19110621ef4500947d06d2276c554919b15b110c643a8a7687ef43e487b8f1921ea43cc09983f7070e168a1e8c3d11f2e3fdc0d690fc87a30f445908fee885f4cd43c38582885b108c6488c35085a0664658442d986a10b421781b31a7510b63b187610ebe10b4094442f8ec61d843af81290cf219c421781b11a1d10be1bc91cf10e910b63c48ac888571e1c7b74423a7ae108a214c75b248d108e5be8423084f034c08d9416884b1d8429a870d0335108e20e8c9d19d605cc6b6441d9da6363c0c28c9c87cf0f9c20e967e88434fcc214441d8e9a143a20dc5d510dd10667968ed5035a3b0a202d0fd1f1a06e473e43ff9d96362c0c28fee87f738dc1fcc3f9036606bc71043f99c7606e47aa43f7a00a43ca1f8c20d1a1a32740d88d8f030a3b4a1d7c3592591010608582db00810d061b284010afe055c1d786f70dd61bc437c834087df175400543e18f222d821efc477088a22ba142c28516bd00ce2a2803287b7123c2a395cc851f0a3c9aa43c1861a0efe980830e874f350488d43a39bde3b7c7a343a194460e9c197c32f14461e140c68a24872f054c2a6851c865f283c1cb83a10b1a0cbc51243a1942e28742b583a11436288c200815328ae21dc42b8a190a8e19aa1cbca23072e1ad43c28a2487430e5c1ccca230f221e1450f943b144901ce0ad8072871305bc8214373831220ba1b3c1db1071094612882c12b6209f21adc751063d0ace159878f15f50d5e1938659061a1d449ed42b395f60d5cafe8af8805f00bc35e82b300d20b52017c6bd08fa00ba1abc78515f9063610f818c86870d0c3488b7686872dd43c795fd16e50cee7a682b911010cce2e8800a802300441ab40bf802202fa198c01106b50c8600883a08637004418d42f580220efa16dc0110675021e008808684ab004412a40998022026204ac01101290b5600882d4816f004405b400b8022002a031c01100c50b66008876e857300445de42b3802218b2152c0110c9102c600880b085430044b164297802236f2135c0110549098600887e48433004417a41fd802223da0fcc01110b506860088b4280130044004418180220b620bec01104c105c600886e682bf00444dc40e78022039a085c0111349028e008899e813700444c7408b8022262a039c0110fc101760088b0680b700443dc40598022209a02bc0112499011e00887d4808b004449d4043802224d2020c011125500de0088926804b004445c40178022009200ac01100e5004e00980110d7e0ae402886a10ebe00543a482b3052e25b424d81fd02bd005600886bf115e1a8436f86e307e61d7c1b791ef24fe47fc9d088b30e1a500457880152a520e8c17a8592802b00441f982b90d420ba4173823f21223694329932311fa041c0fc8025064207f412c808a80270dc435f88b3274247bc008931b28ce0144157801306621814448401385720ba41bf950f0b9e1724022401180220dcc0c04011802a00dc318801300220574020805900ae00540e98042802b060400a858d002e0044009815f0082010e02183710be1005e00a805900ae004c00885cd0b92173c1f080a302be06044268017008e00dc02c805700b601742778c8a802f00dc4b2809b002d011e008801302be0104021837106f6364c72f80471925028e00a858d0301026e01b855d129d02463ad9018808f1d6c3054045a3ae2ebca084017896e005400980110082010c0af859b0136364c1b781a0802b011c021810b09c600dc02c805700ba00540e98489002e01145a8895c808b16142b88932802f015c02e8037002a122402c81d3008e010c08584e3068607344ae80911265005602c80570026004405180a102e21064051805d006e015c242817102fa) (ReplayFast.packedGroup 6 0x80c353890301e60834202407f80b601fc12f80552cee0ddc07789cd020e083473e8a8d08a243d2077c25f00b60ddc00694671cc610bc0838257015e220c736891115a501fe077807f03a2097c3ff40ef80fe074403b40cda8ce1de203fc32b00b60154b3b814f001a074c00a81ef07c624841e683e5019a546c03f40cd8b3a59dc07780cd266a490499d40ef98560ddc0f6882501de04340de8e8b1d0a08ac736410d98560ddc73e91a721ee43fc8c490f91e32089401c822f168103be0f683a3216643f4791911f1d1208bc0998eee80ff0ddc0e3844718c603bc13d8b1303ba1ff4990807e81df4cd40298a7d13d60de439a82b280ff111410691890165016ea2f805581de4f5c07780d900aa098415c83771a163db4006807f00b620cc3fe867d240a22d49d689cd0032552c09185c907a1016e0068377021a03bc06c805507860ae402d8d0b02124cec5288b3914ca044485c90b7089a39ba088c6cd1d220a2484f410986ee0422086c0ef01b2016c19583771a1600340ef833d088a03641bb8d0b05fa0834171407f81de0154195805d00fe51bc17781d910a609e4320880c80ff03bc06c805b06ee342c03f84450213095c1068e7d04b6469a068cda91fb101fe006837701de036402a82b900b6342c3af91ff0c9a01fc12f8601267604fc54a407f86ee03bc7b691ff0ebe036402a826100b60ae4326825f0ffa1d2c30082db0b1a0424644954b2a3e10d202ac0ef00b60cac06c83771a163db400681fd01a208d408891ff106608dc050807f021a4dcc02a923482234f5c06c83771a163db411a88251a0639f4088824681a30ddc0778f6d00b60cac0fe80d91a1600340688235104a08dc6818fef085615847748230846f03641bb8d0b1eda56540864235a93208da086c8251ede097c7eb8ff9045617347f940d181de03647b6837700b60cac0fe8d0b001a4eb406880a1240a006408687fd046e08c42e48234846f4cec5f9816f162108d64128d031fde08d473e423199164cec6818c8883fb017406c8d0b001a20dc20d809b07d6173c1f293ad0142006c03f85372a3e07f4902878108563fd4528900083fb55c437f87050efe138406b839280b703bc7b6800d00b61b94b21808b275a08f4b28405b81de3db400680d906ee342c12282b900b60a9413083c300ba357cafe8645046217249eb81fd15ba29944418b388463036463d804900364eb4101965083fb526416d803127ae3cbc143832f02a23fdc0de8e38831700341918bd72a7e01ec1e293f7240a0bcc1298687088903be0fe837703161d2c8ff825f00ee0b6c0ba92eb0fda03bc00f861c831708c49d5924b06ee1ffca4c818a84630034afe81fd27560ddc118896700ee0f443f682fd17f23bb2118c1fd2bfa4eac1bb924b293205d474d82db086507f6925800d03fa273410dcb132c660ae4a7c41fda49600340fe8b130ffa11120fed24b139907168788aff022906060e7809b0ac21762066c0cd030a2fca090cd4b1c02061473a410790ea3ac2073d575180a37dc0d1828280c31a842204049aa96039a021c09900c20aa4156800d0092051c02181fd07da0fd474e810701ea5562083c099001a0aa403080492a7a2df204cc06105520ab4157800d013209c42f186d908ee11f485586d3011607141508181020e04820e2c00d009104861bf8b7d02c604820c0c00d013209c403085e308ee0aa485594bd16f90266030800d0bba16b418e4061801a0a74154809904621e840b183890a5a0184a9e94e504360dd4417823703ea01f45a881810389086e006829d0462026418e91ef0f42003410d896680c308c41c4852d02c60034154829d11761e841d9839f013201841b883750c661cfc4b38759043607d2030c00d00c1086e0e6942504350ece33a867d0766060403043b397420a8a1c4c0990ac508c6006829d2352186ca72800d053a46a409d816501320aa46f883b318f216a418e4165879608c40b28388813300340058099016d0a7616d827080eb031c145829d00e90e763c29352816721d40594393888a10ac7fb437d8c0648121bdc03b18790de62af855d056509ae135963286d3073c0e8800d054a1b921aecd9d0b350bee55e89ed03220bec5c343578eb606421a8c5cf00ed0d3e7ee86cd201d0c56a1995e10dc90c3e2ae834283db0c3c06081ec861f39b40638d4c85ff425c85682891d050b3e2dd85a9225d0b2e24e839281d7032407541698ab205a2151c163062909d626a83e680e700dc03942498ba20fba0f0c1e106f908a60608eee809f0bfc02741f986a21f2a026c35f00990786006837e81eb1a8421e400d801a03d4156837b06f2037c92582bf027a17d4980830f008658fcb05400d81ea00340f095fd12cd078607a82a906ae00341bd8379053207e40f08ee10c96046c15a8249069e0d9494788170ff24d2c10dc78907c107e607a8357001a0de403b91ee83c307d41ae8ad506ca43343ac875b21fe07e487c411b8f121b8207ac00d0739037ea33859481571e1c56e405983f201642ec403187ee43f2017c2cb1401003608d81cf06ae4b3c01780df06f60de400680ab0552010c15683232ace4eb498c801b0032102401889cd04360c348ea9451061e0264a168715073e0bc40c884371f9a3b241678fe2815700bc00693d70236073c1ab92cf06f60de40f082f5079a)) (q (ReplayFast.packedGroup 6 0x134c2b584b70b3a0c6c22e81531f8e40548048ed30392072c1e980290842401c25483870f5a0e6ca3983fd10be1a548f6407585b618d403a82db02a6153420e4075827a00342e784dd09a6136c089858f05b6162c25b814f02c203cca2f80030112064c0a481d124820db4087946f017604642ce854b01de070c03a87570eb608c471784472a3d01d603a8dc5030e3c4a03accf918ba01d434b8d551ad636ec6ef8039089a04c411692aa80eb061c7828f291dee3834116826500e9070e0e1875b1e7a061c6f241c38212370a077c0350886045205dc1190b9e03bc861915322563aa487480bb0516070a077ca851a3631742e781c70ad633e4768825f21d6423c8638945225a37b4026826501dd097e2ce825f1e6201340998f1484bf04640e393750e6e21f41b487db020e04540df844d0eb64392120c331288e025211ec23d048236dc1318dac848309a41339074847b420c85382651b9508e674381b91f2908de01d923084672a8454f420b8a6e14cc24f82a283bf1e740ef834c83b31af400a864704d503460ec80d0840f225cafe82070f221e241268bcd04160d942a083ae840f57f41038273141215c43c8878906b20734af28b60840f1e443c48ee106a62c345b041db8dc6502c1f7418f823204520bcc387040d03e619381e080b3177c2ec8d5f1d3a052c02c40e99a26371c8704025a88a162c07c80e8803f007c00c802480471b941f4862104725024136802323b900960ed802482bf0b348518357215d04660af8179092a15ec25b8c210d1e04643c7920b031a0644396818f02ae0d4c15a82330762296c3a2866684670ad4396849506820d949c3881516b1063e3c78c21023206340c8872d24160dc40af84b702f2145411e874b092a15ec3478ab310fe10043a282370c2e57241dd4179984204643c7817911e22d1a0bccc2102321e3c0bc825f0b1a482c5e2417982323084478815f076e161425b8c2102321e3c5248371047a0634566819106ca4e1c425823282bf308408c878f02be087c522415f8f1e0464610815f043e2cea0afc11902be0dc461081190d1e1e3c4198ac5068223c45cd415f98420464092c90d06de090412f41198f0e1e3c3478119038e04940bc819106be4bfc46387cf02be053c0c7415f8f1e05e40c8812517ea04640e3827b05a6057c5738151113a07e213dc78f024a1a3c0bc819125fe231c3e7835f0232071c0a9818f913a063a0bcc78f0d8a2eec0bc427986b25792106ce2d05b638aa092c6c50249046636281250f1e2fd408c820d03220d7c16d878f0d8a041c53180af04c33a1c12dd2e70845093e9738e4e841b1b143c7937702f32b9c21886c50d1e093a092c55d086104663c7868f17ea0c842768119172a08345e6848f26ee15740928191113a05e2106c78f0d8a2fd408c825b172a1574a169377021649040598191029e08342c1884084b70c8405b8431215232cc2ae814119c64b6c614424f8d16095a123c365076e02bc74742418b1a08f63a591ff057e4e7c9ef886100da187207cc71b058203e405142378802125434783b7052208d643184c6846702bc35784590ca21b1c3fb88932779081e16b9554840308043318206842f0fcc070801481d31d4410b406da72a01b446040b981d20fec05c8e468463372487781871e2d08ae0d781b31c55089673d81ab1f1504d609a8d2684374f6c09b420d8f0e2832104c4cd06b5080e13f820e83fb05240f041ef834635ca095d4c5025507ae0578ab083b336a47e7828d1c6904160ec823326e62abc10040718a9a0412034c07100d228dc0d0c015034213d20cfcec1033e383a0efc259002d077612284f4832b09044a8418b8eae43ba0a4c149001d0606b2b83de81df030411680ee827f0f74003858524ed044697280af24ed043691f951e821343a40c38f1081df0a2c40140cd87f206ec0de81b51c29026e72281b91eb901fe1af818e80bb3f9c3ab8fec806300c4858405b9aae2f6c7544055874e3c8c0c38dd2809f113c01c813307b1013609c81311e89011e73686cd1d0500c66da81871e01003e006837700aa003c19180d917ae1e9c03d83c50062011c02682612c8501360068055001e0c8c5eb832b00ba0ddc3d380d900f60f140188047074a1aa475e8859040601340b0858d0a5e016c0b18737009e062c08440478d52093c0ca8a2b02c2011c1a2404d8d52490465d85d88063015400787a717ae0cac04d400f80fe003c43780e108fa0a5a007c07f001a1b9400780311abe0cec1bb821b00aa59dc03b95fd26f2074416d836904c2110c4e68053056607ac3c282fa8063173403b400f80fe00343728245001e0fd400a82f52a69003e006807f04360cec1bb937900aa2734ac9805b23de1b940078ec70786502435087c703a2259c70c828705fe08948c482cf15d1003e02a816110b2016c006837723de1b9412282091e86138c00780cd00620bd43229532806301540b0805b001a0ddc8f786e5048a59dc0a780cd03a206041b48261011e00c41438a111466013452040cd9412259c5d18883166501fe195805b00aa59dc1bb800d00fe01dc16d80cd01de481c9c9842f04ae041c0578e031a9a061c74340ef80ee05842c689cd020e095c1069624819b2c4c06687fd04ae083408384452c4901fe195805b00aa59dc1bb800d04be01fc13d924110b2) (q (ReplayFast.packedGroup 6 0x75a036c223046d004e009856b0232045435a8013028a2ed2009c18f002607d4038835f06c2064403689f080e3004c0fa8071038e02dc05d815504c101c600981f500e20554047824f016e0312047d3ab1d1101c6038801303ea0b6c5da8a4506d62cec0aa859b2bca2b14047804525ce39f2047d5e506da2b12038c01303ea004435a82db0b1a2cec0aa80711735004e52280d1011e004c1038ac480271674009807714121d2c8c5889680272824009889681a3155c34c8207158a2cec95688451076193c8c689f1011a37a444b406d80da071c59d818d176a0514522827917762b12036c06d071502ee2ae8b6c80db0aa40c7404b86e20046008804b27f216343a591ff27be0afc036861c8097004496093f8802302ec3a5927f27f20b6c2c695510d5619b4008811923fe20cc9cf804b0b9e05ac0bc80d10226059c08a4179906647fc08c955127f21d2c93f858d05b602ec9cf80110cda1aac02585cf0a9a05ae3368acb148e2d140bc8365015e4c1c1c78e951d223a342088b0a8097012c0b58acb148e2d141b2965a82d703440ab90011c923912089c15706ca4002068c3a110fe07ac5588aef1585012e2b587650ed61d9c0b5838f02f203441d0887f03d62ac456185f1076e1d14089804a81a317c40ab811301a229645168a43076e10043a2849510ca3fec19b852281a3055c2f880d105fa0e0a0bccacb1732291c5a28247178505ae2f8811302d61bec37c86f502f22b2c5cc8a47168a2f0c585824d076e56fc11a41798a92289c099834115d505ae0b58acb148e2d145e18b0b049a0d9494785e71d6905ae2a48a2702662bac58d8277011d02ee3a593f905b61d7c9eb92e7275602ec11082ba82cf29645168bd51485004600691a902ce17c49fc858d002205820b3d3f90b1a00440b0883327b64fe416d82d080231d2c3bf82db0b1a1d2c3be867d23ae4e841a281e1243246bc792801080db20cc3d7874b23fe01b414d40bb81764eac0054155948a02bc59d413382663afc5554133abfa0464553412d9f52246c7d1410faa7a080a084c69902320454390887506c60db412b83b515c9032e0dc8412818705ac0c189d0817b0fd40a6801481633424058819d03dd02c66c081971b2102a605480b12246129c79340b18952129479540a9887244b2022c0450f3a02c41a6840b081a0256163801680eb0b441b3863480cb443488a84151b9d015e09c812d1c39012609b80490cfa0b74b20814311ce47dcb07404983f604dc0b3814329f2085c732403fa47e511c01280592c8a1cdc04a847f0a0e0a92007c1290f0a10da003c1630859000e001854d001d000e2c58057000e010c00182db04b632e46c985cf02c23d349bc4007800e163c2c5804900ea02bc01f4049800e02a400182db0b16153405e800700ae0b6c2c585cd009202bc1b6816102aa0e62024c37702a615341b68161202a3fa40aa875b1565001e02b804300060b6c2c5856b096e167402480750a9a096c1bd8e71041a030c0e385cf0b9a0ddc4a28ea900ca39e41ee80cf0eb608b449c80068093015c02180030b1e0b6c2c5856b096e01c406581c70b9e17349d5837702121dac2ae80491e86387c7368e831d0a39d435e8ef107ba04b43ad822d09664e5a084c56b0b3a0dec738820d128a3aa473c806507ba033c3ad822d12de001a065c58b00060b6c00780c384b602f6403836d02c101c61b180430a9a01c40a9825b10fa39143ed816103823a1c0e3817b070a2eec8d78e0e80af030c16d80bd0a9a096c001858f0ad6041c12b80711972201c0a980af06c6058c72d80572a9205ec26881f68187071c05e858f0ad60464083887504ae10c4b038a0b05c2490457240bd8b1e162c1d640bba59a4eac2f14099a8be108a044c423100d015e43c887d10921f6c92281c108ba071c2f14003a9ca000a024c55f075a026445780350f0a2c3a001c057001e000a01fc0cb1491003e2c5830e80070b6c001814f0846003c707816f1d0d003e001814f00ae01d426e84d305b6162c00785cf05760d0c21081990b79003e0078f3702de4422007c44d021d000e26e84d305b6162c007900922923cdc0b08d4901e600a409980030b8627cc0a485cf1a363a948729147001a030c3ad8ed125864302007c4d305b6162c01f8049011202ec2f1900f22a63cfc09e81611a920f4c0148133001a000c6f390c3001e02f4084875b258502ee2c584d300ae0b6c2e780bb057640547698343084212a480340bb8b9e0b6c2c58d490c69022616d80890b9e02ec7228d49054d02ee57884228113178c807945f1d51012602b807508ba113416d84d30bc604f400681c700ae044c2c7858b0ad602240e887850e420eb437283691abe06fc3158bc10fae1f4c349927b24724be42fb8813072a07944fb80492ca1022616d84d30bc600340e380570226163c2c5856b037e1f5c3e9927b24722f3443a86e506d218ac5df86930e5217dc97f81e50f6a064203ac58f0b163b5c5a4405789ba134c16d858b0b3a01d49eb8d490a9a02242e7813d01b2003405d8153202a39148048ed3201e3f741a780290266522410e822f00ae4072087cf3f02de443a05dc089001a173c2a6858b00ea35249eb84dd09a60b6c25b859d02a640547229009201e0d3c80383d3018611340bc408985b601d49eb84dd0a9a346c2c58d49011a) (ReplayFast.packedGroup 6 0x583c00541479d3a002a096c2a500150496732800a823b357c00541179bd2002a08ad67d0015043eb22800a821b220400541099356002a004c0090015040e0be800a82030a4c00540ed915e002a075c8430015038e0b8800a81b7594400540d5abfa002a045c08b00150346a7c800a8197473c00540c98c8e002a061c645001502fe351800a817b1a7c00540b388ee002a04ac47d0015024e371800a81131b940054069808601a2040c2c5012901fe7c18fdf035639ca034c119001701a404980810afe002c04483410ed21d9cb02400b80fe002c0928897063102c60dd80ca812f010cb21409380162caa046c40b059502260058aba806700cc0f04081801628e2034c06900160d0a034c00b00d223c4218407f801610c2034c72f00160c62019c01f0709002e08a8791006621d4005403380960c72005c00b00d200cc5dd8bcb062e2b92019c00b00662f2a034c00b1796151403481e717660c7416d8249016e174c8c981c702a6581c1cb8a0b10fa48943e888c701022a8c46b807e81030034b1a924117d2280c572400b80162eec55180691766123418e855d06be040c08a84f102d22c8c2b08ee91e41002e57280811546235c2ae8069063a05440fc81c7016e0d64ace800a810304540348bb309e22b9419382b705920d642ae848d063a1cac0408a0b0d364da4243824b0d16231446183630fde215cabc84ad01fe04041ca82eb03ca45cc20f826f26b62c8c0468299053e158422383830bae3c3a040d22b15c60812034c0690f0a0452034c0810a8a01a43958033056e0c9c5dd8ae506b2022491283db0cd2340c443408986b2231c19c876d14164b8c571403395460d7c0198ae52482282c34d828481031d44034831d10ea2f2c2ae800304e650b408e8aa311ae2c8c1af8625117a231c8c787cf1e460d7c28180928067055c0198353056a197c32e833f098a548a005c38500160782034c21f0639018e034821680b3259c103811a803f010c1b887ff0017003402c831b01c6002c00f87b10f690166005801f06ea003471382b7174e2cd4287953d02d5002e00f837106ea046412b8875001610c49158ae300b21a2c572405980b22372005c119022a018c00f8375001a002c18d8081245642f2040c2f10ed61d740c590ea80c70dc43ff4059aa7a4d5a00fc0630232010c08a8059003e1e841b8800d01020e744174081808604641b8805900c6045400f87a1001a02fc218839d0aba5522031c04300b2007c1b8800d0fda018c935836d02c250b408480b280c7002c31a836d057901661b880bc803f007c3f6811906ea00340218df105a2299c08a80db00161d640a08cc104860fd400a401f82320dd40068043022a007c9db831b00164b3404481670dae05dc06183c8803f00346f882d127ae0b6c30d401b803648cc99c87c529ca007c02c831d0b52169472c4059803604f49198512803f006ca72923326721f14709831d1b1a16ec729401ba466003400f8377012e083c2b18d350ad21c14389871b0e1a018c24f810b03360ba4058801b09f202041de401b82160ddc02c93392466003408380c900361ffc7a686bd0721006e17491bd0caa09b418991dd00360944ab383bc81934c448c586548163025c69a801f06e208ca00fc01f012f0844211809a803f34d42b1810b041e1c14389870d05be01642b48407003e018c00693ab012e038406c808107a22edc4eb4097ac4e0782040c255182d01e69eb82130b3e000621393d700022df404080ed02ba490457885df00f22eec6c14001a5ce109ca7293d70002045c213833327ae043c2a98e070639000621393d7025a2e24058817f1f864f5c213817f17ca0434000802180160c72000c0c902fe4f5c0a3950d0442008413a8fc1097e112c0758fbf2abe103ca9b8851109e207c3d9848b0002025c12e826718761edc11d80d501a102c6a7280b0825b109ca7293d7022f05cc058410d884e53949eb8d75267e4b6a083c6e5038902d606980b5003a006415f81de80f301e40aa40bd80861ffa05dc0bd025901669da80078ba6063c0c6800d00b2001c05d814b0a1e0fd42eb8c4f021a0fb4a3b81d10b9a041c2fa945f032a0c049f18aeb15622c5c1ac8238820f0bb42118301020d04360b08f6f1fba3fa4435901c8177001c006814b1af6143a003c5cd0ba60034003803f0175001e02c8751043e174c003818f0b9a175c04c81070602095c26580af063e111474340bb8ba601640c781610b9a175c1b4943b0e6e108c003809b099a003c18180bb203501662e685d30bae00340a5811700b235ec3728f4d05ea143c11f810d03261a8413e4195a5a603ec0ae88390c1d045e0c78195038e045c08c876b0aba2aec59595e51471045e08b86a50aba2dac2c28b2a822f046408b41958ba60654a1684fd0166156c21841958a9a0c3a0c9c05906d2110c1d580f4831f06341b681e0831b0c9c0a440bd8e82105c2088d7c813b09147ab8477013a02f42f1418383c205241c04179801609020b5c04b04e606543f98b7d075a046408a84310e4a123c07f84ed0a7a12c442a92372b66041a0b3cbe11bfe27420aac6bb20d617048ab4113aaae1d4427183ed0719034602182b0818b0be461440bb817639140da8e94817706f40d9900081373654115809a811f023c7e38e5b036641aa047cd1f1acd01c63a780510ec2)))) (q (q (ReplayFast.packedGroup 6 0x159c697402b803600ac190403186da0012015c02b0276186c0188039000900c60a08051041200c201cc02b06da04ea018c309061500ae08f94e500f1006e00d802b0ac607a4211808e805700c4015853b092e042c10d80048063006c30d876100f100ae00d867b0ce61d8401580850c3500ae01580f717f500aea72840702160014139812328a2019c6f085690575009e7968ed50362384200ec01d016238840d38f66804b033405c40198032378a010c0e706e630a200cc6ed18c9004e00280490f69002e2c08ed6800b001418e800b000a0dc402c4005823200ec009800503a2073c006801928be001cb3b81492b2621640b08025004200c2012c03b000a0744006801910b205841918bd71bc203b4059809706fa03d2010cd5b03da08b401280890b9e008401c40259e3e05a4013859d025a50c40298737056600942fa8305182600ac02a85cf00ca1d6c3cd92548077001400981d1039e003400c945f000e1674b3b81492b2621640b085290ac209245eb803b023205ac0448e612af6057c01e8b67018622fa01ecbe703da009c01e80471e1a012c78f928725ca49dc0578bd880973c340138f0b21ae434c0908dbf009e433a023d0ad05fe317c48489c680772c4c08c80d080270014006801928be59dc0b089cd1672004c2b0824917ae04cc58980d114ca02bc2308e0b030a354a009c9cd003205840099671015602fa009c005003205844e6800d002631b4589828104161a1c05580ca80272ce400281c7003205840a78bd7107250b407d8a652cc62b74201873b0e86004a01cc055005708e401581b90fd100ae70181871a9900a608c8088804705ac39b40218bea03cc24b80a2801707f4002c119000a010c1c04005803205840108005058646bc0194005800a006403d8161004214bc00f80330016046400f80890212037414b400b90b2058c01c4005803205840108529003e00cc00292050046046403b800b01b5008e08c8124800b00649eb82bd0c1220e40b080210a52007ca988023000a0222011c01900f6027c03580a52a62058401080330a5e007c0b1811900ee075408085ff030100166378005025e2f7c0bd819e800b001417286cb14a5008600f801902c2058c01982f9235e008c08c8029011204340108115139a2bc44174029805200cc17c802b105e4b34568402b8052073400f801900660be408c91af004621640b189cd25ce039c0c48185018a55cc436803901d500a600f801900660be408c91af004621640b08163005200ac973882f14d64b4c06d803991b601ba015c01f003200cc17c8119005246bcac9885902c627347678ccf105e00ac9eb8635169635dc01d81a31b323b748108d47018e049c1139287259a40f40a983dd22c60f5c81f903b2072053430c80ad02264faa014c019006646bc01181610112043c29982490639008e0b081630e0a1c342958074804304d4436966a803b02c40d481bd1c2d006600c812b0ad600640258021003a410c16d80768043007400c81cd0042167c9eb816505b60c72010c1cd003a00649db8020803b00640258b7d05a21fb49eb816680330034025809d0032052400e8039036606e47f18fd71ea608b406087ed027a3b2420d802902623fc422785a90d9a49dc1ee81991fe50076025809d003a00640a48e751cda38e411681af1c3e1fb409e8e03083600a4098816d1de2011c7418d4d0b5203648b188691d023a14011875b007a04fa050ce93036a390a04ec19300963fdc00e80190a7a064c0a4804b02a23a2486b803903563e5c3f6813d08763c8c006841b01b200a409890b31de2444443481d3045a1b3488b810702d61d6c1ee862b15b206441479286803b00740c9804b27ae0256213843a803b003400e801901a621a40a4804b27ae109c0138f411ac23bb42d2875b027208b40fa81910baa054c044816b1e3a052c067813f1cc23cd4472401d80324f5c0c9804b003617540068427013900669d58193032e064c0df819d0bb20384a6281c1027a0464059809502ea02849d6801d0032063c09191d50f3107060ce81930382026a0e1c0d7001e0ea20dfc193003606fc0c9804b038607060c981bf0381070e38687130e0a026c16f821f001e3fd20e0c5d92a3e04640594175809605d20dfc1930ec214d48ed94710e0a1c3416f8379013506760c9801a8333064c0cbc0070035064e03b804b05b6052405394c502e9029e08c81d1001a0b6c2e7819702d6047404480a72ace57ac07a409d9e3a1b34776404b939a012c0c98149013a01dc0cbc0bf0086073c06585cf05b6000c081867b240a05c427f853926e61c6c6e0409d832605240258043139a29940cb81cf02062ce49d580af03321d84a2d809d01b61c1438d870d092e4dcc16f831283333bd4534857f1c8d065e00d81938256012c0bf819280970ee402580aa813b027491a41959bc248d20c9c2d1293200ca099c359026504ae095811f0c3604ec17c8032813b14d41558c6c80170274005417982f2002a021c043001503d607a800a807f00fc00540498092002a0c7c1d90015008e011800a831b076c005418b8676002a0c0c18100150186030800a820b0414005417f853a002a0bec315001505c61ae800a82d70da40054169abaa002a04bc0970015021e043800a82bb0b5400541579b3e002a0aac2710015054e7a6800a8297) (ReplayFast.packedGroup 5 0x56ca169241014a125c0bc85070a0a4b9c00485330492038c39b812d00860392004c01b04e600140ff8737017a05e42828507000219ec01b801d03c607cc3008009028d007610a815c8037000497380b70642006c30d953d0042006e000926b064100660b08000802b3c3c07482b2801f032406180148017007400c4001807200040d781b30056006c003800d0232003c00f80251c3638a41bb80571c3a387c116875b001600140858873248206941b089f4801716741648325101e22643ca8589028a09cc005401186ee389a007c00f01f2006c007802b023200340038039000206d40d980050292042c05a8349014239dc33a867d0eb6063407680351d29003ea72813700610006007836d0002539401d400f800200e400d8011004e001400782730435009e00094e5007200ac05a8349004e0964129816d2ace35640d88dd8800300e4000802527ae00b4015816d084e1062016cd81035a3762000c03900023e5c0d58e8927ae0254015401fa75600aa000c02b06ee003400d803d00720004112807f045a1d6c09c80830b3a04640b9816f02ee026c12480470356007c6ac8e11005a0f547514047810638b46c08fab1d8603041ee83d51f4a00b4088401f827206ac75583dd1369000601c8173003e4f5c01c816f000235ba01ec0390056006c003803d1f5e06ac88b8eaf27ae05cc6f7403da9ca006c01580071ca500e60238039007a0094213802a808f00e401e802527ae0ffc01c803d004a4f5c02381bb1ae63adc0c283d0808f00e401e802527ae364420c81851fed00f601c803d000a0afc1a3403da9ca04da01dc137000900e6015800d00360ddc01c810b000a014416c843f084a1c3412492350232047201cc03100721c3c0158377001a006c0e78007285600ec1248063023202cc045810f03f600f49d68fe900ba03ba01ec01b007600ac1bb8007039e00e43878063023202cc12482e929ca00f404d8091006900f6966803b807200ac006801b000e00ec3ba811901da464a01dc0390e1e00ac1bb82e929ca50ac164800d003607440e780070232054c044803b03ba119c0d081150206138c1e680d71e5e3f7c7af90111faa3fac1d480cf096601b201dc0390e1e00ac1bb82e929ca50ac006801b03a2073c003815301120d2c23384e30386035c03e8ff6807300ac1bb801f006201440cd8e26803f00ac00d86710cf21d8401c803b000e007c1bb8c8d18fa04643ad80930166063401a8c9080771d843af8763001d00e63b187610ebe00e46888c950252054419a40398ec61d843af800f0056320c0de93ab183900ae00d802b0cf2329400f8039023203b201cc7612a3e)) (q (ReplayFast.packedGroup 4 0x1c0a4832d065646bc08c80430116003c005817f0006006a007d3d7010e18d2003c36d002e49045dd801d06da0c34a3782bf06221d442ce801f26f600341919677039e001c0e88119004200a408e8b671c5e0f34030800f0ace547c00a80a9150a44b45cf842880430d442ea800901ae07c200ed24117760db415f8021027a03cc2fa8149078251bcb3b8323001a007c9bd91e9047a00bc9f089d5003a01dc4e7857515190086a72836d2482007c4ec87d8803f04641b1804303c20e040c1818b23ad00762c580088037178c1948088802f01a41c14011801e010400780090b9e17242c58005002e010c08e850106f202640088d92802f03c4006811c801f4d0401d837903a200242e780430112073c0ad816b02fa162c0079401011a056400b8bd7022e17342978bbb286a078c5b383cd0ec21cdc04080fd060e17249a08149002a17d4a2f8c1318562a1400d82b30176017c0db805a803717342e4804d0b9e071c0548f07184a08a44da875b1289002600d811900860024002801d007e07fc1248022803b04640048001000a05240e780430bea0074044810f0baa022ca2385331a3a01ca00ec009000204640e8800524820bdc0b481cf008604b4007817d2802023410c91e88037000400483272682389a004c119003609cc00281ff0002) (q (ReplayFast.packedGroup 3 0x1c0048bbb000a0c9c0b080a7000e2eec0b08009000a0c9c00185cf05b6003409b81430f6a0adc00581dd023205ac0b882008017329c0444009864e00ca002c0090031000608c80d50232000400989fc80030c7408d800b000a00040b0825d06aa00041398a090ae20c9c08c8043056e00cc173945f12ce041470c400b863a046c00283270232010c15b815505d20b9c0e3801301fe0f3ca878967020a27f4070829502a20d5417f88190b6a1d1a003c0051776001c0008077000e00041b6937b00060b6c022859a800f00745dd836d000e002c0a4933901bd002e00e8bbb000e01dc1b692e70015001e00e8bbb06da) (ReplayFast.packedGroup 1 0xc0038bbb0001000e0038bbb001204dc0a187b5064e0adc0e8800505b6173c001821b001601c49b983130e1a003408c81570021003630481948017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33552 : (runProg 6 (evenMask 217) (s33552,get4 s33552 0) p33552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33552 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3548,Z7366,(R u1 Z14 1)⟩,⟨Z913,(R Z5180 u124 124),Z913,Z913⟩,⟨(R u53 Z1885 53),Z5978,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2601,Z6890,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3762,Z7518,(R u65 Z212 65)⟩,⟨(R Z1126 u94 94),(R Z5381 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2077 u103 103),(R Z6256 u94 94),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2748 117),(R Z6994 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4304 u124 124),(R Z7742 u94 94),(R u14 Z453 14)⟩,⟨(R u91 Z1377 91),Z5676,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2267,(R Z6554 u94 94),Z2267,Z2267⟩,⟨(R u121 Z2931 121),(R Z7108 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z667 14),Z4669,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5773 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u15 Z2417 15),Z6761,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3261 u128 128),Z7232,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7401 u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z5231 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1952,Z6046,Z1952,Z1952⟩,⟨Z2649,Z6908,Z2649,Z2649⟩⟩,⟨⟨(R Z276 u78 78),Z3806,Z7601,(R Z276 u78 78)⟩,⟨(R Z1208 u32 32),(R Z5412 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2138,(R Z6310 u94 94),Z2138,Z2138⟩,⟨(R u117 Z2782 117),Z7012,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4499,Z7771,(R u91 Z535 91)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5702 u124 124),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2320 u61 61),Z6630,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7133 u94 94),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u15 Z711 15),Z4696,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1738,(R Z5799 u124 124),Z1738,Z1738⟩,⟨(R u64 Z2457 64),Z6787,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3677,(R Z7449 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5279 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨Z2695,Z6926,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z340 4),Z3875,Z7669,(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5551,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,Z6370,Z2210,Z2210⟩,⟨(R u117 Z2843 117),Z7049,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4556 u106 106),Z7809,(R u68 Z581 68)⟩,⟨(R Z1473 u61 61),(R Z5726 u103 103),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2351 62),Z6713,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u57 Z3010 57),Z7160,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4726 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1799,Z5827,Z1799,Z1799⟩,⟨(R u64 Z2474 64),Z6831,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3422,Z7300,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,Z7476,(R u68 Z165 68)⟩,⟨Z1082,(R Z5309 u87 87),Z1082,Z1082⟩,⟨Z2033,Z6182,Z2033,Z2033⟩,⟨(R u53 Z2728 53),Z6947,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4177 u124 124),Z7708,(R u68 Z378 68)⟩,⟨Z1330,Z5580,Z1330,Z1330⟩,⟨Z2236,Z6470,Z2236,Z2236⟩,⟨Z2908,Z7074,Z2908,Z2908⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4604,Z7846,(R (R Z648 u78 78) u79 79)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z5751 u103 103) u124 124),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2376,Z6737,Z2376,Z2376⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7190,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5139 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),(R Z5851 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2505 u128 128),Z6865,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3495,Z7341,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,Z7379,(R u65 Z20 65)⟩,⟨Z917,(R Z5187 u124 124),Z917,Z917⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2609,Z6894,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R Z7527 u94 94),(R u65 Z219 65)⟩,⟨Z1135,(R Z5394 u124 124),Z1135,Z1135⟩,⟨(R Z2081 u103 103),Z6270,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2752 117),(R Z6998 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4406,(R Z7750 u94 94),(R Z487 u78 78)⟩,⟨(R u91 Z1386 91),Z5681,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6570,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2935 121),Z7116,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4674,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u65 Z1689 65),(R Z5778 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2421 15),(R Z6769 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7243,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3639,Z7428,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5255 u87 87) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1959,Z6069,Z1959,Z1959⟩,⟨Z2665,Z6912,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3830,(R Z7644 u94 94),Z281⟩,⟨(R u96 Z1223 96),(R Z5529 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2151,Z6322,Z2151,Z2151⟩,⟨(R u117 Z2789 117),Z7023,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4504 u124 124),Z7779,(R u4 Z551 4)⟩,⟨(R u91 Z1423 91),(R (R Z5710 u103 103) u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z6646,Z2325,Z2325⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7140,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u15 Z715 15),Z4705,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1761,(R Z5804 u124 124),Z1761,Z1761⟩,⟨(R u64 Z2462 64),Z6791,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3352,Z7279,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,Z7456,(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R Z5289 u87 87) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1978,(R Z6130 u94 94),Z1978,Z1978⟩,⟨Z2704,Z6930,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z347 4),Z3879,Z7683,(R u4 Z347 4)⟩,⟨Z1288,Z5559,Z1288,Z1288⟩,⟨Z2216,Z6402,Z2216,Z2216⟩,⟨(R u64 Z2877 64),(R Z7058 u94 94),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4564 u106 106),Z7823,(R u68 Z589 68)⟩,⟨(R Z1497 u94 94),(R Z5731 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u62 Z2356 62),Z6719,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u121 Z3037 121),Z7167,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z5070 u87 87) u124 124),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z1816 u103 103),(R Z5832 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2484,Z6837,Z2484,Z2484⟩,⟨Z3430,Z7304,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3726,Z7481,(R u68 Z169 68)⟩,⟨Z1093,Z5332,Z1093,Z1093⟩,⟨Z2040,Z6214,Z2040,Z2040⟩,⟨(R u53 Z2735 53),(R Z6961 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4188,Z7719,(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),(R Z5656 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,(R Z6494 u94 94),Z2240,Z2240⟩,⟨(R u57 Z2914 57),Z7078,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4612 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u15 Z1569 15),(R Z5756 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6741,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z7194,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨Z879,(R Z5150 u106 106),Z879,Z879⟩,⟨(R u68 Z1854 68),Z5859,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6871,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7349,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7385,(R u65 Z24 65)⟩,⟨(R Z941 u27 27),(R Z5199 u87 87),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1935,Z6014,Z1935,Z1935⟩,⟨Z2623,Z6898,Z2623,Z2623⟩⟩,⟨⟨(R u14 Z242 14),Z3786,(R Z7568 u94 94),(R u14 Z242 14)⟩,⟨Z1152,Z5402,Z1152,Z1152⟩,⟨(R u57 Z2091 57),Z6280,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2757 53),Z7003,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4418,(R Z7756 u94 94),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1390 91),(R Z5690 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2293 u124 124),Z6592,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2939 121),Z7122,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4680,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u65 Z1700 65),(R (R Z5783 u106 106) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2439,Z6776,Z2439,Z2439⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7251 u94 94),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,Z7436,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5267 u87 87) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,Z6082,Z1965,Z1965⟩,⟨Z2670,Z6917,Z2670,Z2670⟩⟩,⟨⟨Z304,Z3839,(R Z7648 u94 94),Z304⟩,⟨(R Z1231 u87 87),(R Z5538 u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2159,Z6336,Z2159,Z2159⟩,⟨(R u53 Z2817 53),Z7031,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4524 u103 103),Z7791,(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),(R Z5717 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2336,Z6666,Z2336,Z2336⟩,⟨(R u57 Z2955 57),Z7148,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4709 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1765,(R Z5811 u124 124),Z1765,Z1765⟩,⟨(R u64 Z2466 64),Z6800,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3359,Z7287,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3691,Z7462,(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R Z5297 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,Z6146,Z1995,Z1995⟩,⟨Z2715,Z6937,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z361 68),Z3884,(R Z7691 u94 94),(R u68 Z361 68)⟩,⟨Z1305,Z5568,Z1305,Z1305⟩,⟨Z2221,Z6422,Z2221,Z2221⟩,⟨Z2892,Z7063,Z2892,Z2892⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z4577 u106 106) u124 124),Z7828,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u14 Z1506 14),(R Z5738 u103 103),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u14 Z2361 14),Z6724,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7177,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z5084,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1825 4),Z5839,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2491,(R Z6844 u94 94),Z2491,Z2491⟩,⟨Z3458,(R Z7322 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3732,Z7501,(R u68 Z173 68)⟩,⟨Z1105,Z5339,Z1105,Z1105⟩,⟨Z2056,Z6226,Z2056,Z2056⟩,⟨(R u117 Z2739 117),Z6978,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4241 u87 87) u124 124),Z7730,(R u65 Z422 65)⟩,⟨(R u91 Z1368 91),(R Z5664 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2245,Z6514,Z2245,Z2245⟩,⟨(R u57 Z2920 57),(R Z7085 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4638 u124 124),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5761 u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u15 Z2408 15),Z6746,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3221 64),Z7199,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z890,(R Z5162 u124 124),Z890,Z890⟩,⟨(R u68 Z1862 68),(R Z5867 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2560,Z6876,Z2560,Z2560⟩,⟨Z3533,(R Z7356 u94 94),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,Z7390,(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R (R Z5225 u87 87) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1945,Z6034,Z1945,Z1945⟩,⟨Z2645,Z6904,Z2645,Z2645⟩⟩,⟨⟨Z258,Z3799,(R Z7593 u94 94),Z258⟩,⟨Z1182,Z5407,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7007,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z517 u27 27),Z4480,(R Z7761 u94 94),(R Z517 u27 27)⟩,⟨Z1394,Z5697,Z1394,Z1394⟩,⟨Z2304,Z6610,Z2304,Z2304⟩,⟨(R u121 Z2943 121),(R Z7128 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4690,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1729,Z5792,Z1729,Z1729⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6783 u94 94),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3319,Z7259,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,(R Z7445 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5273 u87 87) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨Z2681,(R Z6922 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3866,Z7654,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1268 121),(R Z5544 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,Z6350,Z2194,Z2194⟩,⟨(R u53 Z2821 53),Z7038,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4541 u103 103) u124 124),Z7803,(R u4 Z566 4)⟩,⟨(R Z1469 u61 61),(R Z5721 u103 103),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2346,Z6690,Z2346,Z2346⟩,⟨Z2999,Z7155,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z723 15),Z4718,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1787,(R Z5820 u124 124),Z1787,Z1787⟩,⟨(R u64 Z2470 64),Z6823,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3412,Z7296,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3712,Z7470,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z5303 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2002,Z6162,Z2002,Z2002⟩,⟨(R u53 Z2721 53),Z6941,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3962 u124 124),(R Z7695 u94 94),(R u68 Z371 68)⟩,⟨Z1316,(R Z5574 u124 124),Z1316,Z1316⟩,⟨Z2225,Z6450,Z2225,Z2225⟩,⟨Z2901,Z7070,Z2901,Z2901⟩⟩,⟨⟨Z644,(R Z4588 u106 106),Z7838,Z644⟩,⟨(R u62 (R u14 Z1510 14) 62),(R (R Z5744 u103 103) u124 124),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u62 Z2365 62),Z6728,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u64 Z3070 64),Z7182,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z840 65),Z5111,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5844 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2501 u128 128),Z6853,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3465,Z7334,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3738,(R Z7512 u94 94),(R u65 Z202 65)⟩,⟨Z1121,(R (R Z5370 u103 103) u124 124),Z1121,Z1121⟩,⟨Z2071,Z6242,Z2071,Z2071⟩,⟨(R u117 Z2743 117),Z6988,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4252 u87 87),(R Z7736 u94 94),(R u65 Z430 65)⟩,⟨(R u91 Z1373 91),(R Z5668 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2259,(R Z6538 u94 94),Z2259,Z2259⟩,⟨(R u57 Z2927 57),(R Z7097 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4652,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1640 96),(R Z5768 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2413,Z6755,Z2413,Z2413⟩,⟨Z3257,Z7220,Z3257,Z3257⟩⟩,⟨⟨Z899,Z5174,Z899,Z899⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨Z2585,Z6885,Z2585,Z2585⟩,⟨Z3540,(R Z7360 u94 94),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3550,Z7367,(R u1 Z15 1)⟩,⟨Z914,Z5182,Z914,Z914⟩,⟨(R u53 Z1887 53),Z5982,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2602,(R Z6891 u94 94),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3763,(R Z7522 u94 94),(R u65 Z213 65)⟩,⟨(R Z1127 u94 94),(R Z5387 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2078 u103 103),Z6260,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2749 117),(R Z6995 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4310,(R Z7743 u94 94),(R u14 Z459 14)⟩,⟨(R u91 Z1379 91),(R Z5677 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2268,(R Z6556 u94 94),Z2268,Z2268⟩,⟨(R u121 Z2932 121),Z7112,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z668 14),Z4670,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5774 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2418,Z6764,Z2418,Z2418⟩,⟨Z3263,Z7235,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,Z7409,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z5232 u87 87) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,Z6050,Z1954,Z1954⟩,⟨Z2658,Z6909,Z2658,Z2658⟩⟩,⟨⟨Z277,Z3808,(R Z7633 u94 94),Z277⟩,⟨(R u96 Z1219 96),Z5414,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2140,(R Z6312 u94 94),Z2140,Z2140⟩,⟨(R u117 Z2783 117),Z7013,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4500,Z7772,(R Z541 u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5704,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2321 u61 61),Z6634,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z2948 57),(R Z7134 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4697 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1744,Z5801,Z1744,Z1744⟩,⟨Z2459,Z6788,Z2459,Z2459⟩,⟨Z3339,Z7268,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3680,(R Z7450 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5281 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨Z2696,Z6927,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3876,Z7674,(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5555,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨(R (R Z2857 u87 87) u103 103),Z7050,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4561 u106 106),Z7812,(R u68 Z583 68)⟩,⟨Z1487,(R Z5727 u103 103),Z1487,Z1487⟩,⟨Z2353,Z6716,Z2353,Z2353⟩,⟨(R u57 Z3011 57),Z7161,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4727 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u103 103),Z5828,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2476,Z6833,Z2476,Z2476⟩,⟨Z3424,Z7301,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,Z7477,(R u68 Z166 68)⟩,⟨Z1087,(R (R Z5311 u87 87) u124 124),Z1087,Z1087⟩,⟨Z2035,Z6202,Z2035,Z2035⟩,⟨(R u53 Z2729 53),(R Z6949 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4178 u124 124),Z7713,(R u68 Z379 68)⟩,⟨Z1334,(R Z5581 u124 124),Z1334,Z1334⟩,⟨Z2237,Z6474,Z2237,Z2237⟩,⟨(R Z2909 u128 128),Z7075,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4606,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1553,(R Z5753 u106 106),Z1553,Z1553⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6738 u94 94),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7191,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z859,(R Z5144 u103 103),Z859,Z859⟩,⟨(R u68 Z1848 68),(R Z5854 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2506 u128 128),Z6867,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3498,(R Z7343 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7380,(R u65 Z21 65)⟩,⟨Z924,Z5189,Z924,Z924⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2610,Z6895,Z2610,Z2610⟩⟩,⟨⟨Z225,Z3780,Z7535,Z225⟩,⟨Z1137,Z5396,Z1137,Z1137⟩,⟨Z2082,Z6274,Z2082,Z2082⟩,⟨Z2753,(R Z6999 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4409 u124 124),(R Z7751 u94 94),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1387 91),Z5683,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2290 u106 106),Z6578,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2936 121),(R Z7118 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4676,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u65 Z1692 65),(R Z5779 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6770,Z2428,Z2428⟩,⟨(R u64 Z3269 64),Z7245,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,Z7430,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z5257 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,Z6070,Z1961,Z1961⟩,⟨Z2666,Z6913,Z2666,Z2666⟩⟩,⟨⟨(R u15 Z289 15),Z3833,(R Z7645 u94 94),(R u15 Z289 15)⟩,⟨Z1224,Z5531,Z1224,Z1224⟩,⟨Z2154,Z6326,Z2154,Z2154⟩,⟨Z2806,Z7024,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),Z4510,Z7783,(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5713 u103 103) u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2328,Z6654,Z2328,Z2328⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7141,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u15 Z716 15),Z4706,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1762 u106 106),Z5807,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2463,(R Z6796 u94 94),Z2463,Z2463⟩,⟨Z3353,Z7280,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3686,Z7457,(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5291 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,Z6134,Z1982,Z1982⟩,⟨Z2705,Z6934,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z351 4),Z3880,Z7685,(R u4 Z351 4)⟩,⟨Z1299,Z5562,Z1299,Z1299⟩,⟨Z2217,Z6406,Z2217,Z2217⟩,⟨Z2878,Z7059,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z590 68),(R Z4568 u106 106),Z7824,(R u68 Z590 68)⟩,⟨(R Z1498 u94 94),(R Z5734 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u14 Z2357 14),Z6720,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7168,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5072 u87 87),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R Z1817 u103 103),Z5834,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2485,(R Z6839 u94 94),Z2485,Z2485⟩,⟨Z3451,Z7305,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3727,Z7483,(R u68 Z170 68)⟩,⟨Z1098,Z5333,Z1098,Z1098⟩,⟨Z2052,Z6218,Z2052,Z2052⟩,⟨(R (R u53 Z2736 53) u61 61),Z6967,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4212 u87 87) u103 103),Z7723,(R u65 Z415 65)⟩,⟨Z1338,(R Z5659 u103 103),Z1338,Z1338⟩,⟨Z2241,Z6502,Z2241,Z2241⟩,⟨(R u57 Z2916 57),Z7079,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z656 14),Z4620,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u15 Z1573 15),(R Z5757 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2401,Z6743,Z2401,Z2401⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7196,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨Z882,(R Z5153 u106 106),Z882,Z882⟩,⟨(R u68 Z1857 68),(R Z5861 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6872,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,Z7350,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7386,(R u65 Z25 65)⟩,⟨(R Z942 u27 27),(R (R Z5205 u87 87) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨Z2634,Z6899,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z243 14),Z3787,Z7574,(R u14 Z243 14)⟩,⟨Z1153,Z5403,Z1153,Z1153⟩,⟨(R u57 Z2093 57),Z6282,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7004,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z493,Z4420,(R Z7757 u94 94),Z493⟩,⟨(R u91 Z1391 91),Z5693,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6594,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2940 121),Z7123,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4681 u124 124),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1706,(R Z5785 u106 106),Z1706,Z1706⟩,⟨(R (R Z2449 u79 79) u103 103),Z6777,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7252 u94 94),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,Z7439,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5268 u87 87) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,Z6086,Z1966,Z1966⟩,⟨Z2671,Z6919,Z2671,Z2671⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3840,(R Z7649 u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨Z1235,(R (R Z5539 u103 103) u124 124),Z1235,Z1235⟩,⟨Z2161,Z6338,Z2161,Z2161⟩,⟨(R u53 Z2818 53),Z7032,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4528 u103 103),Z7792,(R u4 Z561 4)⟩,⟨Z1447,(R Z5718 u103 103),Z1447,Z1447⟩,⟨Z2342,Z6674,Z2342,Z2342⟩,⟨(R u57 Z2956 57),Z7149,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4710 u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1773,Z5813,Z1773,Z1773⟩,⟨Z2467,Z6809,Z2467,Z2467⟩,⟨Z3373,Z7290,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,Z7463,(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5299 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1998,Z6150,Z1998,Z1998⟩,⟨(R Z2716 u124 124),Z6938,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3885,(R Z7692 u94 94),(R u68 Z365 68)⟩,⟨Z1310,(R Z5569 u124 124),Z1310,Z1310⟩,⟨Z2222,Z6430,Z2222,Z2222⟩,⟨Z2895,Z7064,Z2895,Z2895⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z4578 u106 106) u124 124),Z7833,(R u15 (R u14 Z603 14) 15)⟩,⟨(R u62 Z1507 62),(R Z5739 u103 103),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2362 62),Z6725,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u64 Z3057 64),(R Z7178 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5085 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),(R Z5840 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2493,(R Z6845 u94 94),Z2493,Z2493⟩,⟨Z3462,Z7323,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3733,(R Z7502 u94 94),(R u68 Z174 68)⟩,⟨Z1108,Z5356,Z1108,Z1108⟩,⟨Z2067,Z6234,Z2067,Z2067⟩,⟨(R u117 Z2740 117),Z6979,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4242 u87 87) u124 124),(R Z7733 u94 94),(R u65 Z424 65)⟩,⟨(R u91 Z1369 91),(R Z5665 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2248,Z6518,Z2248,Z2248⟩,⟨(R u57 Z2921 57),Z7086,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4639 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u91 Z1592 91),(R Z5764 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u15 Z2410 15),Z6748,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3237 u61 61),Z7200,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z894,Z5168,Z894,Z894⟩,⟨(R u68 Z1863 68),(R Z5870 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2576,Z6878,Z2576,Z2576⟩,⟨Z3534,(R Z7357 u94 94),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,Z7392,(R u65 Z29 65)⟩,⟨(R Z966 u87 87),(R Z5226 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1948,Z6038,Z1948,Z1948⟩,⟨Z2646,Z6905,Z2646,Z2646⟩⟩,⟨⟨Z264,Z3801,(R Z7594 u94 94),Z264⟩,⟨Z1186,Z5408,Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7009,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u91 Z522 91),Z4491,(R Z7763 u94 94),(R u91 Z522 91)⟩,⟨Z1409,Z5698,Z1409,Z1409⟩,⟨(R Z2316 u61 61),Z6614,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u121 Z2944 121),(R Z7129 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4692,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1734,(R Z5793 u124 124),Z1734,Z1734⟩,⟨(R (R Z2453 u79 79) u103 103),Z6784,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3331,Z7260,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3672,(R Z7446 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,Z6102,Z1970,Z1970⟩,⟨Z2691,Z6923,Z2691,Z2691⟩⟩,⟨⟨Z334,Z3868,Z7656,Z334⟩,⟨(R u121 Z1270 121),(R Z5547 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z6354,Z2196,Z2196⟩,⟨(R u53 Z2822 53),Z7042,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4542 u103 103) u124 124),Z7804,(R u68 Z574 68)⟩,⟨(R Z1470 u61 61),(R (R Z5722 u103 103) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,⟨(R u57 Z3000 57),Z7156,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4719,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1788,Z5822,Z1788,Z1788⟩,⟨(R u64 Z2471 64),Z6824,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3413,(R Z7297 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3713,Z7471,(R u68 Z162 68)⟩,⟨(R Z1070 u87 87),(R (R Z5304 u87 87) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2003,Z6170,Z2003,Z2003⟩,⟨(R u53 Z2722 53),Z6942,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4143,Z7701,(R u68 Z372 68)⟩,⟨Z1322,Z5576,Z1322,Z1322⟩,⟨Z2228,(R Z6454 u94 94),Z2228,Z2228⟩,⟨Z2904,Z7071,Z2904,Z2904⟩⟩,⟨⟨Z645,Z4592,Z7840,Z645⟩,⟨(R u14 Z1517 14),(R Z5746 u103 103),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u14 Z2366 14),Z6732,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3071 64),Z7183,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5112 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),Z5846,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2502,Z6858,Z2502,Z2502⟩,⟨Z3467,Z7337,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3739,Z7513,(R u65 Z206 65)⟩,⟨(R Z1123 u94 94),(R Z5375 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,Z6246,Z2072,Z2072⟩,⟨(R u117 Z2744 117),Z6989,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4298,(R Z7737 u94 94),(R u65 Z431 65)⟩,⟨(R u91 Z1374 91),(R (R Z5669 u106 106) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2264,(R Z6542 u94 94),Z2264,Z2264⟩,⟨(R u57 Z2928 57),Z7098,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4656,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1649 96),(R Z5769 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2414 15),Z6756,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3258 u128 128),Z7224,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z901,(R Z5175 u124 124),Z901,Z901⟩,⟨(R u53 Z1874 53),Z5966,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2598,Z6886,Z2598,Z2598⟩,⟨Z3543,Z7363,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3566,Z7368,(R u1 Z17 1)⟩,⟨Z915,(R Z5184 u124 124),Z915,Z915⟩,⟨(R u117 Z1903 117),Z5986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2607,Z6892,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3764,(R Z7525 u94 94),(R u65 Z214 65)⟩,⟨(R Z1128 u94 94),Z5389,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2079 u103 103),Z6262,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2750 117),(R Z6996 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,Z4311,(R Z7744 u94 94),Z464⟩,⟨(R u91 Z1384 91),Z5679,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2273,(R Z6558 u94 94),Z2273,Z2273⟩,⟨(R u121 Z2933 121),Z7113,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4671,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5775 u106 106),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u15 Z2419 15),Z6767,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7236,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7413 u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z5234 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1955,Z6054,Z1955,Z1955⟩,⟨Z2660,Z6910,Z2660,Z2660⟩⟩,⟨⟨(R Z279 u78 78),Z3809,Z7639,(R Z279 u78 78)⟩,⟨Z1221,(R Z5416 u124 124),Z1221,Z1221⟩,⟨Z2147,Z6316,Z2147,Z2147⟩,⟨(R u117 Z2785 117),Z7018,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z546,(R Z4501 u124 124),Z7777,Z546⟩,⟨(R Z1420 u32 32),(R Z5706 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2322,Z6638,Z2322,Z2322⟩,⟨(R u57 Z2949 57),(R Z7135 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4698 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1750,Z5802,Z1750,Z1750⟩,⟨(R u64 Z2460 64),Z6789,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3341,Z7269,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,(R Z7451 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5282 u87 87) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z6122,Z1975,Z1975⟩,⟨Z2698,Z6928,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z345 4),Z3877,Z7675,(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z5556 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,Z6386,Z2214,Z2214⟩,⟨Z2859,Z7053,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z586 68),(R Z4562 u106 106),Z7813,(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),(R Z5728 u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2354 62),Z6717,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u57 Z3013 57),Z7163,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4728 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u103 103),(R Z5829 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2481,Z6834,Z2481,Z2481⟩,⟨Z3427,Z7302,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,Z7479,(R u68 Z167 68)⟩,⟨Z1088,(R Z5329 u103 103),Z1088,Z1088⟩,⟨Z2036,Z6206,Z2036,Z2036⟩,⟨(R u53 Z2731 53),Z6953,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z384,(R Z4179 u124 124),Z7714,Z384⟩,⟨(R Z1335 u94 94),Z5583,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2238,Z6478,Z2238,Z2238⟩,⟨(R Z2910 u128 128),Z7076,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z653 14),Z4608,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u15 Z1567 15),(R Z5754 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2398 u78 78) u126 126),Z6739,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u64 (R u62 Z3170 62) 64),(R Z7192 u94 94),(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨Z864,(R (R Z5145 u103 103) u124 124),Z864,Z864⟩,⟨(R u68 Z1851 68),Z5856,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6869,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,Z7345,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,Z7383,(R u65 Z22 65)⟩,⟨Z930,(R Z5191 u124 124),Z930,Z930⟩,⟨(R u117 Z1917 117),Z6006,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2611,Z6896,Z2611,Z2611⟩⟩,⟨⟨Z228,Z3782,Z7550,Z228⟩,⟨Z1146,Z5399,Z1146,Z1146⟩,⟨(R u57 Z2086 57),Z6276,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2754 53),Z7001,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4411 u124 124),(R Z7754 u94 94),(R Z490 u106 106)⟩,⟨(R u91 Z1388 91),(R Z5684 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6582,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2937 121),Z7119,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z674 14),Z4678,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u65 Z1694 65),(R (R Z5780 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,Z6774,Z2430,Z2430⟩,⟨(R u64 Z3270 64),(R Z7248 u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,Z7432,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5264 u87 87) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1962,Z6074,Z1962,Z1962⟩,⟨Z2667,Z6914,Z2667,Z2667⟩⟩,⟨⟨(R u15 Z290 15),Z3835,(R Z7646 u94 94),(R u15 Z290 15)⟩,⟨(R u96 Z1226 96),(R Z5533 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2157,Z6330,Z2157,Z2157⟩,⟨(R u53 Z2809 53),Z7027,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4512,Z7787,(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2330,Z6658,Z2330,Z2330⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7142,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u15 Z717 15),Z4707,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1763 u106 106),(R Z5808 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2464 64),Z6797,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3355,Z7281,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3689,Z7458,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z5294 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨(R Z2713 u124 124),Z6935,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R Z7688 u94 94),(R u4 Z352 4)⟩,⟨Z1300,(R Z5563 u124 124),Z1300,Z1300⟩,⟨Z2219,(R Z6410 u94 94),Z2219,Z2219⟩,⟨(R u64 Z2879 64),Z7060,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4572 u106 106),Z7825,(R u68 Z592 68)⟩,⟨Z1499,(R (R Z5735 u103 103) u124 124),Z1499,Z1499⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6721 u94 94),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u121 Z3039 121),Z7173,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5074,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1818,(R Z5836 u124 124),Z1818,Z1818⟩,⟨Z2487,(R Z6842 u94 94),Z2487,Z2487⟩,⟨Z3452,(R Z7310 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3729,Z7484,(R u68 Z171 68)⟩,⟨Z1100,Z5336,Z1100,Z1100⟩,⟨Z2053,Z6222,Z2053,Z2053⟩,⟨(R u117 Z2737 117),(R Z6972 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4220 u87 87),Z7724,(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R (R Z5660 u103 103) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩,⟨(R u57 Z2917 57),Z7080,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4634,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5758 u106 106) u124 124),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2403,Z6744,Z2403,Z2403⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7197,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z885,(R (R Z5154 u106 106) u124 124),Z885,Z885⟩,⟨(R u68 Z1859 68),(R Z5863 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6874,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,Z7351,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,Z7388,(R u65 Z26 65)⟩,⟨(R u91 Z945 91),(R Z5207 u87 87),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1939,Z6022,Z1939,Z1939⟩,⟨Z2635,Z6901,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z248 14),Z3789,(R Z7588 u94 94),(R u14 Z248 14)⟩,⟨Z1154,Z5404,Z1154,Z1154⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2759 53),Z7005,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4472 u103 103),(R Z7759 u94 94),(R u15 Z500 15)⟩,⟨(R u91 Z1392 91),Z5694,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,⟨(R u121 Z2941 121),Z7124,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4682 u124 124),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1712,(R (R Z5787 u106 106) u124 124),Z1712,Z1712⟩,⟨(R Z2450 u79 79),Z6781,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z7253 u94 94),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,Z7441,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5269 u87 87) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1967,Z6088,Z1967,Z1967⟩,⟨Z2677,Z6920,Z2677,Z2677⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3854,(R Z7650 u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R Z5541 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2162,Z6340,Z2162,Z2162⟩,⟨(R u53 Z2819 53),Z7034,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4538 u103 103),Z7797,(R u4 Z563 4)⟩,⟨Z1450,(R Z5719 u103 103),Z1450,Z1450⟩,⟨Z2344,Z6678,Z2344,Z2344⟩,⟨(R u121 Z2981 121),Z7153,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4712 u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1776,(R Z5815 u124 124),Z1776,Z1776⟩,⟨(R u64 Z2468 64),(R Z6819 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3375,Z7293,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,Z7464,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R Z5300 u87 87) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2000,Z6154,Z2000,Z2000⟩,⟨(R Z2717 u124 124),Z6939,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R Z7693 u94 94),(R u68 Z366 68)⟩,⟨Z1311,Z5571,Z1311,Z1311⟩,⟨Z2223,Z6434,Z2223,Z2223⟩,⟨Z2897,Z7065,Z2897,Z2897⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4580 u106 106) u124 124),Z7834,(R u14 Z609 14)⟩,⟨(R u14 Z1508 14),(R (R Z5740 u103 103) u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u14 Z2363 14),Z6726,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u64 Z3065 64),Z7179,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u1 Z814 1),Z5087,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5842,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2495,(R Z6846 u94 94),Z2495,Z2495⟩,⟨Z3463,Z7329,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3735,Z7503,(R u1 Z176 1)⟩,⟨Z1114,(R Z5360 u124 124),Z1114,Z1114⟩,⟨Z2068,Z6236,Z2068,Z2068⟩,⟨(R u117 Z2741 117),(R Z6982 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4244 u87 87) u124 124),(R Z7734 u94 94),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R Z5666 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2253,Z6526,Z2253,Z2253⟩,⟨(R u57 Z2922 57),Z7089,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4640 u124 124),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1637 96),(R (R Z5765 u106 106) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2411 15),Z6749,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3255,Z7212,Z3255,Z3255⟩⟩,⟨⟨Z895,(R Z5169 u124 124),Z895,Z895⟩,⟨(R u68 Z1864 68),Z5954,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2581,Z6879,Z2581,Z2581⟩,⟨Z3538,(R Z7358 u94 94),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,Z7393,(R u65 Z30 65)⟩,⟨Z970,(R Z5227 u87 87),Z970,Z970⟩,⟨Z1949,Z6040,Z1949,Z1949⟩,⟨Z2647,Z6906,Z2647,Z2647⟩⟩,⟨⟨Z270,Z3803,(R Z7595 u94 94),Z270⟩,⟨(R Z1203 u32 32),(R Z5409 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6302,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2763 53),Z7010,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z523,Z4496,(R Z7764 u94 94),Z523⟩,⟨Z1410,(R Z5699 u124 124),Z1410,Z1410⟩,⟨(R Z2318 u61 61),Z6618,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u121 Z2945 121),(R Z7131 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4693,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1735,Z5795,Z1735,Z1735⟩,⟨Z2454,Z6785,Z2454,Z2454⟩,⟨Z3333,Z7261,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3674,(R Z7447 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5276 u87 87) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,Z6106,Z1971,Z1971⟩,⟨Z2692,Z6924,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z335 4),Z3873,Z7662,(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R Z5548 u106 106) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z6358,Z2198,Z2198⟩,⟨(R u117 Z2833 117),(R Z7043 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4544 u103 103) u124 124),Z7805,(R u68 Z577 68)⟩,⟨(R Z1471 u61 61),(R Z5724 u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2348,Z6694,Z2348,Z2348⟩,⟨(R u57 Z3001 57),Z7158,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4720,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1789,Z5824,Z1789,Z1789⟩,⟨Z2472,Z6827,Z2472,Z2472⟩,⟨Z3417,Z7298,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,Z7474,(R u68 Z163 68)⟩,⟨Z1076,(R Z5306 u87 87),Z1076,Z1076⟩,⟨Z2030,Z6174,Z2030,Z2030⟩,⟨(R u53 Z2724 53),Z6943,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4167,Z7706,(R u68 Z373 68)⟩,⟨Z1328,Z5577,Z1328,Z1328⟩,⟨Z2233,(R Z6456 u94 94),Z2233,Z2233⟩,⟨(R Z2906 u128 128),(R Z7072 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4596,Z7843,(R (R Z646 u78 78) u79 79)⟩,⟨(R u62 Z1518 62),(R (R Z5747 u103 103) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6733,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3072,Z7184,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),Z5114,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R Z5847 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2503 u128 128),Z6860,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3489,Z7339,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3741,Z7516,(R u65 Z207 65)⟩,⟨(R Z1124 u94 94),(R Z5378 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2073,Z6252,Z2073,Z2073⟩,⟨(R u117 Z2745 117),(R Z6992 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,(R Z4301 u124 124),(R Z7738 u94 94),Z436⟩,⟨(R u91 Z1375 91),(R Z5671 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2265,(R Z6546 u94 94),Z2265,Z2265⟩,⟨(R (R u57 Z2929 57) u61 61),Z7102,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u14 Z665 14),Z4658,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5770 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2415,Z6758,Z2415,Z2415⟩,⟨(R Z3259 u128 128),(R Z7228 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z908,Z5177,Z908,Z908⟩,⟨(R u53 Z1879 53),Z5970,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2599,Z6888,Z2599,Z2599⟩,⟨Z3546,Z7364,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3568,Z7373,(R u1 Z18 1)⟩,⟨Z916,Z5186,Z916,Z916⟩,⟨(R u117 Z1905 117),(R Z5990 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2608,Z6893,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3775,(R Z7526 u94 94),(R u65 Z218 65)⟩,⟨Z1134,Z5393,Z1134,Z1134⟩,⟨(R Z2080 u103 103),Z6266,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2751 117),(R Z6997 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z469,Z4392,(R Z7749 u94 94),Z469⟩,⟨(R u91 Z1385 91),Z5680,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2275,(R Z6562 u94 94),Z2275,Z2275⟩,⟨(R u121 Z2934 121),Z7114,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z670 14),Z4672,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u1 Z1663 1),(R (R Z5776 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2420 15),Z6768,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7238 u94 94),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3637,(R Z7424 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z5254 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,(R Z6062 u94 94),Z1957,Z1957⟩,⟨Z2661,Z6911,Z2661,Z2661⟩⟩,⟨⟨(R Z280 u78 78),Z3823,(R Z7643 u94 94),(R Z280 u78 78)⟩,⟨(R u96 Z1222 96),Z5528,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2149,Z6318,Z2149,Z2149⟩,⟨(R u117 Z2786 117),Z7019,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4502 u124 124),Z7778,(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5709 u103 103) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2323,Z6642,Z2323,Z2323⟩,⟨(R u57 Z2950 57),Z7137,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4700 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1760 u106 106),Z5803,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2461,Z6790,Z2461,Z2461⟩,⟨Z3351,Z7275,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,Z7455,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z5288 u87 87),Z1023,Z1023⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨Z2699,Z6929,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z346 4),Z3878,Z7678,(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),Z5558,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,Z6394,Z2215,Z2215⟩,⟨(R u64 Z2876 64),Z7057,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4563 u106 106),Z7819,(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),(R (R Z5729 u103 103) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u14 Z2355 14),Z6718,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u121 Z3036 121),Z7164,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z758,(R Z5057 u87 87),Z758,Z758⟩,⟨Z1815,Z5831,Z1815,Z1815⟩,⟨Z2482,Z6835,Z2482,Z2482⟩,⟨Z3428,Z7303,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3725,Z7480,(R u68 Z168 68)⟩,⟨Z1090,Z5331,Z1090,Z1090⟩,⟨Z2039,Z6210,Z2039,Z2039⟩,⟨(R u53 Z2732 53),Z6957,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z4186,Z7715,Z387⟩,⟨(R Z1336 u94 94),(R Z5585 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,Z6486,Z2239,Z2239⟩,⟨(R Z2911 u128 128),Z7077,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4609 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1568,(R Z5755 u106 106),Z1568,Z1568⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6740,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7193,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨Z873,(R Z5147 u103 103),Z873,Z873⟩,⟨(R u68 Z1853 68),(R Z5857 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6870,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,Z7348,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,Z7384,(R u65 Z23 65)⟩,⟨(R Z938 u27 27),(R Z5194 u87 87),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨Z2613,Z6897,Z2613,Z2613⟩⟩,⟨⟨(R u14 Z237 14),Z3783,Z7557,(R u14 Z237 14)⟩,⟨Z1151,(R Z5400 u124 124),Z1151,Z1151⟩,⟨(R u57 Z2089 57),Z6278,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7002,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4412 u124 124),(R Z7755 u94 94),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1389 91),Z5686,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6588,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2938 121),Z7120,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4679,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u65 Z1698 65),(R Z5782 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,Z6775,Z2433,Z2433⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7250 u94 94),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,(R Z7434 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨Z2668,Z6915,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z301 15),Z3837,(R Z7647 u94 94),(R u15 Z301 15)⟩,⟨(R u96 Z1228 96),(R Z5535 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2158,Z6334,Z2158,Z2158⟩,⟨(R u53 Z2810 53),Z7028,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4520 u103 103),Z7788,(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),(R (R Z5716 u103 103) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2334,Z6662,Z2334,Z2334⟩,⟨(R u57 Z2954 57),Z7146,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4708,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1764 u106 106),Z5810,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2465,Z6798,Z2465,Z2465⟩,⟨Z3357,Z7284,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3690,Z7459,(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),(R (R Z5295 u87 87) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1986,Z6142,Z1986,Z1986⟩,⟨(R Z2714 u124 124),(R Z6936 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R Z7689 u94 94),(R u4 Z353 4)⟩,⟨Z1302,Z5565,Z1302,Z1302⟩,⟨Z2220,Z6418,Z2220,Z2220⟩,⟨Z2891,Z7062,Z2891,Z2891⟩⟩,⟨⟨Z599,(R Z4576 u106 106),Z7827,Z599⟩,⟨Z1505,(R Z5737 u103 103),Z1505,Z1505⟩,⟨(R u62 Z2360 62),Z6722,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7176,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u96 Z803 96),Z5081,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1822 4),Z5838,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2489,(R Z6843 u94 94),Z2489,Z2489⟩,⟨Z3456,Z7320,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3730,Z7486,(R u68 Z172 68)⟩,⟨Z1101,(R Z5337 u124 124),Z1101,Z1101⟩,⟨Z2055,Z6224,Z2055,Z2055⟩,⟨(R u117 Z2738 117),Z6973,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4238 u87 87),Z7728,(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),(R Z5663 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2243,Z6510,Z2243,Z2243⟩,⟨(R u57 Z2918 57),Z7083,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4637 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1583 96),(R Z5760 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2405 15),Z6745,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3211,Z7198,Z3211,Z3211⟩⟩,⟨⟨Z888,(R Z5156 u106 106),Z888,Z888⟩,⟨(R u68 Z1860 68),Z5865,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6875,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R Z7353 u94 94),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,Z7389,(R u65 Z27 65)⟩,⟨(R u91 Z952 91),(R (R Z5224 u87 87) u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1942,Z6030,Z1942,Z1942⟩,⟨Z2639,Z6902,Z2639,Z2639⟩⟩,⟨⟨Z251,Z3791,(R Z7591 u94 94),Z251⟩,⟨Z1155,(R Z5405 u124 124),Z1155,Z1155⟩,⟨(R u121 Z2121 121),Z6286,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2760 53),Z7006,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4476 u106 106),(R Z7760 u94 94),(R u15 Z506 15)⟩,⟨(R u91 Z1393 91),(R Z5695 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2299,Z6606,Z2299,Z2299⟩,⟨(R u121 Z2942 121),Z7126,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4684 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1723,Z5789,Z1723,Z1723⟩,⟨(R (R Z2451 u79 79) u103 103),Z6782,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3317,(R Z7254 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7444 u94 94),Z88⟩,⟨(R u68 Z1004 68),(R (R Z5270 u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,Z6090,Z1968,Z1968⟩,⟨Z2680,Z6921,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3861,Z7653,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5543 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,Z6342,Z2189,Z2189⟩,⟨(R u53 Z2820 53),Z7037,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4540 u103 103),Z7800,(R u4 Z564 4)⟩,⟨Z1458,(R Z5720 u103 103),Z1458,Z1458⟩,⟨Z2345,Z6682,Z2345,Z2345⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7154,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z722 15),Z4717,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1782,Z5819,Z1782,Z1782⟩,⟨Z2469,Z6820,Z2469,Z2469⟩,⟨Z3382,Z7295,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,Z7465,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z5302 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2001,Z6158,Z2001,Z2001⟩,⟨(R Z2718 u124 124),Z6940,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3892,(R Z7694 u94 94),(R u68 Z367 68)⟩,⟨Z1313,Z5573,Z1313,Z1313⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨Z2898,Z7066,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z615 15),(R Z4586 u106 106),Z7837,(R u15 Z615 15)⟩,⟨(R u62 Z1509 62),(R Z5743 u103 103),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6727,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u64 Z3069 64),Z7180,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u1 Z819 1),Z5108,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1831 4),Z5843,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2498,Z6852,Z2498,Z2498⟩,⟨Z3464,(R Z7333 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3737,Z7508,(R u1 Z186 1)⟩,⟨Z1118,(R Z5369 u103 103),Z1118,Z1118⟩,⟨Z2070,Z6238,Z2070,Z2070⟩,⟨(R u117 Z2742 117),Z6983,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4250 u87 87),(R Z7735 u94 94),(R u65 Z428 65)⟩,⟨(R u91 Z1372 91),(R Z5667 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2254,(R Z6534 u94 94),Z2254,Z2254⟩,⟨(R u57 Z2926 57),Z7090,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z662 14),Z4648,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 Z1638 96),(R Z5767 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2412,(R Z6754 u94 94),Z2412,Z2412⟩,⟨Z3256,(R Z7217 u94 94),Z3256,Z3256⟩⟩,⟨⟨Z897,Z5171,Z897,Z897⟩,⟨Z1865,Z5958,Z1865,Z1865⟩,⟨Z2582,Z6884,Z2582,Z2582⟩,⟨Z3539,(R Z7359 u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,Z7395,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z5228 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1950,Z6042,Z1950,Z1950⟩,⟨Z2648,(R Z6907 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z275 u78 78),Z3805,Z7599,(R Z275 u78 78)⟩,⟨(R Z1207 u32 32),Z5411,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2128 121),Z6306,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2780 117),Z7011,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4498,(R Z7766 u94 94),(R u91 Z529 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5701,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2319 u61 61),Z6622,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z2946,(R Z7132 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z710 15),Z4694,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1736,Z5798,Z1736,Z1736⟩,⟨Z2456,Z6786,Z2456,Z2456⟩,⟨Z3335,Z7262,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3675,(R Z7448 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5277 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,Z6110,Z1972,Z1972⟩,⟨Z2693,Z6925,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z339 4),Z3874,Z7663,(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5550 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,(R Z6362 u94 94),Z2207,Z2207⟩,⟨(R u117 Z2834 117),Z7044,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4552 u103 103),Z7808,(R u68 Z580 68)⟩,⟨(R Z1472 u61 61),(R Z5725 u103 103),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2349,Z6702,Z2349,Z2349⟩,⟨(R u57 Z3002 57),Z7159,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4725 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1790,(R Z5825 u124 124),Z1790,Z1790⟩,⟨(R u64 Z2473 64),(R Z6829 u94 94),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3420,Z7299,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,Z7475,(R u68 Z164 68)⟩,⟨Z1081,(R (R Z5307 u87 87) u124 124),Z1081,Z1081⟩,⟨Z2032,Z6178,Z2032,Z2032⟩,⟨(R u53 Z2725 53),Z6944,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4175,Z7707,(R u68 Z377 68)⟩,⟨Z1329,(R Z5578 u124 124),Z1329,Z1329⟩,⟨Z2234,Z6462,Z2234,Z2234⟩,⟨(R Z2907 u128 128),Z7073,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4600,Z7844,(R (R Z647 u78 78) u79 79)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z5749 u103 103),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6734,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7185,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5135 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z5849,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2504 u128 128),Z6864,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3493,Z7340,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3756,Z7517,(R u65 Z208 65)⟩,⟨Z1125,(R (R Z5379 u106 106) u124 124),Z1125,Z1125⟩,⟨Z2076,(R Z6254 u94 94),Z2076,Z2076⟩,⟨(R u117 Z2747 117),(R Z6993 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,(R Z4302 u124 124),(R Z7739 u94 94),Z440⟩,⟨(R u91 Z1376 91),Z5675,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2266,(R Z6550 u94 94),Z2266,Z2266⟩,⟨(R u121 Z2930 121),Z7107,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4660,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5771 u106 106) u124 124),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u15 Z2416 15),Z6760,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3260 u128 128),Z7229,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z911,Z5179,Z911,Z911⟩,⟨(R u53 Z1883 53),Z5974,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2600,Z6889,Z2600,Z2600⟩,⟨Z3547,Z7365,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33552 ok33552)
