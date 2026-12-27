import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s32894 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 1080983764853276700) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 9372081028500401651824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 114359142055956) (lf 811051) (lf 811051))) (node (node (lf 2885787659) (lf 119852807454727) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688721) (lf 1035923579860729902) (lf 62125695688721) (lf 62125695688721)) (node (lf 680003) (lf 1022407286104293408) (lf 680003) (lf 680003)) (node (lf 13577312604388730732592) (lf 114360215797796) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 83572884127876) (lf 963882479369502796) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 8412643151291691417676) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 120960775381080) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065690684) (lf 14765555780) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805764239) (lf 1144040757645852677) (lf 10805764239) (lf 10805764239)) (node (lf 8486466154191170060422) (lf 8486529212276024311894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 90169483231246) (lf 1859779) (lf 1859779)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 126451891093532) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 1022398488803180558) (lf 131405666967695) (lf 131405666967695)) (node (lf 1663147) (lf 7305793441184017317910) (lf 1663147) (lf 1663147))) (node (node (lf 9887797112474236461060) (lf 138547525812252) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686353) (lf 9298077849736501100602) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587207) (lf 1022425978070679588) (lf 48934106587207) (lf 48934106587207)) (node (lf 13651140118577370775602) (lf 8560118009296671146032) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1761431) (lf 981902375437156438) (lf 1761431) (lf 1761431)) (node (lf 174826577149998) (lf 9371981929517390020684) (lf 174826577149998) (lf 174826577149998)) (node (lf 138553297944780) (lf 5903597691702104670220) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529086) (lf 1818844) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297054836503805968) (lf 1008901980485435420) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14564270279) (lf 8855446081551400173658) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 999906878945787918) (lf 1892455) (lf 1892455)) (lf 3309887))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 846773498378748044) (lf 7600977388355065577518) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62128917192783) (lf 81370504740884) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484301) (lf 90170691190816) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 1026916381478387758) (lf 5435957263) (lf 5435957263)) (node (lf 4094107669) (lf 963872582892437562) (lf 4094107669) (lf 4094107669)) (node (lf 8191327264458147414166) (lf 1022431476434206768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 103366441533496) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 1144031961552699399) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 8855419053356566134862) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 84671790792716) (lf 17114587355) (lf 17114587355)) (lf 3293449)) (node (node (lf 1351717) (lf 1135009369000722460) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 9372081016405773746266) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243941) (lf 5903651739295679725588) (lf 62129454243941) (lf 62129454243941)) (lf 3440975))) (node (node (node (lf 1253511) (lf 3506559) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 963865985822670894) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 1022431474689376278) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 114359947362336) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027202705) (lf 1008908580038639674) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 8486529196882861523002) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 118753900298302) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 14899707964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888236565) (lf 1144037459580928096) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630151028807) (lf 9372026966613175435342) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025179345) (lf 108861046964236) (lf 123710025179345) (lf 123710025179345)) (lf 3195163)) (node (node (lf 15503581351) (lf 1035941170838618140) (lf 15503581351) (lf 15503581351)) (node (lf 12249124497688531337228) (lf 1035953266674679908) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080992019110461640) (lf 7305757411287486660628) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277145)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 1026943867054456860) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758551622) (lf 1022399588180606988) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958125) (lf 118757188632596) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 125353386082332) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 9298239972726016966702) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1022420480244023328) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 127554355527716) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 112159112495180) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 8043744298613848326220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675162) (lf 122060287205464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 14765572166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966546583) (lf 1135039056419192944) (lf 14966546583) (lf 14966546583)) (node (lf 4899528773) (lf 8855473100950141190230) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 91268994875406) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669925) (lf 1135039055815114780) (lf 11879669925) (lf 11879669925)) (node (lf 131405532684431) (lf 1022425976594284558) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533805) (lf 118757322850326) (lf 8389533805) (lf 8389533805))) (node (node (lf 9961448974183116652550) (lf 139647037456412) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 417811) (lf 8265069188806141919290) (lf 417811) (lf 417811)) (node (lf 103367511405016791359471638) (lf 1022435873675477028) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007219) (lf 11811668016) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 1035945571099918422) (lf 3825410071) (lf 3825410071)) (node (lf 12416589985) (lf 1144026463994839116) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862875) (lf 78074720927756) (lf 140202833862875) (lf 140202833862875)) (lf 140204511707358)) (node (node (lf 1319065) (lf 95665565057052) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 8486529214475047567450) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 990906276760911886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227973))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 1062952877562298508) (lf 8855355985369596788782) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192777) (lf 1022435872601735188) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 990893083829141536) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 1135002772535476270) (lf 3288604689) (lf 3288604689)) (node (lf 1387141674337452052) (lf 8412697184591615311930) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9076798001593970114710) (lf 16845766704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 14899675192) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1035947767908483077) (lf 1269787) (lf 1269787)) (node (lf 5167980613) (lf 8486511193479468286030) (lf 5167980613) (lf 5167980613)) (node (lf 17114587343) (lf 990879888347234316) (lf 17114587343) (lf 17114587343)) (lf 3162383)) (node (node (lf 1026913085091496068) (lf 981896874993221660) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 9371972933313251541088) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 6789122476433113088020) (lf 62129454243913) (lf 62129454243913)) (lf 3375445))) (node (node (node (lf 1253509) (lf 95666571690012) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 8412697177994545545262) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579089) (lf 1044959918186889238) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 127554087092256) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 1035930175722176517) (lf 1812127763) (lf 1812127763)) (node (lf 1515689) (lf 1035930176930496570) (lf 1515689) (lf 1515689)) (node (lf 1008925627905540248) (lf 1022435875957178438) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543862660726840) (lf 120960238354494) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537051025429) (lf 1080989262411497479) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217785703672605851654) (lf 8265123247394833252438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 14765096972) (lf 123709890896033) (lf 123709890896033)) (lf 3522845)) (node (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 9298240002412830916708) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080992019110232232) (lf 8560136008302017871892) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 1135030259721961500) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 1022408384273760268) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 127553281785876) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 131950321729564) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 9372080992216517935150) (lf 16174686383) (lf 16174686383)) (node (lf 5570600981) (lf 1022435873407041568) (lf 5570600981) (lf 5570600981)) (node (lf 1085498367650955440) (lf 96768163708966) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1252047976952643590) (lf 1035941170838618117) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8389107771) (lf 963882478497087564) (lf 8389107771) (lf 8389107771)) (node (lf 123709890977997) (lf 14496522328) (lf 123709890977997) (lf 123709890977997)) (node (lf 1139548161054572732) (lf 118761215164496) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 999887088542466190) (lf 139646433427463) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5436416069) (lf 1080981566367072342) (lf 5436416069) (lf 5436416069)) (node (lf 134705812644005) (lf 96766553096206) (lf 134705812644005) (lf 134705812644005)) (lf 3277113))) (node (node (node (lf 303109) (lf 3473779) (lf 303109) (lf 303109)) (node (lf 12684976269) (lf 1144052852273938460) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125297806) (lf 1044959917650018318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501005) (lf 990879889286758426) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 927837189676056622) (lf 11745222795) (lf 11745222795)) (node (lf 12550824099) (lf 927843785873408058) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1022413883576811558) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 114361021104176) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 117656670634070) (lf 5972893717) (lf 5972893717)) (node (lf 12617908384) (lf 8412679181188222074958) (lf 12617908384) (lf 12617908384)) (node (lf 15101321431) (lf 6936642381429482881036) (lf 15101321431) (lf 15101321431)) (lf 3416479)) (node (node (lf 1843361) (lf 927843783054671900) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 1035947769116541018) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 122060555796494) (lf 135805726941351) (lf 135805726941351)) (lf 3342663))) (node (node (node (lf 335879) (lf 3473789) (lf 335879) (lf 335879)) (node (lf 34637904994347) (lf 8855364992568851546158) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901350691461164236816) (lf 1044959918052671508) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735143) (lf 1044923081460006944) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 918836587625283642) (lf 10805715087) (lf 10805715087)) (node (lf 12013854871) (lf 9298140900131284402234) (lf 12013854871) (lf 12013854871)) (node (lf 8120901719) (lf 1044959920468590648) (lf 8120901719) (lf 8120901719)) (node (lf 7986798679) (lf 107764756545596) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707979) (lf 1144034161046044762) (lf 50031738707979) (lf 50031738707979)) (node (lf 125907840311491) (lf 1026933972792016974) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520556769360) (lf 990888684440387596) (lf 193520556769360) (lf 193520556769360)) (lf 3326223)) (node (node (lf 10847144904496058220550) (lf 1080976068271767580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 9371981940512506298464) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 7231862348601457147924) (lf 62129454227529) (lf 62129454227529)) (lf 3490133))) (node (node (node (lf 1384593) (lf 102263641554972) (lf 1384593) (lf 1384593)) (node (lf 792729753094504590) (lf 9298140893534214635566) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8265082710607389065360) (lf 1022418280818081818) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762097385646) (lf 96768029491236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 1080966174076698682) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487963) (lf 9298239979323086733370) (lf 33539064487963) (lf 33539064487963)) (node (lf 123159866572952) (lf 15235334214) (lf 123159866572952) (lf 123159866572952)) (node (lf 1007707) (lf 1802302) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477261) (lf 1144039658738401380) (lf 33537319477261) (lf 33537319477261)) (node (lf 127007486189767) (lf 9298140915524447191126) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976714764448) (lf 81373390077966) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277089)) (node (node (lf 3825541157) (lf 1035945568885194780) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 1080990362460094566) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007725) (lf 9932619796) (lf 1007725) (lf 1007725)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3506539) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 125352379449372) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 1022435872064864268) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 96767089967126) (lf 1958059) (lf 1958059))) (node (node (lf 42333143965709) (lf 9060679708) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450129) (lf 8265060181606887161914) (lf 1450129) (lf 1450129)) (node (lf 1531272257321074708) (lf 15235022880) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 974899) (lf 8560172046994641551398) (lf 974899) (lf 974899))) (node (node (lf 14429659287) (lf 113258624122958) (lf 14429659287) (lf 14429659287)) (node (lf 16980091067) (lf 1008918474770874444) (lf 16980091067) (lf 16980091067)) (node (lf 1135030266232520908) (lf 2056412) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1720444884832141422) (lf 127557308317776) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 122056126677134) (lf 918829986595848220) (lf 122056126677134) (lf 122056126677134)) (node (lf 7047094345) (lf 1144031961552978006) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229092) (lf 8560136005003482988558) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440955))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 12685025421) (lf 8855274920576303972398) (lf 12685025421) (lf 12685025421)) (node (lf 53331750412365) (lf 1022405086275698708) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974509) (lf 114359544709146) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 963865986829303854) (lf 1187857) (lf 1187857)) (node (lf 3825623061) (lf 8265105217603160948794) (lf 3825623061) (lf 3825623061)) (node (lf 118211661586583) (lf 1022435873809694758) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 14899609648) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 1135024762768031830) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 9298122896727891165262) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 82472767504396) (lf 140202699612375) (lf 140202699612375)) (lf 3178761)) (node (node (lf 11476967587) (lf 1026922976333217820) (lf 11476967587) (lf 11476967587)) (node (lf 6107521091) (lf 9298239996915272777818) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394278) (lf 5903633724897170210836) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457357))) (node (node (node (lf 335897) (lf 3383707) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 8043744282121173909550) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 1022407285433204758) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735087) (lf 7674737335355692335136) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 963872583764852794) (lf 11879456909) (lf 11879456909)) (node (lf 135252279705750) (lf 8855446063959214129210) (lf 135252279705750) (lf 135252279705750)) (node (lf 8120967257) (lf 1044959920737026108) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 990910677894496316) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 123153356161031) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 9298194954321929224270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401054597152) (lf 122055186432012) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277079)) (node (node (lf 15503532199) (lf 963883575726948380) (lf 15503532199) (lf 15503532199)) (node (lf 12249124497688531386436) (lf 1135030259722158176) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789404901) (lf 7969822183543728963604) (lf 132506789404901) (lf 132506789404901)) (lf 3424599))) (node (node (node (lf 1646761) (lf 117656670355484) (lf 1646761) (lf 1646761)) (node (lf 1071953480082833550) (lf 1008901982096457774) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8855446076609772716176) (lf 1022435873004388378) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 103365099356196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 9372080998813587701818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547386998810) (lf 124809469624400) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2056411) (lf 999913479639531588) (lf 2056411) (lf 2056411))) (node (node (lf 10478020867438799912972) (lf 126451891093509) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127008023044291) (lf 8855446079352376918102) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 990879888481452046) (lf 827491) (lf 827491)) (lf 3227943)) (node (node (lf 7046897705) (lf 1144031961552699420) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 1144040757646000230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007727) (lf 107762072190996) (lf 1007727) (lf 1007727)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 119854821228572) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1144052852273938552) (lf 1695823) (lf 1695823)) (node (lf 1007691) (lf 990910675210141716) (lf 1007691) (lf 1007691))) (node (node (lf 1812062219) (lf 119855827861532) (lf 1812062219) (lf 1812062219)) (node (lf 1369121227842846736) (lf 9298194936729743179822) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6107619411) (lf 1022408385615937568) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 118758262374436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83572884127876) (lf 981896877879017548) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126003273486450858) (lf 8486430127586663841868) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122610245066907) (lf 124809335472216) (lf 122610245066907) (lf 122610245066907)) (node (lf 208915598884924) (lf 14899773508) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 14966595735) (lf 1144040758115811430) (lf 14966595735) (lf 14966595735)) (node (lf 8486466157489772093574) (lf 1026938370838528086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 7674593210272011567118) (lf 1859747) (lf 1859747)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1135033558256893980) (lf 11745452171) (lf 11745452171)) (node (lf 122609439695047) (lf 1022405085873045518) (lf 122609439695047) (lf 122609439695047)) (node (lf 9224444023323630321834) (lf 990900779739562006) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 139646432673797) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 9371864826031473524794) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 936838889090973732) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 101166881374256) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1008923970718318599) (lf 1253401) (lf 1253401)) (node (lf 12685090993) (lf 1080976068808933452) (lf 12685090993) (lf 12685090993)) (node (lf 138553499295948) (lf 6493893502061884063756) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678942) (lf 15571058792) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10625756950164750401552) (lf 1026916379263352860) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 1008926171352268890) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 8560172033800502018062) (lf 57731273252903) (lf 57731273252903)) (lf 3350935))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 1062952877965000868) (lf 7896125293534955274286) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843434513) (lf 1022425976996937748) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072813) (lf 7674638256163890004000) (lf 2072813) (lf 2072813))) (node (node (lf 2214731789) (lf 1035923580733145134) (lf 2214731789) (lf 2214731789)) (node (lf 3825508373) (lf 9298122885732774887482) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002144061571222) (lf 124809469362224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16913440996) (lf 12348538936) (lf 16913440996) (lf 16913440996))) (node (node (lf 12416458905) (lf 1144031962157006934) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 981897976518230094) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 6493974566855176880140) (lf 140202699579599) (lf 140202699579599)) (lf 3326217)) (node (node (lf 6778331173) (lf 1144016568389681180) (lf 6778331173) (lf 6778331173)) (node (lf 13758980235) (lf 8486529217773582450784) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755045) (lf 6936669407425293664276) (lf 66527500755045) (lf 66527500755045)) (lf 3457359))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 9298122879135705120814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 1022435872735952918) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 118757993938976) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 1008908577555300359) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 9298185936127558189114) (lf 8120639529) (lf 8120639529)) (node (lf 123709622509769) (lf 1044942873944719428) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988264484952) (lf 127555966140476) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 18143888236557) (lf 1035953265466703877) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630151012419) (lf 1135020364117508174) (lf 56630151012419) (lf 56630151012419)) (node (lf 123710025113761) (lf 990906276626694156) (lf 123710025113761) (lf 123710025113761)) (lf 3244315)) (node (node (lf 8486285992611741450374) (lf 1080977167783411740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 9298194966416557129828) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461608) (lf 7674692292762348781588) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 1035951066443415580) (lf 15637815465) (lf 15637815465)) (node (lf 100949364581849158054887438) (lf 1022401787203895308) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941731) (lf 1044956069761974292) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 126450682527749) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 9372026949020989390894) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 87967574507552) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919587504) (lf 6789194543922755797030) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1252013892092182534) (lf 1135019265209892940) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1126002723126591642) (lf 8265105227498765598796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 1044959922616074328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 14899789894) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966546575) (lf 1144046255673950320) (lf 14966546575) (lf 14966546575)) (node (lf 5436416071) (lf 1035945570093285462) (lf 5436416071) (lf 5436416071)) (node (lf 13134568226422340206660) (lf 7674638246268285353998) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3506485))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 12685025451) (lf 1144046255204073500) (lf 12685025451) (lf 12685025451)) (node (lf 8781650092566125297862) (lf 936826794463068174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 14765178902) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593089371192508422) (lf 837765197128482862) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1532083) (lf 8412643141396086767674) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713690646) (lf 124809335046180) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056439) (lf 107763951239216) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 1080981567239487574) (lf 5972893719) (lf 5972893719)) (node (lf 103366442483872) (lf 9372081008709192351820) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321435) (lf 5682263784414951669772) (lf 15101321435) (lf 15101321435)) (lf 1148555360443678942)) (node (node (lf 15100813465) (lf 1135002771930857500) (lf 15100813465) (lf 15100813465)) (node (lf 14564335817) (lf 1026940569861783642) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 114358739402766) (lf 131407277777095) (lf 131407277777095)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 1062952877964951692) (lf 9371864819434403758126) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 101553310987325458780586000) (lf 120956211978260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 990895282852429856) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 1144009971790233646) (lf 5436088337) (lf 5436088337)) (node (lf 1387141673934684180) (lf 8486484160886587736122) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1777753) (lf 1022425979412856888) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 936852081955291196) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029725442067) (lf 1080983766262743130) (lf 50029725442067) (lf 50029725442067)) (node (lf 6778626117) (lf 8855446074954330406990) (lf 6778626117) (lf 6778626117)) (node (lf 9371954918371161194702) (lf 87970325725196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211535)) (node (node (lf 1368103) (lf 1008918473160097820) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 8855473106447699329120) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755017) (lf 6936696429023057936404) (lf 66527500755017) (lf 66527500755017)) (lf 3391829))) (node (node (node (lf 1384581) (lf 102258473926661) (lf 1384581) (lf 1384581)) (node (lf 131403519221927) (lf 8486484154289517969454) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353737) (lf 15234940950) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 7674593222366639472676) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 1035930177802911802) (lf 10134659219) (lf 10134659219)) (node (lf 1515673) (lf 9298194943326812946490) (lf 1515673) (lf 1515673)) (node (lf 123159866687640) (lf 124809335324742) (lf 123159866687640) (lf 123159866687640)) (node (lf 1693419987324829752) (lf 122060286918718) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 33537051025421) (lf 125353252028516) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821732469624815622) (lf 8486484176279750525014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 14899314700) (lf 123709622460577) (lf 123709622460577)) (lf 3178785)) (node (node (lf 3825541159) (lf 981902372551442460) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301381) (lf 9372026978707803340900) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992018976014504) (lf 103364025614356) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 3959775267) (lf 1144037459110920220) (lf 3959775267) (lf 3959775267)) (node (lf 122609573945547) (lf 1022418279878557708) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958115) (lf 6789122477532624715798) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 131950455947292) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849681) (lf 7600977394952135344186) (lf 132503030849681) (lf 132503030849681)) (node (lf 5973254165) (lf 124809335013408) (lf 5973254165) (lf 5973254165)) (node (lf 1085497268139327664) (lf 8560118003799113007142) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118207768879251) (lf 1035941172919189582) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860061) (lf 9298122895628379537484) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 15235530972) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548160517701820) (lf 122060556337232) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122056529363094) (lf 1144052852743716988) (lf 122056529363094) (lf 122056529363094)) (node (lf 5973286981) (lf 9298239994716249522262) (lf 5973286981) (lf 5973286981)) (node (lf 128108474179749) (lf 8560117990604973473806) (lf 128108474179749) (lf 128108474179749)) (lf 3309881))) (node (node (node (lf 565253) (lf 3506547) (lf 565253) (lf 565253)) (node (lf 12685025445) (lf 7600896323561772761134) (lf 12685025445) (lf 12685025445)) (node (lf 8781650092566125265038) (lf 15234875406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 87971265249306) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 927837189810274350) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 9298086856935755857978) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 1022418281623388198) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 990910677089189936) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 117655797940231) (lf 3825475609) (lf 3825475609)) (node (lf 12349472928) (lf 8486466157483194499150) (lf 12349472928) (lf 12349472928)) (node (lf 15101321423) (lf 7231790286609372577804) (lf 15101321423) (lf 15101321423)) (lf 3482023)) (node (node (lf 1335331) (lf 963872580610506780) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 9298194960918998990938) (lf 5302231115) (lf 5302231115)) (node (lf 131407143297191) (lf 14765113358) (lf 131407143297191) (lf 131407143297191)) (lf 3375437))) (node (node (node (lf 204817) (lf 3506557) (lf 204817) (lf 204817)) (node (lf 26941189349391) (lf 927837188803641390) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573325) (lf 15234924564) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 10737926176) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 927843783054671877) (lf 11879456911) (lf 11879456911)) (node (lf 16577257623) (lf 9371927876426256826426) (lf 16577257623) (lf 16577257623)) (node (lf 5973401625) (lf 15235219512) (lf 5973401625) (lf 5973401625)) (node (lf 17114783975) (lf 108864268189756) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404368996933625331722) (lf 1035951066443415557) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125907840344261) (lf 9371972923417646891086) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556769312) (lf 96766418878476) (lf 193520556769312) (lf 193520556769312)) (lf 3162391)) (node (node (lf 10847144907794660253702) (lf 112158239719452) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388921925) (lf 1080987063925211232) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 990882087907393556) (lf 66528037642313) (lf 66528037642313)) (lf 3539285))) (node (node (node (lf 1646737) (lf 112159112134684) (lf 1646737) (lf 1646737)) (node (lf 1071953480082866342) (lf 9371927869829187059758) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8855378520966094717072) (lf 1022420479841370138) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 990893084097576996) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 1080966174210916410) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 9372026955618059157562) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 1022435876628267088) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 1818686) (lf 1007675) (lf 1007675))) (node (node (lf 33537050976269) (lf 1080990361923141637) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 9371927891819419615318) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714698912) (lf 82472901722126) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178789)) (node (node (lf 7046766629) (lf 1080981565829988380) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 9298240003512342544486) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 7969876226739257507860) (lf 893003) (lf 893003)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (node (lf 1532075) (lf 1135032458745249820) (lf 1532075) (lf 1532075)) (node (lf 114912858267791) (lf 124809469067276) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 990893083158052886) (lf 1859787) (lf 1859787))) (node (node (lf 9887580933094851559428) (lf 138546786828293) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974449) (lf 8486421110491804434490) (lf 1974449) (lf 1974449)) (node (lf 186922480205844) (lf 1022408385884373028) (lf 186922480205844) (lf 186922480205844)) (node (lf 811091) (lf 999907980068044838) (lf 811091) (lf 811091))) (node (node (lf 1237139) (lf 1135020364117164037) (lf 1237139) (lf 1237139)) (node (lf 16980091067) (lf 9371954907919625748556) (lf 16980091067) (lf 16980091067)) (node (lf 123160135155916) (lf 1818723) (lf 123160135155916) (lf 123160135155916)) (node (lf 14093884496544902529086) (lf 14765719640) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 927837185984806940) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 9372081014206750490710) (lf 7047159881) (lf 7047159881)) (node (lf 8707908163813707907236) (lf 103363622961166) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473723))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 15906349233) (lf 837765196256067630) (lf 15906349233) (lf 15906349233)) (node (lf 62127843434573) (lf 1022407285298987028) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 118757591285786) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 981880385204600878) (lf 1140973581) (lf 1140973581)) (node (lf 4094058517) (lf 8412679170193105797178) (lf 4094058517) (lf 4094058517)) (node (lf 122609976533143) (lf 124809335062566) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 127555160834096) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 1135024762902249558) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 9371909873022863589454) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 5903651734897633214476) (lf 14967070935) (lf 14967070935)) (lf 3211529)) (node (node (lf 12013838499) (lf 1035930175722176540) (lf 12013838499) (lf 12013838499)) (node (lf 6107521035) (lf 9372026973210245202010) (lf 6107521035) (lf 6107521035)) (node (lf 9076843046387410583718) (lf 6789077440436839301140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 34637770743847) (lf 8265105211006091182126) (lf 34637770743847) (lf 34637770743847)) (node (lf 132506252353743) (lf 1022408384944848918) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 990900780410650656) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 963872583899070522) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675349635222) (lf 1008908579166224442) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288921) (lf 15235252284) (lf 6510288921) (lf 6510288921)) (node (lf 2023655) (lf 999917877149237308) (lf 2023655) (lf 2023655))) (node (node (lf 14698111115) (lf 123154362990688) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 9371981930616901648462) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212121) (lf 9395748876) (lf 123710025212121) (lf 123710025212121)) (lf 3293463)) (node (node (lf 11745419427) (lf 981897974504865820) (lf 11745419427) (lf 11745419427)) (node (lf 12248998395249496195084) (lf 1144037459111116896) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789404873) (lf 990893083023835156) (lf 132506789404873) (lf 132506789404873)) (lf 3473751))) (node (node (node (lf 7379454317793767374980) (lf 117656804573212) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 9298167915131978907694) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 124809469181978) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 936838887815757860) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 1135009369739460666) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 7896134317226884448332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 1044959922079203408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 8560226106682844512324) (lf 2056379) (lf 2056379))) (node (node (lf 10805797015) (lf 126452763656294) (lf 10805797015) (lf 10805797015)) (node (lf 127008023109831) (lf 1008923972329013334) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 87970459942926) (lf 843875) (lf 843875)) (lf 3260711)) (node (node (lf 11342766245) (lf 1008926169741606940) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 9372081023002843512934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 8560181044298291658772) (lf 909387) (lf 909387)) (lf 3375461))))) (node (node (node (node (node (lf 90119) (lf 3539301) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 1135026961187029020) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139655) (lf 1022395190134030348) (lf 44535523139655) (lf 44535523139655)) (node (lf 614443) (lf 999917874464882708) (lf 614443) (lf 614443))) (node (node (lf 2885804043) (lf 123154362794012) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660448272) (lf 9371981913024715604014) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14698602707) (lf 1022413883174158368) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 14765293604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10000416900) (lf 1035940071326973957) (lf 10000416900) (lf 10000416900)) (node (lf 1126003273486450842) (lf 927853681478058060) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122610245001371) (lf 122060287008856) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711436586065690684) (lf 127556503011396) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14966595727) (lf 131950321795184) (lf 14966595727) (lf 14966595727)) (node (lf 8486466157489704943750) (lf 9298185951520720978006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 999890386271125518) (lf 1876069) (lf 1876069)) (lf 3326257))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 1144040757645852700) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 1022407284896333838) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 990906277297782806) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 139646903238684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 483379) (lf 7896134307331279798330) (lf 483379) (lf 483379)) (node (lf 12618104419557713788998) (lf 1022431475628900388) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007267) (lf 103365904662576) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 1035945568885194757) (lf 1677910037) (lf 1677910037)) (node (lf 12685090977) (lf 9372026965513663807564) (lf 12685090977) (lf 12685090977)) (node (lf 123710025195735) (lf 7674485122781442850828) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204511772910) (lf 15571075176) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1297089471455625232) (lf 1035923578652311580) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399365) (lf 9298167939321234718810) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 107761669537806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3547567))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 1062946280492531852) (lf 8043699246124900122670) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192781) (lf 1022431474555158548) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941709) (lf 990888685782564896) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 1080959577006932014) (lf 3288473613) (lf 3288473613)) (node (lf 4093943829) (lf 9371909862027747311674) (lf 4093943829) (lf 4093943829)) (node (lf 9076770979996205891734) (lf 1044959919931719728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 114361557975096) (lf 2023543) (lf 2023543))) (node (node (lf 14563942553) (lf 1008926172224684122) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 9298140911126400680014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038159) (lf 6936696424625011425292) (lf 14967038159) (lf 14967038159)) (lf 3195149)) (node (node (lf 10773348921001831055364) (lf 927853678659469340) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198019) (lf 8855464099248444571744) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 990876590349172756) (lf 57731273498665) (lf 57731273498665)) (lf 3244369))) (node (node (node (lf 1646727) (lf 139646903238663) (lf 1646727) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 9371909855430677545006) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132506252353741) (lf 124809334931478) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 14765260832) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 1008908580172857402) (lf 1543675923) (lf 1543675923)) (node (lf 8120639513) (lf 9371972912422530613306) (lf 8120639513) (lf 8120639513)) (node (lf 123709622509721) (lf 15235317828) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693419988264484920) (lf 122058944577598) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 33537319477275) (lf 1035953267547095140) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630687948871) (lf 1144027563506466894) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961617) (lf 114358605185036) (lf 123709890961617) (lf 123709890961617)) (lf 3440925)) (node (node (lf 1384489) (lf 113257751363612) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 9371981942711529554020) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855486620552901755048) (lf 7969840197942238478356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1080987063388209180) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758551566) (lf 1022405085738827788) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056429) (lf 14765162516) (lf 2056429) (lf 2056429))) (node (node (lf 13624254603) (lf 126452763508764) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849705) (lf 1135002771931463726) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 1022425977802244128) (lf 14698569875) (lf 14698569875)) (node (lf 8892402629997261095088) (lf 999895885439959078) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777027746147745798) (lf 1144026464464650316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 8486466156383682871372) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 14496325720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548161054703836) (lf 990910679236673616) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14966513807) (lf 138547391594616) (lf 14966513807) (lf 14966513807)) (node (lf 5973286983) (lf 9298194958719975735382) (lf 5973286983) (lf 5973286983)) (node (lf 13134568226422340206628) (lf 999895883829346318) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3522869))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 11879669901) (lf 138546787581980) (lf 11879669901) (lf 11879669901)) (node (lf 8191291231262545068174) (lf 1022431474152505358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501029) (lf 127553416003606) (lf 8389501029) (lf 8389501029))) (node (node (lf 11745239183) (lf 837765197262700590) (lf 11745239183) (lf 11745239183)) (node (lf 1466531) (lf 8486430117691059191866) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 1044959919126413348) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 108863462883376) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 1080981567373705302) (lf 2214797333) (lf 2214797333)) (node (lf 12617973936) (lf 8043744299713359953998) (lf 12617973936) (lf 12617973936)) (node (lf 123710025162959) (lf 5903624713299868942348) (lf 123710025162959) (lf 123710025162959)) (lf 3195139)) (node (node (lf 1319057) (lf 1144009971319816220) (lf 1319057) (lf 1319057)) (node (lf 15638077641) (lf 9371972930014716657754) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 990910674807488526) (lf 131407277777063) (lf 131407277777063)) (lf 3260743))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 7896134300734210031662) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 122055723606036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 103364830920736) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 1144009971924451374) (lf 5436219409) (lf 5436219409)) (node (lf 12416606375) (lf 8855419042361449857082) (lf 12416606375) (lf 12416606375)) (node (lf 6510288983) (lf 1022431476971077688) (lf 6510288983) (lf 6510288983)) (node (lf 8523800679) (lf 1044938474622795836) (lf 8523800679) (lf 8523800679))) (node (node (lf 50029725442059) (lf 119855693889626) (lf 50029725442059) (lf 50029725442059)) (node (lf 97926681079912863791333380) (lf 1008919574282502222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 91268860657676) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 10846892702916925472774) (lf 1026932871938015260) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698504331) (lf 1035951067651424352) (lf 14698504331) (lf 14698504331)) (node (lf 66527500754985) (lf 990879888884105236) (lf 66527500754985) (lf 66527500754985)) (lf 3424597))) (node (node (node (lf 1646725) (lf 102263507337244) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 8855419035764380090414) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353681) (lf 1022405086678351898) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 6789194542823244169252) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 1035930175722176519) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 9371981919621785370682) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 124809469542470) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 14496235582) (lf 1024123) (lf 1024123))) (node (node (lf 18143888187405) (lf 1135032459349426276) (lf 18143888187405) (lf 18143888187405)) (node (lf 118210990497987) (lf 8855419057754612645974) (lf 118210990497987) (lf 118210990497987)) (node (lf 1013431976714764496) (lf 127552744914956) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211553)) (node (node (lf 7046766631) (lf 1008923970718318620) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 1135032458745413732) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 120956211675156) (lf 909421) (lf 909421)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 3959775243) (lf 1035953265466703900) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300559) (lf 1022425976460066828) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056431) (lf 87970996813846) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 8926461980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450153) (lf 7896125300132025040954) (lf 1450153) (lf 1450153)) (node (lf 186922882973764) (lf 122056528912416) (lf 186922882973764) (lf 186922882973764)) (node (lf 974947) (lf 103365233573926) (lf 974947) (lf 974947))) (node (node (lf 1253527) (lf 1080977169192976462) (lf 1253527) (lf 1253527)) (node (lf 8389107741) (lf 9371909871923351961676) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766861) (lf 1802339) (lf 139103053766861) (lf 139103053766861)) (node (lf 9335178535360133824700) (lf 14765654096) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122056529363086) (lf 1144052852877934716) (lf 122056529363086) (lf 122056529363086)) (node (lf 7047028805) (lf 9372026971011221946454) (lf 7047028805) (lf 7047028805)) (node (lf 134705543946405) (lf 101164599672846) (lf 134705543946405) (lf 134705543946405)) (lf 3359035))) (node (node (node (lf 1155205) (lf 3539315) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 7896044228741662457902) (lf 11879620749) (lf 11879620749)) (node (lf 8781650092016033906830) (lf 16845488142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 96767358402586) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892968591) (lf 963865986695086126) (lf 13892968591) (lf 13892968591)) (node (lf 4094107699) (lf 9371873833230728282170) (lf 4094107699) (lf 4094107699)) (node (lf 122610110881943) (lf 1022424878693253158) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 118759067680816) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 117656804851798) (lf 5972959257) (lf 5972959257)) (node (lf 103366442483872) (lf 8855401038958056620110) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114603743) (lf 990873291277369356) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 2617548835) (lf 981886979388424220) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 9371981937213971415130) (lf 6107537483) (lf 6107537483)) (node (lf 135805189808295) (lf 14899331086) (lf 135805189808295) (lf 135805189808295)) (lf 3391821))) (node (node (node (lf 335889) (lf 3539325) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 9298086850338686091310) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595533) (lf 1022401787874983958) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927727) (lf 990899680899006496) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 927843786745823290) (lf 14026940559) (lf 14026940559)) (node (lf 101167016493206) (lf 8412724206189379584058) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526963769431) (lf 1022431477239513148) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 7969930291925018607676) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627475) (lf 1080987064797626464) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 8855473096552094679118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 193520556703776) (lf 990895281510252556) (lf 193520556703776) (lf 193520556703776)) (lf 3211543)) (node (node (lf 11342766243) (lf 1135019264605519900) (lf 11342766243) (lf 11342766243)) (node (lf 44535388921869) (lf 9298240000213807661152) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 8560027921910960783380) (lf 66528037642281) (lf 66528037642281)) (lf 3359063))) (node (node (node (lf 1384601) (lf 112159246352412) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 8412724199592309817390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906966672) (lf 1022425977399590938) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695761) (lf 8560118002699601379364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 102263507845178) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 1135009369001230394) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558312547387064394) (lf 120960238510160) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072827) (lf 15570108478) (lf 2072827) (lf 2072827))) (node (node (lf 10478020867438799962132) (lf 1080990363332509798) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393151171) (lf 8412724221582542372950) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976446263456) (lf 6493974567954688507918) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162407)) (node (node (lf 3825606697) (lf 117655797940252) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629901) (lf 9372026979807314968678) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 990899680093700116) (lf 892971) (lf 892971)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 1400971) (lf 1144039658134208540) (lf 1400971) (lf 1400971)) (node (lf 131406606508239) (lf 1044959917515800588) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859755) (lf 101165136543766) (lf 1859755) (lf 1859755))) (node (node (lf 81000833945388945089052676) (lf 138547391594524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 8855355991966666555450) (lf 16174686353) (lf 16174686353)) (node (lf 186922882859028) (lf 1022413883442593828) (lf 186922882859028) (lf 186922882859028)) (node (lf 811059) (lf 118758396592166) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 1135020364117164039) (lf 14429642899) (lf 14429642899)) (node (lf 2072765) (lf 8855473095452583051340) (lf 2072765) (lf 2072765)) (node (lf 138553499295962) (lf 1859806) (lf 138553499295962) (lf 138553499295962)) (node (lf 1720444884832141374) (lf 14899937368) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 53328528777241) (lf 963865983540641820) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512069) (lf 8412724223781565628506) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 1044913185855356942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506491))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 15906250893) (lf 9297996778346138517550) (lf 15906250893) (lf 15906250893)) (node (lf 53331750412361) (lf 1022418280415428628) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 14765211674) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 981880385338818606) (lf 2214731791) (lf 2214731791)) (node (lf 3422855189) (lf 8486466146488078221370) (lf 3422855189) (lf 3422855189)) (node (lf 135804116066455) (lf 1044959919260631078) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 7969840217733447778360) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 1144031961552699397) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 8265123242996786741326) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 6936669403027247153164) (lf 140202699612367) (lf 140202699612367)) (lf 3227913)) (node (node (lf 11476983971) (lf 1080966172666970140) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 1135026961187274842) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 999881590580625428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359055))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 25841409253391) (lf 8486466139891008454702) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573265) (lf 1022418280549646358) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 108862389141536) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 981886982274367546) (lf 11879587985) (lf 11879587985)) (node (lf 135252279607446) (lf 9298167921729048674362) (lf 135252279607446) (lf 135252279607446)) (node (lf 8120901657) (lf 16845865020) (lf 8120901657) (lf 8120901657)) (node (lf 2023639) (lf 118759872987196) (lf 2023639) (lf 2023639))) (node (node (lf 14698373275) (lf 1135030260326170720) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649892996) (lf 1080977168320561230) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025212113) (lf 8560172032700990390284) (lf 123710025212113) (lf 123710025212113)) (lf 3326231)) (node (node (lf 127005338427555) (lf 1008919572671741980) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386380) (lf 9372081019704308629600) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404841) (lf 101165002326036) (lf 132506789404841) (lf 132506789404841)) (lf 3490135))) (node (node (node (lf 1006739467) (lf 119852807454725) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 1026916380605972526) (lf 1450033) (lf 1450033)) (node (lf 712787) (lf 1044959918455324698) (lf 712787) (lf 712787)) (node (lf 13577312605488510795824) (lf 8560172045895129923620) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 1144016568860000314) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 8043708269816829296716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 13959454800) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 114362363281476) (lf 2072701) (lf 2072701))) (node (node (lf 10805797007) (lf 126452897874022) (lf 10805797007) (lf 10805797007)) (node (lf 7896134315035445444742) (lf 9298167937122211463254) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876195) (lf 7674584203072756809742) (lf 1876195) (lf 1876195)) (lf 3309863)) (node (node (lf 11879653543) (lf 1026940568519524380) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 1135039055815180400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 108861583835156) (lf 909355) (lf 909355)) (lf 3391845))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 1144034160575987740) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 1022398488668962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 8560262109091584475156) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 125353251864604) (lf 9597722763) (lf 9597722763)) (node (lf 1450159) (lf 1080959576134516782) (lf 1450159) (lf 1450159)) (node (lf 14430134467) (lf 1022418281220735008) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 14899511332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10201768068) (lf 1080976069681348684) (lf 10201768068) (lf 10201768068)) (node (lf 1126003273486385306) (lf 9371873843126332932172) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224371956933029675210) (lf 124809469689944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 208915598770236) (lf 122060556255302) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10403111055) (lf 131950456012912) (lf 10403111055) (lf 10403111055)) (node (lf 1646665) (lf 9371972927815693402198) (lf 1646665) (lf 1646665)) (node (lf 59930430971941) (lf 8560036925811680657422) (lf 59930430971941) (lf 59930430971941)) (lf 3375413))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 131949449314332) (lf 12550758539) (lf 12550758539)) (node (lf 122609439662223) (lf 1022413881966198798) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194661) (lf 114359276273686) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 139646432673799) (lf 1171471) (lf 1171471)) (node (lf 417827) (lf 8043708259921224646714) (lf 417827) (lf 417827)) (node (lf 12618104419557713788950) (lf 936838890701586468) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007251) (lf 891809487940730928) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 1035945568885194759) (lf 2214797335) (lf 2214797335)) (node (lf 12685025441) (lf 1135019264605880396) (lf 12685025441) (lf 12685025441)) (node (lf 123710025195727) (lf 999877191997177868) (lf 123710025195727) (lf 123710025195727)) (lf 140204511772894)) (node (node (lf 10625756950164750401552) (lf 1080959575597105180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 9371954915616207143002) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 108861181181966) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 1062952877965000844) (lf 8486421103894734667822) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843418129) (lf 972858890016981012) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 96767761055776) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 95666438078510) (lf 5435957261) (lf 5435957261)) (node (lf 1387141674337452068) (lf 8265123232001670463546) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 9076798002144061472918) (lf 15235153968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523817079) (lf 14765457464) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 1008926172358901850) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 9371927887421373104206) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 7674566187574735667212) (lf 17114587351) (lf 17114587351)) (lf 3244301)) (node (node (lf 15369281699) (lf 963882476215304220) (lf 15369281699) (lf 15369281699)) (node (lf 14698537163) (lf 1026943868396666976) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642343) (lf 84672327663636) (lf 66528037642343) (lf 66528037642343)) (lf 3342673))) (node (node (node (lf 1187973) (lf 95666437472284) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 8265123225404600696878) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556881) (lf 124809469149206) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 14899478560) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 1026922978548154426) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262794264) (lf 8855473085556978401338) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123159866687688) (lf 1022431477910601798) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693419988264353848) (lf 122059078811710) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 15944730714125) (lf 1080989263820882020) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 9372081009808703979598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961569) (lf 990910674673270796) (lf 123709890961569) (lf 123709890961569)) (lf 3490077)) (node (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1080989262948466788) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 990895282047123476) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3506535) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 123153356161052) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 1022407284762116108) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941707) (lf 14899380244) (lf 1941707) (lf 1941707))) (node (node (lf 10403045515) (lf 126452897726492) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 1144009971320422446) (lf 11879702673) (lf 11879702673)) (node (lf 5973368901) (lf 1022431475360464928) (lf 5973368901) (lf 5973368901)) (node (lf 1085498367919390896) (lf 8560081975002093977638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1252047977019793414) (lf 1026933973664432206) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4094124061) (lf 8855401037858544992332) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 15235481688) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 999917878491414608) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 87971266216078) (lf 139646903238776) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047028807) (lf 9371981935014948159574) (lf 7047028807) (lf 7047028807)) (node (lf 13134568224772871192612) (lf 8560081961807954444302) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3227961))) (node (node (node (lf 172037) (lf 3424627) (lf 172037) (lf 172037)) (node (lf 11476967565) (lf 139646433427484) (lf 11476967565) (lf 11476967565)) (node (lf 8781587041621250719886) (lf 1022435872199081998) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693645) (lf 6936696432321592819738) (lf 7315693645) (lf 7315693645))) (node (node (lf 13892722831) (lf 918829990421299246) (lf 13892722831) (lf 13892722831)) (node (lf 1466515) (lf 8855364999165921312826) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 15235055652) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 990906279042613296) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 117655797940229) (lf 3825410069) (lf 3825410069)) (node (lf 12617973920) (lf 8265105228598277226574) (lf 12617973920) (lf 12617973920)) (node (lf 140202833862871) (lf 6051198665889813790732) (lf 140202833862871) (lf 140202833862871)) (lf 3260675)) (node (node (lf 15100813457) (lf 918836583665713180) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 8855473103149164445786) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 118756785979406) (lf 128108608413863) (lf 128108608413863)) (lf 3293511))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 26941189349415) (lf 8043708253324154880046) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461298454544) (lf 124809469132820) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584210991) (lf 122056528609312) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 918836587491065914) (lf 9731956877) (lf 9731956877)) (node (lf 12416508055) (lf 981886981401952314) (lf 12416508055) (lf 12416508055)) (node (lf 5973401673) (lf 1022435875017654328) (lf 5973401673) (lf 5973401673)) (node (lf 8523800663) (lf 12616974396) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 1135026961791287386) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342723) (lf 9298167932724164952142) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332287299617) (lf 7674638245168773726220) (lf 53332287299617) (lf 53332287299617)) (lf 3260687)) (node (node (lf 88859811084653856798556166) (lf 1035940071326973980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 9298194964217533874272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642341) (lf 87970862596116) (lf 66528037642341) (lf 66528037642341)) (lf 3473749))) (node (node (node (lf 1253521) (lf 102258473926663) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 981880384332185646) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906966728) (lf 1022407285701640218) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040714415) (lf 8560081973902582349860) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 1035930177937129530) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399019) (lf 1080966173204283450) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008925627905540248) (lf 1044959921408114758) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 14899970110) (lf 1040507) (lf 1040507))) (node (node (lf 33537319477269) (lf 1144039658604183652) (lf 33537319477269) (lf 33537319477269)) (node (lf 118211393167559) (lf 981902374564741206) (lf 118211393167559) (lf 118211393167559)) (node (lf 8302034753247350751392) (lf 8559955861018387841038) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244321)) (node (node (lf 3288670245) (lf 1026938369496236060) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 1144039658134372452) (lf 121510062301325) (lf 121510062301325)) (node (lf 893027) (lf 1044916484390240276) (lf 893027) (lf 893027)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 1433771) (lf 1080989262411497500) (lf 1433771) (lf 1433771)) (node (lf 122609573945543) (lf 1022431474018287628) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958091) (lf 990888685111476246) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 8053293063) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 8043699252721969889338) (lf 16174686377) (lf 16174686377)) (node (lf 186922882973716) (lf 1044959918857977888) (lf 186922882973716) (lf 186922882973716)) (node (lf 974931) (lf 11140579366) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 1080977169327194190) (lf 14429659287) (lf 14429659287)) (node (lf 1548475) (lf 9371927886321861476428) (lf 1548475) (lf 1548475)) (node (lf 139103322218701) (lf 1859804) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089087) (lf 14899871824) (lf 2089087) (lf 2089087))) (node (node (lf 122056529330318) (lf 837765192095219740) (lf 122056529330318) (lf 122056529330318)) (node (lf 5973352521) (lf 1135024762164019286) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229124) (lf 7674692289463813898254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391803))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 15906250917) (lf 8486340039101441851438) (lf 15906250917) (lf 15906250917)) (node (lf 1712209) (lf 1022401787740766228) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 103364428267546) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842263877932630150) (lf 963865983540641799) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825623077) (lf 8043744288718243676218) (lf 3825623077) (lf 3825623077)) (node (lf 119311441649815) (lf 1022425978204897318) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 14765391920) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 1135024762163740677) (lf 5973155865) (lf 5973155865)) (node (lf 1597507) (lf 963883578008715342) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 81373255860236) (lf 122610245099727) (lf 122610245099727)) (lf 3383707)) (node (node (lf 11208532131) (lf 1008908577555300380) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 1080983765390327898) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266394310) (lf 127552879132686) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440973))) (node (node (node (lf 598033) (lf 3359103) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 9371873826633658515502) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 1022405086409916438) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735119) (lf 107762877497376) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 927843783054671879) (lf 10805715085) (lf 10805715085)) (node (lf 135252279705766) (lf 8486511182484352008250) (lf 135252279705766) (lf 135252279705766)) (node (lf 6510288969) (lf 972880880249536572) (lf 6510288969) (lf 6510288969)) (node (lf 2089207) (lf 114361826410556) (lf 2089207) (lf 2089207))) (node (node (lf 14698111123) (lf 123154228772960) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 1035941172046774350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401054597152) (lf 103363488743436) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227927)) (node (node (lf 11745435815) (lf 1144026463994478620) (lf 11745435815) (lf 11745435815)) (node (lf 44535388872717) (lf 9372026976508780085344) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 96766955749396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408215))) (node (node (node (lf 1646745) (lf 113258757996572) (lf 1646745) (lf 1646745)) (node (lf 1071953480082866318) (lf 8855446057362144362542) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8855446076609906933904) (lf 1022431474957811738) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 990895283120865316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 1135009369000722437) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 1144016568390189114) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064346) (lf 124809335406672) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089211) (lf 999907982081310788) (lf 2089211) (lf 2089211))) (node (node (lf 10478020865789331144716) (lf 1080990363466727526) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127007486173379) (lf 8486511197877514797142) (lf 127007486173379) (lf 127007486173379)) (node (lf 1013430876934635680) (lf 7674566188674247294990) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211559)) (node (node (lf 7046832169) (lf 1135024762163740700) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1135033558257041510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 8560172037099036901396) (lf 909411) (lf 909411)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1080990361923141660) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945487) (lf 15234859020) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 103364159832086) (lf 2056395) (lf 2056395))) (node (node (lf 9887797105876965343236) (lf 138546786828295) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 918836586618650682) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1022418281489170468) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 127554489745446) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 1144027563976278094) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705583) (lf 1035940072535146572) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135030266232520908) (lf 15571116136) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1720444884832075838) (lf 127557845188696) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 53328528777233) (lf 981880382318559260) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027399367) (lf 8486511200076538052698) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 9529966606) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522875))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 12684927117) (lf 9371783754641110941742) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434569) (lf 1022420479438716948) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941733) (lf 127553684439066) (lf 1941733) (lf 1941733))) (node (node (lf 3288473615) (lf 1008901983103090734) (lf 3288473615) (lf 3288473615)) (node (lf 4094107685) (lf 8855401027962940342330) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061571270) (lf 1022418282294476848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 990895284463042616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 1144031962022789206) (lf 12416393365) (lf 12416393365)) (node (lf 14161584323) (lf 8486484171881704013902) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 990876589812301836) (lf 14967070927) (lf 14967070927)) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 102262634922012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1144034160576233562) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 34637770743823) (lf 8855401021365870575662) (lf 34637770743823) (lf 34637770743823)) (node (lf 132505178595473) (lf 1022425977131155478) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114734831) (lf 990906277968871456) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027071633) (lf 1008908577555300357) (lf 14027071633) (lf 14027071633)) (node (lf 135251876954262) (lf 9371954898024021098554) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769369) (lf 114355853721662) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440164409) (lf 14765490236) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 981886983751221386) (lf 1135030260460388448) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 107761535320076) (lf 123710025212065) (lf 123710025212065)) (lf 3162395)) (node (node (lf 15503515811) (lf 1026933971449659420) (lf 15503515811) (lf 15503515811)) (node (lf 12249124496039062568972) (lf 8855473108646722584676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789388457) (lf 846758097967349780) (lf 132506789388457) (lf 132506789388457)) (lf 3178841))) (node (node (node (lf 1812045835) (lf 119855693643804) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688745) (lf 8855473078959908634670) (lf 62125695688745) (lf 62125695688745)) (node (lf 745555) (lf 15234973722) (lf 745555) (lf 745555)) (node (lf 13577312605488242360368) (lf 8560181053094384680996) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 237589) (lf 1144016568994218042) (lf 237589) (lf 237589)) (node (lf 94905178124557991190806554) (lf 8265069198701746569292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439131) (lf 15235416144) (lf 121510733439131) (lf 121510733439131)) (node (lf 208915598884972) (lf 1044956072983199812) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14966595739) (lf 1135033558256893957) (lf 14966595739) (lf 14966595739)) (node (lf 8486430125394151096454) (lf 9371954913417183887446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892579) (lf 8560027918612425900046) (lf 1892579) (lf 1892579)) (lf 3457327)) (node (node (lf 12416524455) (lf 1035947767908483100) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 1144046255204139120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 990906277163565076) (lf 811083) (lf 811083)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p32894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec793502d8df605747fe502b8dba048416f44c78242130626386af098140a63308622a04f0f241e28028a04b1bbc37f8fe320471bbc36686510e3516a62bd85a8a04315fc333837b0db216f27d4c3bd1f51407e3188706a03b08040fd8598a03715fc2c181e290271cdc40986068e0b1c1480cc6071092216440947eb8e6a1faa80bc631202b1bbc37f901390921cdc3f188571eb1404642687e4a01f0f2c014500d84363d2a805c3c3077e00a2804c7190a0b14143f25007862e3d2a802c3b71e65400e7ee885ca0031a5c38c4fff8b02160c0144f738df63dca7fec4850a76143a7fdc6cf0e313fe642887b9904e1ee27fbc5170c821c4a7fac67b1fe7212c42688209fe33cc440f4fa98c8a3ea27e1c7371f853fbe3258fed8dde1c6a7f5ce531be205b46ad4fe98e6e215c38c4fe783620cca7f2c6dd02420b627f1cfb910ad3f8616c8fdf8d7a13227eec83f10153f6e42e8718902b20543034fd9863a3e3a7ebc3650b511f6e40688270fb53f5630387e9104e205a7e9c6190c2a0c0a7e8c29b04853db67b687209f9f1bc43814fcd8bea181433e825308193f2e23e84a49f9318a47e3c6ed0dfd3f1624286dd0a76048426447198dde1c627e1c8490dfd3efe7df87e29f83215c7dfc8590f653ef62b381969f771f8c7dcc85910911dfe413877e9f6f0b9c02e87910e7f207439f40f5855e1afc07a82d88b5b0cec1bf426b809216b413581e29f6b00e40fd81b703913ece423876c9f6312142844f2b8186068275ec0f101de1afa080c037055e0402083c037020d376636d8f2a85771ac435e84be856b0ad415c82bb1d790ad66f282b51bb139661c683971cb13ebe01b813f00f516ce2bf85b30c45104e209856108e13eb602482170432078a211c4231f560e0c1c0841706760fda7d5c39d073e0fda211c4231e513ea637d821b0c453e9e3338fa5877a188a7d1c0ed02013e86076813f02013e7e10b86451f3b0f043114f9b873e105c23b4f999cd219dc7304005814a1914121400180120014000805d06ce1ce43d5c8450f551186230807a9f2f1cdc42487049f2b19b43924f9385fa1a7c27d4f91843609241218309011203640524f8f8dea18ec360870e9f1b0eb403d4f8b9f0e1c1442487370f2a20ac17b86010d413e1e2f785f50d420bdc7bec82f107e1e627bdc15d1ee93d5e07581049e6f1eec303873510313cbe23e84cd09493c4e33784349ddf055c0ad8028963b121437c8f370a1e0f2c1bf497790b21e5223acf2f175e11d45fa4733855a0ba40ea82d688eb287c7be815702b6057457384750e662c7427f853f0df215344bb89751e263bbc53f4f13863e3bca777c0b50cde10c421a839f1b623bbc03d81ad051e115c0cb827704f2148c169861d059e0b44195870b0d7d3bbe0eb828b04f136c60d48115032d2c7629f86f912ee25d4283848b00523bbc18f8a7f016a19bc10f81db04f51cce50f8f7d08ea1be43778b550cae1ccc58e8db1086e3c4c283848517121b3c2668f869e27057457386ef09fe14545f98f7b1092212c39b873110ae1fcc38c85510d8a1b3c2658f65171136c67be8b1d16aa195c0ae8ae70dde36c428a8bf31ef6212439b88570e321b1c5f84db196aa11d40ae8ae702b6055c37c897712ea141c35786bd090a122c01483851e0e3bbc789831f080e29fc6d881db17bf061c16f4b1d82ba2b9c37c86ef09fa3d5c42b873710923dec5f98641063a2f7c38a473396aa195c2a68b1d08de10e41d98f8b031213f47ab853b1c4a215c42f8b890e6e1ccc3f887c30aa2128c2044f8b963a3e2621c8f169f0f1c647c2cf530aa13e0642c87f08a0b1cc442d44758a9a0f041e385010a0a2c745aa84391e2611be237807308e93df637c86ef1efa1cdc3de87d510ae3d5c7c0850f07620f041e38b1d16aa195c21c8719081a1b3c0538b891f0704840cc4f819eae1bbc23d848517121b3c2668719094e195c32c810916aa29fc05a81989efb1bbc7ba8ae710923dec5f98bdf1ef93dfe21c83b307b92f7e37788491ef62fcc41c87c90f0e1b045f88bdf0d8e136418782a501fe1b8c24e858905953df6321831d0df21c3a7bdc3130e053cee18c8f3a9e5b3cb42874f7986ea00a27bbc4390aa93dd637d821b1ee70c5c1834f718c860c741234f6f8dde0c7c32c82110e3e3db67a482fa9e5f2fd450f8f2f0e6e1f245f884d908fe3dae07f84969ed318441814f67863a0cb2797c8570fc61bbc4bb847f09ea13dc2fd8149029e1c6457386c50d9e1bec1558b890616048416f822504423cba7b2c12109853d8e053818e9ec313342a845978afa165a7afc757106e1d327aec6dd0d7d3d6e37c83c10a193d663778657076e1c6434b84f49eaf1bbc29d853f17122d5436786570e313d5637a864107821c54353850c9ea73cc43f84f518dea1c427a7c6f9090a14dc1e385069e9b1be42428537078e143a7a5c6fb05560c0a7a4c85b0f2f21343cb4f47854a0bda7a2c2ab04420c0a7a1c4390aa13d0617d85f50e013cfe1d485e89e7b1bbc3f187e50e6e1cc4424885b0dfe17b438c4f3b8df6057479cc2ab06093cde1e384850a1d205642688149e6b1bdc3944f338de211fc27a4f3190b2215a797c2d903fe078a796c48b091a00a2795c57f0cd207842de4f2986820e12793c6d70e55178e1d98365081117862f080790bc5) (ReplayFast.packedGroup 6 0x1e363d2878c8ed31e943b447dd8ff21f723e8c7f90fa11eee3fc87ba8ecf1fe43b34817904e205a3ffc82710491fbe41f883c8f1320fc3c447cd907e1f323e3c83f0ffd1e8e3d187c68f631e8c3d847a18fde1e823c1c7ef0f051df63f7877c8e5b211c39647a7908e1e9a3b0c8470ec11dd642287748d4320d4350481b90661a8240cc8310d411d0e41586a08c0f206c30347419032181a02ec74300b91cee3a0805c8e731cec02e472f8e720172006c72f00191cb6396800ca2070d2c31783df012e09240e0858e9edb0c7c32c86ef029e08447b6479f8f3e1e944318fec8fcb216c42687e509f540de377903685ef1bcc17b42ff8de60bfa17cc6f305f10bf637982fc89f31bc427c44f58de213d227bc6f109ed13ee37884fa8b1b15e42c6458f8af2163a878c04b21e110460258410a1c3160487050b78dee42da85ac57f2169436e31b90daa19b18dc866507b809641ea840c217210140d637b9034a0a71bd482950798a7a41e2391c6f70e4509ae0fe826aa03b15f480e45ad809616b27fbc6f51fed440632b8ffa9ffb1be47fe4fb18df23ec27d0c0371f413e8e01b8fa283c701240f1438180960e021c2c04b07090dfe025837e86fb012c1be438380960e0a794c04b1e511c9e37b87268e4b1bdc392472b8dee1caa285c6f90a15142637c85088a1f1be428745078df2141a286c6f90a193d5628a8f54814b00d405241bf8b0606fa1a2c5810689041601b8104816f011405b45bd8afe16f27abc0371ead040e01b81028b3315f42cc459d8afa16722ddc57f0b7516e62bf85b88b6f15fc2db41c9807207221abc03b06ad0d5601d835486b700ec1ad435980760d621aec03b06b90c0e37d8302860b1bec18243078df60c1a184c6fb0611166e2be859a8b3f15f42cf47158dea1c52389c6f50e251c3e37a870e8e1b1bd438650ed8dda43b2875c6ed21d5437601c90dca18718e4861501b8092406a87fcebb1d6a1b8475150fd870216041a186bea1f71afc07d90f4a1f3121c2448028a1ef393476b854f1db943d630e861b012a3ffa879c6510b4d104620890f186820dfa877c045009209d2876c6f10de62b42875c6f10dde2f02390c6550d9a1c82874c3b308721032873c6cd0d9e2e327b2c5311ec93a5e6cf82571d2d439671a81631aa5438e32c8651150543861d083a7068934fe0b0816d1a7d437e84d802301e6078c16f50dd80c6006c0e450db8cc2115434747958dda1e5286ccf310ff538be108831f1c5d417e2ac884ba0be212a86bc03500720c3486ac29b049538be32c86ed1c5d434e31687018dda1c02868c29b04360912867ce791bd60b0c76050cd806a00ec2328400a197059c63647038dda1c0a7a3c2111e8d43261158622a18f373c6a581671c654316330845b0d1d3ee632e868a9f2f120c27b4e2f8e02215e7dc88568f87209c3e14d459a7a35140b38e2e9a7b05840b68d3c8f2b3e5c3ca50c3806a00e414482170489430630c868e9efb3df435050bf83ce32f2850d0a100b90c2e133830aa17b017485080a0a17700ec78250b988aa1a2285bc65f0e4942d632e85b88fc71f8c42c87f10aa142ce33182910d15202e405883f0f8120064138800a16314cc2ba50af8ca2169239ec8370e7a0172844d08900b942b60f88fb6a1571ffc41f884ea15304e403d50a78962429625b81968fbf1f7c3a9c8450ea542460a19090905b213441686a0a147068c84bd0970ead428684a873aa13f1dbc0d34fb381ca04323a2cfb30e894276236807aa137011c02482de905f20fc41786a0a1331dac3a4c8450e91425e41b876e8fb71b4425287db0b4942564238744a1270514848c0dd00f5423e3a288470ea942361a38494a1171f2424b50898e7a20dc3e25087808a09ea4b8c96f12e201ea842c0d500f5420e0a3807a85430a8414f807aa1030a2483fc66304ed41f60948137094d1bfe37f8f32a0f712141a1837ca0f31be433583c70e561abc2835059a0b21434311848d0916087410c80289f2b1bdc7ca50778f3e1e943f650758dee1b4c33287249f033e043f150738c2218343049049a0921c923ecc83f0fb141c6070807a9f271bcc0a78f92a0df1e943cf506d850e09ca406c827101941ae2739069899a3c7242bc8570f2a1c6e377871b0d320bda833c7f30aa541964bb8848a0c719ec13e82728e5318343048728a0c3120c27a505f909a1fca82ec8490f7b21643de4fd78af63f5a82dc6cd0ca21c6282cc61b0d72143282bc2211ee541561b285a4a0031fdc80050538c6a1c3a7b4c455085d1c4637d87110e261aa47b4475f908a1d7a3b8c7710e7f1cfc02e50518ede1e3e41b878e8f271fbc3c9504f8906129a826c5af0bcd412e31b86888e6f1cdc38c50498d620c0a823c64b0e314116331868e902f205c30350438c720f1c81450418a261c4435385068e471b54391500f86ca3c2a158c6fb0d7a0ac4159900f0a1d1cc6398884a9f9f10ec33e473790ae1cdc4248fcea07f402c311503d816a10c27e1c6f10fee40047e187e2a07721643f150018de213e427b85fb20011c7e377871ea0730dec6ec50378cae1c7a81ac65f0e511fde376885710b61cdc39888490fca40d239ac7350fed3d1637d8f44a06b13e437fc5f30dfd40ce18c8f4a9e73133425344eb8df63ce2273c4e700ee13aa818c6fb061540be09081929e4f)) (q (ReplayFast.packedGroup 6 0x722939c591039149c624f84e8a4df0b4435f526d8b260d62935c41709760df2934c08901491dce3ba8772a4cf01f4055809d24cb42543a552638c7e188c1178598a4c30abc014523fa47e1d323b1c0e902a604343ab87628e373cc44bb871aa4bf1aec35682daa4bb1bcc92d88170f36217c38d525b8d2a1a7492ccfed1e920bda92bc08b01b6029292ac3c70a7e143a7bcd0f9246e12fc08e8f78a4a7080c0e44ff59fea3f1a928c7570219493e3f786e4a49b1b2c26a84a4a4971bc43778bbea4931d0c41c524781d2042a922c0bf017a390a921c0830155490606580c11ae948fe3ab810aa47b1b6c2de523b872e33ea91cc1b503a132e66748cb90b46342a91bd0f9098548d635e84c29f2f0e747cb52338432188a918c7ef10b948be01d803507f548b637d82ab1eb948ae0a08106a4533f8c3815227899a03fc912c47d092d488e33381df0b79488632c8feca43f1e24164521d81fe0b22587c439161d486e0f9873ea4330c6427552178c321c9290ac62f23c9484e1da83dea42303fc24d520f8d8e1c72906c4cd09b22e42905c1e105bd48262fd84f4a40f1b5c39252058c861c3a901c64324030c7438751ff8cce1b641bd85b6a3fb03fc51546998e3a17f434c82fea3f71a647f651f9862220ca8fbc6590e3d41ce18b91ae9fa70c647e990730e1d3e5636b8f94a3eb1b2441751f3855a078a8f8c31321a547be2fa8700a3db085c12351eb842e09da8f4c2170c45479e23f84f6a3cb0d2c2c751e3876e196c20751e1a04e188a8efc4970f96216a8eec47f2351468633391a0a3b717fc27a47d78f961f5a8ecc0870051475e336872aa3ab134425351d389a212528e8c63122813cf679e9000860f089c18351cf8b7e16e28e6c3150e05472e3f786e6a39317bc7e351c78e8621223b8c7710341471603c807509e13ce623e8f38a387188412351c1862a0c3c5784fd38d461aa47e98724a37f01cc1ab51bd80de11e28b5c47d22d546ee31e8358a37317cc7e351b7854a0bf28dac47d092946ce23e91aaa3633d4c2a951af84360c0a8d6c4cd0e06212c2a951ab8f9a1fbc417849705721b9a844c39903f21136844844ca3531b1c37f51a790b61cc47e351a58c5a3f1a8d1c47f0dfd44261e09108a3430dec215519f8d9e13348ced1970aa50cfe19f8354a3371b4c8ccc6650e551bfe37f8f3d09ea216c8c851978fe61fc43988f31232b3f1c2f68718a3273cc427a91918bf61c628c7c7e91002162a8c6c34b0c5e11f424a87cf0f9220043ea858b094a462e2df835f0b6d46263f584f6a30f3f8c380518581fe0c5424d870123071f44429518186760df28bfd129087245f68878852a2f718bc266847d069612541ec91798f721f3a8bbc7dd103545d624184d122b944e628b9138a2e70ebc2db4e5d9cc239742038d7aa2e3124c707516fa02213d28b6c3150e0145ae26884a4a2d318ec360870ca2cf21348b2c6e322c71fe441c43538c7a0d4c2cb5161905a216a8afc30d0e0144ee31d913aa2bb0d2c86a515b8e6220ea382c3b30e09456622e8574a0cf133437f9066a2af136437f883b0dcd455624184d11e66454e25287d90fcd45463c1873aa29f07b439e514d827e040a8a5d14109f1452675e8102a0b318bc82c50d5a1aa3e428a3c4530a2e15ca8a2c85b228740447c851419f761c0237fd0110e621bfa89fc72d0e9544f608687530e5d44ee3608596a273190438651378c1e1c3289ac453077a10aa147c28f051601ea899c66d1e6944c615282fea25f3e042a9512d8b1644ae24a87d1100544a63188fc6a24f190428a870ca24b3eec38145e38872178a891c4d11e394486318910d223f3eec7e3511d878e144c283511ba0ca0bea883c3b7220e3cca88cc7c30fd1445e320870ea22b19ac391511389aa3c72888c4d90aa1443e39a8550a21b120c885c3b509e944262888506a20f1fa43e1840c8e0b1bb410883130e09441610585e4a1e70edc27a50df85320a5403d50d5892a43463e687e6a17b136437150af8e761e0c14250918a4a41862428506a0b30d2c2c5505589aa1b8a824c21105fd410610585e89f9b19ac39547c18f823ece3ec84a4885b185c2164f9786760e027c9c4d10dc53e461da8f329f1700b485e4f878df241627b2c65b1f993d1e37d8f909e831bb47c54f2d855e437a3edc57b0fb534f61da8f928dff1bb437f4b1d8df23cb2002c035000917c62f88f8690b31bb47a0484d8da24152423c6f92081211637b90488847012c211483f80962c722f1c6530bc520f62bd90f28e431bbc39048378dba3d92185c6fb061520d60b78d3c90671bcc7a34831807e3eca415c57b215d209e31c90d4904b18e4868481d84124242408c6ef1f2d201e378906088270eac20942fb8de60bea2c5c5790b1516962bd85a4838b00c40e2434d80660d3204fc02d013d026e016809a813b00b404e40a1805a0282086c03f0219044601f8110821f00fc087410b807e042a054c03d015102ae01e80aa839f01040e741d1808207420e6c0410399074e02081d286d3010c1b4436b80860daa1b3c04306cd1c76377871c8b4f15ec2d347b5909a1ed23e5c84d0f951ff642687fc8e8721643a147f990b2201a3eac8590fa9003640e800c8ef720743bd47ad903a20423a7c81d0e9d1ea640e87ac8f4b20dc3d44779906e1de23abc8370ead) (ReplayFast.packedGroup 6 0x31ca9ccc0c30196305a9cbc3f306b5341e0b78d06a72b005c02f80a4a72733ec2a78d0aa723021c05b4d0782e2301a658ccb1198a07a465e4cb183ee07b46584cf999f2153c683538f9892153c622538d828e4e2e1d084f0a713205c3cd82fca70f4d5468f4ff18c4e3fc29aac57d0afe4d529c2c13d020d4dce0768104a6ab4d549b993838b8e173c50a538181761cfa9bfc74503454a8e951876aa6fb15f42c18ceca6f7049c08650af819242ba9bcc043007e317a9bbc6ad0d7215fc2c084c50986105c1bf4d0f9a3e343c3708cd2a6eb0ebc2f353738afa15fc9b8ca1f0b86285a9b7c0af08614db62be8583040e07229b5d0d1092d44b6317834b22594da667284931a1d4d9e0a79365890613da14ec29d0d1d4d8e2be858106b14d86433886900f54d7e6878cff0a9e32629aec3eb074a0d5a9adc297041a1a2a9acc6ad0d760b629abccad18a20b0c66853558afa15fc9a9ca19144e17045105351827e041a9a7c3a501b60fb423c529781b64a5a169c73d05a549be8a88282a4d73ed413950fd81b611c2826c15b02ae3ffa676c2050391319e6768d070946319a6d7c3b709f1369e1d686871b4b038423b4c358d821c524acc66b0a923cd2491c64b0d8e3fb225ec3a30979013e01f804f1ae51e3e304861104ed16d67da85958c7e165a027c0431b4e013c1a18dae809f3d5c6b880431b4e124c6d2839d1eae35c40218da70676013a25ec201209912e619d8358809f013c0208d89059e365424982c31b4a36042ca8358809f010c6d3804f068704ec25b82d1874213b2028c3c70861013e0278d7b030636d2027c0411b12010c6d38c351866013c25c84bd24dd013e6d785b5033601046c480431b4e0134027805112460b442d78db7059e365437082e70f1e0b4e3b781a485a301046c480431b4e30d4619804705a60b4435f90fd06860e7c8588384924736bc49184d112b116d60208d890086369c61a8c330a9e36ac6da839f082e49ac25d8383068616d4937524d890649329a6c2ab0db60b629a5c59f040e165a9a4c64504914d1e0a08fa2a68b037c0708330a567136436392b30aa54d0e023804503314d060ae82b185624cf299fc3c10a22142a99ec15d267a40c2158c6bd05614cf63108225044e2c7299dc48309f5472e8e5885ca5bb0d2c96e5339a60e212299bc3bd08aa46827f4cfe910714cd61e08506a2fb45f47e3533390721b9a998c52b133e4cbe38889ab265b1b3c8d151d1a3a24432995d1870e311a4e15086918d26182434853298c6e1194344484d8af62132993c65f240d4c967e38fbb21e51f8e3f190f29f033e0488853238d960d948aa53218d96135498fcfc7263b456c3714f33905e1f9c799531ba5ea19e28b3c64d0af6171c8b353198ff2212298bc8510ffe19e2158c50f079a0ac298ac485097d3d2e1128f4aa6270dec36c84bea623077c16d509f8e7a427a816d02d02ba1884818530f8b9e1b8a986c64b0e32469e31491a6a617077c0144fa78afe3e9a8b8cf0322e23c72984c30d1e954c1e798905aa60b0f047fe50078436401a981c15d24a94c061e3842aa5ff149488452e78e2226aa263c545098d4afe36e82d89e8f4afc3714819a2c61692388c31d1032265c3888819132e480c36089a3063a3fdc4cc834b0c5e1aa43848513133e11fc1da8f470b1e1fec81d84fb02920c127a3c86703823d1a40cd2fd24060a9437986c113460c747fb8999069618bc4d492e70af21c24289899f08fe0ed43a187fb0b16173c40c89a6a5fb0c7497dc6430e254be67f685fd05ed4bde37292f58fde208a40cc5bf0af218bc1a585c3103226943dc865d25e70f6421b8688a5e31764977c65d0d114296852842ca5db06ac2728574a31f0ed423f862f0696463a975c65f0e454ba61708fe6a5cf1b244d286cb0d8e26744d692e58a5e466a971c81710314b869188feca2b306bc8ac518fa31e13d296fc8010fd14b762c583d925b71eec40142b985721d0a96cc5290e554b5e1d4835ca5ab450487952d38cd61c92968c3650fb54b3e82d89a4a59b192c31584450cf14b2e2df827d0cf54b2636d86be9fe3192c36385cf1fe23fb2963c24304920a6405252b9a572217a3fec7fd1041493e927885ca58b173c2c692c3a57e1b92960c5cf0b154afe3fe883aa57b0c4c38352bb8b82162a95cc7ff0cf54ade08482d8a56b0c4438052b39ea61c62958c14109d13fc67f8867888eb11d45e552af88de11e406a84348227008c00e8113246d4ab605e81a0a557077c16b52a9877a19bc94647518f621d42953c66904e51006304861707f50fe6200860f07f10fd61fa83e90c454a96137928c839f168c0e74fa586b20d5431e8fa4a5471d4c08552a1805a031c397529f8c2218841fe529d82da02823aec5e900b718cc2f3405980b601642038367021e10ce3d8875c885b10b4219529b81c211e294cc06f09dd4a5e1f78478a52b036c23b52938216002c0e652918b8e3c7a947c6090c2e0ff2946c64523d14a2e0a284eea51319dc79252878b820d327fac6291fe94a161c7873ca5071b5c3934fdf8dba04847ef902aa5031b6c33481e10b7149fe307862104851ac61f383f10c450b760f88031007e04a439f42d585ba1ac416a527d8262039493dc4a3021949e620d80b6860303dc044830102bd49de4068818a4eb03dc35f41bb8376))) (q (q (ReplayFast.packedGroup 6 0x4a9e0f092a6a4171b6c9054be58b8e2f92a5fc24727d609c2a5ec24727d647aaa5dc047297301140cb54b7a7f6165c1d1934ba69617a42cb54b589da04ec0a382d4a137426c01454b383c60b52a58c6c90c92171c2d391630dc9407680e8f3f8b323cfc2cf42b182ba14ac15854af8a6602d40ca503d8cde40f2a56c2212061181e1da8607102e41bc3f48d3ca2df3fec241916f10b552ae10683a30bd552a614d94a78c721a3aa52c1e10db64a0416b85bf05c21b92965c66904e64b2c2dc54a38cc60a2431c868b048616fc0e0949ea943087c0ed81bea93f18b42c6549d8a12142c246949b879a00a2233c48b0796141a230c46708c1526633085270861525e2e79495a49e248a9c4c6f327114ae632586271246173c95c50638cd24a040f085bf20c5524e3318217051218e41398fb50485524610b86390c45523e6ec928107460df297fc48525fd452e1da914aa91b1824a45c6a30e49211e389860f108d5226377865904220c7c40b879b0fd20bfc34f84faa5ef4bdc33d52c7803e08649635487a462248a84ec46b2139419695a906523f152160d88330a9070b8419653df8af64f7a928c12524a14f8e09393e29ef315147bc54578ac2515a8b3c6d122cd498e2be9262a2ab1b2c8aa5465826e5192851c0e921454b2680d92c8a9031b1c995540f81d2503a9fbc12727ed4eee30593ba822701a408952ad82664ab292dc5f724b5435623f90d4a8571454a1553d381824f4a93dc12b24f54d6e31c935aa4cf02ec93341cf83da073a3aec3af0eb951fe10685e8a5db14c497651598a664562a3ec3a709d946663699198a8c30e8ca305273840e49ca04ac3c301294f6e2b093daa7b30ea49ec4425878e1092960c62725814ebe30593aea747058c9d1484d8ca62132978c63325e1488e36d9222a48b03049225241819a490288ec527223920f6366883c90630494418482b8d9a20aa4cbd007132d51ee09e8fa2809f00f402744b9873a12e29c8c0cf272151e61d39362a3030e748c04411873e10422d6c39d0b5951de33780b504f547b614491eca8eb41bc42a8702a8e7053c27c5471a7f616daa37d07705f951b62828feca333151c8cc546b875e13c2841c209210551a61d584eca8cf0e7c20b8382a8cb1b8417341c583da16240da81c4a8c71514260530b80924c2aa30c5af06fd517e337842ea8bb04dc39e545b8c721a32a2cc0db07de49a2a2bc4b109dd5156304861904850d5619e8354a8a7035405b4f8d84163e32049c0930122188aa28c41f289f0354238544d8cc20ef431b8622a8971b5485b544987660f62a23cff30cf94a661cf837ea47f490c074923e84f301cc94c427184f2186413854458af61924409542b87821904a1586a70e2930d631d8c34a8871aa438a5441842e0a1c3c78246a87f218c38f543d8c8a0fda8ddd1bb07f94aee31392ba8aaf411c7a98556a877121429c8506a8731aa416c5437861e0be2a1ac6d109a2459aa19c62925690256051821d012950c607f8de4a85f19742db542d86ca17043ed542b8a1a05fc28354299e624402a13c3650b861f6a830c53b20c150962a087268fc31cfc3f084e0a8470d549fd833d085549d615780fa81f303e493a542180fa5082077c0ef1fc9508605d809ca7e70ce49f9541f836a0732a0ec6b10149506e01983910e7d4dfe9bf809ca8330e8403d53d381064f4aa07c02d0196049c01f940ea82f010c84f541589fa146a9cdc0db27354fde0b081a2a143059c03f80c721424fdaa09c56728230514278540f8e7e092e3ac810a84830904308824aa81b0434a05c43306d549b6012926ca81348fc69552c98046078c15792c8a80f13f428e540582ce4fd21acc3a906b1500e2ca81c8a8030fcc05253ff828e0ebc27653fd81ae02929fdc33b073a0d529fcc3ed08e14fde06383d701394fd603f809ca7e70e2c1b350a3824e428c08653f1841a01ea9f7c10b05ce1e4e3c9875aa7db01f405d80aaa7d7021c06780a4a50b010c94253e98022006403d53e7801e005c03d53e580de01cc27853e3807e1dc29f0c33d06ad4f7e41688090b51001e003809ca7bb08342f3408d8cce16e2045c08b011a188a928c0e524a14f6e1d5813b096a13a29ecc59306ad49b61d4926ca7af098405453d58ede06829e9c40701554f464dc831114350a7631c829ca22b00d406b807a8a87105421086228853150c88a44258a7e141a136c4250852188a133c26704da188a9e7c02706ee078a9e6c07500ee16bc2f445918b223ed20e8c77d03a14f2e03a807906b2009408153c9804e008c1ac93c780ee040a9e2c031025600fc1cd921aa787049c07490a302150b4e06482d2a78311dc238863707fd4efe1ce842723013e360708f8c9a57020c0544835906a34ac0b28d30a77b1b040e453bb8c3a15f42c193af014a01c406c81c904854ee62518c68a53b030c94e53b7811e3ffa9dacc790a9e31da9d7c61d275d1f8e23f87e2a767153c66753b1817a30b2900c6430d4a48029d7c24924a6091a9d6cc39026232429d5c12501ca042a9d4c11b21e942fe35686bb03020b7a639cc73217e32b29d3c135025a3122951d2a303414e9601c803504914e8e06193a180fe026a929c57d0b06494a9cfc14109e14e7635686bb1eae0b629cdc3ef014931ce0f981ed193530fe61f816f02ca30da61fcc3f02c2) (ReplayFast.packedGroup 6 0xb2417e86df0c02206a5a5c6d7216e579442788490f9a40ec5a58ac7136e11fc07f849709a22ae4214952c96971b5c85b95e5109240ec42790ed2b762d2c332918b16d227b4ae9c14f23cd2d2e87686d7216e56ecaf2884920762144406884f2bc2256423f87ef2ba62d2caf381cb2baa47d417082a305ad56ee8cc95baabd3083c83155bb88525794424903b10a2203442786d70a8e0484ae981cb2b7640aaae9d5d308fe579c15291f4abcf282caa68b48abcb3f1caf2862915b157967e387030c520c4c50655e386261c0aa1dc3c12875462e36584d108fa1f643f784a523163e4aa3ac31128e92d2e5a58b7917964c8e1db9322abc32b1c5d08b69173e18a423e86cb0af6577e15291c72569577653d95db842e0a1c95355d98c4e205aaebcbd5169e2df4a1a8bceabab5324a988b76ab771af47ef95bb05a9574e5d0953d173d574636e8485024214ec26155cf8a7244ca930c2ad24c143be32186f9042e198c14491e921de090ca4992010c861be436081c70d7e0abcae554a3842e528aae6d43b0c2e1c8aae5c62107960f349d280288b331b042cc55abab562ddaae3c3c72b8d572631a870cab8f14fc28555c58a763ec2878c4c9074243c2ae1c4850a72143aae0c74f015156fe32b83b324b956f6242853b0dba04847f28fc52b774e3426155b98cba56e2804d0091f21436649190d92a1156e62ec94710b2d4bce317834b076a197c31a8f910fd220043dc92f320b14b5e96b835d074a1a22979c5bf25e556de2688f1aab6b383478d84931e0156ce71e81611c1956c628a8714a45f20bc84dd01123b51a8633084550d19089e37786a0844b190415583c12aaa057428a8227044a142c286853f0d5e122c246922f213556be28e8f1aab5b1b1c42788490fde3cc48118fed16ee1964ad5d4a514b542d636d90b4ab531be43318f9eab4f141487955a58f325692350d25b0d4220bc83795a590ba4be292dc60124b5568e07f8e0cab43065c0c9959f811e02daa3ad4751065567676e8ed1092637aaacdcac715ba477456f54918cc65242accc3a709e14f0635384c88d6b0464a3544878986130435a86b90912121c02593c08dab1b5429c8726ab2f1bdc3368f9e8a7b14f47e655958dae5092ac9cec72b234d44706558f9cca38340b68d68ab1b151c39347238a721c8aac5c5411e6954b6563900515514f06a968622a45f01b401d803500ce4f04917558986be0d946ec8bceab0f11541de83faab0b0e941ae55838a8e3cd2a7ec1cb2a79024e04994fc9a7705cc69d512fa25e479a7c0c4411f024012a82d4ab2a0956062df85c725022f0aa7dd46b075e53eaabfc6650b6d55f636592491f2547a6321920123d155ee1d3835c9e6f3cdca2455798daa19b4abc508d89b254242e7908d10021a5c42086e285df0bbc40b55798a8e1caa895c03b0072167a846c34b22565422375c7cd0fde1bac37385bf0d2e42342cb515d88fe4572abbc1c1059553a623e94e8a3ab11f48ea5575836e0912ab9c4650c6e14441e083fcaae3047c24480faaadf1b6c16b556d8bb24a028fac57b23e955ae2688f932ad3554c24a55678b7e1a32ab2c78d10a9558e0ae9514aac31af492a555f8a2253e2a68c53329a1557633385b6aab71bb423e91cea59710dc2b741dd83ba4b2aaacc5890699555e1a59448aaab05747b955538b7e0d1c2cb54d188a65342aa8c3b3102d1c16318865b0e09553e32d8816aa9b053c6d7554b8dc6123c96053158dc60d7c98a554982c2125a98ac4cb262916f6024804b0b79551e3108244aa8b54ec460477b839a1dec3ac54df8c92537aaa1c84f0e0555061da83dc9e4f0574793553f836e078aa9ec6490b8e1b242d353158daa4c52a9dc63f0b3554e61d9840a888f111c061867d0bf60f72a9bc033005a0f82a9ad09903454dfe03f80c302c64dfaa99c02f0066126a3d2c7c50f4a0d32a98c5c70d921b92793c2ab1e4d473e2bd91ce9d7b3af408254a1855a5282a97c3d70cf954b6111821f005154ae21d9448aa530f1c81e55278d921692a92d2db2425548e24a95218fa2206aa8fc14f2a02547683b82faaa37121435f55198ca6204aa8bc2e11fc95456295933eaa2714c481755118546543e0a482fca3a711f48e954f58c9a53d2a86c60505f9542e33783c70c4554261a592c0aa0f02240af550583c20b5aa81d3ff0add54060a794d8a9574a04a558dd89bff0f5c6ff4f938d963e4aa7fc0cb214553f607c815ea9f701d42f554f98a564cfc2338eeea9ef10dc1fb47a18f421d6aa7ac43b0cf153ce32685cf0c4e0d2c21d94f1a5821ff63fe8678a9df51bca6c54ed89f617fc41751cf8da220ba131c77f0ffe098c33d81cb239d53ae0e582e105ad53a62688496a9cf183c3108248a9bb0ef4a6e54e5807200d412051d58d964752a71c3bd07f93e7631b8f9c9c970ecc1ef4d559bce35540b68e4a879f05cc725433d867a0f3aa70c3b709f53f3e3268fcea9bf171c33d54dd88a610c25f4cbfd17d2170c5f954db8b9e2fda793d0310c323c9aa6cc47f29ad440e40087b922054b1631392c4a9af0ed427d54d581160292a69c31b201953461de903ca99f185c1fb54cd8c4e173c23f834b076a162c96f84faa99701743d1844aa9931b2c26886e6a98f012c1bc8028a98b07fc0f154c389da0b448b954c18c2e143a40cc8190dc9)) (q (ReplayFast.packedGroup 6 0x20162c29505050e0cc45e585e1270a170c6f442ff813e0c7432186c70536414c5be86a30d4e145487782ff061e1b1c04f8643063a0a6c5be851520a61a8c35390ef05fe1bbc2c2857901fe0a948458b0b054a201217fc6ef0af2272c4d082a50c5e2e9418f82110ff625dc3a1881305fe11f44ee81491e9a27b25ebc6412b612c2ea5b8b0a97432e84563d007158d2e8604f831d17422f1404f89fb01fe0c3c1528b1b0d8e1bbc2c2857920a61aa48458b6929263f945339351063e377a58dcbc5013e48b458d92a517ae3f4c56c52a5a64e579258dc09f254a4c9c18e8635054a284c18780ff16fa145458d880585362e94402878d29060b225e2c09f063a2f12822c291208952deae88fc50a760484ade83a1271a0ab4a0984f105aa0ccc0c9819700ea01bc25e829102b602dc8ff81e2a67b0c7c91052c9a70a0cca952d59517ad4966365908aa45b2e9c9938ba0a0af134423e87cd0fde415c24c51e5854a1b1c8efc31f0cb2084492c5057aaa63e4a5e2c09f178a415c8ef8f3b15a9477e04f86c120a6401c56c50d1890a48b25e2c09f23be1b1c379905721a214549528bc51412414c35480ff061e0a94ade84e723ca2dd2952c6f30d8e027c360863b20a6283407f830f054a2de4ae88fc502424feca5b938d0b2e16bc16a4b7996f2139c8f2c4d119ae422e23e84d10e86422a8efcf8f17924c9c5e24fb3abc23f9215bc5cf0c4e1b1c42f885d1f6620043f7858d056e1b92868cc3516fa2f1282bcba1173a1b04829502d892e434427a4fb38b9e15e436386ef10be217440087ef2a9620ba5eed03d179f188413b4ba58c5e479482c81c10b7e51543454b7d8c6a1c4a56ec0a704f529ee5d08b9f167a2da41b285c708fa13443ed4a11844609ea4afc5d90d15204e32d83b3102525760cd833285770edcaa742ab85360cc2078c7e729b1027e04f82bb17ba257c4ae8a1101fe03c453d8add05564cf4816853f16fa2d3c23e84d123be440253dc0f1013e2f3c15d8bdd0d8e257c4ae831f254a29ec5be847d09a23ecc29f866f016a0f1ca948f131b620e7c14791ea81e3027c50880ff05762f7436386ef174a14747be8add0df60aacac88fe509ce2df42688e0326e63d5c083810520ae0b6416a807501e21a8c9644f7d88fe03fc152814f061e1b7c27d86050bfe3df417e4ded816a065a5e7c09f05762f7436386ef179e2b741558a1101fe37b4ade84e716fa1c7423e84d12b1221726f6c51d1bda56449b98f57020e041482b934d05aa01d401181e2ab1333848d54bcf813e0aec5ee86c7054a2f3c508830f044e11fc9528ba4979f027c15282bb17ba1b1c37784e716fa11f42688ce1105e21747f690230cb257745e7511fa12e043a7d9cb4f220256247d9885c965f186412345a9886e103204fd0070b52447c04f847d09a22cbcad589b72b9e4732ad5c31f2b5644a4af189cb13420c4495a90d30c522824506857d2b5156ae268847d109e1f343f78f930b7e125c07f89a1054a4a04aad8a0aa5f318cc2cb4b2f813e1344af795f0813f57bc2d486c7223e2ae44f683130e06213c42488530fde3cc44bb876725f20c7c07f82a509ba027c1e885232bee4dcc70642158c72091204fcb2f029205d40bb82fd018608540d28745013d4be642489771e621b1cad682a325f1558635e92610796143a597c6c70e32416c32b95ab2ac22cbaafbc6c72b8e2cbcafac6570e3157ce42787cd092d57c62738eec89bb137417286e6abdf4a9488f55eb8c8a579e1438244a937119ca4d8506a54b1be47e2853b2ba20484ade804b271a0e8416a86bb055a0abc278807500d236c40d4819302b64984a6383cb08ce078c95285228b530aec2d495e5a00e2b7aaebc2ab205916a615d85a916fe11f42688a1306261c0cae7c84f17a31f347b545a98576258488f86dd14260c4c3818851109e212440687cd12ee3f1429d95d102420d7c265938d07420b6416a84f105460ab415781cb035203fc0c984970292056c34b82fd298e17f42d48bd0ab3718e412355198af6546288fd007223d51d68d5884ea62b19442d4511fa23e51d436391a309ce4c545b454758576447c2738b7f262b1344ad7511f8576566c98a847f057646a488f814f14254c5628e8ac713f60c4415291cd01fe213c3c482c905c23f9415781051c19447e88f8adea373404439891b909f1447e18882a50e06212481d89772a1a13e288dc28706550aee80382ba97ab1b5cac64b4ba23e401229cd11b0e050aee36b8b4b0a7a0aec85b8bd50a7254b4aeb45398dae14f45a7864d14222b7429c95cf0e46466c53d8617179e0844ae1830f054a1b242e3814905fa1e6c3cc880d0fde4c542d242bb96961b5ca3a89b7062a03fc85b870315b22144427880d0f9a1fbc15d94e915710aee36b853d1552193429c919b15ae1b24a9e85c72a62072c2d286e305c20b5c1af84cb057551d65a5952d0dae2d2c29e95e5216e579c1898703109e1fbc3e68851101a3e54ac586472bd62ddca9e85c71f263fd452d825528e92dde5bb95ed81fe53a2af5cb7917960a94aad55e7941a27744f683110c5250d43808a0b109e19948c555e58daa2d2aaf0c4c3271a1322aeac2a52b77084417e4bc38b9e2f0aa96c6652b152d2e8768b4b174a2b74508847f029e0c3c07f91e70dbf0a943f387ed0fd61f343c4906f092e) (q (ReplayFast.packedGroup 6 0x533c9945145a28a3fb2ad3d5a729051d7622d8575066a4314348860f234208343ae52578c72495aac8c29b2aa5495e14d824128aa495aac6c2170485495e12192572951211e2898846aabb19bcaae5589816a0a1c33791eaab0313542a854af836252baabec2911fcd55ae10b8663051209ca965c4652595557605a8274aaa718d4862554f89964c4aaa5c4451fe1535e0a794d6aa471d4c9bd54ed829e53b2a82c37b099153c633090b98c6e42e2a5bc4410aa1524e31a90b2a26f142428586a7226d520e32b8feca45f196491754699bd6373c0b281711b8e49a469b511b8a22446a9adc60f0c2e1a2a976d3eb04e94b4636c86690b714b2e31b9044846f15c4a348572845308a411b8622a54b05ac6a5522f8cae2952916c2872909487e29892ed0aea138c15052198bb61b6432e912786e616da88dc4650ae543be2bc834b2a45422e3c08282a0c31b8c33c84cb25950d4631e900b06a200a27d9c35f09513de62e3882a86a30d441fb4f478c8214543894de58cde47a25bbcb770e190b2607f830f05912f2600c8bc89bbf18e434548df8cba237a6dec34b09e92f162df85ba8dbf18a43768fc7178a214442788010fde1b7a670c5cf29e12f2e304928f07fe0e9423b4bc980c2040a5e2c579238e46925d3c047008a063a5d2d21f109d2e8627884c4973f0f0428a8bd716ef1a9c2834ad9840a51549ad4ab9873e11c254cc31d06610af607f8743057929d631a86c12b71257e4278849105e40ec8ed49479fc644020eec21f03b9238e9f5824491bf18cc4af46df8b9e552a27ac5cf1e8e4b0225ed373020a0acc18242bd8f0e0b220a6c3c10a2a4182051c47d09a23384417409f8dbe03fc04f814d2432052405182bd097a11fc27b87e70f9a125c2688946829b028c53a86c7057a1b7c25e847f0de2027c46f88e31572134407f84970f921f4481d8f310faa210c802881109ea3e44472904f155205340a585ff07722a6456c908b0c82115433082a70d121cb42df87550dd20b9408540a3a00e028a5bac5c70b49044609086dd0d4e1aa47d940a38dbe027c25e80ff14ea1b1c15e847f09e604443f487e70fd620343e68861092e132c4728ad9063a18d436e870f0d4e048405184c302fe0aaa472c6c7208d028e31a81210dba23847c7870f0e261a9c354851b098a3f94815835f26a2072c7da931501f62b5c0ef88270146531a088c0ff11c6237c47088e50dba127c23f86f1200a13dc27a8aa9029205340a585ff077204842a2819303324e140598dbd02221d5439681b3054e3de440d84cb15bf1f4424b4a75897a0af423f809f14ea57947e993270dae2ae483a872515b2134456b86470cd6171c9688aa894eb401c25e86dd2b1a2b7a504c811128b14147fd46df897a401c4db44bd857a12f436f86f1128a282453a4b698c963fea53ac6f116fe1b2c7be4945857a12f40a786df08fe1bc483a84f70fce1f345bb86c91ef912f604f82bd08fe1b7c4f684d1128a12f252dc29121b525164f693270dae1c9c83a8725141a1524505864713ba171c96846df857a1b7c4a24a098d8e3df236fc14f08fe0c3c27b814f08fe1bc407f86de928b1b7404f958d097b284c5b48a09063a0a9415e847f0de21b1c2bc882f0fce13cc04f900513ba12f45be851b0e2b0a6c86d44bd941a192c17fc6f10e322174917885a857b0bfc53a84bd0e2a25144a386ef0b9e189c2bc847d09a23e4c56a8841107620043e5858d057a125a4a3d0071571251617f87150dde29d44a285cf0af22dd24a2ca750af20bfc2e784bd0e2a2e7c36385850ce6027c15280ff061e477c52d8643063a251a38ac4bd14ea1c5404f89452bca3f4c36b8ab908fa134429e90750e4a2aa456b8647284d251637984bd05fe29d42e785850af219cc04f8b9f01fe0c3c1528ad516fe0c744a24b9f8de627b45bac2a515ab11f4abe44bd85fe29d42e785850e2a2b5407f84bc95ab1c5456a95d7136d2b5656a80ff0e2a29d417f8b750d8e173c15b8923063e2684ae88fc50242132c1af938d05aa1b8c0f08841141620344154b9d9e92248a56ac71514ea161456a4b798afe178468f4b758e2a29d42c286d5142603fc56ac2ff0b9e12f253ac715013e401c18e8b6914122b545bc84e716ea13443659595179203fc18782a51bca477c9a89385223629d25bcd00716d22b54504871505fe03fc18782a50daa2f2436391df14ea560425e4b699fb2027a59ec6db2ab92c6e23e956a961702249fe4ac7854a0b2a53dc7ef0f9a1274aa986e2897b1b74242853b2ba23f1409095e124560b5425e8e1094ef09f4533c2e1066527ee36091268e2b2b1c17f8715173a173c4fd8673013e190c18e80ff061e0a944a28ba70d8e477c5338947abb60a1c10b85e1048637a47da93511eae0b524a2d0750bc237a49a89385065d201618f89228e2b2b1c17f8805174e1b1c04f863b0d8215f44fd8945128e19cc37a831d0e2a0c3c152851b23be299caed8287042e4aa45cf8243048e2cf40e380a307e650d42cb934b16d20ebc1d186dd024243e4262480585fe19cc36b872520ea191c335958d14f50bfe04f8bc516362e8417f8643200e0c7456c89b716fa0a6c28a8a9901fe0d2c5d288030fa2126c24e847d0996574455c42ff8d8e1bbc04f8643063a0bfc50680ff061e0a945bc86dd0e1e1aa440291df14ed) (ReplayFast.packedGroup 6 0x1f4442189bb01fe20740ea8abd15d2139ca648e0905c24e1418e832e903b2bac40e8ad703aa2af42668aeb103a2b5c5738aed03aa2af436788ed11d2465c2a88553086e032c51b883910922ba437186e70e060e640fc8133062a1dc29b5c29b0d2128de5738aed03aa2af4367903b1e62440438c8aad0bf619644038a372a522b2a573caeb15d2207456b81d5157a13544ac9327155a2b9c8bec4410c5245f240ec81d15da44be29a9282903b075455e86cf103a468c565481d9376207454d9129109e1f340ea8abd01fe53a45744f83822a0bac16c481d8a56144479044118a5644220eac81d159607545ea8aed200a1fac430841115d23dae3638718903b207456b8f6b28c657427b5d5c502ae26ec08295a29eb30d2c6fc481d97aa20745764bdda00a03fc23f936a903b07542088ae90d8e1c6442d9011103a401456548ef863a414a40ec1d508222ba4363871910c21cd440e8aeb029a2a6c21c911091d7125c07f89ba903b07542088bd515da207442788490f9a40ec79887191eb21a5c56595d11376132c7b5481da39a26ea263c345074a4aba0eac1d5155909de7f1912883ab048436e854511d623bc0ea8fdf20560dd435e82af055a00a426180b30332065c0a48eef03362b2c13b81b115ad09de265912e83ab048436e854511d623bc13b81ff03aa3f9435e82af098613242658375005202cc0cc819702923bbc0cd8acb036244bc56b427791de23ac048895915da04842a2841103c6007c01182ad098e3f14260881d033609dc2718ad725662ba240ec1210046007c2a2815f0325131e36e812105b223bc475854506de09dc0cb80af05d601ea13bc6dd02420b642a2814300f606bc068819902be13c4ae8409182421b742a2866f016a3e0c0cb8bdd2b06076c0eb964d246e131c261809106de1af413b881d05b159360a2807b0742570e1d5842cab0715147ef902b28ee0dd4111926097bb02d433780df01ba2f72a31cae928c6580c57686c72b062a6c97f85171596468c5755583a8c6580c576856515d2138c27284cb07a2570cac18acaab87144cae1546395ce2ba4b268a9b0c561044a318bd50a262bb4abb8acaac9b2b9c28b8aeb0c52518aae1c6c711d623bc57586312252213c3f786e30b7e1a4ca31558395d22a6c20895778d8e40228b8cf5722e1557607f9576a8c72bac57481b115ce2f5457685310dde1b1c0909513032e05240478fc7109e212481d9463159611fc27c85ff2356132c41b952f8912057aa31cfc7109e1fbc26e88530ece1f3442887ff0a9a104447688e925fe574454d89bb09960c5407f86e3093a05d40bb85d50ba60b4ca9744878782570a208c41115ce192c3278aed2af228da208c647082228dc32c958315d91046abc8aed0cae2ab42438acb082254a2243d64d09e6121c342c01f0046057a243d55d2af22bb432b8aad016a151432388eb11de1b74090819728c60dbc20884310c420f2413b9093246d1046abc8aed0cae2ab447788eb016a55740908545032e518c1b786dd0c8e117c208807b042e051413b8685090d5576abc8aed0cae2ab4146821703ae5572b26d57915da195c55680b50a8a3e0aa31c54528c610b41d5814508be01eab25cf9324623fea949c48522391de63ab87792525592603e80a8ac8f1afc07c84ff02bd591605e93f7213234aab21ceb51bae124c75556419cae398c2498dceaa4b41641a5952495bf2b7c3c5563f8b7e166ab1ec0cb089958ee268883b108640443e5873523ce53a40b08552ac531574978549fa93e558e85591a48f071e0c14148e38cc6085c14488e2a5db198c10b828925da091a471c8e304e92b6631b9628852f0a5c56c4b798afa2de2112d563044955661ca95589f3f1be47cf43cf82da0f3aa85c6f92a153e7637c8f9ca933116ca4c546583f25192089c06102254ab60b292acac731b3ca4153158d9a4c52ac3c6372b0d47a637a91e8aa5314fca94547f875e51faac6c2872b1958de5318a8306ca2952b1ad5a101a6065ab19c62f2c2d2dde29485132c661c345bb86a30c2e4b62b19c5290c12183cb18d2d90d5e141a81ac54120693cd63938f350d461824387562f88fe257c38085ef0be63ccaabfc6d32afd4ca623283fd07f24a3c1df8359265158b6295962b8782190428a8b76ac53119434756278fce1fb4417906f0c020bf2b12c4550855588e03b960c888f03242235621a022201a3a1c4d9105a1d0ab0fc043007e12a2b0ec7cd0fde2c6ab0dc47f08fa2dcab0cc63b225550ee28a943aac2f0d2cb0856158bb2166ab09c06f08e14c4e2928485078e3d3c989856523413c4e05a8f129e6f0ecc79b561188725122b07c62725eb173c98792f52c1558360378472a63719242e3931aac1719342208678ac13020c3b156078c761b0426c87cd0fde55a2b02c3470b7e44ea98dd31b21791d0e3a1883b0f9255a6ab490bca49315e4924930eac0714bc975560184220bda7e7c62b1f9d541636c9504abff0cec1ab55fd8c7242caafdc5232b8d57e62df90bcabef110433e55f1888a18ac33e55ef8c9619e2af2c4370aa1577637c857f0cd23e7a8f0c66123c150de0a79436aaa318c4aa855d78cba52a2ae7c639218956f61e385270a1d56e637986590422205aad8c5452625379637a8de4ab5b195c95955ab88b614cc2b954cf89da18dc23283af074e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0431d87211f1d0f8608c87bb012e283c1ed834b178e1fac8038adb2a022e8c1e88767186a2f6431883e107ba036c1d992692b8e2d323b3c1190f76025c50783db06962f1c1a387eb200e2b6ca808ba30ece0c343c583dd076218fc11f859f01fe1a9cb3681768f1718943188bd90d821c8611f859e87c3283c07f900715b60c3c39080a500de041c6f143db87c217cc1ed4721941e401c56d801d020a0c3c07f8de28b2315fc2be85e6882b283c8038adb0b2218c458c862d178e15f420a8bd302321fac3908a792b522e8c0a78daf2b122d32390d00715b64fc45ed4591a00e2b6cb388bdb200e2b6c2c8831f14f2576c5e693390e0d1646b4f8bda882b2f6c314900715b650cc18888491c5e3cc453c95db179a1b34ac495f5169909d683a81e2823304645ec827517a6214c803943315b5046620a8ba3063a046220aca0f200e2b6c187859117b61c8418f8a7904ea2f4c325841510c220a43ce895b12ae053c7fd82fd16f6083c2fa809120c62d345e686cd2be90466507900715b60c3c2c88bdb0e420c7c53c827517a6192c20a88610f161e7408c814905fa083c32182872aba090a08cc95b12ae3fec5bd95d11f8a14ec7fe83a1107e078496885ab0c420462390ca0f0b222f6c4309023179a10543ce900715b60c3cb0095db14f1164620a900715b61bcc9419075179a151c2a0857b16f62e8c36884831035105680382a515b50f96314870084eb214c8038adb101e2e8c13a8bc71fb22f64152831123de1e748038adb2d420bf213ac7210522198c471860f0c42411485983ad22be2f6497e831d24063dc41f282430b2243f420a8274a2bf1c8442988030c5a457a8f8c62f0e01457e8af94a291c71c843318853200e2b6c8f48bd923e2283a407c7210cc618e410b95fd29520eb4407950b0e2a15fc2be85e7040e0804471480f8e42198ca5495fd075a16fc10b8291101e214c4ad8957169a47ecad495dd0b02160c5e6884d2cf62dea8fdcb1921fa3dc45ec916d141d1c8653c88610f3a401c56d932717b6196418f8721174647ecb5190488e43401c56d82a5200e2b6c9938bdb063e196410888610f3a4124b0081492d4e1c845e656a785364c9c5ed886111be2f1cb538b7b0d9e3fb2b53c30d200e2b6c3798f4d169a1d0458c8f552ce22f623a0c5790c5e0ecc3a056a5829256eab51d00715b65a860a78a0ea0db085c836569fa30e5a7681b871f0e3a416c5a686590d9e2f3453c903916f53f5e3298fd6ad370f2c1a256998d9e4caab4bc0ff059529d636286cd14ea2f328b6c63122d941b6336906cad2b0224014551b8df2546a08cc273051e046417582d48f3f1a7c34b831f0f3e4122b49cf9514f15a46b3a8bdb099a2e62b47c193011e065a22bc45726dd5a360a4903b1b5d1296252904f06d210cc08554278ca6509a79bc5791e6d58961de9624ad174c9c5dc560f8d92583a825c65f20955a262e1884ca0ab1b2c82a56878caa169296dc62f25b641628f6c63923d95a1682c88011082136485e869722595a0e3168b4aaac718b4ab1858aad0318dc23283c10a220fdab3fc47f225959f6344868b01c211c28b5c6cb22d5463626886cb2319456e8ad8700a90f1b1ca4351b589a20d2c89491832369521ea43930e9f6704247d94175833e05d2b3dc3c11dde3ff2b3bc6a90d4e59da8c9d03b232559e680285052be959de7f282e10dce20de26588372ceb136404f5673876a45ba519c6570cb228caa4cc3c7293148c636388e524624c3a800c14f20011ad62a286b4ac2f1b3c4fa52dba5b6585a912c4cd244959c61898a0eacdf143c2af850cacdb052428651a186f654148d09223023e409a8ebc54123ad59ae10882baa283450480256698f961fca79bc34b0c5e3cdab33c5e70d21599623f834b09353cde21c8f36acc711bcb30c4452cbf148c78a565d899a2e5ab2dc31f14c1593e313834b2c9e44a2b2cc4cb2ba1595e25c8f049fab3f5480256558c961c7ab29c4411f8e212c7b056518d464b4ab27cff92a5542ae82c90ab0e0156c62668eb4ab4756545db559bab2a2e8aa12c6a32849560e2208f60a983562c2a094c0a9d7213c3f78851101a1b2435486a30b4e53ac37255298cc63e72a36c6590e31518e8c5885c8d6b47fcad886b52a093eeea6c8fbb22510d0e90583431bb14fc632c885784220c7c18988572bc54b7e01780330939493e1ba84c8a33b456c89451658d92459441e517b8cc60a443464bed8d9218a42e3931e963751b44084ae1876e2b82393c5350e4d2bb6363924f11c9295e326864f14ad2ba62e385c117d92b9e07f84d9092d2b5e21c83b322f50ade15b88e49597239455ec4451f092ab67c892df24292a6e26c86c7233926ee1d0838091d30a6cacd481d875a4fc20eac8e915ae20744dd8a9b03aa58b456541d591d22b5c55e853303aa0edc5564abd903a23a456b89bb1536145c79049bb93762ba20eac8e915ae075455e85350a662bb45568ae18cae45ba4ddc1d5157a11f440e84d115ce26ec565849506962b8431d86c11636450e8a1883a95d70f1c78949bb903a23a456b85130a5644dc9b995a313752b9e0ea8abd11d22b5c40e87c91e622b9c565852b0a262ddc5769101155a447435e86af1f0606c411b4ae78f9228de81d8f9091db139c78e48eb88723d82474c54d03aa2af423e84cd11d6) (ReplayFast.packedGroup 6 0xa440f1533585220cca1abc3ed06ad32d62bf8581096e0e0264dcc9b0b1232d2999c6ad0d760a7c148901b05ad2f9635686bb1fca3e0c277448189022f945bc53158c9219345ad42c7854a0c4416352d18402406a5f2c57f17ca173c2e08bf897cb15f42bf8be517dd4b1e33b8cc687fb186c2be860b0b020e941fe835a890315fc2be85e1090139de07993b6890315f45f5857f17ea0af42e18d1e869b0b041618e7685c71fbc3e68497093a1a5c240834d0dce1e9c1718738a4ff4f941d58476a4bb027c17c45a98cc616a28fdc0ff1149449e2ed9126a3df0eb42c851e981fe28ba8ebca2f143a170c51251b781fe28c28afc6110c321a2a887ca25145e171c51550af818604b40b681a0a10b1b1cb3c50698d9a194481ec62926554066262835f1ed13f5e98388389f130eac8424f718c9618a4a404f6f8c5240527b4d05b20064c5208cc09f02313d7689284f69eab399478d854f1e291fde3fb905a9e8314c40d895a09e6b1b1cb3a919326653c4eb3a86e6974b2e943804e05a4c23d726f1c4832351378631885c7262e44a25ffc48526692ff636691a297e31cc48944be78cc2012c02283bd1ed12f6e887884297b3195c7b54bd38cca1b4c2de4bcd876e45ba5dbd03d12b63c4a5d1c661078e2e4629f842a96f7119c777949c96bb0c541f24b4da21a2b345b48ad296470c548e69565059516a631c828921021a3c05385a895bb18fc0e392c695b7011c02584c8922f245c48a8028950f0d2c56d4a27814a18e4045498582561d8a390c5450325108e025941885e30364070929e857b2d34390898516460bc415e8bb70a9a14ec2118b5d08de3e223cac1f5215d108e2118bff144e1e5417882bd176e0f1c7a681491bca2a1c1878f6e930b1e5415e8bb7029a0bc23cac42317fe1c845fe8a2727e22a1c5bd88491e621e542a682bd176e3c8482d85232bba2fc23cac2f1057a14ec5db42f188462ffc37982bd176e1c842a68b910d9e1e5427384cd08fa26145fe8d0d15ba3c6c42e885b09fa20bc3988e3b05e21c0a4c2c79517220af45db8721174614545918add10c21cd4475898497471c845c884cd0a9a2bbe2738f1a95bb1e542118bff17220af45db9101130b14fc5ae47958e422e442a684e720d21c822a4c0ff1c09108ead182bd944e108c56e8fd315de053c83a91e717e21fa43f6880d20de0c744c28f350a8e15245c88b5d0da2121c1b286530f2a0af41308a8695bb2ff456e87eb10a647345134b7babc6289a211c42315bb289c80395d315dd108e8038aef17fe1fac430905b08462fc418f95db150d0af67c78be70af2289c143832d061e0a9417082bc930b289c15294368e6f072c56e472185f2289c390912f17fd1c864c28bb7200e2bbc0a7873716460ed45bd8bfd062618c43908a872b12405c5ae4721863e1c84a444b7b930a2edc1da900715de0c747c7922d17ce2a1c2bc862f29111cde39b8bfd10b30c747fb4737930a2edc8038aef029e0c4c42c831f150e5344aed8b5d17e2195c366873690b3401c5778b7b0fda1fac837885310b12dee4c28bb7200e2bbc6d78b5d2b122a1c1088538930f0a94a7742bd8de211fc15e4985930e26141588b7b144e144c5fe8aef17462f349f88a86979b2dec2898bfd0a222c8c3188a2715de0c4c380884f0f1206c415282c905c20a1c1994ba3ab2a2ffa5bdc52b1e412d368038aee963329e411b4adb81fe37d253cc6af0d7a3e0a507c573046e0eacb0649578a5e4a0a431c4fd0a311e561db90052232103a263c3150e6d108e38f871d204640dc32c86cf17e22d7454390391721105624194e087c3122c1bb84c685f31e545d181192b2a2f6a08cd00715b6046418f8a79082a2f64321831d042e562414395db169a091c17c8b19297a0f84331843b17a50be63ca8ba3082a2f645e68a0f200e2b6c28a814d173e3d549b98b7b08460c3c07f83651bc104663ca8ba3082a2f6408c82f917ae0c344ab8bdb200e2b6c1528227029a2dea17cc7951746046420a8bd90a2a255c5ed8a0f200e2b6c3538f5b02920a9418782f920de218cb4e4119a00e2b6c1528a0f061e046417b906f10c6255cb4e8bda823310545ec900715b6084453c831d023129d681190031079046608c8bd30512198c20a8bd923d2283c8038adb061e0a9431a895717b64bb493f81c11f6a03fc53a82cb0f1256922ccc5d90b31046658c862b12ae2f6c3258a0f200e2b6c6f1830f0231378e3ca8ba3082a2f6418e86432402401c56d820f042229e4143950b048e2d3421d83e08233283c3ca8ba3082a2f644ab8bdb02321f448038adb2b7e49745a683b11bca29e415280ff23be089c34b86cd16f6125c5e684850a6e553a4adc39f0701255e3ca959a890f1b447eb4415882a5a4c507900715b60c4c4ab848716321c1c42484150f2a2e8c379821112b2562c5a686650cbe0ecc5e6944517a5121e20a8a0f200e2b6c18987951746256c332866d179a29e410895e3109e21244bb82a505fa556c0a4848716f52f1eacb86ad23ad256e3ca8ba32b1610524abc4150c524c9c5e9422788fa1b3c11348e388fe20ba1e4c3c9016610d241fc30f1037053c8db480f8af257623cad00715b604643f595d3141d1e2e2bc862d2032434a3b3c79505f91c8634d86950d3a3d021f0c1190f76025c1e883db068e0d2c5e383e10a46)) (q (ReplayFast.packedGroup 6 0x31e43a38163185d2eae07580c3005a33942be86e1112e058c0b884b905f24d742be858126c60d6c03b83d10a2e1444667867500864de47ab8c428ceb15f42bf805d0f461144225867517562ec45a58bf697572ba42e091411755333e6228fa318ed225e370889701d5333658180eb018600b46708ce51a2e4d7491d816d155233343708897912e427a666cccd19d12c0e0758ce119ca345c9ae923b0afa4e4c80d938f1606333c66684b919d133360fc80eb02da030c67280430afa16041ad83d11f152c0e0758ce51a2e4d749c9901b271e05b4061802d19c200ec2a78ccd03f242fc8658ce7250a1d1c5819363185a019473b9358a1972aa467250bf81d605b46728d1726ba030c9da90bf1552339a85fc07f005a15f42c092850e8e2d3c04e501b81d6030c0168ce119ca345c9ae857d0b024d8c1ad84b900ee0f447d193b500fe058c04e874720364a14674854f19cd406e67b81f9276502863a280a0985f0274a10807f185e559463c4ca1a6fa31cc65084a3059e316272ccc0f26fa304a67bc1f903e633349be8ca499d7011cad14cb78086010465b4ce1826a04cc6674cdb83ca406c6394c97aa6a34aa63dc0cb2761319e63e8cfb18d253fc606cd0b277233ba5a8d597217d2d3e1e8835a885f565c35686bb05bd03ae0758c991866061468e43dfa58e347a1abc689270d03ae1ab80eb19ca4d8c1d2857f080616b42c0857d06b20f7c2174b498c4e33821efc3df26a910be67d840719dd0ff6309860b26660ca434540eb86ae03ac672966d19ca15f42c08359014e184c30d8aa9085e33bc309857d0c1615fc4f083fd13bd03ae1ab80a719ca184c30d857d0afe0d7c0758b512cda10bc67d89e113be17041ef89e2960715f42c0835b19ee0f441f99421182d1cae2be857f0e552bfe1c6945c8e571a1c88240eb86be0d5c05386130c3610dc21780eb19ca15f42c083590afe27842be89df192e170c4f240eb8c360d7c30980a7086e10bc1ab8ce501d6345c35686130c361ae4a3c91bf07e62d444e2920113ce2bfc2af966f097e1cac4ed89d90902378c4f24aff886e27741ef844513c503ae67283570c360d7c30980a7086e10bc075947902fe1ab435c84bf02f6319c4ec40eb99ca0d7c30d8613014e10dc2178877007643d407586ad014e1ae435288770d7600ec35990fb0afa16041ad947907a2060c25f89d9160613444f240eb86be1ab435c857d0b0251e407584c513b2319c57f855f06b627741e884cd1607499c60c4aff9a06128c63245c588fa126a1fec5c10d12278a1abcce52c1a0d5c1fe8c93089b15f42c0939687fb00f405386130c3615f42c08c0d005a432c05d9479192632449ae8aa926a23964647842f191a0d6c1ac8c87080e0f4464b81370dc217121abd60d19ca15f42c0835707fa51e49ae8aa9089a2bfc1ac83df1606336c0b58c1e96074d441938d0f057a2c0668f92c719fd2bfe67280a700761ab435c86bb0d661a9457f90fb00ca4d8a57fc0a70076011c9d44aa98afa12e2226cc0b017600b467283fd26ba31dc01e80a70c26186c2178c75080e11349b18ce500761ab435c86bb0d661a9403290fb030631ea226cc7526ba31dca3c8c79072e1ab435c857d0afe16041ad83591eae0f4463e84c518aa04ac2518b31089a2cca1efc6130c161a221abc0a719ca184c30d857f06ae0f7c2d68f970a8a10c21efcce519d65834b3d861b19ca0d5c30980a7085e59c404b86ad0d72187435d857f1a2e51e42af83f32402060c28f84c52062150424096950d9e0f7c5548aff169e2d2418986310ca24caa1efc6cf07be15fc5ac905b10c21cd42a984a318d50f7e2be857f07be2c0c5808a930ca218b4b4943df8c624af442888490f723cc48c883dea57b4af48d28aaaad2b15f42bf8b3116662bec59c8aa50c5e1944366969386264caab3dcce50afa16049cb8d12ace30d5c67f857f080616b42038cebace20fcc67556718afa16041ad43578afa16041d28356ac1b583468e43fd87fa4d8a8dfc57d0b0202241f991bf2801566e02380f32b3559b61d29362ac1b05fc64c4b518afa16041ac45c58afa15fc5ab8b51089b17042e2844c81db03b49e39362abb3499404d4cb5874232d2ae9c6ad0d72011c02584c4a3b301148ec55a587de148a9cfc3ab273d568e0758ffeaacb0114ab2495b8afe16044ad559b8b06160401a9694ab2f07f4134901aa76f20ec37152d183d607328f7c6130c164edc8f792d10d1547be30590b3208a08048f7558b8b86170415e54ad8cf63fcc1f25087a95a0124309861d210e52b635d94acaacb00dc2c18581011e03b40144ba582c22e92aaec76b0341556eaad8315061e2be2aadca310622270aaa7cc5b18d2168c62f550baa16323291dd23b07360e64679523ba476342a9aec57d0b024d72a85cc830b46325aa56d4a32959538668f8ce50b1232baa51c15502b23ffa105c3af0415432e865816d02c630da999c20d23dd082e105859089034ccca51820d090247bc9be8fd10c26182c191868ea97b4df4121529da12a4a72a51d3330902528c309860b06461a2aa51d33309024df47e8c61d0c163f42a4ec61d0c160922a1bc62d21554da69b48c52a2b7456c37254198402078a865d0cb18714cce240933309021ab435d82d70c2615f4305857f0d1e1a2c1d682010bcd4ede2bf8583053e) (ReplayFast.packedGroup 6 0x144c28b89b52cfe26ba02acef9080e3bda029c3ab17c9002e9ac800b0c3a182c19283292979002e026800b191e03040668c23085e3212005c00b00a60134a2c8c9280a7002c02a8053031d015e20b889680ab0154026800b003a4e6c6494055809a002c35c86bb191e0304611805301f64d449ac4053806a160c2c091d88017307c00580c50176309c0268c85030a330a005d359183e02ec026800b2b2e0ca4611400ba6b2069c39581510616256c026805300ae0154000835906523244641950b191a0ce4251836b281a1ebc00581d086b34d64026832918ad0c2e35686b9061613120d3cc1f018a031c0268c8f034e33020a8cc1f018e33fc1ac80b9075610cc0a8847707fa4d620a8c561183e031405d8c2702a210cc0a283ab06b21ab435c841f099213a22b0c1a70867013464c4359983e013421983590ad615946494433983e031c35686b908661314261852d112e33fa219cc1f009a10cc2b0877b0fc21ddc62b856918c91f8664885691a051dee00083470c36182c1ff856919311dde06280bb009a00042be857f0eee308c6428c8d0e56565c251950b161a0d2c5c047778ad2345a2b0cc1f06b3031405d80c7009a0d62219cc1f018a02ec063804d12b60d666478c2d16a23302185c39f26ed069e1949358809b015c00080c3017a069c0269399180a1cacacb8c1d1822054460a83390b460d6460487e1181603a4185856106d610cc9bd456182a2305424f84a3183630642b083ab25610c2e02680c306b2302402b9399017a30140d3959718221cac60e8151182a168c3bb80010672011405c8c070ef6128c60c83ab06151f860c58c1a8ef7502c4184777800215f42bf803912ca16246074359809a030c05e8c05031a306a026c1a7019608d40268c7b047232940438359009a069c2178c7a86b3335401a8ceb058a3112026c0bd009a30ca185d08326b1054620d8896809b0134356959b034e1aecacb82de809b011401a80871ffe069cacb872b046a013405c86bb06b21dec05b824d06161f8444b811b01c6000430d86b90afe315462c8c5b18be553c9cd81b50672073c0ea850d02a21dda44bc57f0b024a623f0c1a7010e0d6401a872b18d233ac6288235195a0b149ab832319b11dee0438045006a3ffc20f819b0236064a0a8c001006615f42bf81b50b121cb40a88ba88e570eb43954359834e021c02280351ffe08d4071939b06b119d619c836686b3069cacb805300aa02e46558cbb036a0d6405b824d0ef6042a1acc41f1a25069e0648cc6827f07dc0fc81f30fc232fa076c38f0e7d0006672947919ca15f42c0835919ca345c2be8581272e0002075ccb1046a31ca000c0010cea04fc076800101d607cc33a81e503ee1f8402a82cf034d1f869be8c9c834f15fc2c181e3049a565c9be8c3b181e316461296491ebe4eaa09fd37d18e503ae07680010cea339468b935d01d64e4c628937d00aa03ac6728c7319b632b412681ef059e33146349597275630c43ac96450e9e31f4b2491bf183903b6000867519ca345c9ae80eb0afa16049cb937d027e12e46398fa3059e069c3f09393183a03b463347e1a6fa31cc167805503e633dc6078ca118b231bc2a781632145069e68581f31951000633a8ce51a2e4d7491d80eb0afa16040008cf3034e4e5c09f8c191f4631e4a078f5718c5069e00090cb19d21f840758ce51a2e4d7467980cb1a1615f42c093a7189200bc942876f06b60fcc0d38c188fc3339468b935d01d6066c9af400199ca345c9ae80eb112e03ac000867519ca345c9ae923b21962aa43f081350afa1604581802f0e7242541ad8ce51a2e4d74075854f19f204d41e883f3182e05b485f9421031630b2581c0eb0002153c33a8ce51a2e4d7491d90cb155204d4170857d0b024e3c9cb813f06b6333c5818c1707a2113639c909517550006672857d0b022d3c6728d1726ba03ac44b8d1719ca4d7491d86752196000455480eb026a0b84609844d1606307c39c9095175630846218fa118e930869ae8c21027e3e8c63f4c21988a30dc2038c210316313a226c44d19c9304e68b8ce526ba48ec33a90cb155203ac09a857d0b0200bc39e876f034e4e5c60f41a781d605b40d34001955203ac09a82e119ca4d7401d857d0b024d8c1ad806500ee0fcc9cc8b030e72017484a87a30896339c60b8bab199e31dc0b6809d2842000461684a31cee31825d5c16327e92c0e018802d1cb12aa665b82cf26f1225e05c8c7b2732021ca0047e199ca15f425c80eb19ca345c9ae8cfb01964e4c09a923b19de010c3f08c1d005a03b484f47e199ca113468b467599ca345c2be858116062aa433a9397183919d66728d1716062aa40758ce126ba48ec2be858106b612e41e883f3182a306460b8c1300861b842a780cb05f2145c28887e11eae301c01788971a0e19d23f0cc150086306435686b9098a3024251892f0fc12c0e58181f703f207cc65f9253193d2c0e66881f503e233149298cac95532c0c0758ce119ca345c9ae923b155203b407580c3005a33942be84b9282e33ba076c0eb19ca05b40b18c5101da31f2554c0eb19ca2eac554816d02c630f40768c709553339468b935d17562c0c07580c3005a338491d8aa9282e332a5d5cb0301d6030c0168ce119ca345c9ae923b0afa16046668bab18924d8c1ad84b900ee0f446748fa3250a))) (q (q (ReplayFast.packedGroup 6 0x1b7c46386fd006a00ec31b9587180a24644b586c32d0625348688c24984f216c3cb87312252309c36f88af1846401c4674c2790b61cc431b90d70e0522c6613946d0dbe00d401d88c7115e561c5ec88b0985b03fc6f84c27a8da309a41bc6df00d2019c009806b00da401c09084852ba223d441b84f10dce3d0498982e12965309e89488492076213c3c487cd0dbe01a4033801300d601b4463886701fe53a445a9007024222aca8082a511760b24ae882e109e20b547a0931303c5309647a93f11129308e18f91f898431b7c462900711e24fc44484c05807200ecb0a488d81fe22325c0c0ff10e524e609082d490df11fcad3459f807200ec31e859e8ef703fc44846df97021b7c3bd886f0d8e24e4602864b2079301601a8039042e430c1438c05120d24e636f877b10de18c4a4086df0ca2192c86195db12e921be3bd80350072085c861886f050e0af418682450c52191431f890912d642ac2e095db12f51dee3bd8939006a00e448582172bd524e63bd8938983b03fc704494f806e00d401d8d351bfe37d249cc98d1842134449c84cb183a57444a74c1d931a1b7c7c887eb10c2239460e4c21931a1b7c36380390076430c4c488e5246221744b687ef0c7e58fc3714c1da186262260dc03f2279306613b8bd8982f00d401d8d6d1e0a0f5c78c4c159e86304e7a98bd89823195c99549658b8e2592607c2c50586456a605c579105d3026318914a980f18a4b294c058c8a09125f2c34b12191b7e8038f9511fa0a945f2898f063a264c86182870dbe262a5f2cf95170200dc8fd8dea975334c46e581631b851b7e01a8039042e576c12289830c7e1b2436f896e97030c344374b5186ca3f2a5a7c8e70f5e23e2581c6c90b8e42f2577c07d01765764b244ab98f1e4112554c039007618f454dc5e90b3526de8ce8f9292b759d45f6486f850e53923f0c62920491ebe36096188ef70c7410b864327491c2602480470d7a1abc16f45cd867201743d8927106cd172e06a85ca873b0e74aff45cb873e106c23943fd805a00f49c0428384ae0a0a172c1fd05a90b8e09392a2834f425c0d041519e9e14dc09095d1016a3ef207dc1a7136e1c244e189bf05ca26cc17189b107fa270436080fb13723d3cb3a89b522ba05444d743fd85c626c42e589bd0cc2173442d83fd0e6216fc89490b9135d173638489c3137e1b1c17289b305c626c438c905b0cb2075481c899687fb069c4db8709138626fc36383fc8b97069c4db8709138626fc363864b0b9a07542e385ca8b9b0b944d982e3136247fc2df87091386192c0d389b7137e1b1c2e5c71907fb21743f790bc85cb069c4db84cd0e12270c36782e313620b944de8b6910ba1fbc4df92310dc626e42e381d50cce1dea172c9bf0ce61c244e186cf034e26dc171886b10de0ff40ea905b10ba216c43087ef0e621cd437186e70b8617342e582e513721b044e091291ec258f454d43fd834e0b8c4d88661093e1dec4dc83fd234a270407d8aee87fb1c244e186cf0d52213c42487ef1e621c6432c83fc8ef71c244e186cf0d461b044e0918b0957213c42e919485c7069c4db877b136626fc26a87af05c626f425581d48f5f069c4db8709138626fc5ec88610e6a1decac189b2895726fc38489c30ef626cc36781a7136e13545ec885d0fde1b8c2df86e705c21f6435486a30cba16dc1af92b709551dee4df877b0e12270c35486c717b221743f795170dcd0b8e0d389b70e12270c435886f0d9a26fc5ec885d10b621843f787310e6a1b9c37182e50b86172c4dc86c113822a6c8bf87030aa2032c16082e28ef726fc0d396748eef0b0c6f44709834e26dc99389bd284a26d4b28868993621104802903b0fe244444df41a78d46069c39389c2834f069c4df45618cc210ce22d94a8885f06c4319845b243e43120d3c42f13721b044e081a713661b1c8d189b525fe26bc894884f0fde59da0d3c1a709a211f421986c70dde1aa435386a30d82270499689b5221226bc894884f10921f643f791ab1e6253247c9857b22020b842df81d513622cf47d982d888671b1c21789b90d8227048d1852b136910be2c281a7834e1b0a1fed4a5132d0c2e11c8ad8834f4bf407dc0fb136e1c244df86c113721a8c0d389b50a2a26bcb4285bf0b86173c0ea89bd0cba46342db868b0d1226cc1bd80e11571069eb3a89b709e6146c23f86f10af21a8c0a889c3034e26cc36591ab0fce401496989b0834f11fc3788429136240143f391ab0d9241d40ea415188fe1b1c9189679232626f44d888392bf253c207dc9bf0d8226e42898517136a26bc07d91751f2226cc3f5852d0a5e21844d88bd9138503ee36089b90a2e26bc1a58709137e1a9c351815101f60c2c0d39657097d0c2e4dc89af0696170c2e781d5137a197496b8f0281f7054438489bf0d8226e4265830b0aca03ec2e185cf03aa4bbc4de430b8996054438489bf0d8226e435189b709ce0c2c4e186c71e4a170c2e781d5137a47fc32e9127136259f4b3c851513690c2e8cd92eb1f9a07544de960f136105464df86c113721a9c35185bf034e05444e186c70616132c1d780fb28d601d409d86e30bce132441c837b1e620d66afa89b086171b042df81a70d4e1a8c25f84c3097245c20e8c62f25b9069e4df86c1137226cc23e84d1225a26bc28b88ec82a3466c97585e081f7) (ReplayFast.packedGroup 6 0x1a613186df12b2232c80388fd042209744c98311054a12444c5806900ce01ac036877b12c21c94486867b109e21243e6897705fa05240d883d52a2618fc49f89710f8e47ec2e243d584c61dec4b08725121a0f5433dc25d04c6264c8b688a487ab098c3bd89610e4a243436f88cb042221443ff825d04c6264c31486ed0dbe232c327806900ce00d401c803b00d601b433e867b0b7e166c4b8880f07aa0f4c6af4725806a00ec22987248ef7097413189930c521b7c465864f006a00ec95a88510ffe19f421b8445121a1c961de88668c8309f401a8039184117ae2df953a8923124418b849104c600e401d8641264e25bc319894d0b3644ac4c185bf04c64c9c4c785eb0caa09744c9830d29d61c0a320d3270bd6124413188fd04220a9412e8263132618b4376898f061a00d401c86390536229412286210e02213c424897705fa05240a789511ffa24fc365847d181517ae13186df264e232a248c0350072209a12ec31d04ba1b5c39286090c324e92214c87312c90ae607f84d91c050976131898f04ba2584034803700da13c426c91fb1c11015602a8da084bb0974131806b00d2019c03687af12e2190c901831d0d46485c9d2425d8f5e1b7c034806700d601b412e88c726c20ae42f5842910b222ba214c6df0572231413188cb16ee22ec2e78627006e00eca6695250696059c6fb42b98dbe098c4658b771176124497988ae84bb097444a8037007603fc42c8f591211097612e82b904c61ebc01b803b00d601b42f5898b0b9e10a43e391fb1bed10a613180370a2e47ec705425d8f5e19041a5825d25e62ddc436887e84bb0d2c31783d10dbe019c01b8035001e004c01d806b00da17ac41b84290a5e02dc239919b03c621cc82c8df719c635746d18efb1d321fec3bd888d07aa0974a2248738b9e170c4ba483780d601b42f5834b00d200dc01d84ed10e6173c3bd8837125521ce1a590ba8c832f54035806d0f5e21cc2f580370c8224ac43c89010b9e03fc28b8e0a8c8301b403484ed00d61ebc43985eb09a2221c320803b006a145c1ff8617291644e2443c037120e2e042e78e0690e72ddc248960310e6240c4808fd30de21b2c7be88ce90db01a401b803b00da2ddcb0184ed124203fc41bc4d11be5181e3788606904b18d434747c784c62f923bbc66108b6149c980459f876e3f522c6c31f1065124628b90cc85730a6c3bb4263906e124418e8643274a086c47a8263061e2252131c2b9106e124418e8643274a086c47a831f0f5e25ac41282bd0c4e186410794e504fa196431e88330d8a1b343cd826312f5124641b84910632190c48c4491906e1634248827d0eed16363638825057223c431e830f1121124641b87af0d8e0ae42cf831d09222d3c31e830f110d1246035882500da20dc3d785eb0d8e0ae432c80370c4e173c33d92f710461f1c248858c906f167c4c688b1104a262415c8659006a00e401d886d1156248c4b6885f0c7e1ffc2cd85bf0cf619fc3158437200e242c47c83fb106e539a436c59f10d922c6458859f0572196413e94e5061a0c5c44e88f9063e0844152871b0f0e5a5a458c59f057200dc458827d29ca0c5c44e88f9063e30b2458c59f131a167c4128989057222c4455896c91632094363859f13120ae401c803b0c7e166c2df900711f20c7c31e82bf292922ae2cf92b910db0c7c80388f890cf19141fd4825806a00e4413859f063a26342cf8035007220dc41288f8906f1b1c18682b90c7b0a948ef42b98b3e1b7c46482b9118a18d431e883710cd18f636f803710da18f46f5486d8dbe167c18e88c8906f1b7c186830f274a086c4554777863a539215cc6df0b3e23243d788c10c4e192c3398037006a00e4035806d063a090413e88c70bd60ae436385cf25ee124615f877685731b7c2cf88c90f5e230431386730af21bbc01b8039007601ac03688c70bd61b1c2e792c50b1a375473e87fb09220ae22cfc83711c2167a31ec0ff10cd167e45a8837116218a432589310c7a0c342cf83c1077a23748a088d48b3f22c441b864b0c7a0c341f288510ffe167c31488b51262239c322803500760fec21b86790b9e23d231ec6450c5200d401c803b0482539c13e83fb086e511c7e4459f916a22c4314893111ea20dc2cf88b10d8e18a445a89310c9618f418683e510da213c07f87cd0fde53a4b3b88d88c7b00ec31e80390b3616fc01a824104fa3fd245ac83711621b7c01c803b115619144a788c10b3e166c46385bf0d8e50cc42787ef1169253e41b86df0c8a22ac45886290c9600d401c803b286621443ff894f2bde19ec21b827d184f551c1fd494f8dbe22c42e788c6916b59dc7c988b491c300d401c821b062e4d2241bd007116218a432586df106e22ac1889481118d20de45886291262309c4a788e1106e2364894884f0f9a23d4af6886c906f06c4894884f0fde544c0a48fbb11ba20dc36388f4984f22c43148c26929f22c431486df200e253c4578c279262233a4a7c8b100ce01b4339854d08f21bf436f806900d6309c291894f26c1309e458900700ce01b4339854d08f21bf4613852310da253e07f894e984f22c4612c6291261308618b8240980b111478a4931862238ba48cc21b274922c661086df184e22c436386cf0d9a231c498897b12322424894884912ee308c80388f4929b18cc60249198afe)) (q (ReplayFast.packedGroup 6 0x3ca7c42b1801e0ac2230c00f08c1245e007909c922b003c9854913801e420a487c00f1f192436007904c9217003c91b4909801e43e2147c00f051d241e00790de9207003c8494901801e3e1a150c00f054123f6007902691f3003c80548f5801e2c72014c00f005101ee007807a918f19644634091801e0242478c48b090a0e1213acf9504e9239e9de870e91c7003c1d5907091c304a408548dd8a9a3cd246cc6ed2c5d1d76296875c888f18ac22348d58de2238a034c13300d10b8e07482e2919f010c57f48cb8c5e555a464c64b2c95231e3678b1a918b1bc4b3548c38c724bb212ec43b04b91e7e32c879e88af0ef422b4675871219d2460c1e7283d22ee29f8aea916b192c52b48b181765922457c2af2ae10a2e14581d704e122ae10b94be914b1b2498d489d8c6e4ca244ac61717952246378895e911b4d8c7d248878dda5542164c2a5059121fe3788f7c90f3183cae542bb8de20aea439c6c7292921b6363949690cf0eb4a2b48658c5654aa42ac3d7050114e6189853885ef1cc43cb82a5256a17d417b48378cda47aa40ec3790ef5203e030804b008e019435186a717410a0e0f491510505202e35186a709891f1e09a81330dcd1ebe88483c120f619147d545e3a21a44642f147a19f923f8c5b4479381920954845877984aa07a43bc478b8a623f7a3bdc00f24c240aa392c00f01ea40fa36fc5dd1f7119ee04393fc8c83003c40e444d805a11321b3c0bd192d00263a787a9015600241b345e5872200cc06581330e7117160a095988643042c3d083208b3b1b7409084c489230d94926442980e601c42f4440b8b4a202c20443d585aa47cc16c428181862eaa131c6270d96135497a425d87661934204425385ce1e4c0874249888a443481d87f12b0101b66f5816d1aad01ae010802502bd01a60b18f2a80cf035493c40558062486a00ac163002900ee095810c80731e7483787eb10aa13ec2f98706806f190c1208247006b06e40e4402b801e011c8544015805a030c9f140138c1218641244011805636da007c06904ba1b7c01b8039002241d401a8013002a003c46488c30c52231c3648e11181e3a22009c03900761674a46859a801f00d4009806b0dbe01a483a81e30056003a01ac06920ea1244035806d04a61792015cef504c23a7a00ac06920ea0044248842912f617044b5400f801e019c36f802b016e3674009806b0dbe01a483a81e3001e019c01580b7006e00e46c38d7f1ade095416282c31b1e36641918d9280231244008805512ce01a483a887305790046248825d131201544b3862d0026003c008802b002a245c034806b00da00d483a837f0bca25d413189571255098e01b8039109a0d944048dfb1cfe1cc41628700806b124402a89670026003c008802b002a245c36f88c50cb6019c03684770069015602a8491120e01a4035806d20ea2aa201ac03b006a0154248890704ba262437686df118a238432288f107f60c4410883b10f150156034907500aa1244034907504a700e401d806b00da18fc54d4055805601544898491122a019c03683d108e601ac2f2890f0b82305a02ac6df09220154462843b0c9a097446486310766019c036802b07a211cc0348013007201ac131912910a21f0c3ff84090cf20d7c2df82532afe078c46185a31cd5098e01d8efc84a71b7c01c803b0b7e1624aa2405580d2124412e82531312098c21c895505020f5402a852f0a5224ac890894a80ab019c036849100560f442398069001e1b7c05b8035002a00ec8cd837f00aa0f5c69343d580d200ac36f8013002a01ac036840704c214d48cd81e306fe3a6a140c2530922098c21c895500d200d401d85351ab20f5c77242638922019c036802b07a211cc00786df016e36ac129849104ba262431886ed00ce01b401583d108e6098c12f8cfd102621247e34263892209744c4863100ce01b401583d108e641944788891062a0c5c765425380ce01b4248802b07a211cc00786df016e00e421d825304c6328c6538d7d1cf618ac12c825f1f9e204c40f4263806e38041618ec5058a3b5c12e8035064a22746b2816d1cc1094e31586ed1f8e10ec315865b0766019c036849100560f442398069001e1b7c05b801300d6214442487c30ffe19f433c85bf04a6102c615835f102655fc12781e31b05094e21d862b04b2094c66f881280d300ac248825d04c6019c03689931316247c314806912c211dc22083d5121a44a442887ff0502582a1eac25d04c6264c31486df1196193c01a803900763f2442887ff0cfa09f43228c2684ff18841fd406984c612444c5802b123e01a4428884912ee1ffc13f82818502263a13fc25d04c6264c31486df1196193c01a803b0cf209fc21b843b07f22432140c263007200ec2df85cf2a7625ba13fc25d04c6264c31486df1196193c7fa86790c8210ec47e890d054a0c4410882fd0a2222940a7895080d3098c248898b04ba264c5ae88a48057098c36f89591196401c47e821104ba264c18882a50922262c31488a50056258495a884f10921f344bb82fd0292053c4a88f4d127e47ec912402b92b2098c03488a50dbe232c248898b04fe0a0480388fd042209744c98311054a18a4432802b0e4a243433d884f10921f343c4903b12ee34f417e8951029256f47a6847b127e47ec1649185092e53a409b83491f6d) (q (ReplayFast.packedGroup 6 0x31c397873d0e921d1c9f68439013931d663a8c7703ee07a47494c7798ea3a2c0f68ea098eb07ac0fc81f51d1d31ce0d09099015112fe0c484be860f0c1c0144c7183364aca46ec47f11b920d65d48171106931be36c84c498d30c74916416b82d205ac6964ba99a8a2ea2633c16302c234da632cd91080e3ab2631cd29080e3582630cd71080e37f262fc4d50fc5316e4c582fe98b3110432683b7081241747e44c55874a11e2628c0bd1b2d313e0c3828f04e131260af969b005131162419153200916e62dc922296f72dec5ec4c43987a217a2dcc37103be01ec2dc820d05ad30f631587ff0f720f64b0286788c83050c06f86409877085c2be863f0c4525be878890a8c43188430c85292c61164e022896e88e703a41cb967509c109b6115823b04d90da620393d30ea20da21d4c0db074a4fe2135c0e10d0e0eb42394229836e09ac02483a90b2608a447c93e0986f1bb4aef4c33a44e460c8e647c78aa21f1c2a94c13982652da56fc2a501fe2b7cb4b4c31899a3e145b44abd899a2af45b44c2f8a2644da616c14f05fa41dc4084973842225ca615c54f1c71309eb47815e81a3034406983329843011c02482d4982f16fc9664c0f8af61b3446a4be58092080403d4bcb9da2561476b498d8f72404439a898c976f05f41984bab88ba116403d4a0d888a10e44f149cb941a272c21d89dc974338d471c86771c7d2e460a78a0892fb053c4be4b81a7ce4fa40af4b7d80f201d427447658f2e40440a7947309ee18143b24b7b90c21cd47bb4b4f861e18f25a4ce0d24563c6a58ec7191637217457fc7cd244d26361da862b088a263427c4aeb91aa1f9a17dc211063e0bea425c55510961c1a250c6cb1fba1fbc8fa85a509421b8a159c16f1a950556159815506092b1eb0387430fce476a3fed58b0ffa4aea554c6070d3a53ba113c2a5044d2a6e03b91bc94af389c1eb8d38942334dc1eb8e0091fb2edc31088fd03b651da4c9c5d925f1263e26a90550b8e1f1a10fc1e1043d1f7e20b854a8ef308241028240845f1de49ea408b81b608bc045941c89c304ac27087df007526362aa81632a810bde18882f686f7121429b837a8f8f032c37386e30f8e42224c5c5fb0bee3cca4c4c0e902a525f68c4869884f71a5c7ae421f8cce48f41bb80b504f6088c10f894d0052046c90546998d323bc220dc39f0836513a38ec4f30a351a66430871d0e3e196436790370d32483c4c4920f20462d5c540897d01222e2a4c4d0071316053c4f289f5207226a23cec54507911a662a684f30a3a1e7434c831910c2483c81181d5206e1c7438f86cf1312196451d479d8d322184907879d241e40dc38e871f0d9e1964803898b94762626560903915611e7634c886123ee408c0ea8f4515011a66430879d0d32218438f4983aa3a36ba29cc14f0a71260626c956892ff07eca9f497b9f0636c4059894c88bf117c9b749799ebe4fb22eec1d90bba42d24afc3ad08f10f2636d86670b7a0f221bdd1ff204208040ef837b0db6199c2de895f097e541408f813b11fa25bc21a43c9a0420dec09081df079224242644975824237640f0866924160de44a680b1142125ce886814f28dd258e0d681a900f50efe1df834492a700b40188033005e374c69783f31ba125260a48f72924b0a94379857b0da22412488c629230e2da2482d22708fa5482445c3a508e5200e42787008e1b18c44ba8ff90e0106be0d581af00f5163e4269003220115b68d3905a89eb00c40178311158d115628992fc82ef25e40bb8911120905de44589810e1a25cc32586c702ee25244c4897f08aa254c289803322d2258c2c784f51692249426584370a4a15b2386c177129226244bf845512a6144c0188033005e18d438691691e02383474293cb27924ef22c7c033006218bc2c788030fa2134496f491182ee25244c4897f08aa58b44a9445592221154492491182ee25244c4897f12f60534482445588aa24444458981006600bc266849d28521f2222ac177129226244bf897b120a14541e0888b130200cc0178f4f124a1b3c266849d0f923cc43ea90471e5e25cc1af866108aa2e424bdc1771292222c4c0897912f6244436383d10a9a26244bf8033005a00c44c187cf0fa220043dc8843242a0f6c85e8963086e11142df86c10c76165c4b993fb174525ee016803308722f647e083da911726244bf831d02ee25244c4897f16ee254c4bc888b12e618d432f8f8f0e1e3d1c39189630d462414492853d15ae2442445c177129226244bf8b7712a600cc017888b12c61b045eb89050c561114b3a953722f21272445c177129226244bf8b7712a600b401992c10b9e200c40087bb10824154492943b120a11141ed4177911605dc187897a8ecb1a7c17e4177805a00bc4c581770eca1f3423f9532931705240a78f7503a92626445900703aa00c401782a51645246632286f9078214449198918930759d496f497ba00e07524bac02d0066392a4b8c51516f91f0606482e2885f1b441b28653076e120c3e08408801f003c217496f801e3e224b6c00f1ced25ae007908692cf003ca514423801e108a4b2c00f1c0925860078b7a92bf003c8d04693801e1a4a4aac00f2c99254600791e086a3003c1a8494f801e4d024a6c00f24c1252e0078eee927f003ca4d492b801e5582490c00f2abd247e00794c69233) (ReplayFast.packedGroup 6 0x129221fcc210e490a0e02082828817085caf343c38ca6102a0c8c0c3089905ee3248de0822f51842644015802a051ca3584f1075634fa00ad22b063a05ecae28015197e00540bd849f1a7a39947068e3d1a7e0f0c6ce80e728d6068409d876b2a4638aa00ac117002a19cc1d58c9107ce112494a4117863a00540bd95c50ce6045c65f867302f600540c8811787564a542788145022d064669e8bc31cca376c3b58749009e3c547068ec71d6e36740c8802f03ea10fc3b844498842346468b8d76832338f49218db2822f151408b8190878703240658eae8233010c6964015a4560052034d5f30e0d005625b867f02f657140348745002a1464a3581451b3100569f283f9074e13c41e18145027602dc41a95790232399478a8ec71d6e35a471e8e2b089207d400a40698cfe05ec6ff83d107f201a41d394108e8b19fc33991690e8937fe78a816713951d16a7d8d3e8cff0eaca08833280d319fc71e8e651c1a3b1c6b494050e8a01a219fc33f27f613226fdc3ab01be11da6fbc3a72845046608c8a129beb063c25a819482f705ec0be83329be71a8c9e04df197ca09ca6f4ce011d020b0c7624dd19c1e3744764417b82f614ec5ff8de916160cca6f4c17b1e9e14ec5ff93470ce611bc691814528d634fa0bdd34702f6255611f8d7e896f1514790417ba7ca05ec2a284b7028a13c4032807912a912de0bd81170a8a065a08bc545022e12dcae184f082f719cc0bd916929f649fc69f417ba68e127c6f48403066605ec4bc4de98ce649fc1998cbf828a51ac69a49799ad238346d98e2b12f220c22dac5b5197d376e64f81a10266376a001c00326f5379e09081969b073c146c18eaa9313020c4c4488da9c64a3c306888c9bbb35ec9338d4a9ba71bd407c80890636057a6e8c2c31d0d35fe7068d7f1d8d373678b92891d7135666ac8db2979f19bc5e7945e9b97182430882729b932534ab74dc59bce376c15f8dd29b871b3c31e4dc182020b626ddc01f037a00126dcce651ad2058c71e4db7875e4d2c2f04d339a66391a6c9c0c1019a36426a3cd47250535161d58d449ac703140638eb099830314660406d80da393264ecd931a61319e8638c671ac6371a33fcc9d0cfd36ae0b8816f1a6d368e2b2846e9b4304b40938dbe9b3b04b40998ddc8a3319cc237851882cf38f470681671ad13666339846f1a45365e7ca81e29adb35b4734816d1c21364e6aa816d1a85363e0b68d529b1739846c3cd6502da3802691ce651ad23c546918e0c9b0719dc77e4d7f85863a126bec16102de38da6bbc6450462188a6bac745050134ee092812f1c39168e2d18eba9a6b147469f4ba19a622e8469a81611a7532760648c9c9adf059c0b48d569a9f41d46a74d6382da3502651ce2d1c3219dc71345a39d22168c7564bc39786328a6b0cbe505a9357611a953a8a33146469f4d59a4ce35a26aacd531ada19dc6b24d4f9f2a33826a1cd431bad351e29a84e69a8b2a6c2774d439c2219dc7004d3f9e2a3adc33b8f229a7b56cc7324d3b9bae19dc7084ba99c9239140fa8ba8906b20d47324d35974234c40b08e009a67375c0b08e349a633e647234d2f84d20b52446c3f9253e0ef41d3888d067610aa13fc61104fd0f0e1fc8021078646ea696c03f1c450c1e7a58155060d349e10c89609a4b086447a4d2382da272a685c0791a153486039806f09d9344e1d785e91a1701d42764ccf8476432265fccbf199e39b40f98ea098f3358c5778da8975337346a48e491cbe38c472a8e5b025e010c63c48359a7e37140b18d3482d720d45d4816b1a763702683cae90d0218a482f87069a0718fc9a540a181423caa67eca2d062226fa262c4c505a933ee116823d0c4533de30791c2965f182459743cf99ee0f3c6e64cf9905a4eda67bcd5502e205bc69a43cf879e3522663c67319ed32c66588cc6939719cc4e58a0d0882271267bd38326a533ae1d0838299d318fc79f4ce78c964c52672c60f2a8d338e096877097c718a498b83e495d32ba4a6d8be298eb00bc019802d1a652f86a0181bb18e917465f085d0999b0e2c1c88e20998f331c6dc81291b9132fe6678ccc97c3032465f45d1997e03340628d468b9317442e985c917c1338636b83d499bf020c0554cd981960e6484f4bc381922f0a628c0cb18a1328e6518bc2996304b46584cd5824e447c0d04ca3819a328a667c1f703de07d42da8e74999b16d46664c758b061afa2dac5b518e933360f881f91cdd332e324942c898b01240fe807a897f12fc26246818d020be2656c0cb1959331e097812d024a384a42ace351aa621547554cc5809201ea661c1b525a1330605d80c71b1532fe65f80c30196353a65fcd43018e390a33fc67f1aea02ec6a14cbb997632fc06380c11a4132fe6a380bb1aed32ee06180cb017a3492658c133024e36ea656c0bd1b552f0e92292411b151a062e38bc28cff030c05e8d228bdb1a042f6867e995718a4a564ca987664e22653c1291b7d329633485bc994702fc6bb4ca187da4f6264fc12d034108be093822e993b02fc0628d20992f096457740ab81561d24aae40ed808603b2649ce091b9e15ac7004c9181b611e23c7d0b305221e3a646c13b09dd1aae35b86ab05b131fe3a993aa98fb1324174842298f700fc066913c98f30e448504c778c16186c1fd4751880e4f4c3a88674813b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ae10282d480ef01dc0378476941b30ac71949799a96153c6b2495f9876085c9354355874a0d52480cb2f29511a3612a81e924dd1a1e070868712bd186630886190d19225637c83c71a4a318a1e7cd17079e4972413c2a50ecd1f7e26689f4879f3d5419883cf01c20cbc1048f5700560e94ada43ff904e36b21e7cf2107fe152c1e7818f083e3d52358c0cb05c50f3e1e781891e410f3e9b98f2107fe152c0c584030fbe0f4435883cf1ab11ac61ff854b0fbe3d5420e8331045a346435847df9eaa0ffc44a854b0806062c3ef8f1b1c563c242518978912b35447aa48279b52153c6bc477989460022050c0c301411b0e18f9048806b0a6c31c8827048e1de401a46bf93a60adc4e645b1899a332a1ffc3ff1ea914364e58a0c87ff0ffc1558d5f0a1a142c357832f2b8e11bc3228901066211bc07082871b4e3e6c44a93910ce2063c16785ba87ff3d541ff82ab1e423d1c29f846e87ff3d5480383fe8a0739940b78e0c87ff0aac6af86f91e424d1419885031f360a1c0ad81570a7e11bc6d28da70c8a0e941ff8c49045a08d46ae82ad0c4606fc36186bf0b6219c26bac6a32871357e1e083c708dd35568e08a29062226f26a8c0db24d134fe0f082d49a7325349884d37855a0b6a3fec6490ff902ae05e80aa9a6b13345cd4d2d89b213345304c7f98fe1daa693c3a5073e0d12691c2eb05d201ea68fc6c71fd21b92683c9ab061e28f2677d3bb01124eba66fc64b1411334e26c8c14998359a42a844698df20f1c29f8d2718c5118e234846300f532fe03b9612997708640144cb58df2410a658c0bd19bd1f963f29482995f1fac34c4ca38c6224c2635ca8d063e2bd2631c6392051259e30786170d1d187630e86bb12ce40c2122c637042e198c12283ef294d0fee1fd84010125318614d84a516f1283650689d0964b2c9421c8b6098b719743d89666974311fc62d4b79842e57f43318df0911b0ebc1d5868c886b198421a486390c639140628d4890c703240618d508f630ebc1d586908f5f00041ca838919dd1d1617483328d432bc431e8a888c37186c4868ffc8d0341bca1f45c9808a012c21644c583be00a2149c47f20590a36146829300f512de37786cd22c2416a252c663015a47aa210c6370d410fe6869862d118a21421bac3750a3107ce809870280a7195c79b401595e20c7c5444007802a001c119857d0afe19cc191832716f217240298001006615f42bf8673093e32bc6698c9916f233fc0f98133009a1a0422287b10f5e34721efc2110c0d09b631392f681a30484b1a4007863a001a02ad42124ca22c2003c00700aa148c25b4055800e005419380550a8a034411c888d0a3a1be41368fc481a315148524007802a0c9c02a8007047203441ef83f902823d5c7d1819287f3148c69140d1802a001c11c832700aa127c8538df507f212d4431934701a10fe600a83271bcd03466d98f091e2a101c4bc4007802a0154193800701a20f7e25a818b0c3e38ac7328f151c7a032c9158d3d05c5034600a8323064e001c06883df030e34bcad043df8c3e3c82003c055000e0e9c00a823908020fe41fd851d0782333a003c3df096a0054193818f268e00541938055047232ec25884b507a20c8c24f8cb10842001ca03958e800f001c6ee4421997639740038d8718c205b463143df802a0c9c0cb8015008e04ec483413f8c52511c1f240558ce600541d58da525360c9c09f80550a8a1bd41de842080ab04fc00a8055047219cc1d5832725360f4424f83df02460504252958f1c5638346b48e65018634fa252c673253636941de94070a3a1be4210c1970842333a1efc015075604fc19180e1098904fe09d83ab09e1015602a8673002a0eac6d283270e4101567ab80150276011c471820300aa0c8c6bf4055863a19cc00a83ab1b4a3d3428e401580aa480400a805517422c041d5922b0ce64a5c1ef80010afa15fc18684cb0e8a129468f8c1f027e0e546838c6b007e314c0058001006636840b68770894b19cc58083ab252e184c30d84b5196a1294957843507a237ec60f8c991a5a314a5d0c67300aa51e4352860b0afe36da2dace9704aa09646c440558b6a01540a2946a86d30e2c1b44745802a187e65f852287f7183430f83fa8b6b01543a2946a8343121428d4007800e0682259cd8f1bad001e3b5876d0ea642542599421000e35ca259cd37106234e2256c50f079a24aa02ac055002a0eac278814728260cca02ac055002a0c7429140558242005424f8dcd095a12cc66083f30a76328c01f8d3524561bd43858dd32276350c017812510621d643a9805528260c940c28079070e16d45f0872f1b2637a202acd3117421dac02a80c9034133066e6853b1aaa00b400a8ca3007e127c69a870b2456350c09288310eb2357ca098325030a0e1c1d385b519821cfa6afc49f1946350c41887530ed635548578d309a7f001c8574009906200243ac4cbfa60a14723d8c0430e7201743d387b1197d34b6857929d0ed933c66af816d1bf132fe19c928706d501567588ebb01960e6402a8bc3847e39c2003c76b0eda1d4c84a8007021925b6074937a906b35d479547af896233c23a2c14706651c964a682d888bf198422f47078a221eba33fc6292c150b9617482e483cf079c91c45998c6a166228cc6612c491296022896c889b150479344498d3e) (ReplayFast.packedGroup 6 0x38bc5998b8b125229741f28851109e1ee43ff87890fde0264586841112421af435781db29420b5c0e082e1058d02663638177124e18a41d9843b10ca3f3caf783dd0692175404c84dd24dd22de55f8aa51ede2ada254cb6b03e62cca12ec1dd04ba12a45fd8b67180250d46014707a24a4012254c1dd04ba1c1c15e8b6117ea0d943688af308fa578c2688851109e20343ec87ef090e12a4a6481cb02121c3617082d48e0f0b9c55a81d5286a2bda173c2e7062618a46b28bf889a7213c3e695ec85cf1b442bd862908fa30da12ec1dd05ce09745af865715e249742698bb90bd7251420a44d396be2fcc1b284d284bb0b9c0ee825d156607546fa8af484bb07741738ce704ba17ac38391010b1e216c2e39011082a2ef2383cbb317ee1054282c50511c917ae5c88b4484bb49740ee82e70bd61c341b2852b2202163c42f85c70f86097459385110e0e3c1a386cbf70362239442e87d90a561b3c37782a508fa475407f882f021231349b981928bd72d8c5ac85bb8b8e232227dc2a519f10b9e0ee82e703aa377455782bd22020d9442e87d922d50b9e18982e7057a395436786ef16aa15ec23e95e309a251d2269c52b0362094478542e78626339c6c7425199d60e14794838311e2349c2ba41dda4ba0b9c0ee90eb04a22e545cd8ac516762dcc314864d0626053c1db870310a221243ff903b09f61a6c46288172bd22992128c25116e22ce45c98ac3172e2394165c85b20225532128c25116da2afc59a831303e509463148251156e405455242518c520c4c71795db0c52293480a8a5883bb07745ca8b9b158a2cec36d862906261c04427878910a21ffc3dc8943054a03fc16482cb05c207041288b150822248435e92aa84a31934314843b2c9e219433c8b87068e17aa0eec1dd15862e5c3638b4f2bb6298a0eec1dd157e24b429582bd27e2578c3638a5f109e4a046ec948f0fde16fc1d18021294a1b9449582e1189d07760ee8ac11f9221247988923109e1fbc3c488510ffe1b6c36388db154a192c314852b0362094454a851112421c1c83081df178909463ff87b90c9618a421d964f10ca3f3caf78abb068e16fcaed953b146a070418a82512d2e1a7444341dd8db614ac0d894bb03ba104428889210e0e1af453c873303be0b5c23095030b75077629583130c5238bc6cc884912ee213c3f788510ffe1ee40d894bb1322077421d88651f9e1c34af7834903ee16fc94088b714c2134c36384dc83bb1b6c3258a4316223764a47906303ba1b1ca5280210682083ca8888f4932318a41898e2f2bb62932173c2e724b924461f282bc8f6f2d3c53847ad909240ec42786ed090653b2334c483029e380c20a44d38c520ecc21d8fcf07ba026493742e785ce06c42698b6715f246dc6008c032ab61b2c43f8bc109a2193415286690f321edc41187ad2b760bf4548820f0bea418a3d6c52b02924cfc0c98b2b1eae0ecc315843b07ba058c64946698f9a53a2269c2e709a62bc457a86db056e239407f8ae310ba1f643f7918b23aa5324304810905c250e482b45d7969e2a32269c2e70db6134c880885d10b6404420a85d70f5a1b3c5a7918b0cd229c23d6c52b2202216c3cb885d0f9a1b3c37781b1061e0a943d6847d10591eb63008c9505fa1e460b094e88baf1b3c5a795db1519134e367830f054a576c72142e792220b9c57984cf95ee0c5472242e792220c4c72582e723fa0af4af1918329d10b9e18983e5109e1e243e6864d0c52168415284f517de161423e80ff05925a5ca74806903e2264426784d31f6e0b9c221879117c61eb42eb4e59a722319a5f7c31307ca213c3c484f5054a1f34326862908fa03fc90882c92d2e53a403481f113222fbc26784d30b123edc2218be29c972d847228b649223244418a8e4b1cab48a48804e4b955e2ac4722c6291acb11f407f84d100d124464888d650d9e576c722491186262442724c0ff24b139165a78a5087f315e41fc4e4396ce477c52a4e3fab0e3e5c28c4e318e02212481d814f09f213dc302869f0ecd361e18f8d869c5b37fc27d4e23909240ec27b4e21868e46124b5c63904363dec7ba829b062e25ac123430586320c1435490529c3b1964b39496b8a3e4e5458583ce844325ac11095289c27217442d909b11a93846a6282de929f05749a1894e9c174fac63341b98cc223bc900831d1996495c0dc8cb49c0f120c6ff8810985b053c61685fd1411381614890451bb2078420d82709c070a946ffc6f32c4d10560a784149bf7120ca6b4df58b8e163a6f8c65d0db6176ca2d839f285d37a61b28f689bc3171c6554b9d863e2e7417d4ddd96d2216c3988b5c9bb711f493b4dd38dda11f48e395e29b9b0dc459e4db7811a2cf40ef8377129534fe1088629104d313e6108d3f03c204546274dada63a1c0a159c1730565322661f8c889b5337ac72681611c6d369e23e80ff00d136768728e469b330c4c1f24d8f8c525a626bfcd7f2c71251e4a38fc89b0f48846bfcf4905f534be2598e468a07140c76f41878b5e4f3c4dd40b7811e034c0c38d2f016d35e61d386f9078250f4b2384ff21c225326bbc25904c23a32274c3a109d135968808fe32bc5357e37c860f0c2e0f04a6a4d5986ca31126a8c4d9166d34666108724837306e49394ccb8536377a63bc3a3279a2f92631c001068e31da61dc4d92cb9)) (q (ReplayFast.packedGroup 6 0x1bb41738bf50e0a2e52173c1b105160c4c314860107ca0b9c428884f171e1ffc3f7953114ee537a300c28b05ce2e62145c6ed01e60a2c17e862505790a2e18980f31ee21802079c533036252ec05a866f01e60a2c6d88bab00a1180618986291c5e29843678600843f497404c821f06261bb429981b1091647f45ca82bd08fa134412e85ef00d1087e36d81770cce15fc18981b1043e0bf41f28629109e38bc3c48a610d8e0b2443f82e114b20ccc19786f9078e333a173c6ed05ce2fd4382c2cb057918969f882cb14fd18063148a8108fa15ec61b45eb862624445df85b990920a940a789772b75123e5a78a6c81e714cc0d894bb295e37b403580f311f9122e36d81770626578c42489770916299415295bb0292053c2028b728917578c4248977109e1f3431486db02ee0c4c152848b0ece56ec3008a8f0d96374a245c149029e1014af68bbe880b064c08a925509161012230c6cb054a1eb48e6421f8db605dc29981b129760c4c996821f057a4fc423e84d101fe118453682c7149111863188068843f4cb436786db02ee0c4c314864b07ca38bc42787cd043e57b4537421f878e0c4c31486db29760a941a4837712f610140a4821e880b199c36d94bb24aa065435e848d016602bc2dc80288693199c59e842b0b7e10dc5f141d9815e02cc36d837706e225ec6e481d900f50bf69f88a5e843f0c4c6e986010ecd05de652821e81330264993809924ba05dc0dfd57d0522198c20282eb00ca31820bbd25d013206fc875817705fa2be45688ac309061b3c51e8ab30bd60d240ea8365091e1fa43e1880d08c1123e8028ab2869319741a4848f15410d26885834915c60a6c46f43498fce1b6c2ee865d11f6302c1518f83069117ae24186cf2b4d0bf60bb925d013206fc17e8b9b16ce2f0418785a518050bf617e814f0bd62ce45318b97076e0c7c3cf86c70fc917ae91786cf0bd629541878f6c85fb2dc436787b682ef497404c81bf02ee0bf45698ab5062a1c1a17ec2fd0c4a477456046259466378c5e68ab088c3121c1fcc26123c50bf65538acf062a0bca0bbc31308c20bf40a7817714ca2cec5cc83b707f22e1c34e87050c4a2c5234ec69b0d2a1a74716462588ca4bc45c7856d8d9221fa0bbc1770ad9169636586688adb120c0a7831316ca1b2c2b687010be6380c99d456d8906053c71142fd88c206fc8758bbf16e62d1c539865b04220c4c3818851109e21243ec89770ada2eb417e85a5162e11949788bb506ca45aa2d2c6310766204ca8c8d152c522ed217ec1b114e6084415282fd0292064c0ca8f571cb115b640685792d12221c5da8b170cba123e23294a888c30c4c23081f3091e293429cc211063e14e2247c3130d9e378c7b68a5288c306fc230848f09db29645b784a98d8e2d3a247c313091e0bcc537448f8d9e0c4c31e446196862cb452786cb169d09463678afd1eda29020dfc461037d071e1a587410fa2474a0dfc1bf04a22be43798b9b0a56300c0e3825b85962fea128c1bf04b62acc56181b10a56071c0ea8251201d096e12d8a63063e0c3c15288330f321e2490e829b25d1096e0d8852b038e094412d84a9061e123a254c31f2c6e3c2a247d6391c9e3b9c42e83652c6e1f345fb87910425096e29581c70dde2d8c1658b58837f11840df424f84ee44020dfc1bf0a5606c4a5d911b038e0754128857b062a093c5628aa5146a2a54519863122524094428880d110e096c41e829b0b7e3f9c3a2869105d6245a127c57b091e28fc55a8aa30caa0d94318870110a220344438487049e096c14d8ea6891f123c3188a330af612a41b282f31dce28ec3808851101a221c12d8486895318c46b28ab0891f403c54944438cc6110a0dfc1bf08c3198c295844383620a44abe94bb080b06c43a282eb0693245ca5442f3a4522f620dfc1bf05e629945308a4d0cae0c4c29581b12236290c318948085e714ac0d8911b27e22cec58a87050af6071c5c741dd8d8e48820dfc1bf062614ac0d8911b05e62a3c0ee8a4a85e714ac0d8911b06261bb41a48657038e0944202863107665204540847d0af60d943808ee710a2213c40b82f3239d10168078a4686930c4c52981dd1481084e18f8d7e837f14ac0d8911b042606fc0e38349062618c423e87050e0215ec34e884f10922fe43e6897709a256ecaa48c9486931bb45948b21059715ec12ec2a51c91071e0d881c700de0454ad041c78cba1b6c2de85dd038d084e29581b122360c4c9f88b65160e07763188d64838f530c48b8574837f196c42b41778626449420a4099a4ba44bc0ee825d01322e545cd8ac5127a250459d8b8f19ce0c4c5cc857b0dda18a42e386c907ca32ac428884f101a1ffc3f7953d0b4a19e4a9886e303d20d842218405026e1cec40b877d0422084c0e6409984ba077492e809916722e340bb8ac320b60b2c5b84177a1ce2e3449d8b93167205dc312862b0c4e2c4c5c284111242071c35386bd043240740df417795862e5c49d8177058f248400f84110d721abc353852b267e14440d88a790e6611842b78d7909d905de2e3857b0cae1bbc58983b3087657bc4118821103e1fbc3da88151e621b8c4329023091e0bcc8fa409984ba077492e8099116e0c4c254817716da07cc59a409981322afc2b681d4813302645c493392bc5026604c8177862641a204cc3130c52) (ReplayFast.packedGroup 6 0x440442e87d90fde47548b594c902120d9417081d50db64c420d5caa70a2614ac23391372c5645a41ad815715262aac0c3c105150d02d604c801524ba02d455a8af7158a11f40d58ad321e61f9c3e687ef23a60d1c26886cb1f264c3c2df913b15c902d604c80b5030e2a9456085052009061e1e2864b1ff6216c80890050c963fec42d901110ba1fbc3ec87cd09062ac426894c922d63e4c40891d305fe41f41c783390b8e052c22440b58132497400a8673016a061c28b81ab159e13449189169159102d692e8015013219cc11380b5030f061c55b40b58c96440442f885d1002084c3ec87ef05660ecc0d58acf2a1202d456442b391a22a5c54f852b286a53248ea896103aa0b8408486db03be34da113c673030e2a9a109c7b90a262a5c1d9843b016a232c5644099a4ba44bc00a809924b907662689259189648ac680409998d202620e3c57b096d02d621d8c3c8133026416380b5044e071c109900508fe053c18782a51bfe1b1c0ec4213836229bc5368a590d8e084c28b913908ca1a8c35485771f06533a109c2a5061e11f426886f3148a097456f90ef0af60704534859914d5071e52982b3149d02d616380990426216410882cb0cb60c3c0e3814f130e02d20e3d61b0de62eec5b98b17177e13440e38bad061e097456f857b038216645da42cb96762d1c2548b6484272164163830f23ca0c7c10882cb0426053c6e18b6e84270c7c108898304262dba165cb432a3e2c12163c52b0a2606c40c382372b921a8c3548f828133216404c42b38d8e21fa0ecca610d9e0a947034099835602640ec822794ca2a3c2548a7283b322d410f81d9076a54043f487eb0f722184113843b1196239461e8a7c844f2da452641d994de293ca7983b308762f646218a68813322d404c830f04221bcc05a862b044e2d1c5b98bbf038e3f645d640b5965202d458a4099861e0c7c10888b5013218acadf81d884a3053c1da869d2911026604c814f173a0c7c10888c713062cda04cc0991611089e0a78aa8843f29145c88a4283b3496c0ec862b0c0e089c59641d981322bea0d5c673030f14ac28981b10ae258b450740b58d962c1c3348b1681330944880885b20221e5c20a858d1489005604c8959043e0054561809924ba2be43678187016a5344550817703aa19440d58af1293207620d5c17703aa1944a688aa115861b3c0d581d9a0122b420d5c17703aa2b0c45d835f15ea171c7c991631055061e10f801524ba026457c818708a606ac5788661295106ae56181ab03aa16ec57a41ab91f614cc33381d8830f061c57c8a3d035607545508ac30d9e2bc43158af509a2171c8b28f93108220e43ff8f310e0906ae33381ab08662bc20d5cac3154218ac0d8853315ea03fc26894e916921f3c3128520802b02644ac8014834b39346ab81631c6d03cea3482b300d9005604c801524ba05dc07940519ad23b7c0b98e0c802b026492e805108a6087c168925d0362497404c8533002a2c642124015a4ba0264028845908ba14cca5d8d230666116c19781ab2082114c10f8565034a0054548844307a5005600a831f18d6298c54184d12521069622c845d0a6652ec691833308b60cbc0d590410472394c6ad8eed1d863bd409a80c3034a4144a3241ab878e1be42bf8667199d014692e81b124ba02640c3925d0132087c29985751a1601442b9852108ae0b2c89a82c708020e9c0d5947c858f49740288099043e14cc2b9852108ae15d468983f3058e0b9c5cd8c03178212a6365887e858f12a411f953b058e3bd2254c331245635741638e511d9a05bc6f742cb9a160e8416542e7863e0b9a0d5d4b503561a140f144578a661724333853305a20766a6e913508ae0762028d25d0362026492e8533043e01442ba43d38de6084418f8b9b18062fec5958c01095215ec32a862b108220ec3ff88170f9619e41e991d289533e4c5cd444398062fec2e38c00858f2ba45f4425b8c0210aa028c53300a2110c29985c9058e096a165c9bb279e52d212dc53300a2096c0ca922b1c15096e69086f324d24d1c7f5825b063e31ac53182cb1505096e3798b9b04b6300a028c3c70b92199c36d94c300a210ac08a814701660ddc69c8370888714cc2b395c708ce05f44dd842c86e3252c47a41d986e2348c0ec42e794c629c48718b9085a30b445488a6314e2053c0c38a090c962a22168c2d105ce12a41a2c14f17362cac36584831bf6556c70142e797822dc43678b4e85a32e5c6018a8d177a31ac0a788c6843f02644ac821e835704540d581928517176c6e6421f8132087c92e818788b614cc0d885750886342c145851929e20e840c394b48517116c29981b10aea342cad585c90cc214846fb877707420b44a5a8345279e0e0210fc21f05162bcc2678ac48517087c92e828b05ce23cc55f82bd058e2a7426991288517087c14543c58d8e1b3c560428b8c520f140ea828b1f8d1c16a6f82551fdd0f1618a83c48c4b1ffc20243c5a4ba026429981b1297618a41f28851109e1ffc3e684050c4a2adc23f80ff230a01a41a384cb068a08dc2ba84530a410d1636d82eb12f629e46d881d9078a0d12312d32d2bda2b3a202c6670db652ec1e384051b6e16fcaf7843708560144300c37103b202bc69141778db605da173c2bd157e378c566428b8d9a21247989046843f026492e821f0516))) (q (q (ReplayFast.packedGroup 6 0xa9c379830f054a335c15486cb12090aa65df840f26cd0a9e2a6969115a62bdc37886cb01fe489cb1d82930f92415426e8b030bfe0ee43ea85d3120a096e154844884a3401c03482132ab656241e9835b04a2300415e8bbb08c22bca128d55b0a9a094412d84d509ce56ba12dc5eb1805094657b84d504a101a610f853f1ef658ac109854d2d22139c6868069172a119c57940698426153429f84e72d223434688806917362e645628bed01fe2e3c7049385091501a6aad806904ba0942034cc0323d218a423e806884a32be43148da6843f084c15a825b054e562410f825106930af436383e084a30d24325830f04a21b1c5a78a4314b210cc7b5425196de2c44530862b04a10d261e28ab7152a10cc823421f843e0d24367830f054a2d3c6168a6c86932b3454e8e1d1471087e5b4885d0fde1f6432586cf058e135482a8acb0b7e171c1a48b4f043d0d2654b81d5249a0d7c59e42c78d9e0b1c5a78b9114dd0b1e5679673153d0a9e2a682a70c860c6c28d944320e50a9e2a6851f062e3dd407981a916163e8c028425b856a084c2a683c70a7e0b1c1538de506920f1c6f2854d058e0f7c363825b07c32afc5a78a5e84b70c74363854d09ce0f1c6f292010c861be412d830f169e290c45c8d2d088a18ac76a88a507c2297212dd2010c861534163853f078e1be454a88db088a18ac452825b03a90f7e1e38de52402190c2a682c70df20af45608b11126a29841878445169e0c7c18e86cd17160f8476543498a9a139c18e834909aa341476d830f09aa1b3c37783df147211f432c91ab1fb50f7e26a86cf0dde2da48d9885c8693100415e42a78426153416382b52bf605240ab815b2b120f7c21886c7054e2afc6aa8d8714bd0a9e1538b131486309454a42a78c9611141a4830f173a298c0bd8be314ba16fc15343498c96236c561831502f60d245f14431857a2b045cb8c2514c10f7e22e82128613175c57a42c786120574afd42b584260b1c1ef82b52b1210c45b98b95162a2b14532830f054a053c1da862b0422193c34e9388886310c418784b7162e2ca4241814f0d96380c27b44b788620c3c18e854d08ca1354273851b1db11196152830f177e25cc547443195a62bcc551824915ed0ad61ef86430dea0b1c24082130a9a139cb48831d056a2e644a18b95162a2b14222862b061e229476a83e1171d096e33383e104b610c215ac3c71bca0ad41878cd708ce1194379825d1651119e379825d057911962a684451daa2a6c083943087c314fc1e386670c46087410c83e106e10ad637a848115e62a8c51f8af70c9e111431586cb1b7a22949138ae503aa1f3c3e886c1187a210c2ff86030dce241436d82e11d7a0ad2221cd0d04b90f7e16382130a9a556cac484430a3e34541a2846516e62e5458a8ac514ca18a432783de88cb0d142a6851f08ca0d6a1a2caf918060d145e044658a9a473442484650bd613542308f1b17762c5c6a28c0488cb3cc481d8b4d1545110eaad82130a9a57ec0a4815702b6110c5cd8b95158a34fc5324443aab6119457c899518022cac54882a5088a18ac32795bb0f361ffc33c85bf011a110a232d1cd109e21243f7897708ca0a94add8a8f119a2a2c26a905517da16fc0468a8488cb23fc5798aa315ee111482a817b069316fc04681d4858f086c8198f7b0426153428f8317058e3b7a173c6450a7e1be41de8a6312762b0c5a790e705963e9c1738d2485a314fc1de81d506920ddc168445d88ba119418a8d0688cb1b3c61984010d41117636786591639116624191930f92489a22bc6cf082a59cc5c88aa08867217c42d898d10c110ae36791cd10924cb47988a6d267a2b3220ac7b715a1103e57f87e68613086c0ae930306361af4184440196362da21e9cac517362dcc5328b95042218a4152814f0ecd0eee6ff936486b7556c51f8a9114e62a2c1f2814f090609ec152889086170114025843485cf02cc04a42d18c8a14fc1e386f90cce3e9c2de821d04320dc2165c64502b6055c29f83c70df2199c7d3821912c2252c27f837718920fac21542c784364c2200ad4d300290ace3258a5e8557009c1c042a782ee22e4046c6db167a02341bb84c485330c5c15542278ca60d943e1880d081e1cdc24340f3862e3dd4198832f02b23e8414c80a501e5084e803801483b314ac4a741aba942076c1198bdf04e105e607f81d8802b026400a817924b9061e7d0832e82f305e429981b1228e480c18e86a3030e06c429981ab02d604140838bc9004a25ea0d5d3eb0329061e9b9926901e505e66909158816b563c9a38db8813349748978099002a497405a8ab5158a05e456990050fce1f34af68af682f3144c29584672c5644dc8b4835b1546055c0c38ae4816b02d404c801524ba06ac0bc8aa5210a2b020bcd25d002a026405a81ab15c21bbc55788d711a62ac426882130a2e3fdc8b4830d113a03fc04b829329d207641dd83b90f921f4c15382a90e5a1f543b4875523aa05e4093810a842718d423f8a9322ea442c55587e70d8258720d5c1ab156e144c29584672c5644dc8b4835b152a055c0c38aba835706ac1e2847d0426089c28b962d1fee45a4567889d15921344a1381d50cba0c2a113c47d08aa2b3c54b84d1220221743e687ef092a1b8c1a3834b0b7e44ec564421391e62b3415e85130a56119c4b0801f129a) (ReplayFast.packedGroup 6 0xc3cabf881b0b7e17d4b054179a00e084c0bc82932d16084c81a82fd17e50a4e1098279888209e213fc4d522cd09e626682ca82f315348cd854121da2b445de82a50a3a05e212dc25b264e2fcc24882bc84b70edc326844118be10241b28bf6846303cc03482b504624c9c5af423184262d8c26a86cb04622d14378854d1a8e147491380ff056658ec7c98d010f920a4c92c838f160613743ea83b904b508c62a0844d23362acc5ac8b630de60a942bd86c9120908869938aae843f5a94a6040fd8b7e0d7cabf81d481e701a4109821f01fa2ce45cd8b970d8e2f6442e88610fde1cd4079822115862d3c53182310c6e30ec2a886e3086e16fc8bd422184262ce40798b9b172e2f64430873510b6404442e87ef0f9a1b1c1188221200a2dc2110cb9702ba30ec2a886e301fe10dc2df849d2aaa13ac1a3822104fd08c65cb8b9b16722e4c61d8c1281e72e6c5cb8bd910be20343e186c70cae2c4c5bd90e90336029c0798ac3169e298c14395db210209c45c694fd172503f6034821f239a21247988977200e03f4118827917b2416c5c595db058d09e610991cd109225dc81d8aa5166e0a948008c230d8e2cb452682790c6e2cdc8e6884f0fde1e243e683151aa21b8c07f96970b7e12740e083470b12166c5984279966e2cd46a88bed2bba2cca118d1cd10923cc41898bd920b609e4aed8b8a81fb084c56282a501fa08c431b8b99239a213c3f787890f9a0c542a6969101fe5a5c24b849d03821a5c1a386e30b7e16242cd8b8684632cec2a68b950882139cb488f1101fe01dc0838e0881fb084c8e6884920762cec562954d16e61be41528943090221443dc8b1508720ecc31883dd012e08c431c82d114ca4204a48956b081602c41e581c1036e252c0148b23091a03f408d927485a30a948e688530e6a21244bb83150a9a56ec0b196910ab108c658a854d2cc62e52110c2390c31087e0348213043e0ad411083090d9e084c5598b63054a0c3c72182a50d9e1bbc11885bf25022d6414cc57b120908c682a88391e62416caed8b58844301a4109821f056a0c2410986cf16c6247448d84d508022d7c14c83d104422d142419193046108863678221245e2c7210fc2b500d20b44601821316ce1b2c10f82b306be0d945fd86db0b7e50ba168c06904260ad41688b66868b0c7c3409600862747344248977154a308c52695db239a21249838b3286170b9c569429984360c5c14c84eb161623a2184cb1b22010bf6368836505650b9e207900485a330042208d350597330491342b59866084a159d2270fae3cba0a5c30f029501a64ac8068854f3cc4472427b8d8e4c32128c63509aa524c82285bf086e2f6c82a42318fe220e43e3421f856641520a5c483054a053c1dd406980d218e4330814b0dea480414d88ef063a20943608ccb0e2a495c0458207006d052e11880690cc2084c14d958902962f9c21085bf043e09ec12882b505961b1c1538b4f029e3cf453142cb95822e5c29c8a6084a318e436782cb20aa20ec41c90111e621c642fd8251100e1052165c6cf06124cb45678b4f14dd09ee13d82e7239a213c42487ef12ee0b1c36390bc858f2b046118a6084f71b3c13d84d50dc60ace41d87cb244d09ee3678c330611087e30e8fa88297562414d86610426153410f814b04f60ad413c86c7054e0c3c5a7814f14c6302452142a7946a2b0c32c84c684f718e436786ef04f6094420a8457090619644c582a5147909ee3678309058e19649968a6e82973dd418b8cef0295087e109854d078e14fcafd830b121a087a13ccac1172e2c446518a6084a3135436791cd232e213c2a887ef086e559c82a423180d2084c2a682310536436c97e81b90a3508c624080690426153414d95890296556c12884210b7e08c413c8b9b158a29945b985b9239909e6aad8279054a09ec36584d50dc620ec39887030eca2f0213dcbbf1806120c0a7870304f6224213ccaf715f21b2c26a8dac84632f9c240854d0a7e32d42739691043a22541658e3f04623b6a128c2130a9a12040a5955b2b1209445cd8b15158a299431882a504221d9c0a4814f2bf62dca128c2130a9a12040a595890536094410983450cc2473442788530fde1cd413c84d520aa16fcaf2945a84f32ca42328af684a312042a683c70a7e0c2c10fc52308d1052e33086fb04363ea44b5831711d209e4513406980d2087c1de821304a2052c6f282a7200e0b4432c82b285a30ad41688697078a1b1cb2d897c85a31c6442e885b0f9a404416884d908fe479caa492b285a32b045a78a60856b13b455b42a7877a379480384010d9e11642478acc82970944034821f07a2084c20190072b12052c1a484310d8e4c345618b4f14c5052e367814b1aaa10ac350414b96d2218439a885b0e6221743f787d90c961b3c5ae84150612120c66f8b9122de493426a958105fe587c253814b11ee0ee41c585530dce04a44c7844884a3087c29f962b0a7e087c03482131ef60944ac482e7054e0bf455f42a7ab12153429f84e70c963f2431488510ffe0a9c1898e2f14c234b45f680ff14ba38249c28404854f2b044ad831503aa1b6c168425188ba34743378f9e80d3087c1de82130a9a100c034900704a237941538b73158a29940a7830f054a56ecb4887992c362f42153c31d054e0af45dd84a915e50a9e2a6969109ce)) (q (ReplayFast.packedGroup 6 0x9e60148909249d0976260804b121504f6090813c84b71a8c35384c2800700fc3b5876f0ea6000c39e4251873231ea08ed4bb02421b7408e424598ee16bc214411dad1e047210fc6dd043d04f636e8fe5043e1af409e411d8d0a242c08e815e8443247c1df421f824248d47f241d98d9204fa0e0c1b71b7505d62a78472822701ac1bf839f0b5a0fec44b8c62820f041c082922b0225052e1cf8476827b132407fd1c5084502a611683f4813304f48a4408b8e7e01be3ac88e080d31b445a84015815200540379327029602640349007158101a60a580990a9a2e64054814b054a0c3c0348b370cae01bc31a86f5068a29843318291208a03fc18e920125fa47b4045824481ff01bc0548635208a42cc1d68069197e318204cc06903b202a403780ff0462026207fc15d060902660a580690152153427380991aa22a94187831d1db902660a580a900de1534273831d240609447c78099086e03fcb4881c11db903fe5ec88610e6a444204cd25705361a444809273040e007c2f3807780e60292037c0a900d201bca69809880df02a4037814b00d201dc5b78b37126624bc15e8bdd01fe135c80284db0fce1fb43c48769043e3f4c560830f054a053c164969702ea42b210fc14b00d22cdc2208b6f076e193480287e90f86103405380ff0a9a152c6d881071c1d01de054806f029601a410f8fd320ea096c03b822084b72cb4552856d166501de2a684e704b601dc08396751839096e220854d09ce59d47884221a41a2f745b6421f80de01a40ecc54d0a96139cb3a8f1c8383401c1878ac480df07640e0814b015203fc0348b37057a11042a684e700de145410f8e0c80df15342378f111e2a3c5c70084fd270a04140838e391cc200740378163014a25e20ecc06924ba076404c41c18a9a139c0a580a900d2070459a8d5104423c4422282b515f508862a6807708de041c28a82b883831534273814b0152088415a81c08443153427380a900d20ad42a684e708de136478841c188822c3a0a5c0a90426052c03481c104ba4c9c83a8fd3057a11046a3827904b61bcc15282e717621b4411042798a9a1504b15846f099a3c3a12ec1c120ea084c0a5825d264e1b2c26a827917ba0acc1b28bae84bb13542a6854111d907060a5821300d20704149825d057a067c80382a9061509762a6854b09ce13543658d090506401c18582a504b90a4e10981c102960a4c13c82bc852702a4109854d09ce07040a5806905260a6415ac515043e0ae214cc4d50a9a11bc788844116490a4e109814b05072c6c5ec41c1a00e084c0a5854d00d207042a584e72226492c12d82a505521b3c12ec4cd1a0a241212dc2e7159d088614c8bb0838302a411081c104a319742bf86350dea0c7414d94a91f1e495c36f808b006d088605482130a9a139c0a5822103aa08c491387cf0f8609445fc8b1f0cae1b3c5a783b30b522a02128c4cd061e1bcc12e831d19ad088610982fd0295070611880a8833f1104618414b8152067c83a8fd3042601a412881c10d96052c0ea92270fa2210c581822084a341d47e981c12506150459f8aa70af61bcc12e41c1956224945ab419f80d2084c2a6819f09e6152c835419f833e084c2a6806909ce13340e0854b16862a9c6848d0504b9070605481c10463145497e421fa6e604142468f5a838301a410984cd0a9a139c0e08b07160a08c454941c180d202a410984cd0a9a139c10f92270f921f4c798878d04b61b2c0e086ef04a2343438c825d14650706365847d156a1bcc152830f04ba43bcb4b857b16a607042cc8b5a84b7489c3e9878d0f923cc407f8b6515621bbc367933d054a0b24529890505c20a449648c46843f1534273846f043e2d8426682bd155e08c63778442843f15342738445099a3c420cfc0a9063212f4109854d09ce01a40cf854b099a15220cfcf3b015106762e38fc91fe619fa0bcc44118bd03ce82a9321107617ccb1040a980d203cc0bc8231042602a40ce8b71043e2e340cf93271725067e5cb86c90ca60edc49b84410b8e0f0c1b0900715860c3c3b287bf0fe62024410840d0aa21554a9e85ed09be067c141421f842606745b88b970da642dc7c08b92833b2e5c2a0844d206a466c5618b93171a0c3c2bd85c70d9244cc5318c3b054a1bcc37184fb107611ec3cb821e827f2bac80240a981e601a40bc823104260a4c054932704b502a61db83150dda19343148b5d088231648be92d5109621444248be3027e1a6c34f819f033a1f0c3ff903b03ee205c2068daf1eca02140548ba50e9a1b84497928485270a4c15a932716d90ad618a86ed0a82113481a919b157e0af48e68b89054a213c42491f512ee11ec89994c12d4a297a149c54d05262dbcb3a917c85270c54326844117c616fc5ae884912ee18a43398541089a466c14985c72b162b045c182a50e5244cc53095bb02925304353847b1c42165a149c44d0a822d744248977109e1f3418a8b8b03aa0a948998a5d2b760524a60847b15cd096e8e68849207636bcaa681491eea2afa118c213167208c4596825b264e2cd212dc629062a38c48038aa484632cdc2a0903523362cd45998d5117d905e60798231056a084c8038179200a1fa43f387c30fb2096c36990b705262bc48e085a505790a4e802903b0fe21fb483787e90ffe1f0c1db864d088256042048af506be) (q (ReplayFast.packedGroup 6 0x1340208969193632f2026c57f0afa184c305868f0bc22c040268001006601743d1845119fd0aa62a685330a6215fc2be85e10b02084c1c29355181a27ca0f6c5750a5614820f3c7af03da0aa40f38c8083db0d6c0fc81ed19650d6e66881eb19790d262ad8d1c86330c64acb8cb6866f00041a386ad0d721acc2be86a5040a2f82026c04d191e03346424319808600f4614431580020e441c98cf286174e9c9d6430780020d1c9b44305a4025692180c54d042505a66448c3f18da05a461c42fd81b60fbc51341c18c26182c0e042858c26182c142868a85cf0194031859085b73264629816d0472307a0f3cc830016000401993790e761df4a8581e685530aa4643812918ad0aa6093813318b90a16999868e85073d5c0c7422187d6148a0e0c4b5038107be3098fd105364db46ef41c1911a32320d2ce1105b1068616a934d03c506665068e3a82e3007c00b801d043a254205bcda9016e0c146e74165a9521a4432e93dc82b30e94238411787de11ba077c3ef21f9016e348805b0d1d034e34786910cba179a05ac4e7079d02660b281a481131b7416d40158a361c4a009cce100ea3702002c00500260264192808926a20142002c013035a06c404c83250286001400a80b502421b7407f95e1222e068205ac0130362026400a822103dd02be18381590051022600980d70132001400a832503620ca409086dd200e578435e848509121c24815950703820664043890880b31b1c97086e68027005404c8005002601640448a9880b3005404c80050026022402c80b5015e15cc0a382e90b2502be05a8045002a004c04c80050112016427180d30242348c0c9968f015e0a0c07785211f8a0a143398015000a0264009808900b202d402280d30242064cb4784e31a4602bc14180ef0a423f141428565015a0ba49a886dd067e153463a85d11a5e3fac6c5811702e10a16a3f82451039045e1c88639294e0bf462d85ab004e0cdc2c294c5022e295c50883d7007e04943468d4c822f0e443d2845081df401c36e812125fe191403580ef022e1dea141c01501320014009808901a6016427181210dba15949a8854d193a174424f8d2f1ada362c0fb8399050a1e043c287570f4611441e8833f02e2295c4188a1081a7004c00a8099000a022402c80b5008a138c0678d22816b00540028de68113051c10481210dba401c0c981972d1e034c2118fc52a5e132202cc0150242004c14180b50506016402280990026051c0028015019e4fac0438bff01122edc18090730d0a242436e8c7c8507004c04c801504430a4c28e4089800a064a02cc005032d004e00a80050026016404781bc8027004c0028015044202240dec1210dba401cae881bc84430014817801483df574428e4059802a001402c41bd8d0a0972071c2e71e21016680382a92ba20472009c31518cd0016002818b02fe0054298853b01321b7480382e905d61a1402c80e30c86480c18e88e70d4e1aa440783312882004c8158907298a0dcc8b984be81c7026400a8531000a3e840bf80590a761474ac74059802a14ec00290070d0a026417582e9031605fc7d085310a8e541c00c80e303de06f437a864324024bf418e88e728b2146c1f483f30662254c67d890705060e1c0c5818902fe02647d08015093e08847268d9b1c3e3b4476b8ed318a2368402c4221831606240bf80991f42005424f8221195a36840b78df91b7e35c46fe8e0100b30ce402c8c1a844339041628dce837b005404c80050a7605fc7d08531037a08e428e850283df006417486dd21023cb432e92192952036c69141bd800a05fc198823f002a14ec0c58189013214c4170849f0a3a564c75b8db31de238ac742883104b202fc0f787830eb503be35e8909037a40aa002c0ef013200542988329064a0ba49a88005061605ae7c78036812b07040f14005802a0264077853106520c940d69351115e0ba40c2853b02ce0c2c28d92031f1e02541f986a70d52203c8158fb5000a36ec7d68221005103be00a81210a8a063c18a80ef063a05ac19840ef8a6203ba18ad351013105ae143939102d50c4e69d8ca682e333c472b416582ca4a94719416582ca05c46a042fd8d221a3c1d1865d06fd04f636e872481df187c69e406da8b201b205bcd7d02d238ca04cc0b70362026407780152976087c27184e5120d01b617e806c816f02dc0d681a9013204f400a4283850e0a0c48340ff84b603fc6f9430b8c3e059a05bc015024200540778099205e52ecb4781970dba3f9415682af04f202da17ecdab1a9605cc6e7409981320c7417e430983d60b4217ec099002a14c47f2832f0d5205fc17e430582ca371a04cc0150a6214ec07781210dba4d647f286ab0d52026419382390a3a3af4ac74099802a04847f286a90d564d6436e85310a760cbc0bf80990a3a059a077cf6701dd0bf688b870f1ea2146c3078ffc81df0ccc0d8801501de06b40d4813c85cf19dc78f41679c1a38f40b48ede81df0ccc196817f002a03bc0d8861f12aa059a168c12918350b261648eb081df005419981a901dd0b2e2da8ea91d2209846c842c99d5a364475587511c6903be0778102858f184486040a981b202a4a6a41bd837a55d215cc5af28310ad67fe861b1abd0ace36e83d4855304840c742998dba401c04942538252094a149d38d1f890a0e1b783730ce1) (ReplayFast.packedGroup 6 0x30544cd82b10372269a158c039052e26b414889a0852f565499380391342267c4d38bd5133a13344ac899b08821f8a01cd2e7052e267401c899f25fe266431882e7134a14c40d88bd5135a26a415881211bce57447e2968f00ce132c5f6931f134e16fc9b54039852e26744cb82a500710b9e14b899d0a6221a40d881211f8a064cb4783791296077c3bd42b18d8e26a214bc297225e26b214bd2e7132e1b3c14b89a70c52192c188932a852f4cbc4cf933103624b9c4cb911b1352266414b856113350a5e31886cf0de60ecc32b8bd91de6346c99582ef10bd00e65ea89ad036214c497389970242064c23f89a9062205243638e0309f200e4a86424f85fe27e43658a2e843b087465d421389c61394150411d8ab601da050d3ff0d2101de897805d8142145c03b805d0142144c0028a071402401c50186c7136a1bbc08e89eb08fa13447768d0d063e1c4427d83130b7e07b694089fe80bb44bc00280a10a2e144c803805d023a084c0f6824f052e274c84289c4852f0bfc31a8f910fd6218499e871102e355f40b89044849f26cc57089b0842707b44eb8a2f023a27a44fc86cb22ea134450e90d5188a1b041a38365132628920f6c45b2161017680380050142145c28981ed023a0bfc23f821313a226bc4e989c709a2337c02e82f51dd9084e08e8213057a27cc8ba8fd9142d084e08e82ff0c96402208ec531023907b600280a1145e145c51589d703da3f6450e41ed8b9e463a0b8c46d08d6348a03bc63524060a6c18e86c1066a495c01a829711ce007c9cd807702c901b603680b6822b0a1c54c4107811e514a050c1ed0142157494140a183da15740508107000a281451695d1224627da083c1ed020e116c235846d0aba0452097c9f513a6093c4f241159a464cd47f395a1022a0a82083c0a103da157421b854d025e05c41f58511000a2804440887d140e280c314864b1f921b1c428884f0ffe1fbc33e95ef03ee171c2e989ff0db2041cb2084dd05a505c609795d10a4104be05081ed0a9a04bc2888453042628044f58a07128e276a097c12f06020d540f685211f8e0bfc428884f10921ffc798817113e60af4158847d09a226f46868c3682e30bfc21b864b2bde3fbc33e85bf04fa0ac40b889c713ea26cc0bd831f062905c619982e10fde44043a282eb175653244f2412f86020d542a68fc710a2213c3dc87ff0f9a1fbc45189d7114e27e451582e7145e1344a6485d50ba653a4731812f088e427a050c00503da15741b583d107de399c78e8d6b026a0282000c00102e10bf600082fc8533000414c40a9800202a21fac0012a510fa60008cb487c70004a6a40938002024a114c00104510f86000891887bf000421f43dd8002289a1ebc00112c90f56000951a87a70004ad443cf80024aa21e5c0011f390f16000949087870004a2643bf8002150a133c00104cd03e600080f88777000494643b980020fd207ac00101e90e1631495ee86d713cc29041ed83da14440028385140a0dac2888a070dda15d4299853113b627ac367847d14062f64268885d073334348d5438586d600140f69007070a27042ba8a31145a1b1c23f83b9259626ac18f95a707310e16803800503da15d423f83bb23520e149658531060e0bfc29995a713c90eee2988a2f08fe27e436584d1070a14cc4f48c4506ca575c51243b9945a28c451488e510b6404480283998a66279a1c2c3850dfe14c417f4385945614cc314932513ca46a44f4436f8b7e412a1b5c5350ae9097608f825c823b0474a89436186720daa1adc3b310ca10ec3d987bd08190d5e38c905b0d9e27c21aac6290c6227421a4c021004e0f2c47a4345862226ca057cf4b015d0cde364864916e90c6621d9538862b27c4940899c862715ec2e384fa86170de448a4307937e0c7c4d443059fe653d217fc6c72c2d0b9e5178a3113f226dc4eb42db8c96195c4f1413d984204f216bc311104d0aa632c8344853f1534b48429189b22b2a142c1e90f2508ce1708312845f058c933420b851212920f7c0c9045d079e1f18354838300cc2e6416998ea2ea204ec03d0139048e56d896e80bb017417f40eb817a31ca02ec5f91315015e6e588aa8003345c9008005000215f42bf88a1113222244478057234a1b242e184cb2639015eae982e70096011c2be857f10f62264444888f0b863032005c4fd1701000668e81c101d60004005925329390136070805680170134182400181d60c9c075804d000a05a4005832303824e7c1198001068e15f468794e11431015e1d58912801705a40e080570f5e03ac18c8233000a0004019805d06460a7c14891ef19b607bc47181230276002c3b881e683df00042bf8d0f1442314c2498cb883830014154816981d61ab435d857d0afe17840b4832923de0b5a0b4c0eb0e56082c026935f24b903ae0b480eb0afe15f42f08285273903ae0758169800a184c305868b270d03ae18383af0b220804026857f0afa17840e093dd24bd0136026855d1a39017616d9386809b0d2490081b100ba01347ab935926a2013602680eb2b3605a40f782a98c26182c1ab41ef8afa15fc0f785e081d7013419886bb0b061ab42bf828703490136026805d98c607b2026c04d26a24e72026c1ed04720f441858575062a153400083470c2615f4305857f0d1e178458082bd1a1e0cdc15482cf01d6))))) (q (q (q (ReplayFast.packedGroup 6 0xb406184331d620e2c3b8443380f201c403a81e5084e3ab40e0842b1c6a07346a990e50866364408494511d7110ce061802d026610e42198eb088730e2c04e443380860424238840324861d3439e88cf07123ad4acc8eaa856b0b8c70c41cd9d6e10cc215807100c601e40848cc901de0ad4758925d0a9e0732219c1c10212146a215c43303823ab403892690856103c723442b9aa6386408480c3085638640028cd488671024218c42705c2257472341c183823ada215c49f094607365be8eb483833ab4021842703ca07046a9802d039a391c2048e19025210ac7588d6307161cfc20787591c6a03a4470442b884e073472384091c3204a40e08d53005a3ab41f58eab081e38d4074842b01760ea46c8442b8712010c0f281090e7e1d6493d810d1d6a127c5be440f82fe3ae20e6c1c11aa600b41e88ead0086109c0f280750266030c0e68eb107d63aac1c481911c6a3e8c6eb84b319c507367568043071606449508e350e9207349f681d3881e36420e6c40f18c907061e88ead0086109c0f283ef07e63ac47558391006610ac7238133019607340e0872f1ce2100c6328775040e07ec9c88e910b4609340e9442b9d5a109c2048e19025210a40e083a91b2510a663283a9830a3ae20e6cead067200cc1c88043084e079403a807100f204cc06585e50e5e1e9c3ba95591d762f9474881b50382100c6329391049a07320e0c043072200cc0f2872f0f5601d403c810927e6532c0e095b0839b07940e640db82120ea49a7866101b5109e1748ea2882b38d4207c18b1d71019e2048e1900ce03a40728e3528f6375a033c4091c3201d403c80df17ca3a441038e71036a00b4094803f02161d6c3aa877d11820b0c1268dd728f6040c71a801d00fe3aa43968261067236440338eac8813060c75c424184822cbc67b895e880b0eb45f2410982123ada0b0c1f901d90426084840f1d6904260848e19008e132c2028076821304242048eb702c23ac42ae8565297201da0b0c41502c2102475b8bc900ed108e63f81a282c3058475a84159d6e103e2ad8eb882c3375c2048e47019610dc75b854d09960e5c2ba81611c6a062c03b8d9100963ab4632877882c3132c6eb80cb27ee05843b590a30e92127c25196431d5a10369df91811b22364c201924288174fec7554409880a3ada07cc0f92a0d10162af8eb888030e5475d43ed872e0e2c1c88eb51d5a3aac21384b12301036e66480db07da0f72077d39b252e03bc000c63900010a363318917051a1a3a14ec46d05390fee7c887e70f9a2ab41629664813b01f401e80c3005a027484f43f984b203aa1e3c0770ae10ede20b9298815308f405443778c620a9418888d510050926368824886d73efc465409f8a62027a19ac5310a8e00145094313817a032c20643018c923782046cb3d00960232175c0770add0b7e00289c684c717748228e0508c606a41759334806f197418e8f8f006d04fe48b82a10d1d00d683a813f04c600d436a89fe806b098cabc813f05be00d44ab8a0a84c704fc131895913c1098e941813f264e287c510826313fe27c40bc85351415098e2018a1f1a8e27c45bb8a0b088213541318f11142a27ec237424986ca15ec3798483076e20b49ef92e30f7e0fe42f8413f85be1bcc993813f057a481c18e866b1f1e0a944f28cc701ea15ec3688ddb109904fe2bd82df264e1b24124831d25fa481c7c7866b142e0a944f1813f14022ddc36a8515013e27cc56b89d084934c9c2e3831d24063e3c35185e117aa351c124872724b90b7e7e980fb240500de31a86f5063a4bf414d94a70dbe0bf401b42b1854a04fa07acbd513e900d62a6831d006a2564901907517aa3e3c35190b70bc2139c07a8cc7049227d44f28a211432120c2d8424989b23c7a07ad20d08fe0af44f989e3143e509c50b403585de0c7407a8249056222a436e8121060228ac14d88ef1f1e0cc419686a9035a0ba4691803505be486404a43018a9a59d423f86f11f0227a42a283c9144a1b24189424985de03d451782ef063e1a643f582490d2e1b348798a210f3a2792124d33d08fe0a9470940f5849e03d44fa8a2f063e1a6410ec4cd062903d612784f30a9a0c74321830101ea3e3c00a8a1d0e2a0a942bc813f13d103d64fc84d51152093c2a686430dea28ac1248f8113ae27a418a88431e261b8c98782e10b7e443c50e86db1f4e199c2db83770d8203d410e43158fd61cd43ee93650aa61544358904e8603153418f84e709b23bb2145c297135a26a4363828b133e265c3798ba085df265c14b89ad05de26a2148c6f305210bd64cb83110516267c14b89ad265a26740f98703133621242a28f3107924b3a177c28b133e0ac637986c705230a945d0428b8562269c145830d052e26b401c89a1132e0c444d589a905220adc4cc89a30d822f5a158c28b061a0bbc4d5897105622662177c28b0622265a145c2ef052e26b44cb89a91e622f644cd83c70a7e0bd44d3845f0d8e25dc434871920b617f44d286db0bba0a2c03d8f8314f20a8ca8784ac85eb0bbc7988297135a2da44ce8fc506be26a47988297135a2da44ce87f917b23de44cd837b13490bbe14b89ad007220e44248703135626a436396750562266428a82ef134e4c3c8b489a285df212438189ab05622664173c31d12e10ac614b89ad135200e44d0967507a2) (ReplayFast.packedGroup 6 0x1d475894591aa601f475a8135000a02ac0218e350012391c75b80751d6251646a9807d005a3ae475481891c3213f475a8135000a00f400181090806152c7ca829720ea0984a338e911d5a078c25181b31a9e27c40878fa106c61d546eb80e50e5901d60048e471d6a019e084854f24b9010e0218149014e002414140439bae0024723812d029234cc65880091c8e375c0a48d33017a327c2018dd70012391c0a48d33008638640738083014e1dac3b6875f212a054c279819500ce319475893db2c86036c9d18d5280cf042425d854b230241d467596428087002472380430ed61d4c01f40439bae002472381491a6602f464f403f824e491a004ceb9030a364475480091d2209c4130800d800a0bba004c03f001201d475a4009807e0034004849f0812386475c817f1c6a03a40c2812b09463ab40f0810b07061d643a78066807f003412680090812386475c817f1c6a03a40c28d91007e3ad409584a31d5a0e7c7588d93281100fe75c8185001a3e54004849f02fe38d46c8808308123864074810907560e847588ead179e4f4c2a5874b09e61d840028152801b3ae40c28d9102fe38d4001800d1d6a00fc0f185a100ea0eac1d383a1008501d6004849f02124a2a01fc00d1d6a002424f84091c323ae40bf8e3501d206146c8803f0212009c0d981b71ce200c40ef89bb1d5a4a2c04183ab074e3ac475593d3067244fa021cead1d623aac19c8368801b3ae40bf8e3508123864074812b0496002424f84091c32128c756800d1d7604ac75c817f1c6a03a40c28d91000604243a7806700860e7c7588d93278a39c40db8074808703a4021807584ea042c3aa87610a9613cc002898880cf364420184172486364c7584043804e077c1c0400d87460ae42d782aa8013000c75c817f1c6a102470c80e900123ad401d87590e9e06146c8800d1d624f4c756804b1b263aa404193d71d2234ac126804300ce258a037c0051455019e1d183731d7625fc9e28e7080873ae40bf8e350812386407480091d6a00ec0068eb1030a36443ac874f27a63ab42068042809f00144f94043a70a590a006ceb91d5206146c8804f001a0124021400d801a000c4b1400d809e102470c8eb902fe38d407480091d6a00ec3ac87a9030a3644041803f000604241c383ad074a0e7c7558ead00660ce433a8361001a100c2d085a30366365c2a584f3000a2612027c4091c323ae40bf8e3501d2002475a803b0eb21ea43a781851b22020c01f8003021215140278065070e0eb41d2839f1d563ab4019833906c200342d085a30366078c2ce824d121222c41118d5320fe045c75b404f9d7214ec06f84091c3205fc71a80e900123ad40958ea9030a364400181a912c63314748827104c222f4434814f0641002675c817f1d5206146c880030212132c0a2804f001210dc06f807b198a3a441388261117e22e429d8545117a1f8c45940099d7205fc0c2804f00060024025896280133ae40c28eb11b26102470c817f1b22042475682c908520e2c00485c51bad013e1d583a707420b22021ce9104e2098445c4003800638d420784308007000c72384091c3203a40338eb9081238642138129093e04343ad877d00860b840f2807500e201e40c284b11b223aa402790ff040e2f947388e9104c2330a033c0031c8e102470c80e900ea01c421382e103ca01e4033804f1ac243fa033c0031c8e042403c928a809f386409493ee8007013c001806707de3ada033c04300ce3ac4084854f1d723ad42588b7c80cf042492e404f80060f440a484271aa6013c7238d9d026620d2027c3a91aa6000c021842703ca36440278e470812386409480e900ce0ff403740678812386409480bb00ce3ac41c883971d563ad491f8403230212c475c406780ce3aac1f58eb680cf019c200404f9b22013c6a9800307a2010c21381e500ea01c40848133045e4dfc0c88403087a3ac40a586370dbe16b4755839507263aec75a88671d71000e021842700e201e408481c1009e3644045800308e2105c75c40039c8e02f4099814903ca01d403880791d62073404e80a50006007420192430e9a1cf401781031bad02767238d531b3a0272001ce47014a00841be849f0006386425d8eb8800702f409980e926f6000c3ac92ad05ba2f0c752408b838236440278043084e07940388079021233242048e19025203a40458d53014a00841c48eb11b260f741be849f021a1d64a0d840a87bb3ac46c98427081238640948d91080648fa1c4cc9121fa10641ee408b884e102470c812900e2042402181e500f200b405d808b1d6211c420193fb27da3aac3a6806708021cf2045c0bb005a109c2048e190252010c0f2808b039b0e4420541c18086109c0f2807502124fac20d8d531d6200b46b181c11c8e102470c803f025203a4470875928361cfc75583972b323ad20e0c0430212106c75893eb1aa6079475c818d1c320fb4a07404380f23ab40e0842b1c6a073472384270812386407484330eb21d3c0218d531d6e0424664867b01de36449e98eb0808710ac71a802d084e3ab40e68e470812386407484330eb204a40e0807100f204240218d63017611c46c8841f1d71010e02181e500e201e408480ed0e7e3aec1c6838907163ad47558eb12af6177c23c44338812238470c41cd88563ab4021842703ca04cc0e68d5321ca)) (q (ReplayFast.packedGroup 6 0x3c44e98a2d0c62054401f85bf0af626fc27284e319fa407ca1b8851143256e431985df02e20bba0a8d603145e1b3407889d30af626fc27284e300aa280c0a8837714590546aa982b113c903c6b018a2f09ca138c02a92cb25fe436c1838a0310de2792053c0f11442029c97f8a0308fe21644ab8a2d057a18a42bd89bf145e1b3461b40a781e226fc15e8a2113a6029c26582a5144200d451786cd02a2280c949851313ca45a41d9843b1432331c0e841518de611fc8778fd91431029e4e98a2d0af626fc67e901f10a21f0c4ab8a2f0d9a0ddc5018525145a0af43248957145e1f8418380910362379c7e280a713c903c627184cb02a2287c36486dd01e228a40e08355263e3f1cac5884f142e1fbc29881212cee0cfc68141c192ae28ac97f91a3140103c642c8151137a287c36484e313a203c48b4835d0bc2285c2e1834b1dfd03c62bd85670a262804a898149054a23540784151899605440cb81c1144600d451286c703c2273c6de8fd91429078601a8a250d8e1bcc26592ff0a2e27fc8b4847f142a331c2bc84fa83a7255c51841cd93aa00d44eb41c18d9219242e384cb0dc6210440685a703960cdc1af878a832f03ec90189c082a3132c0a88bed03a905460e08957144a1b1c0a891a313fd05464ab8a250c9618a429292ff139e44a4498885105de1f0c0a881b10242065c7e289e1014f029c1af83188383132c5f641b385a6336433e41af80960eea0d3c7cf10822602021c21105ad002e0058042807f002c01f411d801604720c8c00b078d05d6005897482e7002c175417180160a320b7c00b02e105b6005826280bb002c02e413f801604fa03bc00b00ed05960058348815f002c057404d801601320b1c00b0c8102d600580b482bf002c13c415d80160dc20a9c00b12c5053e00581ae8297002c691414180160f82007c00b001d04ae005877a8253002c471410f80160f5a085c00b12c1024600580908213002c349410380160d42074c00b10f1039e005893e81b7002c48b407b8016244a036c00b22290196005890e80c7002c484406180160a3a02fc00b1205015600582a08097002c47c404980163eba014c00b00510116005807a803735a402a8db2803338a470a854f1c4d005e26a86cb0629004603685028017001400888a100c2017c00c801700c601948038045006a006c4548899174e1b1c3848c210016057c21282e10a5614ec43b888510f62f6426a91ca808b52ec00dc06500c6401c00888a1006a30841708899115221c437a8049008a0ca419282711f1e0bbc44490dd063e21b444992fd02d6515417e816480230044454801b112618a4025814901b621c40ae8fc31105036e00888a90036224c3258629113202ae1889480809701240228c21174e0ca400182710b6a0bd200dc0e72686036c44780111152039c0a4801b129e1fdc441401b81d2040c02580490032005c022815f1f8a308419480ab0036000c138825705e9040e0d880e9a976039e0738103110603a429d887a81d303a40cd8011115204248cf88848213040c2958882820700445fe88a881d303a429885330a5621ec43b888301b6223c991889881d3042443b80e90205042600888a901b6223c82d885b17ce2fc443a410390f6221400888a901b6223c82d885d0fb21b341b28f2e81d3006400b853b200e057c5d340e7911e036e02580490cba48f2008c011264e224a055c87b113201840248065110a13bc26a8e9c80230124008906d10d100460318bd30ce601942f48899111e171c02480450021027632695f681171b4c8c54087984e064a03ed6750fbd01e6294850b0a12185c35792d880eb197c1e540678c62195c376912910a221243dc87c31e623dfc87490370e322bbc12f86951025011e10882488087157c2ad805c807f084c27284e30d264d6c2b290908037006c0218d9b007e35ec0b78bc91ae100fe0218d9b003600fc6ca80490652000c13885b5200e0c3c4564043807e365419280471af5006e01f8d950036366c19280671af5006e030806300be010c00b80a50c8a006400d830d020635c41628d8111ce01d2023c0491b12010c01f8d95008e35cc00c914d1ae2049411c8003050a367a021c0431af634a40308019020635c40b680671b360b146c090dd1f1e01d64508311200e21c2033c03f1b2a01246c480471ae60c8c6cf81ef0005010e694803f1b2a0064021914d1ae1010e01f8d9500920c941948d9b000609c40b985b510d100fe02380490e1900b6020914e80134e6c077801d278d000e0168d91082a00b46c880751d62002472380671aa6030c01f909500063ad40218e19024e0424074816305020f4420d8ead034e49ea03ac067007e42540018eb5008638640168d910012391c08480791c6a21540ba849f09463ae49df8eac80cf000c75a80091c8e01d40338eb080eb00b403a8d9080f300b40e9403f8eaa002472380431c3200b46c8803f0829000e915802d1b22002475c818b1a660024723802d1b22000c7588eb9031638d406580430569000e0048e47008638640168d910006164c0a081471bae3a8c9d587530ed60b0c16090af1ce23a9411f8d5280eb021c9cd8eb6808700b46c8818d1d7100f663f8c9e805b00f4016810909cd00b6016803d893e010c71a8eb9031238640048e47000a02f466a402d808638d40048e471d6e) (q (ReplayFast.packedGroup 6 0xc347fb89f51f1e0b7c86c89ee82e30bfc31e416f822a0bbc4d98629068a38ba08ac9f5200e024c4f681b102de04544fb416f8c9618a41a29480820f27d44ec8717020e0bbc31a816f0e2e27b40ab817119a60b7a0b8c3d305de041c11289b2802b100c00a415793da024c4f98157002a42144f5415793ee1b1c8d189ea802b276431a9591063a1c540dc801482a300d44fc410793f2196c4fa824f020e27b431e830d053631c4198410793f2093c18f865b0806093408389eb228a216416f4107836214ac2898c2f046e15cc0838db0815f14d40d880610ae1026e0aa80ae8127026c42d873110be0544177809302ad05460a889b329a627dc8d3809a82a3026c42d873102a2055e7e489f682a30c7c4fa809b10be1ffc3dc871702120b7c31592cd2a9616fc2e389ef13e244ec1a3961127f62cf44ec409bacaa026c177831f200e26ca04dc64b06ae05dc4ec8bd913e9024e04d89f102a21ffc38b854d259a024c16f409b8ffe026c9408c1705bd05462e389f481371c5c084405d8ad20172040c289042e0852018c005200e270c1528081006215e45178151138628c4aad809a82a300dc38a8a2503b227a204dca2f054a18b446c91410d92093c4f48a250a8a4cda040c081200e026a098c09d13d103a6378859e818f04843904081800a0bb4018857914560a9431381091462556c380884f1092235481d8977010206c4063828b2baa0524a89824e818f562480289e8810315e415282ed006228ac084955b0c4e13cc5188701109e2354362851d0c8a00c43138701109240ec80289e9077a214c39a847f0102558c1a383f7086e48245f14081877a284c2c285bf0b8228948ff86670b6e27e425c94f71ec100c60188081013700144e1408181d20d2c1da847f0436031c3f487e70fd620043e68853242a020424d82c523e2026c51840c7843603a44a494d881370c6c3219102806305440ab858902e21f2401889d7010311fc908403182e21f243d9815102ae16240e1858700620a941da847f24264844b328131092a0f6406382c50736229c39c90952742026c04094ee82e328dc4bb903b13ae20fc302947282af055c302817120762ab4a3989d682af055c0b8c7fb242a1e1c15289d7061e5a5a0abc977107e2ab44eb4151a31e03a2098c47f069659940988494829f001401a411d8abe04720a6d143299104462988190821f120c0e3410990b2024e1e880b501260c7480380051e8e49740848a0313b659d460941098d1211fc37782a51742071c363824f13ca28840ba9005060e32ba05ac093000a0c744f48ff7145e49747c08a070a2a50ac0a680b4812704240498859063a49748038643021e0a7c00289c3145e093c4fc86f3054a11f49248a1d0d822f5c5638a068127042442c864b021e4974088853f000a0bfc823885f10ba21843bf87ef0e6a024c1708f13140608744fa409390b20c7408786f5079e001403e82ef0a7e49748038643029e0b540e581511aea154c0cd832b04fa0a540f186db1f4e199c10780931ec609920a8c027003e34643519202829f0c740c1832e82232164087831d200e1bd41e78b9f000a497427382ef05fe01f48238eeb10c20c7c4da821d136501f603e925c821f15140889202821303a418e8f8f000a1afa074c00513ad029e0fd8c2a811f332c1d694a880a71bbc029406183622f546a38076807f0b1c0b1915e80733f5c82a400fa00e138c272800f00c2016c01c8531036204846f3857301aa3d0201cc00f00b600e427184e500c2159c2ad85130dea544c0908de72c6a0cc4047868500d61c2c031810e807300fc007805b0996576c01c80a705b604245148a2d13821b1c108831f1fde0164a43885d10b6286c3cb922b0c7a0b04898830d029222bc0a7852525fe12142878add01d1053e1528a0511aa14c46264109814e003caed8039007e042415e89bf060e18a4832413fa02a280a084c03f001e016c05382db2bb600e426586c7021214c40d8951302425a3c0a4806b027a0b8402c86e7063e20ec8dc89b48213003c078c5250362544c0908fc52d1e055c1bc830b0255029e00795db007200fc97289c3145628c41088629014e0b5a06dca3113d2281c7e3884903625a34a8940a7829206c4a89406180c237641a192a7095e0de435486b70446043a02dc52d079100fe00785dd09ca138c007865d053a0112007c4e509c6029c02a800f0cc600fc06d805a807f198c0eb82e91b960ccc2b5868e801f029c27284e300aa003c084856b0e8a036a007c00f014e139427180551fcd003e01f800f064a544a01fc0a709ca138c02a832d066208340a7400f8362029c27284e300aa0ccc01f8685283201ac05384e327ba003c1bf878a807f03c405384e509c60154b0184cb007e149497f84850b7e11540a88633001e177c0a7817101b604fc01c89670c8e143c0a48331061a0ccc17086dd1f8a04841af837f004e069415181c1138628940e989d713d208442bd86311951070636386e9108220ec40687972d0e0bec0ea4151814e121497f8525007e1394271805526ea01c410381510aca0b1c4b3850f24d208520a8c48525fe149427284e300aa3ec4283926919c903c60538a2102a211540a8803f0b7e580c51786cd01e2274c27284e300aa28b40e083b1076642444f285670eba003c186943714310706b018a2f0d9a) (ReplayFast.packedGroup 6 0x37aa042c1851dc101fe0c28d9a80134e140158e1f1c9a02140c38e370012153402b93c28013061c71b808524563b747708e4d0056387c66e8edf24ba43dc0048d5700fe127c2518ed3082e0e7c1be8025020901fe4b68755212a049c03f82810ec60f4438e4085a6e648ac66e80991dbe01dc0048edf00ee43dc92e40578196015c76b4065818603846ab40578192030c05e80571d4a355c6cd8453019d015e66e80c9018602f47528d571b364fac9c883e707e2099a026c0ef1add00ceace81e7074a0fac62a847127f610d2016c5671dbd00ae77081831c9a02dc08a812f0a9a013476e90f71dbe03c419781891c6e3b3c0c68139026a366c04183f91d4a00ac0328ed11dc600cc0758d2b0e9a00b4042404d831a062471b8e4d016e366c04181511da648ac6f5812d00ae3b3c1fc8ea5009a3b5c2038cb080af054476981891c6e366c09d80b700ae3b3a0a8c13b025e153409084e8825f393405b832f031238dc767818d1b3604bc0968f571bd504be1b380eb84c2021202bc0831c9a3b040998cb101d60fe420382611d4a3b5c02b8e94818b3b040f880c51cf104a676f807724b9045605e818d1b3502de7ab8189016d03d67c7852281e30e4c1cd838d00c23b447718ed31dc20fac1ce8417076e1a1c46f846e819f033c66e8235045a08f473c83bf272209ac126828904d23b8c44585cb1d2a3b4476981b5038a1dcc0e740e199ba032c06480bd1dae3a946cd93eb0c8a0f9c11683bf04ce4e42062cec119ba07ac0fa81f91d2a3a94771926d0451017e0f2805f040a081c0fd80031d823b8c74a8395061209440628ed707de355a06dc407013b05f46cd4085859e3a52030c38d07263b4c19d8ed080bf080c02f402b84120e94070802a80af07f4094405382a2015c0298061010a03c4339862b07a203d4503912113f2036c04e40f582a2015c0298061010a03c480b8a0301ea0bbc08a83850b7e171c0f640f5810a015c029806101ea03c208acbf1104103d680b862b200e24c44da40f18c9a28c451695771409025e2df85c702290216315815100a60214516805700c228c41d98cd324ba28c404b910100f227da04bd25d146228b4363889b113e193442f885d0ffe1fbc33c85c70baa174c51184dd200e2704aed82ef063e56e40d981b11915021602b80971832025c029867300ae054431583d1025e44a4b278085013a214450c85bf0f7251241a3800f0a4a1654090825a812f014c339815107a2025c04ec46f2cbd025e31580570c9a19cc0308151225221443ff867d109e1fbc042827d221e28bc0d880f113f2299ca6440798a7606c4007819080c3014c03c83d100c2148a042c62b060a44a203cc08500a628b4042805702a20f440ab912910a21ee4432834700f2280c89080f480f319cc78a80792b9a588c6a38fa32b69021602b81510c560f443398085012e11bc92e9675114a3e0478689ff2332139a04bc05700a6021431592830a5e351c78d84d113ee2d2c4f5408582a20f44339816f00a60544294808502f657348cd8d472b6e27c2042d5cd13ee351cadb4053806a002e18e80570c9a0544315800b145e025c92e8171143258cc029834b0f661ee43dd835b1e621fd441480850e3e52dc7bb809d09b60fe20b8d25d033e27d41d9864d07a230d461e851b0fea5964a5b4097a5f6144c5018f8f200a0dac50c400b82a20f44339817125fa025c0058f1682e3015c1d9864d02a249740b88c3d0fea59d42a84171a4ba015c8468cd3143905be2378f1482af0f44339846f02a23c5204bc46f1b46017202bc9e502de279c0a8862b07a2055c0e089e9200e26c4321805705de0c7c4918ff110be277c3dc87ff0d8219f433c827d0b7e171c18e859713c20d1c36d83db012e2cbca384057838227a40b789e702a218ac1e881712bde208c7ee831d050e576c02b81cb2a7a27820e0c16f006a279a0abc16f13ce192c0ab416f93ca1bf40a883d10ce6070423789dd2252214c39a81c32b0215542a8816f0336132c28f8f54838327940e185350381070e4f29283038327a40a8862b200e26c40e082ef02e257bc410873128650706315893082e316fc2e3928113c105be29d89d882a30f444e5843b02a227a429a843b02a24a0c4f4415182a244a421d89e5054e21220a8c43b13ca10ec4f3815102af00d44f441518876279c0a889db0c9655da0a8c43b07a2272c5bb89e90a2645a415b89de822f271424389ce822b4a0451141078152107408b40af943a00c45034093812611f437e854d093e139c45388a309aa1b2c2f98629015e28ac503851d053603cc833915522ae3acc099838f0f2902be37686fd0bde3decaad91ab2a85024e23e854d09aa3f1c42786cb093e139c376839881030844177407d80fa27cc00a932713f101f603e89ed002a27e46a380ae80fb02044fb801513f225644ec854d00fa45f2040c151002b024c4f989b3010200540834081812627cc04089f7136627d408a82ef063e077417b885a822b0f4c9658156810327dc04989f305be05bc17781152ad642040eb81db27d60724040416f93ea26cc18f827703b9045604989f3022a196432882ef2ada27c208ac631012627cc4d981150b7e176417f89f102de24c4177416f8c6255ac0e592b52632169a08ac633126242cc1774093812627b44d9811505de0c7c0b789f702e2)))) (q (q (ReplayFast.packedGroup 6 0xac026802b00222f540d88009035a066c006800524ba02ec0ff803f200e00b47c792050c8605ac7da86a72b1a025404b805700d90036002802b035200245db8bd509d60614008800d036206b401680ff240900b667e802d2ab500ae032818502fe151429d81b1000a2f54192800d001206a40d6831d0106016c004925d0006127c0cd851d00da38f47638e2b1b6600ac04e82332c1202fc7c0923e8107002400182ef0a3a3bc412c8db280db0af44f195ad14550196192800d036206a410f938b00c9016e13880990f1d00360418181001209c40c1806d00b6003204cc4051571020e7ab800501060c940368181030600240018db51ba208fc64b8d6a81070b3c026406d83063bca02dcd771b0a09546c6405980b60a6c02c405b80b209f47c782e100da016c32c86510c960304177405b81323fdc7c786c700b62744317834b017216fc04180a514020ed4842916f13c647fc4f940a58d8e211c28985251ea21c4c38c89f30d461824a3140999fee3e3c3638a17139a192c315805325ee16fc04191ff13de053405e89fc80db016413e8f8f0d8e0b8492e806d142e192c78988dd108227f43ff8f472be22732036c6c700da192c02d406d8022497436396751e262374420883b140220043e58f4713a20d2c90a82c50939016e2e7826c80b30cc4016c02d0362497400483251f1e016431a938500b601b4102803e80db00440a584d90f623a0c1628e0880b31c5c0168009064a0ba402c806d012f1bd4321816b0212515406b83e280db0c947c78ced02d6042400f93fc80b306c4174802d001249741928f8f05c20164676816b003e035c05288dd1e8e280202cc1b1005a497419282e1200e26f4321958d05de136432c831f00b100b60d89007005a2704192801100120ba401f8d550c960b84576809705de0c7cb3a8058805b401c192801100120ba401f8d55270a00b201fc3250006050c01f86390132090c036808f1be21984331897f05de4e442da402d8d8e06c4803832500220c4407d800905c206b40a580c3018a0e942ca802d27a1031618880fb24ba350c16292c527a20d4cb3089ae8187192c2df8d1e818352ac50f40bd8a4e211a05dc27105960bba05cd2c30b1502de36686fe81531f243e68f31109e465204ec1f504a502661928b2f1bbe058ca544089842e091c3068240810b0d3473982c51d7d020e6639371057901fe18e801080e3007401186dd04b9019636e8fe0802f005c4294061a25e497202fc5110c4101764ea80531451016e039807101be0374069405780b61ad202ac11d280d01462b2805c809b0cb4004832e80271b5c0094045855a06aa01dc063024500ce33987fc805f11fc709402780aa2de2004c00920ea0ca49418f95052a060c6704009800a00bc193832905ca35d401392050011009e7a58f450341002601782e502a60ca416a81b124ba0c9c004819b050e0a6caad8d55004e078c36d82d90d7a33f4363803300fa0dcc63784c91f8a132c1d3818502fe14742ab8f011b6638f43a88f088067066c5b484d52361009e6aa82d51aea009c00f81df036e04f467e807d09aa48c467493d0805f3d5c0c1832700120ca470782c11d9100b62e786c7234a527c42787ef057e1b92015c101257d0046008800900ca3932004c01119ba02146cd80c1017602fc76b8d571d4a00242b18edf01521a0c0834009802202146cd80c11dae02e401680091dbe15a40194011805e3b04008802d1dba13340268ee121ee01146cd802b1c3e00246f580e50652000c0bf803b1c6e3b3c3ac808304b25702017c009005a56740088edd099a013476b83970056387c6f580e5005e0b8406282d0809b00442a68437005a3b740048deb2b3a124c76f83eb01ea2f2a022cee1002200b402280d5083e153401680091dbe56741f58158808b061487b4011808a015c008802d1dba00ac70f80091bd6039476f84e1009a59d2008c02d1dba00241cb83930736018476b8ed11dc600440b190cf27b232841f5805080af00b476e802b1c3e00246f580571da6017c3ab927c80bf00246f5802b1c3e04943b787c500be068c726405f9dbe017c76b856924b9017e03f805f1c6d01fe0168edd008a3b7c0158e1f1dc2157c239405f886e00b476e80571da60e3476f80db24ba112c227855f00a605f42164057805a3b740048deb008a3b7cace802b1c3e4fec1e883f31aae015c02f8e3700fe1d1ca10809c80ff00ac70f800924a237aa02fc0e5280a423c01d4057805a04a2022c02d1dba134417c8ee1023a3b7a016c02b1c3e00246f58125008a15340168e4d00ae108c022802d0012140c026c11d1dc100b60168045808a00ac70f80091bd601341d083af1da64eac7718ed70056387c0048deb024a00bc3ac87530ed63b8402f80ed02c207dc7608ea5065239340028c9e80bf032c060807f1c990136a088005008a3b5c72680cb013101161d5804528223932022c0451c6e0eac026802b1c3e0194171404d9c6e00246f58cdd009a059a022c089008a3b441108ede808b022402285231dbd0116273849f016e0eac06f8145008a00ac70f80091bd60394092802f1dbe017c17490ce816f139c24f802b1c3e00246f580e5024a04343a9876b1c9a02dc8578d56816f516476f408989ce3e3c1d58009005613c48e28147219e3ed40dd8088813300ac70f8009007a) (ReplayFast.packedGroup 6 0x26fc07d8173001e01f489491b5109e26e431f961c806f000492e8031138600944d781971362014c4de8657137e1b1c3188037061a4caa01cc00f022100de14d94848063000403040258002009403089c2804b26fc012800124ba004c01b89bc804b065c000925d004a26c42998453006225641f289c3109206c47988173001e0192018c00124ba26f40308037138500960cb89bf0002497401289bd00c200c44e191dd136900960cb89bf000249741f28849225e3cc44e19101007201f2000c025000225644e14025937e26c401289b50002270c0cb80c700fa512c00089c3032e26f48cc819d03a900960cb802500fa010460389bc8083000499389c2804b065c00089c30a9a59d48be89bd0cbe1c8a000c025000201f4020819709561f64797835f232e3d8421b87a1137a468c4da88eb174626c2000c1970082468c4da854d00b621247988001012e3d3c1ac405b832e44a4012c0010049010636389be800326fc0cb800104f626f2000c197000226e4316829b008100063638197234626d437c864501f6016c4d883c30002086425583c12c3a01f429b837502b9016e2a696750d8e2f64179885d0dd60b0453d40418a9a59d436381971f8e4c7c42485bf1e6210845ec89b0806f26fc3638197006e00c6018805f138500c601889b125fe01f4ab983c10df2065c4df80fb2202217442d87d90fde1cc402090d3137213447c980690b7e075432e926280834bfc03e8197137e1b3c6f184d108fa26d4b408347006226c4880885d0f9a1fbc24c82c10dcd00c63308140802700c4188801303aa41d413d80be80731b1c97f8037a34626d2018c197054a004c05a867300620264aed82ef100a216c3cb86c3029200dc01c800b0d8e4c1414880ba807305240364037832e004c05a82a50062576c1778099100a217418f86c70de602e4019c7ef08fa5324051882f058248ac6204031aa5a02ec897925d12b23e040574013861a16842e38031002a02fc01982e1057e0b04897925d006e00e400995cd20f202e413f80ae80730a1c41b9133030a0caa01bd12f0dee065c15285c7006e02140098217050e19b41dc8088802702ec897925d032e0a9437985a10026256409080af00b602e201bc6d7032e1bcc2e3857b0b4219cc29e800b178e004c56a812100f900ce2d08031002a02fc0cb82a50de61b242e386490af62064a58953106be072c420883b101a20b436b8033017614f4057884d1f8a01f2019c48300fa151c7ef4031806244bc4ad401399c2004c16a80a704023752018c30d017e00cc2e38aec805f18a436485c70c921c045f18851109e033440687890fde54f4a9386e32a6201040f4838b026e49bc27a886a802b02d400a9007032d005617685c7005e497401c80150c96003401b831f05de0a1c01840378b8e21cc53a82e1006d00be1528071061a171c176864b0dde00bc1778805063e21744398a7509420b840e58939002900be0d88287005e0caa038c54d0b8e0bb4363863d05de06c4ac480af0b1e00540908079013e003c03880868157192c31480aa8193084418f86590e35011e18882a5008d031e24190f30fce1f64079924d092203f2012c005135d0076012801d023e3462049c099012628ba02ec52b0215002e005805c818b002c30f40c380163552060c00b19f902fe005955a817b002c51640bb8016281205cc00b13ed02d60058a22815f002c4f340a58016275204ec00b145102660058a30812f002c29140858016147a02ac00b00a901d60428dc480bf017c03a40959f9221443ff87c30c5211049928f650d360aea045c9c500a6278a041c20303750206365817908fe43cc6ac87e7143e1994045407f80fe2bbc1ff407f9a92359c2a78c7880b3016415e405b89061b2c2bd91770921016602989d280af1af415680f701cd00fe36e83d4806f072c49c40358a3a002e002800a80670b84026400b863a002a018c333005f0b8468f400b801600bc02c804c801700c40a780050066002c01a925d24061a9c360911d015d00d6002814f005e00cc018800b0c561bd4222908d114a2874512863b0d82199c01a837b053201b201ac033000a053c018800b200e18ac0178445114a28948468a1d0c761b040bb82ef0c9e270c15286f313f2093c23e81a70e8617fc61e4033800a053c5158005029e00c41e88033015e287422a925d006e06e48eb92db13d100ce36088ee8063053c01a80310066145c8b4803e806700c4019802f1fb22874b3a80b517d61c545ee8b52807f001450e4033800a281c4fd8a1c8063053c0198035000a00c41738a06806b1bf401a40338dfa00cc01ac005039900ce05a806e805f0014019831d222e1a9c7fb82f900b6401c01a89bf140600fc517802f0d9a0bfc02b8a20805f0a94017933d208e0bbc52d82bc80db0034063405b846200ce0199007000a26fa019c00500b60bb401a89d3140628bc18e92fd1f1e144c50c82f90c5e0d2c01f81b9057a111455e803300fa0dec510406596d201f202dcfd900fe016c1878a1880b70c3c1fd89d2807f00fc15e803500a604244e9403f807e016c03282e713a501964f28035145e195c37783d1063a495c7c78fb51432230c0408f3680b700fc15290070c6a15344f28035140628bc80287e70fd61a64183816d181e288201fd007137d00b6286925c805727240298a00801b)) (q (ReplayFast.packedGroup 6 0x4c92e8bd5001e3f94815800303b600448f5818b016202b4031814b0b3a0e7c1d1801903321f046984011800a007c36e8009004a2f54005800d001e3e0c815812102ea093429880070a8a014c009853b0c2a09bc0c7806b1f460044405805501f2006a008c0030b5a00f494c8d8301c6124c6a1400f803e05d436e81210a62001c2a28053004a004c29d86a90d6e1af415682af0b3a003c0088073015a0dfc035818e8023182400f8175049a1b740908531000e00940168011016209bc095893906da052a008c01f0a62497429d8545031e03e4089941500fd003e10b8273035e072c4eb9019139d003600f8531002614ec2a28001004a2f5418680150042048436e800d042e00ac01b8033005e062c0eb81db0162018c007802900221aa435b82cd00620f7c1a0833d010a4fac2ce811910c648ac2098c7502d233547128e171c36333400b4011806e00ac7c18011004d003e93a801d00220122006c2a505de0aa404c89e90e0e281a005c005003e002401281210dba064cb4781bd001e004c00380350016008c0af8087043200e2005c12103265a3c0de800f0016003201ac021001a1b74090809102ea02b4022802b007600d4018814b0d550026002802500120cc2008c08f002100f6339824480730fa400840378416004201ac88d0021009e0138010806755ac0084031878a0042017d081002100b63398f9a8057198c00840218c720042006c00d1bcd007636e801c802f04cc3ca4011802e013c5ea8010802f00440028017089a005200bc02f000a004415e80210056256442780170f9a1fbc5a0922529920b04016402f800a00bc01584cd08fa0af401086ed23923f1c8d585f30fce201c500402f8d960af2008c021005601bc008847d099a467c36780370152465c2558f610fb2032c25392270079004680380c3005615340088013005e013c29d8485001a00ac2a686dd02425784199402f800a27cc037802100561c0c4248f312076153401780c9006207cc82d8a6d02ea11d2018c03114da02445a0403182420034037802b0a9a008423f91e7016e052423a8721008d00be0909007001a0084381884920762b340f991e7155e0524390402d8d96133423e86ed0e0646b4428884f0f861f343ec91ab2bda125c79c85ff0bee0c4c01e402ba4ba00140d890070072007a010c0050139002e9f2959e801300bc8978033089a00d4019815501363d2c14d802f12b244bc005804b001200c435e91ae801300cc7a581550016012c04d8021005e44bc92e8009020650f41a784bd0056086c181808300ea01ec7aa402b81b20bc49478844801700cc017844d053625640158f450536022c897846f005a33d4774800b06aa0bbc32d80e904be441a019c02f12b2002400f85472af20342017c287001201340198039007e00bc062803502b60a4c0de403f85de0044778900700020c7c05f4033a01a007a018cd271b490096006801e80470abc01186dd07920692009c29b007e00140098099007e004c0218033000a00940188041066a2dfa020c30d07ca21443ff803f008209f40984031a4ba00fc00980050125009601985450026001401f803113f1004e0128317057a1b1c002828700260bba023c17514a100960198005061a4974012864b0a8a14ec0238629290204fc4f24047817a02bc7c080ba808700fc03740418c52001404c403f97aa009618b802480670c5c0128033006a3c82019c121090a0c8c019850f02ca0f3409e40338242121437c832305aa35d436e81fd007e132402b8501050e08ec11585b3056500be02a80c4804b001400fc07d002b00540128031005e009400a809900020a6c01995cf13d20104177865b003e281c02180471449010e012829b0066007c00a8a070132197456c89d7017e474200fc0330362010414d8025093e3f9c00f8051014201da020c1bf006700540128030805f00540128a2b017e01042df910f005e009400a8099000218a402181490362016402989d72a2a00ca02cc533032a064c059811b01190106012801501320004a19884f0fde3e4c517402f802a009405f8099145e0bbcaed8a25005e0c02019c9e90132450450340158d9e000400a82ef063e19647f6885d0de60a9431e80330181004e000863d0186004c060401580b20054020925d00025624aed932d0622085c367805b13c2276c32883f5265618c44e2405ba65a0c44ab581cb0cc6085c367910100ce304442f85f3101a089c08b83d313fd016600a956b0396562405795db1bd202d200ac0012b120b6c7fd885b0e620164aed801480b30c443814041800206fc020958905b6576c15280150622363c50f81c7021e11ec2088a00802b027400a80bc80830004ac481bf05b6002c02c8355290202ac06140378152125a018c09324b9007e29581b12b5601742b98237003e514c6d84025a64e256424f912f24ba009415e89e309aa139c78e854101022802012c025225e49744ac8031180e2792018c0250c5244bc92e907512b21b2c26a80130e02213c3f786e30b8e301c4f0402592b202bc8979075016a009404e925d04fe02f2012c959015e41d405a83650ca644bc92e9035017a02ec26a8483085e178c3ed843706de0292000c00124ba065c4df8025135e18c401889c30d8e00dc020845b137a192c009932a8083000492e81b1006e14cc01289af032e) (q (ReplayFast.packedGroup 1 0x1400f800100120c345ea800b0a8a14ec298925d001a001c00182ee800f0a94154809913d2025450340038012001400f8121001614c40068007004a) (ReplayFast.packedGroup 0 0x200e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32894 : (runProg 6 (evenMask 217) (s32894,get4 s32894 0) p32894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  intro h26 h42 h46 h47 h64 h78 h79 h86 h91 h96 h106 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have good : Claims4 f s32894 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z4879 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z5871,Z1976,Z1976⟩,⟨(R u53 Z2732 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4019 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1192,(R Z5304 u124 124),Z1192,Z1192⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6294,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z2885 u64 64),(R (R Z7556 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4478,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1479,Z5657,Z1479,Z1479⟩,⟨Z2330,(R Z6673 u46 46),Z2330,Z2330⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4705,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1815,Z5802,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,Z6030,Z2013,Z2013⟩,⟨(R u117 Z2751 117),Z7265,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4044 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 Z1228 96),Z5530,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2191,Z6374,Z2191,Z2191⟩,⟨(R (R u57 Z2929 57) u58 58),Z7641,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4590,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5701,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6716,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3237 u47 47),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4777 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),Z5819,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,(R Z7013 u47 47),Z2613,Z2613⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1123 86),Z5247,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2038,(R Z6133 u95 95),Z2038,Z2038⟩,⟨(R u117 Z2787 117),(R (R Z7410 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4230,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1300 26),(R Z5556 u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2237,Z6470,Z2237,Z2237⟩,⟨(R u121 Z2977 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4619,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),Z5728,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2443 79),(R (R Z6778 u64 64) u128 128),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3357⟩,⟨⟨Z864,(R Z4824 u78 78),Z864,Z864⟩,⟨(R u117 Z1905 117),Z5837,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2667,Z7053,Z2667,Z2667⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R Z5282 u124 124),Z1146,Z1146⟩,⟨Z2067,Z6210,Z2067,Z2067⟩,⟨(R u117 Z2835 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4394,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z5572,Z1394,Z1394⟩,⟨Z2267,(R Z6581 u95 95),Z2267,Z2267⟩,⟨Z3072,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z653,Z4670,Z653,Z653⟩,⟨Z1771,Z5749,Z1771,Z1771⟩,⟨Z2485,(R (R Z6868 u64 64) u128 128),Z2485,Z2485⟩,Z3443⟩,⟨⟨(R u91 Z961 91),(R Z4854 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1950 u46 46),(R Z5854 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2713 u124 124),Z7130,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R Z4883 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1998 u47 47),Z5962,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2737 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4028 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1212 86),Z5308,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 Z2125 121),Z6310,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2906 u128 128),(R (R Z7566 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z493,(R Z4502 u124 124),Z493,Z493⟩,⟨Z1498,Z5672,Z1498,Z1498⟩,⟨Z2344,(R Z6679 u47 47),Z2344,Z2344⟩,⟨Z3201,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z744 79),Z4714,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1822 4),Z5807,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,(R (R Z6970 u64 64) u128 128),Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1103 86),(R Z4899 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2022,Z6074,Z2022,Z2022⟩,⟨(R u53 Z2755 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4048 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5535,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2213,Z6382,Z2213,Z2213⟩,⟨(R u121 Z2934 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4604,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1649 96),(R Z5706 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2430,(R (R Z6730 u64 64) u128 128),Z2430,Z2430⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4781 u78 78) u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1860 68),Z5823,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,(R Z7023 u46 46),Z2639,Z2639⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1127 86),Z5254,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2047,Z6150,Z2047,Z2047⟩,⟨(R u53 Z2807 53),(R Z7440 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4246,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5560,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2241,(R (R Z6492 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z3001 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,Z4629,Z599,Z599⟩,⟨(R u42 Z1723 42),Z5733,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u79 Z2447 79),(R Z6789 u46 46),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3382⟩,⟨⟨(R Z914 u90 90),(R Z4841 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u117 Z1913 117),Z5842,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,Z7071,Z2672,Z2672⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3984 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,Z5286,Z1161,Z1161⟩,⟨Z2072,Z6226,Z2072,Z2072⟩,⟨(R u117 Z2845 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4401,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5578 u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2290 u106 106),Z6634,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3076 u58 58),(R (R Z7783 u46 46) u95 95),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z658,Z4679,Z658,Z658⟩,⟨Z1788,Z5789,Z1788,Z1788⟩,⟨Z2495,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2495,Z2495⟩,Z3458⟩,⟨⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1959,Z5858,Z1959,Z1959⟩,⟨(R Z2717 u124 124),Z7135,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R Z4887 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨(R u117 Z2741 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4034 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),Z5312,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u42 Z2145 42),Z6330,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2910 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4533,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u26 Z1507 26),(R Z5677 u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2376,(R (R Z6687 u64 64) u128 128),Z2376,Z2376⟩,⟨(R Z3207 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4727 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1831 4),(R Z5811 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2601,(R (R Z6981 u64 64) u128 128),Z2601,Z2601⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3839,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1110 86),(R Z4903 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2027,Z6094,Z2027,Z2027⟩,⟨(R u53 Z2761 53),(R Z7303 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4210,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1279 121),(R Z5539 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6402,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4610 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5719,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u79 Z2434 79),Z6738,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3331⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4815 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1871,(R Z5829 u124 124),Z1871,Z1871⟩,⟨Z2657,(R (R Z7031 u46 46) u47 47),Z2657,Z2657⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1131,Z5264,Z1131,Z1131⟩,⟨Z2056,Z6162,Z2056,Z2056⟩,⟨(R u53 Z2817 53),(R Z7459 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4376,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1381 91),Z5564,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u42 Z2245 42),Z6526,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3013 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z619,Z4646,Z619,Z619⟩,⟨Z1744,(R Z5740 u124 124),Z1744,Z1744⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6825 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3390⟩,⟨⟨(R Z941 u27 27),(R Z4845 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1924,Z5846,Z1924,Z1924⟩,⟨Z2678,Z7087,Z2678,Z2678⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3996 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),Z5290,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2078,Z6250,Z2078,Z2078⟩,⟨Z2857,(R (R Z7511 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),Z4406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1453,Z5582,Z1453,Z1453⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6650 u64 64) u128 128),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z666,Z4692,Z666,Z666⟩,⟨Z1797,Z5794,Z1797,Z1797⟩,⟨(R Z2503 u128 128),(R (R Z6900 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3472⟩,⟨⟨(R u4 Z984 4),(R Z4871 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,(R Z5863 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2723 53),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4891 u78 78) u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2009,Z6010,Z2009,Z2009⟩,⟨(R u117 Z2745 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z243,(R (R Z4040 u78 78) u124 124),Z243,Z243⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5525,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z6346 u64 64) u128 128),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z2922 57),Z7610,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4542 u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1530 96),(R Z5690 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2395 u106 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7842 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4772 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1837 4),(R Z5815 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2608,Z6999,Z2608,Z2608⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1116 86),Z5231,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2032,Z6110,Z2032,Z2032⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7387 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨(R u26 Z1291 26),Z5552,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2230,Z6430,Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4614,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,(R (R Z6763 u64 64) u128 128),Z2439,Z2439⟩,Z3351⟩,⟨⟨(R u65 Z843 65),(R Z4820 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1888 53),Z5833,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2661,Z7038,Z2661,Z2661⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,Z5277,Z1137,Z1137⟩,⟨Z2061,Z6178,Z2061,Z2061⟩,⟨(R u53 Z2821 53),Z7468,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4386,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5568,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u42 Z2254 42),Z6562,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3039 121),(R Z7759 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4663 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1762 u106 106),Z5745,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6853 u47 47) u95 95),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3427⟩,⟨⟨(R u91 Z952 91),(R Z4850 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1945 u46 46),(R Z5850 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2693,Z7123,Z2693,Z2693⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4014 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1180 u95 95),(R Z5295 u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2082,Z6274,Z2082,Z2082⟩,⟨(R Z2880 u64 64),(R (R Z7530 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,Z5586,Z1470,Z1470⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6662 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7805 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4697 u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1805,Z5798,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3501⟩,⟨⟨(R u4 Z990 4),(R Z4875 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,(R Z5867 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2727 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R (R Z4880 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,(R Z5872 u124 124),Z1977,Z1977⟩,⟨(R u53 Z2733 53),(R Z7163 u46 46),(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4020 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5305,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u57 Z2095 57),Z6298,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,(R (R Z7560 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4482,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1495 u95 95),Z5658,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2334,(R Z6674 u46 46),Z2334,Z2334⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4706,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1816,(R Z5804 u124 124),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6965,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z4896 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2014,Z6042,Z2014,Z2014⟩,⟨(R u117 Z2752 117),(R Z7274 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4045 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1235,Z5531,Z1235,Z1235⟩,⟨Z2198,Z6377,Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z546,Z4595,Z546,Z546⟩,⟨(R u96 Z1643 96),(R Z5702 u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6719,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3258 u128 128),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4778 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1854 68),(R Z5820 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,Z7014,Z2623,Z2623⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1124 86),Z5249,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2040,Z6142,Z2040,Z2040⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7428,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4234,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1302 26),Z5557,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2238,(R Z6482 u47 47),Z2238,Z2238⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z7704 u64 64) u95 95) u128 128),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4620,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R Z5729 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z6781,Z2444,Z2444⟩,Z3359⟩,⟨⟨(R u26 Z879 26),(R Z4825 u78 78),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u117 Z1907 117),Z5838,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2668,Z7058,Z2668,Z2668⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5283,Z1151,Z1151⟩,⟨Z2068,Z6214,Z2068,Z2068⟩,⟨(R u117 Z2836 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z387,Z4395,Z387,Z387⟩,⟨(R u26 Z1409 26),Z5575,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2273,Z6623,Z2273,Z2273⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7768 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z654,Z4673,Z654,Z654⟩,⟨Z1777,(R Z5750 u124 124),Z1777,Z1777⟩,⟨Z2489,(R Z6870 u46 46),Z2489,Z2489⟩,Z3445⟩,⟨⟨Z966,(R Z4855 u78 78),Z966,Z966⟩,⟨Z1951,Z5855,Z1951,Z1951⟩,⟨(R Z2714 u124 124),Z7131,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z4884 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2000,Z5966,Z2000,Z2000⟩,⟨(R u117 Z2738 117),(R Z7168 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4029 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),Z5309,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2126 121),(R Z6313 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2907 u128 128),Z7567,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4506,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1499 u95 95),Z5673,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2345,Z6682,Z2345,Z2345⟩,⟨Z3203,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),Z4718,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1825 4),(R Z5808 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2581 u58 58),Z6976,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3569⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R u86 Z1104 86),(R Z4900 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2024,Z6077,Z2024,Z2024⟩,⟨(R u53 Z2756 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4198,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5536,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2214 u47 47),(R Z6386 u46 46),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2935 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4606,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5707,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u79 Z2431 79),Z6732,(R u79 Z2431 79),(R u79 Z2431 79)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u79 Z791 79),(R Z4782 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1862 68),(R Z5825 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,(R (R Z7026 u64 64) u128 128),Z2645,Z2645⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1128 86),Z5257,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2052,(R Z6153 u46 46),Z2052,Z2052⟩,⟨(R u53 Z2808 53),(R Z7449 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4250,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u26 Z1313 26) u58 58),Z5561,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩,⟨(R u57 Z3002 57),(R Z7735 u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z606,Z4634,Z606,Z606⟩,⟨(R u42 Z1729 42),Z5734,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2448,(R (R Z6792 u64 64) u128 128),Z2448,Z2448⟩,Z3384⟩,⟨⟨Z917,(R Z4842 u78 78),Z917,Z917⟩,⟨(R u117 Z1914 117),Z5843,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2674,Z7072,Z2674,Z2674⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3993 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1162,Z5287,Z1162,Z1162⟩,⟨Z2073,(R (R Z6230 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 Z2846 117),Z7495,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4402,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5579,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6638 u46 46),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7788 u47 47) u95 95),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z660,(R Z4682 u124 124),Z660,Z660⟩,⟨Z1789,Z5791,Z1789,Z1789⟩,⟨Z2498,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2498,Z2498⟩,Z3469⟩,⟨⟨(R u4 Z978 4),(R Z4868 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1961,Z5859,Z1961,Z1961⟩,⟨(R Z2718 u124 124),(R (R Z7136 u64 64) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),(R Z4888 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2005,Z5986,Z2005,Z2005⟩,⟨(R u117 Z2742 117),Z7191,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4036 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1218,Z5521,Z1218,Z1218⟩,⟨(R u42 Z2151 42),(R Z6334 u46 46),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2911 u128 128),Z7586,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z523,Z4534,Z523,Z523⟩,⟨Z1510,Z5678,Z1510,Z1510⟩,⟨Z2377,(R (R Z6690 u46 46) u47 47),Z2377,Z2377⟩,⟨(R Z3208 u128 128),(R (R Z7837 u46 46) u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4730,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1833 4),Z5812,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2602,Z6990,Z2602,Z2602⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1113 86),Z5224,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2028,(R (R Z6098 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u117 Z2780 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z322 79),Z4212,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1280 121),Z5540,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z6406,Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R Z7678 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4611 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5720,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u79 Z2436 79),Z6740,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3335⟩,⟨⟨Z811,(R Z4817 u78 78),Z811,Z811⟩,⟨(R u53 Z1874 53),Z5830,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2658,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2658,Z2658⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1132,(R Z5265 u124 124),Z1132,Z1132⟩,⟨Z2058,(R (R Z6166 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u53 Z2818 53),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4377,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1387 91),Z5565,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 Z2246 42),(R (R Z6530 u64 64) u128 128),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 Z3036 121),(R (R Z7753 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4653,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1750,Z5742,Z1750,Z1750⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6828 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3422⟩,⟨⟨(R Z942 u27 27),(R (R Z4846 u78 78) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1925,(R Z5847 u124 124),Z1925,Z1925⟩,⟨Z2683,(R Z7091 u46 46),Z2683,Z2683⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4002 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),Z5291,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2079,Z6254,Z2079,Z2079⟩,⟨Z2859,(R Z7518 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,Z5583,Z1458,Z1458⟩,⟨Z2295,Z6654,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z669,Z4693,Z669,Z669⟩,⟨Z1799,Z5795,Z1799,Z1799⟩,⟨(R Z2504 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3488⟩,⟨⟨(R u4 Z986 4),(R Z4872 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z5864,Z1968,Z1968⟩,⟨(R u53 Z2724 53),Z7147,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4892 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2010,(R Z6018 u47 47),Z2010,Z2010⟩,⟨(R u117 Z2747 117),(R Z7244 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4041 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5527,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6350,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u57 Z2926 57),(R Z7615 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4545,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u86 Z1535 86),Z5692,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R (R Z6705 u47 47) u64 64) u128 128),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3233 u64 64),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,(R Z4773 u78 78),Z758,Z758⟩,⟨(R u4 Z1838 4),Z5816,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2609,(R (R Z7000 u64 64) u128 128),Z2609,Z2609⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1117 86),(R Z5232 u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2033,Z6114,Z2033,Z2033⟩,⟨(R u117 Z2784 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4222,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1294 26),Z5553,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2233,(R Z6434 u46 46),Z2233,Z2233⟩,⟨(R u121 Z2943 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4616,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z5724,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2440 79),Z6764,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3352⟩,⟨⟨(R u65 Z845 65),(R Z4821 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1891 53),Z5834,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2663,Z7042,Z2663,Z2663⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1140,Z5278,Z1140,Z1140⟩,⟨Z2064,Z6182,Z2064,Z2064⟩,⟨(R u53 Z2822 53),(R Z7470 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4388,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1391 91),(R Z5569 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u42 Z2255 42),(R (R Z6566 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7760 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4664 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1763 u106 106),Z5746,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2481,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2481,Z2481⟩,Z3428⟩,⟨⟨(R u91 Z954 91),(R Z4851 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1946 u46 46),(R Z5851 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2698,(R Z7124 u46 46),Z2698,Z2698⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4016 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1181 u95 95),Z5296,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2083,(R Z6282 u47 47),Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R Z7533 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,Z4416,Z436,Z436⟩,⟨Z1471,Z5654,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z6666,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7806,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4698 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1808,(R Z5799 u124 124),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3503⟩,⟨⟨(R u68 Z999 68),(R Z4876 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,Z5868,Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z7156,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3783,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R Z4881 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1978,Z5954,Z1978,Z1978⟩,⟨(R u53 Z2735 53),(R Z7164 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4024 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5306,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u121 Z2121 121),Z6302,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2901,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4493,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1496 u95 95),(R Z5660 u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2336,(R Z6677 u47 47),Z2336,Z2336⟩,⟨(R (R Z3183 u46 46) u58 58),(R (R Z7817 u64 64) u128 128),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4710 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1817,Z5805,Z1817,Z1817⟩,⟨Z2560,(R Z6968 u47 47),Z2560,Z2560⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z4897 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,Z6046,Z2016,Z2016⟩,⟨Z2753,(R Z7279 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),(R Z4046 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5533,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2210 u47 47),Z6378,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2932 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4601,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1644 96),Z5704,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2428,Z6725,Z2428,Z2428⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4779 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),Z5821,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,(R (R Z7015 u64 64) u128 128),Z2634,Z2634⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1125 86),Z5250,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2044,Z6146,Z2044,Z2044⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7430 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4238,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u26 Z1305 26),Z5558,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2239,Z6486,Z2239,Z2239⟩,⟨Z2999,(R (R Z7722 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z590 68),Z4622,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,Z5730,Z1706,Z1706⟩,⟨(R u79 Z2445 79),Z6783,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3373⟩,⟨⟨(R Z887 u22 22),(R Z4838 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1909 117),Z5839,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,(R Z7064 u46 46),Z2670,Z2670⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3971,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1152,Z5284,Z1152,Z1152⟩,⟨Z2070,(R Z6218 u46 46),Z2070,Z2070⟩,⟨(R u117 Z2843 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4396,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u26 Z1410 26),Z5576,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2275,(R (R Z6626 u64 64) u128 128),Z2275,Z2275⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7773 u47 47) u95 95),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z655,Z4674,Z655,Z655⟩,⟨Z1782,(R Z5751 u124 124),Z1782,Z1782⟩,⟨Z2491,(R (R Z6873 u64 64) u128 128),Z2491,Z2491⟩,Z3454⟩,⟨⟨Z970,(R (R Z4856 u78 78) u124 124),Z970,Z970⟩,⟨Z1952,Z5856,Z1952,Z1952⟩,⟨Z2715,Z7132,Z2715,Z2715⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z4885 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2001 u47 47),Z5970,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2739 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4030 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1215,(R Z5310 u124 124),Z1215,Z1215⟩,⟨(R u121 Z2128 121),Z6322,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,(R Z7575 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R Z515 u15 15),Z4510,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨Z2346,(R (R Z6685 u64 64) u128 128),Z2346,Z2346⟩,⟨(R Z3205 u128 128),(R Z7833 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4722 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1827 4),Z5809,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2582 u58 58),(R Z6979 u47 47),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1105 86),(R (R Z4901 u78 78) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2025,Z6078,Z2025,Z2025⟩,⟨(R u53 Z2758 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4200,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5537,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2216,Z6394,Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4608,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5717,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2432,Z6733,Z2432,Z2432⟩,Z3319⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4783 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1863 68),Z5827,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2646,(R Z7027 u46 46),Z2646,Z2646⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1129,Z5259,Z1129,Z1129⟩,⟨Z2053,(R Z6157 u47 47),Z2053,Z2053⟩,⟨(R u53 Z2809 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4252,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1369 91),Z5562,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u42 Z2243 42),Z6510,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3010 57),(R Z7739 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z608,(R Z4638 u124 124),Z608,Z608⟩,⟨Z1735,(R Z5735 u124 124),Z1735,Z1735⟩,⟨Z2454,(R (R Z6817 u64 64) u128 128),Z2454,Z2454⟩,Z3385⟩,⟨⟨(R Z938 u27 27),(R Z4843 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1917 117),(R Z5844 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2675,(R Z7078 u46 46),Z2675,Z2675⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3994 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,Z5288,Z1165,Z1165⟩,⟨Z2076,Z6234,Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z7501,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4403,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z5580,Z1447,Z1447⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6642 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z663,Z4686,Z663,Z663⟩,⟨Z1793,Z5792,Z1793,Z1793⟩,⟨(R Z2501 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3470⟩,⟨⟨(R u4 Z980 4),(R Z4869 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,(R Z5860 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2721 53),(R (R Z7141 u46 46) u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),(R Z4889 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2007,Z6002,Z2007,Z2007⟩,⟨(R u117 Z2743 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,(R (R Z4038 u78 78) u124 124),Z225,Z225⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5523,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6337 u47 47),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u57 Z2920 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4538,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u26 Z1519 26),Z5679,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2382,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2382,Z2382⟩,⟨Z3209,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4732,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1834 4),Z5813,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2606,(R (R Z6991 u64 64) u128 128),Z2606,Z2606⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),Z5226,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2029,(R (R Z6100 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u117 Z2781 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z327 79),Z4218,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u26 Z1289 26),Z5541,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2222,Z6418,Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4612 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5721,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u79 Z2437 79),(R Z6744 u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3337⟩,⟨⟨(R u1 Z814 1),(R Z4818 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),Z5831,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2659,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2659,Z2659⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3879,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,Z5266,Z1134,Z1134⟩,⟨Z2059,Z6170,Z2059,Z2059⟩,⟨(R u53 Z2819 53),(R Z7464 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4378,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5566,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2248,Z6546,Z2248,Z2248⟩,⟨(R u121 Z3037 121),Z7754,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4658,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1760 u106 106),Z5743,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6844 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3424⟩,⟨⟨(R u91 Z945 91),(R Z4847 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1928,Z5848,Z1928,Z1928⟩,⟨Z2684,Z7093,Z2684,Z2684⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4004 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,Z5292,Z1178,Z1178⟩,⟨Z2080,Z6266,Z2080,Z2080⟩,⟨Z2871,Z7520,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z428 65),(R Z4410 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,(R Z5584 u124 124),Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6657 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4694,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1802,Z5796,Z1802,Z1802⟩,⟨(R Z2505 u128 128),Z6934,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3498⟩,⟨⟨(R u4 Z987 4),(R (R Z4873 u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1970,Z5865,Z1970,Z1970⟩,⟨(R u53 Z2725 53),(R Z7148 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4893 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2011,Z6022,Z2011,Z2011⟩,⟨(R u117 Z2748 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z250,(R Z4042 u78 78),Z250,Z250⟩,⟨(R u86 Z1224 86),Z5528,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6354,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u57 Z2927 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4547,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5698,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z771,(R Z4775 u78 78),Z771,Z771⟩,⟨(R u68 Z1848 68),Z5817,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2610,(R Z7007 u95 95),Z2610,Z2610⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1118 86),Z5233,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2035,Z6126,Z2035,Z2035⟩,⟨(R u117 Z2785 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4224,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1296 26),Z5554,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2235,Z6442,Z2235,Z2235⟩,⟨(R u121 Z2944 121),Z7692,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4617,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),Z5725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,Z6769,Z2441,Z2441⟩,Z3353⟩,⟨⟨(R u65 Z849 65),(R Z4822 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1900 117),(R Z5835 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,(R Z7050 u47 47),Z2665,Z2665⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1141,Z5280,Z1141,Z1141⟩,⟨Z2065,Z6190,Z2065,Z2065⟩,⟨(R u117 Z2833 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4390,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5570,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u42 Z2258 42),(R (R Z6568 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4666,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1764 u106 106),(R Z5747 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2482,Z6861,Z2482,Z2482⟩,Z3430⟩,⟨⟨Z956,(R Z4852 u78 78),Z956,Z956⟩,⟨(R Z1948 u46 46),Z5852,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2699,(R (R Z7127 u64 64) u128 128),Z2699,Z2699⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4017 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R Z5300 u124 124),Z1182,Z1182⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6286,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2883 u64 64),Z7544,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z440,Z4418,Z440,Z440⟩,⟨Z1472,Z5655,Z1472,Z1472⟩,⟨Z2325,(R (R Z6669 u64 64) u128 128),Z2325,Z2325⟩,⟨Z3158,(R (R Z7807 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z733 79),(R Z4700 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1813,Z5800,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6953,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩,⟨⟨(R u68 Z1002 68),(R Z4877 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,(R Z5869 u124 124),Z1974,Z1974⟩,⟨(R u53 Z2729 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R Z4882 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨(R u53 Z2736 53),Z7165,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4026 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5307 u124 124),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u121 Z2123 121),Z6306,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4498,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1497 u95 95),Z5662,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2342,(R Z6678 u47 47),Z2342,Z2342⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R Z7827 u46 46) u47 47),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4712 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨Z2573,Z6969,Z2573,Z2573⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R Z4898 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2021,Z6054,Z2021,Z2021⟩,⟨(R u53 Z2754 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,(R Z4047 u78 78),Z281,Z281⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5534,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2212 u47 47),Z6379,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2933 121),(R Z7653 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4603,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1646 96),(R Z5705 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2429,(R Z6728 u47 47),Z2429,Z2429⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R Z784 u32 32),(R Z4780 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1859 68),Z5822,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,(R (R Z7021 u64 64) u128 128),Z2635,Z2635⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1126 86),Z5253,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2046,Z6149,Z2046,Z2046⟩,⟨Z2806,(R (R Z7433 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R Z4242 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u26 Z1310 26) u58 58),Z5559,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2240,(R (R Z6490 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z3000 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4624,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,Z5731,Z1712,Z1712⟩,⟨(R u79 Z2446 79),Z6787,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3375⟩,⟨⟨(R u86 Z897 86),(R Z4840 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1911 117),(R Z5840 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2671,(R (R Z7067 u64 64) u128 128),Z2671,Z2671⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3982 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,Z5285,Z1158,Z1158⟩,⟨Z2071,(R Z6222 u47 47),Z2071,Z2071⟩,⟨(R u117 Z2844 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5577,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6630,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7779 u47 47) u95 95),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4678,Z657,Z657⟩,⟨Z1787,Z5752,Z1787,Z1787⟩,⟨Z2493,(R Z6874 u46 46),Z2493,Z2493⟩,Z3456⟩,⟨⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R Z5857 u124 124),Z1954,Z1954⟩,⟨(R Z2716 u124 124),(R Z7133 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3791,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4886 u78 78) u124 124),Z1023,Z1023⟩,⟨(R Z2003 u47 47),Z5974,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2740 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4032 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1216 96),(R Z5311 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u42 Z2138 42),Z6326,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2909 u128 128),Z7576,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4530,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u26 Z1506 26),Z5676,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2347,(R (R Z6686 u64 64) u128 128),Z2347,Z2347⟩,⟨(R Z3206 u128 128),(R Z7834 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4726 u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1828 4),Z5810,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2585 u58 58),Z6980,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3837,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1108 86),(R (R Z4902 u78 78) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2026,Z6082,Z2026,Z2026⟩,⟨(R u53 Z2759 53),Z7297,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4206,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5538,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2217,(R (R Z6398 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R Z7674 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4609 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5718,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2433,Z6734,Z2433,Z2433⟩,Z3323⟩,⟨⟨(R u79 Z793 79),(R Z4814 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1864 68),Z5828,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,(R (R Z7030 u64 64) u128 128),Z2649,Z2649⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1130,Z5260,Z1130,Z1130⟩,⟨Z2055,(R Z6158 u47 47),Z2055,Z2055⟩,⟨(R u53 Z2810 53),(R (R Z7458 u47 47) u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4374,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1375 91),(R Z5563 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u42 Z2244 42),Z6514,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u57 Z3011 57),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z609,Z4642,Z609,Z609⟩,⟨Z1739,Z5736,Z1739,Z1739⟩,⟨Z2472,Z6823,Z2472,Z2472⟩,Z3386⟩,⟨⟨Z940,(R Z4844 u78 78),Z940,Z940⟩,⟨Z1919,Z5845,Z1919,Z1919⟩,⟨Z2677,(R (R Z7081 u64 64) u128 128),Z2677,Z2677⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3995 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,(R Z5289 u124 124),Z1174,Z1174⟩,⟨Z2077,Z6238,Z2077,Z2077⟩,⟨(R u117 Z2848 117),Z7510,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1449,(R Z5581 u124 124),Z1449,Z1449⟩,⟨(R Z2293 u124 124),Z6646,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z664,Z4690,Z664,Z664⟩,⟨Z1796,(R Z5793 u124 124),Z1796,Z1796⟩,⟨Z2502,Z6899,Z2502,Z2502⟩,Z3471⟩,⟨⟨(R u4 Z982 4),(R Z4870 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,(R Z5861 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2722 53),(R Z7143 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4890 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2008,Z6006,Z2008,Z2008⟩,⟨(R u117 Z2744 117),(R Z7234 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R (R Z4039 u78 78) u124 124),Z228,Z228⟩,⟨(R u86 Z1221 86),Z5524,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6342,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u57 Z2921 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4540,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5686,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2388,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2388,Z2388⟩,⟨Z3211,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4770 u78 78),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1836 4),(R Z5814 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2607,Z6995,Z2607,Z2607⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1115 86),Z5230,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R u117 Z2782 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z330,Z4219,Z330,Z330⟩,⟨(R u26 Z1290 26),Z5551,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨(R u121 Z2941 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4613,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1659,(R Z5722 u124 124),Z1659,Z1659⟩,⟨Z2438,(R (R Z6747 u64 64) u128 128),Z2438,Z2438⟩,Z3341⟩,⟨⟨(R u65 Z840 65),(R Z4819 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),(R Z5832 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2660,(R (R Z7036 u64 64) u128 128),Z2660,Z2660⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,Z5267,Z1135,Z1135⟩,⟨Z2060,Z6174,Z2060,Z2060⟩,⟨(R u53 Z2820 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4379,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5567,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u42 Z2253 42),Z6549,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4662 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1761,(R Z5744 u124 124),Z1761,Z1761⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3425⟩,⟨⟨(R u91 Z948 91),(R Z4848 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1937,Z5849,Z1937,Z1937⟩,⟨Z2690,(R (R Z7117 u64 64) u128 128),Z2690,Z2690⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4008 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1179 u95 95),Z5294,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2081,Z6270,Z2081,Z2081⟩,⟨Z2878,(R Z7527 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),Z4413,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R Z5585 u124 124),Z1469,Z1469⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6658 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7800 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4696,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1803,Z5797,Z1803,Z1803⟩,⟨(R Z2506 u128 128),Z6940,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3500⟩,⟨⟨(R u4 Z989 4),(R Z4874 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,(R Z5866 u124 124),Z1971,Z1971⟩,⟨(R u53 Z2726 53),Z7150,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z4894 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2012,(R (R Z6026 u64 64) u128 128),Z2012,Z2012⟩,⟨(R u117 Z2749 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4043 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 Z1226 96),(R Z5529 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R u57 Z2928 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4550,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1568,(R Z5699 u124 124),Z1568,Z1568⟩,⟨(R Z2398 u78 78),(R (R Z6710 u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7848 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z773,(R Z4776 u78 78),Z773,Z773⟩,⟨(R u68 Z1851 68),Z5818,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2611,Z2611⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1119 86),Z5234,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2036,Z6130,Z2036,Z2036⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7397 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4228,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1299 26),Z5555,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2236,Z6450,Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z7693 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4618,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1694 65),Z5727,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2442 79),(R Z6775 u46 46),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3355⟩,⟨⟨Z859,(R (R Z4823 u78 78) u124 124),Z859,Z859⟩,⟨(R u117 Z1903 117),(R Z5836 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,(R (R Z7052 u64 64) u128 128),Z2666,Z2666⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1143,Z5281,Z1143,Z1143⟩,⟨Z2066,Z6206,Z2066,Z2066⟩,⟨(R u117 Z2834 117),(R Z7475 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4393,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5571,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2261,(R Z6577 u95 95),Z2261,Z2261⟩,⟨Z3062,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R Z650 u78 78),Z4668,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨Z2484,(R (R Z6862 u64 64) u128 128),Z2484,Z2484⟩,Z3441⟩,⟨⟨(R u91 Z958 91),(R Z4853 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1949 u46 46),Z5853,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2705,(R Z7128 u95 95),Z2705,Z2705⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4018 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1189,Z5303,Z1189,Z1189⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6290 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2884 u64 64),Z7550,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4420,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨Z1473,Z5656,Z1473,Z1473⟩,⟨Z2328,(R (R Z6670 u64 64) u128 128),Z2328,Z2328⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7813 u46 46),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4701,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1814,Z5801,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6957,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩,⟨⟨(R u68 Z1004 68),(R Z4878 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,(R Z5870 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2731 53),(R Z7159 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32894 ok32894)
