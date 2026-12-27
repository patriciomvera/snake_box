import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s16039 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 17181925396) (lf 90119) (lf 90119)) (node (lf 11745452195) (lf 8560289150480558047288) (lf 11745452195) (lf 11745452195)) (lf 6375989279) (lf 3375425)) (node (node (lf 10403045515) (lf 7305703363693911605260) (lf 10403045515) (lf 10403045515)) (lf 1515673) (lf 136904835916005) (lf 918821194462494750)) (node (node (lf 2214797335) (lf 140748226035732) (lf 2214797335) (lf 2214797335)) (lf 15369543875) (lf 1859795) (lf 1116979577060458526)) (node (node (lf 122606352326807) (lf 1153025968546758682) (lf 122606352326807) (lf 122606352326807)) (lf 14698602707) (lf 141304358953183) (lf 1117004865827897420))) (node (node (node (lf 1597587) (lf 1022435873407041568) (lf 1597587) (lf 1597587)) (node (lf 97318524477583) (lf 140750239793214) (lf 97318524477583) (lf 97318524477583)) (lf 139652943790294) (lf 3342681)) (node (node (lf 81604190059559036492267526) (lf 1044913185855012878) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1126004372998013082) (lf 1941731) (lf 1116988373152940039)) (node (node (lf 50031738740763) (lf 17180622868) (lf 50031738740763) (lf 50031738740763)) (lf 598087) (lf 17114783975) (lf 139646433083436)) (node (node (lf 1335331) (lf 1153024869437767712) (lf 1335331) (lf 1335331)) (lf 122610110881943) (lf 3514795) (lf 1035945569556414550))) (node (node (node (lf 1237127) (lf 1130531062167699512) (lf 1237127) (lf 1237127)) (lf 7583703081) (lf 827491) (lf 3424615)) (node (node (lf 139277) (lf 1153012773601722382) (lf 139277) (lf 139277)) (lf 34638576082975) (lf 8389501029) (lf 138547525812302)) (node (node (lf 10805797005) (lf 6789194535126662774806) (lf 10805797005) (lf 10805797005)) (lf 6107521035) (lf 141303956185273) (lf 963865985285799982)) (node (node (lf 88859811084653856798556166) (lf 6789194543922755797030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12691900403601495359512) (lf 3244303) (lf 1135033558256975974))) (node (node (node (lf 1646725) (lf 6493893502061884063756) (lf 1646725) (lf 1646725)) (lf 16577454265) (lf 108203214782563847118798918) (lf 3219847)) (node (node (lf 14161240211) (lf 891790797719519246) (lf 14161240211) (lf 14161240211)) (lf 4228358177) (lf 16040911023) (lf 6862972508620426952734)) (node (node (lf 52229017165839) (lf 999881586957320214) (lf 52229017165839) (lf 52229017165839)) (lf 5302181903) (lf 68727329366109) (lf 1035930176393625658)) (node (node (lf 7046832169) (lf 1153025970023153712) (lf 7046832169) (lf 7046832169)) (lf 1126021967331803290) (lf 3260709) (lf 1022399588314824718)))) (node (node (node (node (lf 286731) (lf 140754333909014) (lf 286731) (lf 286731)) (node (lf 12550758539) (lf 1153029269363392572) (lf 12550758539) (lf 12550758539)) (lf 52232909938719) (lf 3178821)) (node (node (lf 7453250302387237781643) (lf 1153018271025725452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16711622825) (lf 1049465172316979368) (lf 86868935032839)) (node (node (lf 3825410069) (lf 972874282441244692) (lf 3825410069) (lf 3825410069)) (lf 8412634141899923931268) (lf 8389566565) (lf 963865983540641836)) (node (node (lf 87421577519247) (lf 8560036935707285307424) (lf 87421577519247) (lf 87421577519247)) (lf 1769682) (lf 9445881521099734106334) (lf 1144031961552699470))) (node (node (node (lf 172037) (lf 1130531060557086752) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 1153043563551637572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 139652943757470) (lf 3473755)) (node (node (lf 96217938911371) (lf 6493929531958414721038) (lf 96217938911371) (lf 96217938911371)) (lf 68723570860077) (lf 2056431) (lf 112159246368844)) (node (node (lf 10671579283) (lf 5903651740395191353366) (lf 10671579283) (lf 10671579283)) (lf 860233) (lf 2023655) (lf 125351842578476)) (node (node (lf 1017906985415508131) (lf 8191246169420499304480) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 122609976631447) (lf 3211529) (lf 1144031961552912470))) (node (node (node (lf 335879) (lf 140754334236734) (lf 335879) (lf 335879)) (lf 11879694504) (lf 1859779) (lf 3391851)) (node (node (lf 10805715087) (lf 7969786151448175050766) (lf 10805715087) (lf 10805715087)) (lf 12819325103) (lf 7315497005) (lf 119855828041818)) (node (node (lf 10738679948) (lf 8191147084731138834454) (lf 10738679948) (lf 10738679948)) (lf 14698504387) (lf 1153058410315186360) (lf 1135002771931398190)) (node (node (lf 15503515811) (lf 1153022670817132582) (lf 15503515811) (lf 15503515811)) (lf 16711884953) (lf 3227925) (lf 1144050653250650224))) (node (node (node (lf 1384601) (lf 1044912086343385100) (lf 1384601) (lf 1384601)) (lf 12819161239) (lf 128108608413863) (lf 3441021)) (node (node (lf 151734215417860) (lf 999877188910809102) (lf 151734215417860) (lf 151734215417860)) (lf 4094107697) (lf 958547) (lf 9371783745845017919518)) (node (node (lf 34636696870927) (lf 1153043560464629782) (lf 34636696870927) (lf 34636696870927)) (lf 7583948877) (lf 14020088513050138345532) (lf 963882476215320652)) (node (node (lf 12416524455) (lf 972874282710007856) (lf 12416524455) (lf 12416524455)) (lf 8389369947) (lf 3309863) (lf 1022421578547707918)))) (node (node (node (node (lf 1138821) (lf 1130531060154433562) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1153040264479834172) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 69825364418639) (lf 3178833)) (node (node (lf 9887797121270329483268) (lf 1153025967607234572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 94905178124558541550665754) (lf 909421) (lf 95666571690028)) (node (node (lf 5973155865) (lf 140749299908628) (lf 5973155865) (lf 5973155865)) (lf 56630687948871) (lf 8121147479) (lf 102262098051116)) (node (node (lf 8191210140077751713934) (lf 792721501521838112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 52232775720983) (lf 141304359002361) (lf 1135032458745249870))) (node (node (node (lf 1351813) (lf 140754334023716) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 1153049061244076102) (lf 1450033) (lf 1450033)) (lf 778329) (lf 3375457)) (node (node (lf 783713206245908614) (lf 5903651735997144842254) (lf 783713206245908614) (lf 783713206245908614)) (lf 2072765) (lf 1859755) (lf 119855827861582)) (node (node (lf 12550627475) (lf 6125039690877872898070) (lf 12550627475) (lf 12550627475)) (lf 14564270277) (lf 13872496543863466164312) (lf 139646433361964)) (node (node (lf 10773348923201055662084) (lf 1153040262600785952) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 135804116066455) (lf 3326217) (lf 1135026961187209306))) (node (node (node (lf 598041) (lf 1044959921408114758) (lf 598041) (lf 598041)) (lf 3959840803) (lf 107598678076773038304280612) (lf 3359091)) (node (node (lf 11879587985) (lf 1153018271159943182) (lf 11879587985) (lf 11879587985)) (lf 140200551866527) (lf 7584211047) (lf 126451354222599)) (node (node (lf 1302559) (lf 846759199492243478) (lf 1302559) (lf 1302559)) (lf 6241755149) (lf 1040507) (lf 981886979388588090)) (node (node (lf 2751782949) (lf 1044926379995136038) (lf 2751782949) (lf 2751782949)) (lf 104576584825608357357961290) (lf 3162391) (lf 1022405085738827788))) (node (node (node (lf 1138699) (lf 6493947545257412608012) (lf 1138699) (lf 1138699)) (lf 104465954029718) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 10256524826167014998022) (lf 720658405899026452) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1441185969646010400) (lf 974899) (lf 1134993975838097438)) (node (node (lf 52231030431759) (lf 8191075029336124031002) (lf 52231030431759) (lf 52231030431759)) (lf 925769) (lf 140754468946108) (lf 112157702864972)) (node (node (lf 15637749925) (lf 140749300269104) (lf 15637749925) (lf 15637749925)) (lf 6376087639) (lf 3211569) (lf 140752723230734)))) (node (node (node (node (lf 1597575) (lf 1022418281220735008) (lf 1597575) (lf 1597575)) (node (lf 34637904994319) (lf 1153049060572987452) (lf 34637904994319) (lf 34637904994319)) (lf 140202699612375) (lf 3408215)) (node (node (lf 918813498284261508) (lf 140746884349964) (lf 918813498284261508) (lf 918813498284261508)) (lf 105016045559963) (lf 909355) (lf 9060614188)) (node (node (lf 12416458905) (lf 1044939574134423572) (lf 12416458905) (lf 12416458905)) (lf 1035945575462789254) (lf 17114800375) (lf 112157702848556)) (node (node (lf 270353) (lf 8560118000500578123808) (lf 270353) (lf 270353)) (lf 103367511432038389123694614) (lf 17249059064) (lf 138546787516494))) (node (node (node (lf 188423) (lf 1044959919931719728) (lf 188423) (lf 188423)) (node (lf 3288703017) (lf 1153049062452035672) (lf 3288703017) (lf 3288703017)) (lf 6241853473) (lf 3391845)) (node (node (lf 3288473615) (lf 6493974567954688507918) (lf 3288473615) (lf 3288473615)) (lf 8523341883) (lf 9224444023323630321834) (lf 8926396494)) (node (node (lf 14698373275) (lf 8191075027137100775446) (lf 14698373275) (lf 14698373275)) (lf 5302231115) (lf 141303956299993) (lf 837765195719196718)) (node (node (lf 1368103) (lf 1153049058693939232) (lf 1368103) (lf 1368103)) (lf 1777753) (lf 3260685) (lf 1117018059967430756))) (node (node (node (lf 1253511) (lf 17181728860) (lf 1253511) (lf 1253511)) (lf 1507492) (lf 1062977070778040516) (lf 3424633)) (node (node (lf 1812111379) (lf 855762000700489742) (lf 1812111379) (lf 1812111379)) (lf 140200551768223) (lf 8523735119) (lf 1144052852877934716)) (node (node (lf 18144022421519) (lf 8560145016600784257046) (lf 18144022421519) (lf 18144022421519)) (lf 112713499443340) (lf 2089211) (lf 1135009369000886330)) (node (node (lf 3288670245) (lf 1153022671488221232) (lf 3288670245) (lf 3288670245)) (lf 104576584825607806998102042) (lf 3277083) (lf 1022439170599796748))) (node (node (node (lf 9597722763) (lf 6494001588452941152268) (lf 9597722763) (lf 9597722763)) (lf 135252682260630) (lf 57731273498665) (lf 3473791)) (node (node (lf 14429708439) (lf 1044919782924828692) (lf 14429708439) (lf 14429708439)) (lf 14161600707) (lf 2023651) (lf 981871587702292510)) (node (node (lf 88521357615247) (lf 8560117997202043240474) (lf 88521357615247) (lf 88521357615247)) (lf 1761491) (lf 14093884496544902529086) (lf 981896876469731404)) (node (node (lf 1400875) (lf 1153024871048380472) (lf 1400875) (lf 1400875)) (lf 6376054863) (lf 3473723) (lf 124807857881108))))) (node (node (node (node (node (lf 155655) (lf 1022405086409916438) (lf 155655) (lf 155655)) (node (lf 12550791339) (lf 1153043562746331192) (lf 12550791339) (lf 12550791339)) (lf 8523603999) (lf 3408193)) (node (node (lf 13624270987) (lf 7969786150348663422988) (lf 13624270987) (lf 13624270987)) (lf 2039993) (lf 136904835899561) (lf 86870478929950)) (node (node (lf 3825410071) (lf 828759092217905172) (lf 3825410071) (lf 3825410071)) (lf 13758963909) (lf 137455464104146) (lf 1134993975838375966)) (node (node (lf 105014166282383) (lf 1153043560733065242) (lf 105014166282383) (lf 105014166282383)) (lf 14698569923) (lf 141304358953151) (lf 1135019264605814860))) (node (node (node (lf 1597603) (lf 124805307924512) (lf 1597603) (lf 1597603)) (node (lf 131403384938639) (lf 1153043563148984382) (lf 131403384938639) (lf 131403384938639)) (lf 122610177982622) (lf 3359067)) (node (node (lf 81605370651179753903570950) (lf 140747017977870) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1548349) (lf 2056429) (lf 102263641718842)) (node (node (lf 50031738707987) (lf 1044957166320730132) (lf 50031738707987) (lf 50031738707987)) (lf 5973286983) (lf 17114783959) (lf 981902372551442476)) (node (node (lf 2617548835) (lf 855771896305139744) (lf 2617548835) (lf 2617548835)) (lf 119311441649815) (lf 3547567) (lf 9298194958719975735382))) (node (node (node (lf 1368199) (lf 140754334187576) (lf 1368199) (lf 1368199)) (lf 7583703057) (lf 843875) (lf 3457383)) (node (node (lf 270353) (lf 6789194530728616263694) (lf 270353) (lf 270353)) (lf 69823216705583) (lf 7315693645) (lf 139647037456462)) (node (node (lf 12684894363) (lf 7010555464011580047382) (lf 12684894363) (lf 12684894363)) (lf 13758980291) (lf 141303956054201) (lf 981880383795314734)) (node (node (lf 10847144904496058220550) (lf 8560081975002093977638) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14564384969) (lf 3260687) (lf 1144040757645934694))) (node (node (node (lf 1253521) (lf 1152999579327774732) (lf 1253521) (lf 1253521)) (lf 12416508055) (lf 108203214782563297027211302) (lf 3375485)) (node (node (lf 115459056910483) (lf 8191246159524894654478) (lf 115459056910483) (lf 115459056910483)) (lf 4228325425) (lf 17114718383) (lf 783713204097630238)) (node (node (lf 17044242358287) (lf 1044917583902113814) (lf 17044242358287) (lf 17044242358287)) (lf 6375989263) (lf 14020088513050675347548) (lf 1116994970223247418)) (node (node (lf 7046897705) (lf 882802290162434096) (lf 7046897705) (lf 7046897705)) (lf 1126020317460381850) (lf 3309861) (lf 1022401787338113038)))) (node (node (node (node (lf 548875) (lf 1022405086678351898) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 8560181066288524214332) (lf 33538393350181) (lf 33538393350181)) (lf 69825364451407) (lf 3227973)) (node (node (lf 1155085) (lf 8560117989505461846028) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 9150634525732254580904) (lf 86870479208478)) (node (node (lf 5972893717) (lf 96763197653012) (lf 5972893717) (lf 5972893717)) (lf 1630279) (lf 2023543) (lf 981880382318559276)) (node (node (lf 105014032031895) (lf 1153012774809681952) (lf 105014032031895) (lf 105014032031895)) (lf 1720516) (lf 9445881521099734106302) (lf 119854284357710))) (node (node (node (lf 303109) (lf 140752723378208) (lf 303109) (lf 303109)) (node (lf 8781505959783715651726) (lf 1153049061109858372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6376104025) (lf 3490139)) (node (node (lf 6420178585566483398790) (lf 675618015605342222) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8389107757) (lf 1958091) (lf 112159246647372)) (node (node (lf 10671579275) (lf 6493947550754970746902) (lf 10671579275) (lf 10671579275)) (lf 13490512069) (lf 2023639) (lf 126451354222636)) (node (node (lf 1351717) (lf 8560181050895361425440) (lf 1351717) (lf 1351717)) (lf 118211661586583) (lf 3227913) (lf 1026940569324912730))) (node (node (node (lf 598023) (lf 1022435875957178438) (lf 598023) (lf 598023)) (lf 11879694480) (lf 1859747) (lf 3457387)) (node (node (lf 11879456911) (lf 792711605917188110) (lf 11879456911) (lf 11879456911)) (lf 12819325087) (lf 16980484325) (lf 1144034161180262490)) (node (node (lf 12617777306) (lf 1153018271696814102) (lf 12617777306) (lf 12617777306)) (lf 1679437) (lf 1153058410315055288) (lf 1144009971320356910)) (node (node (lf 15503581351) (lf 8560136018197622521894) (lf 15503581351) (lf 15503581351)) (lf 1117012018962432152) (lf 3277077) (lf 1144052852273938544))) (node (node (node (lf 1646745) (lf 140746883760140) (lf 1646745) (lf 1646745)) (lf 16577454247) (lf 9076870068535266394310) (lf 3473789)) (node (node (lf 1237015) (lf 140747018567694) (lf 1237015) (lf 1237015)) (lf 4094107681) (lf 958515) (lf 918821192918990878)) (node (node (lf 52228882915343) (lf 1153049058022850582) (lf 52228882915343) (lf 52228882915343)) (lf 925775) (lf 114852565098911132447113276) (lf 981896874993238092)) (node (node (lf 15637749927) (lf 8191327243009885143088) (lf 15637749927) (lf 15637749927)) (lf 68725718605901) (lf 3375405) (lf 1022425976594284558)))) (node (node (node (node (lf 1138823) (lf 1022407286104293408) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 999902477678247996) (lf 1433647) (lf 1433647)) (lf 52232641437727) (lf 3211601)) (node (node (lf 9731940491) (lf 1153029266142167052) (lf 9731940491) (lf 9731940491)) (lf 94905178124558541550600218) (lf 893003) (lf 9060335660)) (node (node (lf 10805780631) (lf 1044936275599491092) (lf 10805780631) (lf 10805780631)) (lf 963880284776317062) (lf 8523800679) (lf 1144016568389681196)) (node (node (lf 1318945) (lf 8191147090228696973344) (lf 1318945) (lf 1318945)) (lf 48934106488855) (lf 141304291885304) (lf 126451354222670))) (node (node (node (lf 1613957) (lf 124805710577702) (lf 1613957) (lf 1613957)) (node (lf 3288719405) (lf 1044953867785830488) (lf 3288719405) (lf 3288719405)) (lf 6376071201) (lf 3408225)) (node (node (lf 783713206178758790) (lf 6493947546356924235790) (lf 783713206178758790) (lf 783713206178758790)) (lf 1564735) (lf 2056395) (lf 125353386082382)) (node (node (lf 14698111123) (lf 6493974572352735019030) (lf 14698111123) (lf 14698111123)) (lf 15638012101) (lf 13872496543863466164280) (lf 1144052852273938476)) (node (node (lf 15369281699) (lf 999887084515459104) (lf 15369281699) (lf 15369281699)) (lf 9076798002144061571222) (lf 3178765) (lf 1144034160576168026))) (node (node (node (lf 598057) (lf 1044959922616074328) (lf 598057) (lf 598057)) (lf 12685090981) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 792721505079378060) (lf 1153022669206519822) (lf 792721505079378060) (lf 792721505079378060)) (lf 12819226783) (lf 8523751535) (lf 138547525812336)) (node (node (lf 18144022454295) (lf 8560136009401529499670) (lf 18144022454295) (lf 18144022454295)) (lf 51132458639373) (lf 1007707) (lf 1026922976333381690)) (node (node (lf 3288670247) (lf 1153049059096592422) (lf 3288670247) (lf 3288670247)) (lf 104576584825608357357961242) (lf 3211543) (lf 1130500272888872972))) (node (node (node (lf 1006739467) (lf 6493974566855176880140) (lf 1006739467) (lf 1006739467)) (lf 135252682408102) (lf 1908841) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 792716001010696212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1441185969645944864) (lf 811059) (lf 8043744273325080887326)) (node (node (lf 86441664369572614550798358) (lf 8560036932408750424090) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12396716463577138528272) (lf 139105000063164) (lf 1135019264605536332)) (node (node (lf 12416589993) (lf 1153043562209460272) (lf 12416589993) (lf 12416589993)) (lf 6376087631) (lf 3309881) (lf 140754333843470)))) (node (node (node (node (lf 1335435) (lf 1022420480244023328) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 1153030369009254462) (lf 34637770711055) (lf 34637770711055)) (lf 122610245099679) (lf 3424599)) (node (node (lf 1171471) (lf 1153043559793541132) (lf 1171471) (lf 1171471)) (lf 1126004373065261226) (lf 614443) (lf 138547525812268)) (node (node (lf 14563942553) (lf 140750239547412) (lf 14563942553) (lf 14563942553)) (lf 1035945575395639430) (lf 16712130791) (lf 119852807864364)) (node (node (lf 10805829785) (lf 1153022670414479392) (lf 10805829785) (lf 10805829785)) (lf 122610110882003) (lf 17249042680) (lf 981902374027870294))) (node (node (node (lf 319495) (lf 140754334122032) (lf 319495) (lf 319495)) (node (lf 62125695672361) (lf 140752387293276) (lf 62125695672361) (lf 62125695672361)) (lf 761889) (lf 3424613)) (node (node (lf 139279) (lf 720654011879129102) (lf 139279) (lf 139279)) (lf 4228243487) (lf 1941613) (lf 7516831751)) (node (node (lf 102815008776339) (lf 8560009908611962896406) (lf 102815008776339) (lf 102815008776339)) (lf 6107537483) (lf 136905775456473) (lf 9371783754641110941742)) (node (node (lf 56628003282983) (lf 1153018272636338212) (lf 56628003282983) (lf 56628003282983)) (lf 8120901719) (lf 3326221) (lf 1135032458745348196))) (node (node (node (lf 1384583) (lf 17181925468) (lf 1384583) (lf 1384583)) (lf 1540260) (lf 1062975421309026468) (lf 3449251)) (node (node (lf 1812127763) (lf 8191210130727875624974) (lf 1812127763) (lf 1812127763)) (lf 1144019321196232862) (lf 8523735087) (lf 783713199668428830)) (node (node (lf 34636831121431) (lf 1153025968278323222) (lf 34636831121431) (lf 34636831121431)) (lf 129756131049612) (lf 2056411) (lf 963872582355566650)) (node (node (lf 3825541157) (lf 846773493143404592) (lf 3825541157) (lf 3825541157)) (lf 122610245066907) (lf 3408159) (lf 140752723214348))) (node (node (node (lf 10403029131) (lf 8560036924712169029644) (lf 10403029131) (lf 10403029131)) (lf 1515577) (lf 66528037642343) (lf 3506559)) (node (node (lf 7895918115861830975622) (lf 792721498568917012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1613893) (lf 2023635) (lf 9371927861033094037534)) (node (node (lf 122606352326811) (lf 1153024869035114522) (lf 122606352326811) (lf 122606352326811)) (lf 1794259) (lf 14093884496544902398014) (lf 9371927886321861476428)) (node (node (lf 3154485291) (lf 8560145035292481929272) (lf 3154485291) (lf 3154485291)) (lf 8523604055) (lf 3506491) (lf 15234465812))))) (node (node (node (node (node (lf 548871) (lf 1022425977131155478) (lf 548871) (lf 548871)) (node (lf 11745452171) (lf 1153049060304551992) (lf 11745452171) (lf 11745452171)) (lf 52232909938767) (lf 3522881)) (node (node (lf 11476885643) (lf 792710506405560332) (lf 11476885643) (lf 11476885643)) (lf 16711622825) (lf 1117020816129425608) (lf 981871589245796382)) (node (node (lf 5972893719) (lf 855780690384781332) (lf 5972893719) (lf 5972893719)) (lf 15369576645) (lf 8389599349) (lf 1144001175227334686)) (node (node (lf 122606352326799) (lf 1153049058291286042) (lf 122606352326799) (lf 122606352326799)) (lf 14698569875) (lf 141304358887615) (lf 981902372551442510))) (node (node (node (lf 7158066364012550996100) (lf 1022439171941974048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 1153049060707205182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1144036915530088606) (lf 3391835)) (node (node (lf 81605370723237347941498886) (lf 5682272792713718054926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094124077) (lf 1941707) (lf 102263641997370)) (node (node (lf 10404224882845061103626) (lf 140752387293204) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 598085) (lf 2089207) (lf 117655261069356)) (node (node (lf 11208532131) (lf 8560145022098342395936) (lf 11208532131) (lf 11208532131)) (lf 135804250415255) (lf 3383707) (lf 1117010363386036310))) (node (node (node (lf 1630343) (lf 1022425979681292348) (lf 1630343) (lf 1630343)) (lf 91882494582086001678942224) (lf 1876195) (lf 3309929)) (node (node (lf 401425) (lf 7231916388498450808846) (lf 401425) (lf 401425)) (lf 69823216705567) (lf 8389501005) (lf 119854284357637)) (node (node (lf 12684845197) (lf 7969786155846221561878) (lf 12684845197) (lf 12684845197)) (lf 14698520779) (lf 136904835801273) (lf 1035923579323858990)) (node (node (lf 10847144907794660253702) (lf 1153018272770555942) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 16711885015) (lf 3178773) (lf 9298276032309361573990))) (node (node (node (lf 1384593) (lf 720652908340871180) (lf 1384593) (lf 1384593)) (lf 16577405095) (lf 131407277777095) (lf 3391869)) (node (node (lf 1243006692703223812) (lf 1153030365788028942) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 4228325409) (lf 7584161841) (lf 9371729702649489375262)) (node (node (lf 34636696870935) (lf 140747555438614) (lf 34636696870935) (lf 34636696870935)) (lf 52232104501263) (lf 14020088513050675347516) (lf 1135009369001164858)) (node (node (lf 11342766245) (lf 1153029268558086192) (lf 11342766245) (lf 11342766245)) (lf 9224371956382669815962) (lf 3162407) (lf 1022405085873045518)))) (node (node (node (node (lf 286739) (lf 1022425977399590938) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1153030368875036732) (lf 26941055082509) (lf 26941055082509)) (lf 52232909873183) (lf 3260741)) (node (node (lf 9887652990688889487364) (lf 1153024868095590412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 34638710399003) (lf 1117020816129196200) (lf 1134993976576671774)) (node (node (lf 3825475609) (lf 999895880608120852) (lf 3825475609) (lf 3825475609)) (lf 56630687899719) (lf 8523817079) (lf 1135002771930857516)) (node (node (lf 122606218076311) (lf 6789194540624220913696) (lf 122606218076311) (lf 122606218076311)) (lf 1769668) (lf 9445881521099733975230) (lf 1135026961187029070))) (node (node (node (lf 565253) (lf 140754333990944) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 999907975236386886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 778333) (lf 3539291)) (node (node (lf 711647915559436422) (lf 8191029986742780477454) (lf 711647915559436422) (lf 711647915559436422)) (lf 1548475) (lf 1958059) (lf 1144026464598868044)) (node (node (lf 12550660251) (lf 8191048005539336503318) (lf 12550660251) (lf 12550660251)) (lf 14564270279) (lf 2039929) (lf 136347495825452)) (node (node (lf 10773096719422698307588) (lf 1153030366995988512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 135804653068487) (lf 3260681) (lf 1035947768579670106))) (node (node (node (lf 335889) (lf 124807858061382) (lf 335889) (lf 335889)) (lf 97318457376912) (lf 1876069) (lf 3285391)) (node (node (lf 10805715085) (lf 8191147080333092323342) (lf 10805715085) (lf 10805715085)) (lf 17114325179) (lf 15906676941) (lf 125351842578439)) (node (node (lf 12617728140) (lf 8560117995003019984918) (lf 12617728140) (lf 12617728140)) (lf 6241755205) (lf 1121531562716496056) (lf 918836583800078394)) (node (node (lf 8486285992611741450374) (lf 1153024869840420902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794139) (lf 3293461) (lf 1022399588180606988))) (node (node (node (lf 1646761) (lf 6493929530858903093260) (lf 1646761) (lf 1646761)) (lf 16577454231) (lf 9076870068535266394278) (lf 3506557)) (node (node (lf 47830836387863) (lf 1153043559927758862) (lf 47830836387863) (lf 47830836387863)) (lf 4094042145) (lf 974947) (lf 86868935426078)) (node (node (lf 34636696838159) (lf 7010483408616565243930) (lf 34636696838159) (lf 34636696838159)) (lf 7583932489) (lf 141304224653501) (lf 1026932871938031692)) (node (node (lf 11879653541) (lf 1153040263674527792) (lf 11879653541) (lf 11879653541)) (lf 8389369933) (lf 3408175) (lf 124804099964942)))) (node (node (node (node (lf 1204359) (lf 1022408385615937568) (lf 1204359) (lf 1204359)) (node (lf 34637904994343) (lf 140750105575484) (lf 34637904994343) (lf 34637904994343)) (lf 69825364418591) (lf 3244369)) (node (node (lf 13758472331) (lf 1153030365653811212) (lf 13758472331) (lf 13758472331)) (lf 94905178115550791936065562) (lf 892971) (lf 119855827861548)) (node (node (lf 12416393367) (lf 1044938474622779412) (lf 12416393367) (lf 12416393367)) (lf 1035937878814244998) (lf 8523800663) (lf 112155421147180)) (node (node (lf 270367) (lf 8560081971703559094304) (lf 270367) (lf 270367)) (lf 52232641372183) (lf 141304291885304) (lf 1135033558256894030))) (node (node (node (lf 1105927) (lf 140754334040102) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 140751984623704) (lf 3288719401) (lf 3288719401)) (lf 778273) (lf 3490145)) (node (node (lf 1187857) (lf 7010456380421731205134) (lf 1187857) (lf 1187857)) (lf 4228341807) (lf 2056363) (lf 126452897726542)) (node (node (lf 12550627467) (lf 6789122477532624715798) (lf 12550627467) (lf 12550627467)) (lf 15638143177) (lf 13872496543863466033208) (lf 837765193437495342)) (node (node (lf 15369314469) (lf 140748226527264) (lf 15369314469) (lf 15369314469)) (lf 9076770979996205891734) (lf 3195149) (lf 1035953266137808996))) (node (node (node (lf 79791760605869320014184452) (lf 124809468690524) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12617973924) (lf 130307766132901) (lf 3375481)) (node (node (lf 1204243) (lf 846754801445732366) (lf 1204243) (lf 1204243)) (lf 17114325167) (lf 8523735143) (lf 139647037456496)) (node (node (lf 18144022454287) (lf 1153024868766679062) (lf 18144022454287) (lf 18144022454287)) (lf 112713566560397) (lf 1007675) (lf 1035930175722340410)) (node (node (lf 3825541159) (lf 828759094633889840) (lf 3825541159) (lf 3825541159)) (lf 104576584825608357357895706) (lf 3162395) (lf 1022421578413490188))) (node (node (node (lf 1812045835) (lf 1153009474932572172) (lf 1812045835) (lf 1812045835)) (lf 135252682408086) (lf 62129454243941) (lf 3408255)) (node (node (lf 10256777027746147745798) (lf 828744798566531092) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4765294659) (lf 679987) (lf 963857189192777758)) (node (node (lf 86441664369572614550798350) (lf 8560081968405024210970) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1728595) (lf 2089087) (lf 1144026463994495052)) (node (node (lf 15637815465) (lf 1153049059767681072) (lf 15637815465) (lf 15637815465)) (lf 8523604059) (lf 3359035) (lf 124805307432980)))) (node (node (node (node (lf 1597579) (lf 1022421579755667488) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 1153040264614051902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 140202699612319) (lf 3473751)) (node (node (lf 25840603750411) (lf 1153049057351761932) (lf 25840603750411) (lf 25840603750411)) (lf 1126004373065261210) (lf 109412288176133264657432618) (lf 139647037456428)) (node (node (lf 14564139161) (lf 1044953867785797652) (lf 14564139161) (lf 14564139161)) (lf 1646665) (lf 16712130775) (lf 125351037091884)) (node (node (lf 10805829777) (lf 846764697050382368) (lf 10805829777) (lf 10805829777)) (lf 119311441748119) (lf 3162371) (lf 9371927891819419615318))) (node (node (node (lf 581639) (lf 124806918537272) (lf 581639) (lf 581639)) (node (lf 3288702993) (lf 140753058463836) (lf 3288702993) (lf 3288702993)) (lf 729121) (lf 3457381)) (node (node (lf 2214731789) (lf 8191075022739054264334) (lf 2214731789) (lf 2214731789)) (lf 8523341871) (lf 8389533805) (lf 9060614222)) (node (node (lf 102815008776331) (lf 1153009475603660822) (lf 102815008776331) (lf 102815008776331)) (lf 6107553867) (lf 136905775325369) (lf 918829989012013102)) (node (node (lf 56628003266595) (lf 1153043561404153892) (lf 56628003266595) (lf 56628003266595)) (lf 5973401625) (lf 3162383) (lf 9298276031209849946212))) (node (node (node (lf 1646727) (lf 140754334498910) (lf 1646727) (lf 1646727)) (lf 12819308711) (lf 1892455) (lf 3473785)) (node (node (lf 10403111059) (lf 1153025967741452302) (lf 10403111059) (lf 10403111059)) (lf 4228358201) (lf 7449731119) (lf 86866653446174)) (node (node (lf 52229017165847) (lf 1153030366324899862) (lf 52229017165847) (lf 52229017165847)) (lf 129756131000460) (lf 2056379) (lf 981886980865081402)) (node (node (lf 7046766629) (lf 1153024870511509552) (lf 7046766629) (lf 7046766629)) (lf 1126021967331868874) (lf 3490079) (lf 140754333827084))) (node (node (node (lf 11476770955) (lf 6789194529629104635916) (lf 11476770955) (lf 11476770955)) (lf 1405189058262794264) (lf 66528037642341) (lf 3539327)) (node (node (lf 1253401) (lf 828750296124751892) (lf 1253401) (lf 1253401)) (lf 11953832472922519257092) (lf 2056419) (lf 1026907583976079390)) (node (node (lf 88521357582479) (lf 7969849208440028119066) (lf 88521357582479) (lf 88521357582479)) (lf 1728707) (lf 14093884496544365527102) (lf 1026932872743518284)) (node (node (lf 3959791659) (lf 1153025970560024632) (lf 3959791659) (lf 3959791659)) (lf 6376054815) (lf 3522875) (lf 127558583386132))))) (node (node (node (node (node (lf 155659) (lf 124804636835862) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 1153025970828460092) (lf 12550758563) (lf 12550758563)) (lf 69825364451415) (lf 3547567)) (node (node (lf 13624369291) (lf 8560081960708442816524) (lf 13624369291) (lf 13624369291)) (lf 16711622809) (lf 1117020816129425576) (lf 86868935032837)) (node (node (lf 2214797333) (lf 891809487940616212) (lf 2214797333) (lf 2214797333)) (lf 15369609413) (lf 8121131109) (lf 918829986595848236)) (node (node (lf 122608365609119) (lf 8191102054232423186464) (lf 122608365609119) (lf 122608365609119)) (lf 14564352197) (lf 141304358756543) (lf 117655261069390))) (node (node (node (lf 106501) (lf 1044959918857977888) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 140750642446404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 139652943790238) (lf 3440987)) (node (node (lf 81605370723245044522893318) (lf 5903633721598635327502) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 8389107771) (lf 1941675) (lf 1144016568994218042)) (node (node (lf 10404368998033136959498) (lf 140753058463764) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 729161) (lf 16577781975) (lf 119854284357676)) (node (node (lf 11476967587) (lf 1153025968949411872) (lf 11476967587) (lf 11476967587)) (lf 122609976631495) (lf 3178761) (lf 1135024762163953750))) (node (node (node (lf 204807) (lf 140754334220348) (lf 204807) (lf 204807)) (lf 97318457376912) (lf 1892579) (lf 3359083)) (node (node (lf 9731956877) (lf 7305703364793423233038) (lf 9731956877) (lf 9731956877)) (lf 69823216607263) (lf 8389500973) (lf 119854284357639)) (node (node (lf 12684894349) (lf 792716003963699222) (lf 12684894349) (lf 12684894349)) (lf 13758980235) (lf 1153058410315186392) (lf 1116988373153480750)) (node (node (lf 11745419427) (lf 8560118003799113007142) (lf 11745419427) (lf 11745419427)) (lf 16711885001) (lf 3195157) (lf 1135043453861691504))) (node (node (node (lf 1646737) (lf 792710503452540940) (lf 1646737) (lf 1646737)) (lf 16577405079) (lf 131407277777063) (lf 3416479)) (node (node (lf 151734014066692) (lf 1153040261392826382) (lf 151734014066692) (lf 151734014066692)) (lf 4228259873) (lf 974965) (lf 837756399626174494)) (node (node (lf 52228882915351) (lf 8560289131788860375062) (lf 52228882915351) (lf 52228882915351)) (lf 647245) (lf 14020088513050675216444) (lf 1144016568390123578)) (node (node (lf 11879653543) (lf 1153030368069730352) (lf 11879653543) (lf 11879653543)) (lf 6241869901) (lf 3227943) (lf 1022420479036063758)))) (node (node (node (node (lf 77978150488493595035746308) (lf 124804905271322) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 8560262131081817030716) (lf 33538393350157) (lf 33538393350157)) (lf 69825364451359) (lf 3342661)) (node (node (lf 9887797105876965343236) (lf 8560145011103226118156) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 94905178124558541550665770) (lf 1117020815994978472) (lf 1144001175831429150)) (node (node (lf 5972959257) (lf 1044931877552914452) (lf 5972959257) (lf 5972959257)) (lf 56630687883331) (lf 8121147495) (lf 1144009971319816236)) (node (node (lf 8191210140627843072142) (lf 7969786161343779700768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1761367) (lf 9408965512754617893054) (lf 1144034160575987790))) (node (node (node (lf 1155205) (lf 124805576359972) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 1153043563685855302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6376103969) (lf 3318163)) (node (node (lf 783705509597364358) (lf 1153003977508569102) (lf 783705509597364358) (lf 783705509597364358)) (lf 16980091067) (lf 1859787) (lf 117656804573262)) (node (node (lf 14698143899) (lf 8559982887014198624278) (lf 14698143899) (lf 14698143899)) (lf 15638012103) (lf 66527500640313) (lf 138546787516460)) (node (node (lf 10773348921001831055364) (lf 8560262115688654241824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 122609976533143) (lf 3293449) (lf 1117012562409291866))) (node (node (node (lf 598033) (lf 1022439174492110918) (lf 598033) (lf 598033)) (lf 11879645328) (lf 107598678076773038304280644) (lf 3482023)) (node (node (lf 11879456909) (lf 8560081961807954444302) (lf 11879456909) (lf 11879456909)) (lf 140200551866543) (lf 16980484301) (lf 125353386180708)) (node (node (lf 12617777292) (lf 1153022669743390742) (lf 12617777292) (lf 12617777292)) (lf 5167947789) (lf 1024123) (lf 918836586081779770)) (node (node (lf 1384489) (lf 1153025969352065062) (lf 1384489) (lf 1384489)) (lf 52233044189211) (lf 3326229) (lf 1022401787203895308))) (node (node (node (lf 7379454317793767374980) (lf 8559964867118130970636) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 16577257623) (lf 9076843046387410583718) (lf 3539325)) (node (node (lf 47830836371475) (lf 1153049057485979662) (lf 47830836371475) (lf 47830836371475)) (lf 3825606689) (lf 974931) (lf 1116979577060179998)) (node (node (lf 52228882882575) (lf 720660608948895770) (lf 52228882882575) (lf 52228882882575)) (lf 925773) (lf 140754468946156) (lf 1035940071326990412)) (node (node (lf 12416524453) (lf 999895880608481328) (lf 12416524453) (lf 12416524453)) (lf 1826911) (lf 3457327) (lf 1022439170734014478)))) (node (node (node (node (lf 1335431) (lf 1022413883174158368) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 1153043563014766652) (lf 26941189316623) (lf 26941189316623)) (lf 69825364353055) (lf 3342673)) (node (node (lf 13758505101) (lf 8560262104693537964044) (lf 13758505101) (lf 13758505101)) (lf 94905178124557991190806554) (lf 909387) (lf 7516553223)) (node (node (lf 14563877015) (lf 140750105313300) (lf 14563877015) (lf 14563877015)) (lf 8486466154191170060422) (lf 7986798679) (lf 981896874993221676)) (node (node (lf 270361) (lf 1153018272367902752) (lf 270361) (lf 270361)) (lf 103367511432038939215151174) (lf 17249059068) (lf 136347495825486))) (node (node (node (lf 122887) (lf 124806381666352) (lf 122887) (lf 122887)) (node (lf 7583703087) (lf 1153043564893814872) (lf 7583703087) (lf 7583703087)) (lf 761945) (lf 3514795)) (node (node (lf 1140973581) (lf 8191048001141289992206) (lf 1140973581) (lf 1140973581)) (lf 4228341791) (lf 1663147) (lf 7516831749)) (node (node (lf 14698111115) (lf 720658409925640214) (lf 14698111115) (lf 14698111115)) (lf 1663051) (lf 141303956300009) (lf 7896044228741662457902)) (node (node (lf 1026913085091496068) (lf 1153043561135718432) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9076798001593970114710) (lf 3244301) (lf 9298194966416557129828))) (node (node (node (lf 1187975) (lf 127558583386204) (lf 1187975) (lf 1187975)) (lf 1540280) (lf 128108474179749) (lf 3408249)) (node (node (lf 1543675923) (lf 1153024868229808142) (lf 1543675923) (lf 1543675923)) (lf 17114325151) (lf 7449927759) (lf 1144050653250650119)) (node (node (lf 52229017165851) (lf 855766398747000854) (lf 52229017165851) (lf 52229017165851)) (lf 129756131049668) (lf 2072827) (lf 102262098214970)) (node (node (lf 7046766631) (lf 8560118009296671146032) (lf 7046766631) (lf 7046766631)) (lf 104576584816600607743361050) (lf 3244315) (lf 124803965747212))) (node (node (node (lf 1812062219) (lf 6493992581253686394892) (lf 1812062219) (lf 1812062219)) (lf 135252279607446) (lf 66527500755045) (lf 3441023)) (node (node (lf 10671546515) (lf 1044917583901540372) (lf 10671546515) (lf 10671546515)) (lf 13356277955) (lf 111830139851395718072385586) (lf 9371909846634584522782)) (node (node (lf 88521357615255) (lf 1153018271965249562) (lf 88521357615255) (lf 88521357615255)) (lf 6107619411) (lf 14093884496544902529118) (lf 963882477960216652)) (node (node (lf 15637881001) (lf 8560136028093227171896) (lf 15637881001) (lf 15637881001)) (lf 6376087583) (lf 3391803) (lf 124805575901204)))) (node (node (node (node (lf 1335443) (lf 1022425977802244128) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 999903577189875774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 140202699579551) (lf 3211609)) (node (node (lf 43433863667727) (lf 792711602964168718) (lf 43433863667727) (lf 43433863667727)) (lf 1126003273486385306) (lf 1958125) (lf 95666571952174)) (node (node (lf 1269787) (lf 127550328897556) (lf 1269787) (lf 1269787)) (lf 4899528773) (lf 2040055) (lf 126450682937388)) (node (node (lf 88521290481808) (lf 8560136014899087638560) (lf 88521290481808) (lf 88521290481808)) (lf 122610110881991) (lf 3416479) (lf 1026938370301657174))) (node (node (node (lf 1171591) (lf 1044959920468590648) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 1153049062854688862) (lf 7583703085) (lf 7583703085)) (lf 1585318752055656480) (lf 3359079)) (node (node (lf 3288473613) (lf 1153009475066789902) (lf 3288473613) (lf 3288473613)) (lf 8523341855) (lf 7584194605) (lf 136348502523982)) (node (node (lf 8043618172539877081226) (lf 8560036930209727168534) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 6107521091) (lf 141303956185305) (lf 1135002771931119662)) (node (node (lf 10846892702916925472774) (lf 1153049058962374692) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 66526426882121) (lf 3211535) (lf 1117019159479058534))) (node (node (node (lf 1253509) (lf 140754334580840) (lf 1253509) (lf 1253509)) (lf 12819308695) (lf 57731273252903) (lf 3187075)) (node (node (lf 14161207443) (lf 1153029266276384782) (lf 14161207443) (lf 14161207443)) (lf 4228358193) (lf 17114718439) (lf 86868935147550)) (node (node (lf 34636831121423) (lf 8560262110191096102934) (lf 34636831121423) (lf 34636831121423)) (lf 6375989319) (lf 2072701) (lf 1026922977138868282)) (node (node (lf 3825606697) (lf 855780692398161968) (lf 3825606697) (lf 3825606697)) (lf 1126021967331868826) (lf 3178789) (lf 124804099375118))) (node (node (node (lf 13624254603) (lf 7231916387398939181068) (lf 13624254603) (lf 13624254603)) (lf 1515689) (lf 108807751488355205487591464) (lf 9060335621)) (node (node (lf 1677910037) (lf 1044923081459761172) (lf 1677910037) (lf 1677910037)) (lf 11953940559313576148996) (lf 2056403) (lf 1035914783230836766)) (node (node (lf 105014166282391) (lf 8560145018799807512602) (lf 105014166282391) (lf 105014166282391)) (lf 1728659) (lf 115457101795695841518534718) (lf 1035940071998275660)) (node (node (lf 3959808043) (lf 1044936275599786040) (lf 3959808043) (lf 3959808043)) (lf 8523604047) (lf 3350935) (lf 138004279394324))))))
set_option maxRecDepth 524288 in
private def p16039 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x196c3344ac1822a01ba2e8c65f0ba119c61f486708cc30d841c986ae8b5b16b402a45c78cc2171a55fc055011a2af62da85a88f1f0bbc416478987e20fcc1fa87888f0b1e143ce83f90f1d1e161fd83ff0f092aee020804304f116f632f85bc94ef145c1cb8a7708c116d633085b49573046c068806e956f045c13b4ab58b6a19842e945ad8b5a039432685ca8c2b16ac329861495670474037460783fa0aa414945fd85260f642fe86070c592ac62ac852109be162a2b7c5570add2abe068819e8c37196c30d4aad8c0e17f2321c64f0c852aae26e809f0466087a2bcc5510af213c41474aa98f86198a553c4a3093e0b5c52043d78aaa0adc0908a550522126c1eb4aa586ee0fc41e84a55856e2952551c6670c6529ee2218a7a9543144c26a8576953f12bc28083e2953b0aac11982f294df0ccc037464b8aba192c14f4a4b855e157452545d58cbe1752522ca6f00a9192e2ae84b7040e082452245f38c5e17ca24ec64b09392a6e1bd83dc9533153c28a857a8b3f167c3324a97860e0d5a54ac12d1515188e33986228afb15442be4a9389b215f2548c54f098e0aac119856905e6236e33286670c0518d604f88da8b43168431a43b386f20eca547c12d151b0b2c150c55d05412a2e2ae82cb0539092e1be837f00490926125806504912a262958278950f154428984d50af1118e2218462950b0b542c54647888e112c0e645a58b4a191c24e462b8b4218aa2b9c55d0ae519c6205855107ca158c33185a50c4619c453243e588160cf426c855109ce13a42bb83e507a12a0e333862486870d1c1a1802487cb0f9431246778c8219da540c4490896009253fc515082215da2b9c2af0ae529f62a8857894eb1574165820314e929c653886708c83196c3204a7b8622118a53cc12112e129de321864f0c3915de2a8857694eb04b41504a738c4629c633986628bdf193c2f74a6f8c9a16b2533c50301be09d218ac2f706290d56019807f06aa0262531c38107bd296629580fa948714a4521498d94b226340f1899494b3077c0f08998931306940db43ad83a607844c441e9808607a403743a7875a0e9c2814a4f808a0cbc0374a4d89ca26e2524c14704b5291e08c819e8beb0334068887c87ab153c2fa85fb0b4a1684331862b07a60f5427484930ad505d6160809f02e90f5e27a83d68f8719cc2fa43e58b3e19d21c2c38507c91cae2ab857288b3111422c43ef8e560fbc33ec67d0f811d1629585028cfb0ac452645f78aae04bc5238557094a0ac42b943ef8e8a1694331867d0dfe1f0c2a883ef0c4a167c33a8a4f07d20fb43d6877f0ab604bc531834507c10fbe26387c30e8a1694331867d0dfe15442fb83ef055615942b484e907d20fb453887ad0efe1ed61bd87938ab60d141f145f78f6a19d42cf85f70f861d142d2866314921f0c2a884c70abe1e4c15582ad0aca1d8427581fd05720a3a3dac7c31492299c3da82ad05721d823dac7c30cfa1bfc5378a490abe1e4a3a2c7c30c4619c43da8a490e891e4e3e085970556285a3a2c7c30cfa1bfc3e08a6f0aa21e4c26c857d0aee0acc2778a710b2e0ae415e885d0ec229643a24a71823e04bc3d683e907a529be1f78a630f5a0fa43c98a658aa2136419e857709de0f42531c3ef0aa2106c3d087930a2a298a524c3ff0f251ed615887c30aae191c33e86ff14921eb4097857314ba1dfc26485570aa2129c265829f0f6a1d84220879303fa136419c849c94c713642bb4a5d8aae292a524c5570f8629243bf8a4b899e15ca524c3f50ce2188c2a883e706760f442778a490aed19f63e18a5d1495181633e82f30b47168c3024a4b949629343e04a6194a218c2526c5570ae6133c526877e9497100c2a88a630ec20b1452585a50cc6299c33a859f0bee299427582a714c129961538a7094970b142a886711495298e201855114ca29bc53186630b4a19c42be84db05921d1222dc445060e116a531c55114ea298c08f8a7309ce13a42bd86750272167c3d6862507a529d62ae829f096e1cac52783e9148e1eb2539c551023e298c2b18491092615f433a81390b3e1eb431283d494df154414d82030e8a1cac26d857d0ce21694331855d053a298c527429b8aba0a6a531c3e914c529962ae8a6494bb1f0c15f82a30f86100c52e85570ab615743e087ad0ec204845344a5d8f861544537876114e6169433182af0f8229741f483ed0f5a1dfc1a28139148d29761518a5d0ad129ce33886230f8629bc3b084030aa215ec2be84ef092e136c3a2820305920a8408f83d914c529be15184030aa20ac43e08a6f0cc616942fa86710af615f42788499051d29be151855114de19d42cf85f714e213ac530ca61051d29c652e856494df15445374a698aa229a42d28663092a17dc2cf867514df15ec2be84e70922159224ac29109d61252536c67514d7199c2fb4a698aa217d4338829109e215ea533c5511495299615982c70e8a080c14d4a6382721eb2530c1fd0e55297e2ab85990ae1125614984950ac92976263872a94b70ccc2464a5984060a82324c49d0cea199c3244a578a0a13142b24a558aa604841494a538c0229463398670949f131c1558568949b0d9c3c94a4b8afa292626c8792948f0dec1f14a4587c60e161c183850049290e22384e1039611c2520c5250b1d121e0318069049d1216242806d090d) (q (ReplayFast.packedGroup 6 0x35c2d6463b8232032431d4b4f866a2d3a5a0c4df0b1d177e5a085de96c701a41e54b618a4a0b5c2c64b5d80c60f2a51bcb5d146d2d7e1bd812f07bd28de51b843714752d76218842d14692d6e197831896b313ec1c44b57893e12ac1ad457982ce0f3c2bc45ff8bfe173a5aac11b07952d4e0858b3496a314942c64a3f89ca28fa5a7c54509192d3629484e1039611b25a5c1f7066a15142474b498a5e09f25a3c3cb0a36140a5a2c3870a052d0e00e8098968316c40e04b3f81ca17062e485c09677035c072404f88ae123a006c051009e00240068b3a967b0194244426784ce140a59dc08d16732c640724b37834e06da59ac0d901c92cce2e380e4838717142d881c28bab01cc2ea4b318b6a16fa2e9c0e50ba603ca597c0730149175605185bf0b6a023a2bcc075011a155609385d50b6513ce03c80c7015913b652887c30af112762aa84ed093a17e433c857889db13b42798a7d14da0a3a596c25704b62cae0f781b694df147c139463b806629ba1cbc51107760fc41cb444f8c76113a594c4f1051d2c9e03b80a2964b030c05d88b88cef07cc123463f8a262a1c33b863e81df0cac0774b23834606b2590c55d0e892c7e06480b08ba7171c2e9477786ce1dda58ec1dd14892c6e1668b0716112c662dc85ca962f0b2410182a08a1b14342bd4b058a3e2c1258ac1cb04f12c4e06e80fa962313bc24b83d095230aec54841fb857607ec10f4b0f8506095a273c57d0af612442738562961b048415b849496171d5c1b3874e96131494166858a960f12b41504495854e1252163c2c709b615f2322c52509c61912582c2830a952c0e090829495ff131457f429d855a0a72580c51b08e12bfe2638718843f027c26e821e89ef13dc3314afd80ce0c2257dc067033d2be64b0839314592bde20b82bf1525192e09c864a8f2704e43c94af5854a07f41494a618af6298421f4af38716046c19883ca8ccb199421f4af18652078c30ac61506e52bbe26085090ac52bb6103820904952bae1a28a9a95d3131c155856495cf0eec21f457794a20f4424b857695cb18f42274ae394e2159217bc2f706252b861bd8adf860e0e2a56ec4df0a420cb419a846a935b26b41b088be8cab2a0c1e8405585fa17fc02a46258c4a195256ac08101552b162cf865691c7027c4714ac3823a0f2a299c50708ee14ca552c1f709192a7e156829e952f080c14d4a85810202ca53bc4cd152d0cee1f3833b0c7129961f684c50ac5116626684588ce729cc2b343eb8a0a13141f5867314e6158a2b7c4cf0add19ce1bb83eb06760f42333c195087d197e0fa84888cb70cf41e84459860e116232cc3bb0a610a5e0ff829681df0bdc18b40ed81da03bc00785a68ca7153c56145fd8aaa17f2328c44314ed0e162ad8384892b153c24a464f88162992326c55b15a919162ac8a848c7f110c56246078aaa181a31cc553154918de067824e85271554149444f8882113a230c44308c106be01581ae835b00ac0d642fd805a0bf217fc02d05fd0236013808c811f009c0474091804e024207ac03901e903ce01c80f281e300e407840a1806e0282052c0370149028e01b80a2814f00dc05341c1807607020e1c03b038506fe01d81be81d300a407441b1805606c20e2c03b0389039e01480e681cb00a4072457b8aa215ea317c6670c7113de33984f68c4b19cc31f460d8c9a18322f0c64d0bc116e632685b88b8719342e1460b8ca6182a2f3c6530bcd172632985c88bbb18dc2ee449d8c9e1272307c65b0cb117fe2ff860e8c4317fc31046178bfe185a2f4c62f0c89179631785e88bc718bc2f1400f8cbe003a2d8c65f0bc913de32884f680ab16c402a45af8b5e01522d4c5a900a9169e2d380548523103c1628121052213d42a88293093613c424c857f0cea199c31283d895271544549428f8aaa0a3a14bc555052d0a462aa8290852b155414a45638a9e158a2b5c54f0ad515a62a7856894af153c52b457f8aa215fa1ecc55307b10f462a983d087a7154c1e9445188821142229c44108a529660208a58862b011418a4a7f89b229fa531c55b14c526260f28988839b010c0e64317808a0c5a18dc04506350c4e02283128633011418c458d8ab216322c5c5590b1516262ac85888b1f15642c74a418ab229020dbc031036d0f862ad83e087bf156c1ef43dd8ab60f721f1c55b07c52a6e2ad8a9a8ae3155c2b841a9889606a2057c03f015d02ce01f80b288e3111c23840fb808203ea058c03f016102ae01f80aa815b00fc0564099805e0262237c44708dd11b6223846c88d7111c235430980660c2214ec55d05390a7e2ae829e8c8f156c54f459d8086191a007c59d001d020e04184b893a713944e9470d95ba08dc11f870c95bb1d24119872e95b70c5c22482f90a052b6628180e301112b5e21e8a10811312c4257808915012a8e0a7814b00f602623d1c5130a2a1e8a10bc8dd042e273a143c2871545147628e83c50a952b561bd850295470a14037496f92de24dc0b188ba8a8f0f1c2a3466595461992569c509098215962a7856494a7294c17845678a9e159a568c4070aed2b3e0188acd8506096255ecabd00a92b2e3e1860095930dec1c5463d8c9e18f2563c83b106208343ee4ac589aa11822d5c6530b56015230ac61500a92b0e28484c10882096412b81ab054611442b2863b8c76) (ReplayFast.packedGroup 6 0xb3e1678a9697cf0a0412b4a8d89be11aa16cc52309c6107c16c429d85a20a722c7c4e305b30b642c746e5856e0ad4372413d868a0d6a09dc4f905962a3409e8abb02762a0214ec12d05392f9607581b904f1277e28f82830a9927564ef89d497c70ca42d54be18f821d0a5efc043008a11c25eec6df04661b8a5c5c72704661d0a10fc2bb043d277e5ee89de960f0b345838b8a895b0b342564b1585a62c525eec2e51321267e15a81ff052526761c085028b4b135c2d249518a5211ba46ac4cf17b11f1617482ef133d1f0627182d514811eee010813e8e9722ec49b816f136512ae3e387bb08ee1f0223ec47d0f890d5e24f84ab06ad1c3e46a899d02b22542117c74b0e1e1cc2113c989044e08bc0f68ad08e9708fc119874a962b14a458a418f808200fc0c7470f846e1c3a256c29b095a2902108c4bf04212f4617288fa95a3032c1274a8f971612b454744638c86118a54cc2bf082a2a6232ac2bf081e15ea203c2bf081e15f21c1cad106ee101c32a86748403045407d41a98402071c0d4434987060d241ee4b0983ee123a277cb09095a2d9a24bc40f024215f42bd8499092e13bc2fe4b4794862d34571c32f062529f65718a7c81db00e40764649888e2d1a2a8c5510c9106b60ed81ac966704cc59943c182160f025c0c3f317012b6e0228ada817b02f45e84acb854a2b2a5dbc0bb176d007e2ce801e96cb04045b24b4f83ee2d3a5dcc0bb17712e3e05d8b8e97b71114281446783d6119a591c1d1164518ee08380e48bab02dc2ea453383ee18ea0e0c1d70381143e28785328973033c25c4bd985621caa027c1f1009d2e4e1998b9297af0a0c5374b2f816e2cba5eac1ed036d2c960628b2495ff12f457f4bd383e618da001c037000502be06380ae968314845a0431586560c524c4c031131119262218649150d2d9e166829a968706740cd806e956707cc559460b96860c2225cc1ed049d0bf65b381b6844700e408285aa810f08141118082800b00b430585ab000a0bf2042c087010a12e25e8c36302c21752011c023036d2f3e27182d90b1504c609a813115012d7627d854a845b019c5ae4225845a12b41124bcd85960a725e5c4cb0e5518f61f083e3070210a2229c66b0c7a114a5e4c49f0b1d2f1e1f1817b07b92f1620e858c81e3035c0784b3b81fe2cea52cca590752140a5e1c3af01f52f060348065033d03860708502977f0d44266c073177d116e266845a977f02dc0474bbd85ea0c7c17e4bbb865a01ba5dcc077171d2ede0b48b8e89e706142794bb58a722db2599c32d02360e7c5a383168c3f046c57d401f803e2de40e6446788ce12321e0c3c11666187a5d9c11d17630cd41e54bad82362eb25d7c0d701fe0e3c2e94bad819206140cf4bab86a22ea603a808e974f0dec1f14ba5823603240cf4ba38236067a078c0ff01e12c4e0bb8b12814701cc05b80a297432db407d4b9f84da140a078c0e50b8a17440784b9d869a0bf25cdc18916912e661308502972f07c452746d786f60f7a1cac3950dad0046008801300dd2e560c68b9496ef018c0338b7680ff041c59a407d80fa01fc25c4b9587422d225c9c45706112e4610d80a0971f0d8405145ad805216b25b4c02902160c9c2d64b49822e2c4a57dc02f019a01ba565c2b903fa13b2473c0d916d117960c68b12809f0ccc02745e3822e0e8407d41ad834617942f181ad046606fa1d4c3a901be03ea41cc11b15f62d5236bc0ff01ae059c2e942f786560bda350c077014118860408a8081ef03fc078c0d701e1022607b80888bd301d404640af80f202ba099c32d0265173e21b882087630fc41bb83d2826f17a42d74133888e11241cf8316809720fc1778838809304dc0998024808f2b2c1794003807222bc01e88e50fe61fc41d5803b118200f447287f30fe2011c0018115022e2e3c46988e708d214bc4774003808e000c024803b118200f447280410fe609bc1318adb11a611a4477852f0796239a023c003009200ec460803d11ca01043f9826904de237456d81cb15620ec2001c0490076230401e88e50006011c3f9852d114603942e786210d4200f4472804700960e3c1d183c111cd012601e88e5065e23bc19688e70076230400180470092228c07285cd0be6098c5a488d28d43010413782630a9211a456d43b18dae0af435043ab87560ec42814b8f80d60c5c17c826f0a052b5652c8502872f0ddc1cb4385819a0d6a104c0c915a90646020803f0321081e15084b7040e08241c24b8d86ee0f625c5c2cd1481149e2238527170d2e262e185d8970f0de42814b8587b218ac33d8a7e8ac70ddc2b14a73822603ea2b1c3e90ac629cc32d4ac58a220fa41dd8563158a14c2568c51515a12e0e28f85f18aba140a122c1e1017e023412285b50be11896298862508c1199e1fb8666893b134c15c849c97030fa432d8b7f8c5619b42b44651862219425bec55916f714942814b798a52140a5bbc379079518be317865695cb2b9432e4b7586f60e225b9c51f050609d25b8c1390f692dae16b80fa80a714ec281405180a2014c13e8b6b01c92dbe10d81be96db037c28145a78156169a580c117074603ea1aec4891602123a1acc35d094a0d625b5c5f30b992da618f82f501ca17fc17e41c188be07025b3c01b013102ae2e885b101e206fc0a8821301552d9605e80270072))) (q (q (ReplayFast.packedGroup 6 0xc5e223844907460c5a31dc4c507da15a2317c0c700dd18a625081470e5518860338b3c8097012c41346018a020e2a2fec44508962f522fdc82709ca205a2fcc17f033d179615885968bbb14042c2c3310711001e003863a8ad703743104551866a122227ac0d10ced13261ff8aa0894f26d421e8a3488ff02d4047444386f22c8220dc8e906c228b2206ca2f06c223b2149c52307020a4a1f0c52306f20a4a1dbc19512dd0a7626f852117bd00c60188b96852b0fec1fa879a8527010402283b684e31af435c8024843f147c326420386a20d8c2ea41f985da0b9c5034173808a2eea058c1f90f5e02c43b1829d16e21e02058c20303f21ebc05887c90f8e05cc3808403058a2a4c33a8a6b0b3e087c23f87b4843f110c3cb417382e607e420d87ae82e705cc3e38203856202c452f417382e619d42cf820305521cb2101c1f90f5e080c56983ed0f722b843c0417381621f243d28a7f0f2d02c60b980b1023e07e43d7821f083a0dec581421f8162047c13841738162047c0fc87af0832298a058c1730e8e07e43d78293083a1c041608797013e02c4542821f0b0e1fa41ed8b7c852702c40fc87af025e0f843d2879705261efc18880b102e607e43d7829506920c6a149c1730e8e2d0415982930e020654023872c85270a4c05843e183f21ebc0588173043e0f842c2812f0f2e1d1c3808a85058218ba1f0c1f90f5e0e043cb80b102e61d1c5208701150a100404f87ef16f902c613881730e8e087c0fc87af083210742c387010f2e0b0404f88b501620324116896d087a25f20b9c1730f2e07e43d78367081909c60fc87af0f2e09c41a2844284e307e41f087ae82e707e43d784a708321e9410f85870f2e0a4c38084010e5a0adc0ca8af5054a17e42fd87c30c861774300817305e203ac13d82710372072c53d87be894f1e5c0fc87af15d6110a149c1f9025e1eba10fc293043d10363da878085270a4c2fc85ef081a1c0416081ff0f2e2aac396444386ce1e02149c79706ce1e042068701058207fc0fc87af0f6a15bc08f82930f8d10360fc8bc50f5d089e08a85e483f3089c2b581f8844f07e41138763055e1cac2538b66844f1cb415282270e8e092411981f911aa0ac43c083e713b5089e0fc82270f720f662658bd8853b0d9c3cb422789c607e42a9872d054a0a7422688d505622f643c084a707ce284c2c3822704b507e60fc829d87e61e5a0fcc7c707d21cb40fc876307b20b3c14e874715221c021ecc3e90f9229d415584c883f31cb43e384f507b21f1c39684f505660aa40fe83e9081a1c0416081210e8e0f540fc8a9c881b1f1c39684f505660aa40fe84c707d2080c3318623081a2d043df84430f2d13d615481fd07d2080c33186230f860a3c27a865b0f2d13263e48a9314e2080a206c41f0f4a2edc3cb43d985721f2210fc6450e8d05d615b840d02ea0cf40ff81210bfa0f64176821f0c510a6e26a81fd099215420c5c273031609da14ac7470f2e1c04542841311c507e6315866d0c5a2ab40fc820305460a6c5ff4203980615a20fcc1f904061cb43b184c705520a52601c4c70e5929d653a82bd0e8d29d615f8a750e012a4e549879689d713ac2b24a7b8a2e29ea5bdc55b095e140a289c5130afd2c0e323855b07be2dec214435586aa05222b5c2b114bd0a562b584eb05292ba60f881b6955325540ac88d694f7135c53d499d80f600924a7c55b13390cbe4c48471065e11b236dc23f0db5234e469894f02b2266a54ec121160613d41e9460786ee04841ec45db8552181c5548ad2852f0b04200819502eb048419e81750bb62a0c53583d909ea0a5a312c5110622135c31248db95d2236c54e46598a221962149c2a70525189623b8624953f0a9c3a845778c4615da25bc139096e2a7a50fca1f02be23a2600c2b909312ca620182c6893315f42bd849916512f965f2839888c7118c1cc4bff854e1d8a5feca7115a52c36269857c95230654548432f865e07c424747bd8cda2c32023caf5054a08cc023447f823e125223dc47b08ea1ef209bc13708fd29860ca82bf14c12fee0af88ea97f303441274bf796322cea5fac12f0f692fb616b8bec8ec30fa457747558ec20dac3aa40a180e60282572c331006600fc0658ab28a1f143c23b8ae497e709ec5f54bf181822da25f5c2ad04ad2ede1bb84050cb52a6e183838c951b035c2d64553856215c2148c2c5052106be0e881ae8887154c2214a6d80ee2eda38bc52317d504ee258813a8a6700fc29945a78076169a228c47708a2143a31cc521151918d654186388c5f100431a45d381ae174a30ec1ff051d129654d84a50e55114631784508bbf0dac3c144c387d20fb438b449786620e2a228c507098611421aac22d06a90a461488a6d092d06be0d185df035d0d1e04a834706b513de25a822a8883110427b8aee88c7118c30e4bef8a4a108c2c641b5836a09625f6c5251799106e097841a94d30ae45344acb8a46140a2f5cacb0bd5106e20d8a62979b166c2c64a5394a62a1a10fc5ef043d12de25b83e283f708cc0fd41b5836a06cc0e64843812a05223c7c78f108529f626382ab14f916960968bcc8887110c19e85a4948310745204bc58a4a0b5c5e24beb883e16325f4c12d08452a5e292858a859f0ab416749a391b2255c0ac89a28bfb0cf409082b7081a17f2520c2d71481) (ReplayFast.packedGroup 6 0x45c0208107005200cc1908089148a1fb40e7862e806b18040178095020e00a401a859d019e172c0728837100e10d401c885510b204cc1d18321148a07840ef8857015e20f2072c43b005d033e017843b012a2cec40340078c02025401785c700fe08841a580071676033c07186610876201a071c02f0876203a067c59d005e1f5c3e787cd085e2e543ec40078b6a171c003404996322ea201ac4a10c020884257835b019e112c2228bd50c0216741988033012a01245598045008600d4020802f01860e8c017843b064220bc403883303a2122a024c02f012a041c2ce844b088a2f5402480e90b9602ac21d8435105e20f442a81db0266213401e80ad86422912055c199005d0256017843b0ff5001e003808e811305545dc40798a0e143a024c02900561fda017c60100f200bc2ce80c90236067c0198221095e1284098835a805f01e40178601012a01242c28088812b1404242408981561f7c0cf81510112010407887e0811302ac0cf803309f2140427e8129012a051c0448ad8812b1f8c3f587ed044200cc28084b10fce0a7c0a680951502038c0bf81810fd21fbc14683cf06be1d42024c0ab006612bc280844b0892191c5e3804900b2067a055c4450892019c18a4079815a00bc30087e501560ccc0938079015f150439640798c0202b401787e5088a02ac19984470912206440b87f5021211242228333061200fc01984af0942112c0f581f1102a204c1ad8079004a035407281ad0b9902ae41383290fea02ac3e880c1015e04dc084810b10322b944104137826e204c0f38815034600ec41381dd005600cc2d485c703822cd440541c183ce2054065803f08961124040856b004a200c06a85a6815f02ac3e880c10fea209c19481371026077401f80330bf61c0434b81490ad6122c40140ab8fea02ac07e810901fe042c40c880310420cc42a18823085a0f2c1d08824815700fc224844b006601e401280d50fea209c09b881303ba14041c280c5102e079c40a81a3015e084c05580e50b8a16c40e08347103d02ae40981e7102a068c06a8079018e1fd440180ab0b8a03921c2c827026e204c0ee8329070a00fc224844b006601e401280d50b5a1fd21c2c501007a00e440f8803068f0cac18b8388826f209c01f8033095e111425084470896112419483471032078c3fa85fd044200a408488170bf60d6c06280c700f2009406a83e3104204dc29685ad0da211dc36641378662205c06285fb104e0ca40198447070a0f141e480ef00de207c0f2803d08be04da1f1c819104e13e41dc852f0a9a0e162fd80b0868f11142258b2a815b00bc056882a862b0c2425784a1070904c62258449007e01e409840ad8c02088401984af094202b41ad413182620092056c0cd089611243f8803f00f2009405681318a0205f40bc80e2805f180401781310c0214041c48447062a0d8c4718033095e1114250844906620c241ad81410a0212bc1f1847501c612841ad80cd089611241a38025174613e40c38aba88f303fc2e941298252067a23ac18112dd04c6223831506c2207a017c601088e00bc0988315103d04a609487a48263180423a8445089604c45748a4888eb12bc28084b1088a111c2c288510ff204c4110834b0282051c31483e3101a211414f847908ea1e543aa82a90e3d11e63c8871d05521d4a23ac029065202ec01b847508f20dcc30a861101fe042c2de880510962c9c0a8816b12de213a2c2c4470629122e07f8a8c890b046c1c44127888a111c32f402f805e208c3008131088a112c3b1402f86161804222844b024e00bc3b181308443140422284490b0a0c22098c4af088a1284224835b0bba0c22017c80b005e12bc22284a108920d6c18483310b9d00be01984a108961124330814510061cac09886c1005e012409486f102de05b4412881d12fa20aa098c44b089220ac110804907d204c2110c445088e017402d804304421ad422f853f091504c60a2881b0d6204c454f4127895e026c01985010942112c224811f00ee0f8c2168437090a0fb41f4876b0d620d6c1a3802501aa184c0a38797024e2e3a309c44508962cb2242c501095e047c1f184850e8e1e32242c437085a1404257811f07c60c8405d84450942111c22583e70c260dcc3ac835b0e8e1e443ca8475071212143b1c147165912162228447105612144134759888a111c22483090ede1db43b9833308ea1d8a309c077023e026c05d86110c2616f42da8bb914da023c0a881210f2e1d643ea87d90fb625f62c384268eb312c40a38629053e1d623cbc1510f2e2084412896f8742108a471c361109d22d60898b128cc3010406e802e890b14fc242459d8a020e22110c8210082011411088030cc2207a1dacb310119049e5c48126844313e42808041008a0ed2079c0db01e500be2258449005e26720f3c1e704421672429c075017e02323e4c07301191f1e1a880908f7f05f40cf47b9818216a23d7c1d5037d1e960958a808c0b1814543447788ee11d405847978f2e054c0aa87e08f2f200c0b187e488bf207c40a845f104d114e260850908a62bba3c0c183148d1d8e42b8501087610dc41388530c520e2c19884af088a1284224835b06111d1e222844b05622cb2396c445088e07dc199848a8e031f4440b820d10251ae60a18b168cef08a416d45f9822617e21d1c43b1099)) (q (ReplayFast.packedGroup 6 0x22820dfc86f10a624ba0bfcbcb131103d60bf80f5108220fc07581e704ee13ec28f83a116aa0e2207ac17f01d608c427e8103037e2cec06b85c50b9a17442d885f3047e08dc12182e305d2049c29480f504fa071428b830d077e1344230863f0c861974298850504ee095c29282b10e6514a64e58147028621ec4b98075011906fe0bf80eb04ee095c28f852505621654493417f837e23dc3ff87fd02fe29bc1398599124d09b62e080e6837f08c427e852904da042417480e9047e08dc12185c50b9617342e385b10b7217cc13e852d0a5e156413981bf000e05fa0dfc029127e254c01d81bf028e16a4006886e8a5f095c15881470286165444e85e9130909b641f884113f625340bfc17f03ce09b4242452985c614a2139c52504e514a611f82df048627dc0a38143111625e42f480d90a4f16dc2e480e68a3723fc093893a8a272ebc1e5450f8a0e216c216885c8a0f155c2ac859689fb13f428381e103a6271a283c4fd1382075c4eb44fd83aa078c0ef89c289f327240e989d889d703a42ff81da89d3045c0b9415783c62f8a030c05f00c2054c0ab88ac80bf13a4030805e89d322c4494816f12e1139e0c18b1e869f291c0cf811b0a9502365fb808c869b0d3c44c834d11250d3e1a78351144d134e2c88552896f16240c3858a896323441b089e6881b10341b1835f11c912be4318361112912860938b3b064a172c51388df093316e45df449789ae1942245c2a903fa131c275828e888f111c5bc402388ae008c5c9448596da29ca1e0c39301ae0f020aac10f087d01860aa806087f70fd41fd872288ef0304062886688eb18c421f41eb808607ac037445f96160dbc1b5874c889725dc27289848893112420183fd07ee1e72224c4490df60fc437b444987f60fd437944458f121e12220c92d02b222da213c49309d215841e8441d97ae26245664417931209620bac37702e9102e141854887ff25a412f8a0287c710745af43cf8e520dac38e43b585062faa1d9c1f103ee09621d1c4c516fe0cea1d0c497071103be295852901dd0e160608ba8821f030c29a8531021e2bc2103c139040d0e0611f82330e790d961fa83470af615f43158b10868f0fd433d857b07ea19ec2be851507ea19ec2868b0d06ca02c41a3857507de136428d84470f321e1c2ab8b8686cb19ec33683f507d2139a1a3c4d50a2508460fe84d3047e17ac10843458a5a166a1a1c0a300e60ed218fc24b0a0500ce0198b4282e700cc0b942078066081a18bc0330c9504ee019813a862b00cc57642f580662a8a143c033050d0b160198342849700cc12541e9806607a214fc033149d0096019802480df00cc037429385260d441a789e2852722141a6887e84cf156456541cd89c6137c0e6420987e2158a056c03d015908062838624808f0ad4023400b8a12002a0fac0c90f01028605b80a0827b05e4104402d88320a4a005c54f08810016019833503ea2ae2000c34f000a16dc0478001001600b2056c0c3015904c629280f9078a107c1d940e589620a8206fc27904e6037c100405d86f20f141c44035806a1b0c1b586d4806b00d418a805c806b017401a813106d6039409e83450c7a047c09c86d30d9e1a9414f869881cb01741b586ab06ce017609880350032017434186b301ca1b0409e8309159104f601a8345099e18f409e814514b9039613386750b3e0394354837b0f6a047c3c986a30d260a7e16285da84cf100c0228b2915421ad4521869e82630a7c222803505ea0fb4098868307fe0c5c1334131853e0bd426283ed063e0d9c3518693055204c42b442f5806a0bd457086a885eb0ffc01a805900ae0bd42228088863f00d418f83650d520ffc1a3828580b2015c1424365853e111401a804500820fb41b286830806022421486af145a258428a839314c10d9614f83ed006a0ffc133834788520e0425b431f806a0d1409c863c853f0f6436083ff088a00d434686c100b2015c0cf8195053e0c5e0448428862b0dac34542ff847e1a4a17ac429050b099c21d819f053d043e087810d0a6900d6213803505090abe02c8057033d00d601a805900ae0bd40cf82af0d061ac4360819507d226ca17ac03500b2015c0cf82f50d621a140ca829e85eb00d400a8013007e01041578683032a22f44d9806107ce25c43548a4b027d0abe133843b053f011401f88bd06c226a2142c42700b2015c00a80130d1e1b2c36183f304ce0f9c1f486ad0db22974157819f027e1a9c0ca8a7884cf011401f841a822b04541d482668443083c42941e78a562e1a0edc2f5063e0bfa0e8c18114b1070617a8b9c835b0a1453741a397de10920ccc55d0a4d05ae1888396826f00a40138864805700ac58e40a784362dbc00480a680ab00cc0208ac0805b00b41a7832500a904ce1b285d48263198c3e18a5108060b1424c41298a3e2d3452181cb0a8a09dc53782d31601049e01c848a81cb14245324033959e00ca071c3bb0a2214d2067c377170101860b581631271017e45e8167114d00ce02f803300c20e341e58379071502be27d838a81571414562409580e602dc1da80a0811314ac4a7407f8086010427d8278806b00d420784170d6100d6341840b0d0900be15f82b70e75001e0558601044212bc250835b005e10ec300859d012a00bc01a866101c601fc2e580070b7e0cc418b83a3007a) (ReplayFast.packedGroup 6 0x1c6025838900622d2c2268b4f00aa0e2c0278447100220b4418810703b203a42e585e1036100ce025803116960c045a7844714862d1c1cf850e806301542a9804b03820cd401884ff09f614041be837f06f20dec1c3825904ae0ecc03e83c900e2051c019834d06b21342019c23100660d3c2428057016a032404284e3010e08a40418b36810b1124212889b124a25a412084a0806708c40ce8bcf006607ac01f8225047e061c34e83fb0d361a541f48a3a80e3070403e83c90062012c1d9825906f213ec19a80550aa611cc04282e300de01c424081b3036a092c049814902562d2413b408580fa00c412c81c109f6012c1188085029208ac02b8093018e069a115c3c907660cd40f5806f008209da042c1c10062095c1c381450109069e12581a70366069411484e10c4102161ac832a80fb00c4025837903820cd45aa803104b2012c1d981c1066a123c0d98455091a0de428084fb09fe0814171824b010a052403e809308ce2adc0374085866a04ac5a4808508ce09da102c50109f613fc27082050496019603e8085029100c60e0804b061a14ec02a851d04ae08ec1c5811b028e00c41a78065004709641158023094612cc1ad40318382012c18680550a3a08ec1c5811b033a00c21aecad30a12113a018c33503d609641d9822b08ae00c4254835c89a30e041b8c2370e0d0db60958148865708fc1b7836b0e2908ee02581c1061a015411d430d809607c60f8825884770f2428e878f045714ec19a83b30c922f6c244420589c22f7a0f8c04f0715070602a81c116ba0e220e0c04b04b2013c1c64055809601542a0826f009601540f8804b038201520f8cb4b17960efa0e0c5410159015602582570562015412b82b1009611cc12c81c100e2115c1c641c184ae09640e08559009609bc29b81f105d9020e22a81b301060092043c4e30ab2010c0d28989004a1154102808705aa08aa0f8c4e306f207c41c6833308ae262417b835c841708fc11b836f0e0d020e1028083045107062f28256815b0e34027825a80e31c3432984d080ab14fc2cd404b8462012c038823b08960154272889d124e02fc06c80e70b9616e42f48221041a26fc1298a1880ab139405680cd028e01c4118823b0896012c08c892701b2039c2e5860d061a01540628a3d12d6096c0f7817314620c840e081271456074c19881e913a50156186823b124e01c4118844b01b2039c2e5860d0bc202b406681470096010451e8055041607bc30f84e9066228c40e08a2a841728644df820b1646098c4e94055863a0152186c23b147a10dc51c423b847602b40258147019a096c0f782e705fb23545e582fc85db001c281423b809601c4176814c8037026400d8b2c81230114195806e80e302b40a1814100e21394003889d124e02fc51e8a1910be0d4410780910b6e172459d852f12d501c627280ad009614d40a18549018a01c42a18599047609041b881268477254c4b182df085a25642c3896680e3012c05680c50a9214d40a081430712146c1be837f0b9616e4294803901ae08ec038889704822da2038c0c5011a0244038835106da0c3409381d313a108ee062823b16d2225c1078a0e8a5303144a9886f041e14a229ac8b50a6a01742ab859a8a93050c48f89150a92150c2cc842d05be248c2c389188a93247c21b891c8a6b001c297c1e7116902b605684e50a5d06c611f81b08a5f293421d8a3c84df0ac42cd40ad84de02b4025852f029514c62ac8b6b0b062db2137c26f015a012c0a7852f85620efa294c86f0f8e258a21ec1e707950bbe0f7825a84df001c03d80ad0096150c2cd850711aa02640f3822c815b09bc02580ad029e0bb615882e6815b02b4137ca4d09ca0bb2056c0ad04dd0b9e141859a84df052c113c2b105cd02b60a2807b07120df41bf830d09ca09bc062838906f22d641c682f70096089c05642ed887610f4519422784be089c14180da815b0bbc29480290a36041c2e5824105da02b4505452985da2452186c0430619146e0748b3b0216257a268c23f079d118617b831305f20e2a1dfc5430b350eb64b5815911dd0c8e10787c8863f01cc046430d804a069412d42ef875a26bc4d583230a350b9e4ef859a85c708fc11b869084df26e41768a1880ab09fc02a424396b215342cd82b104ad06fe46a8bcb0c15012e272804a8317166c02e85970a3215341e480f5031a2dac2c7818b168206d420e40fb800e2df207ac0070b36165c28c854d079201742ac8ba080a32ed407d404b80a203d4158804b1332281417389fb0b2e161c4ff842f1401012e07a82b100a2077c025810305de26e447f8b3b0b9a17cc2cd852d04f9012e07a82b100a208c402582e305de269449d88291372166c2cb85190a9a0f241e28bb516d503d602880f513320bb44fb40f580a21f1206dc59b0b322f24395405180a2244c12b81470286222c4bc89ff017e036407385cb0b722eaa028c0f50086077c0df825904ae069415881470286001c11f824305c6036c59d80d7024e172c02885b90a5a0c34135826f011a17a40388811063d09be2cd889c81b709bc43488f9123e249c06d89230b0e165a06dc0db0af109be1718918837f03d412b8147028609bc08480e905c6172c11f85b9061a09a40df430d911e214c4bf426f800e1ffc47b8869123e079c137848502a206040be89230406)))) (q (q (ReplayFast.packedGroup 6 0x1940e78023006201ac22589111112000c4f680d917e101ae13782890485013e4688bbf13e1006e01281430022008c018801b00ca112c48888d1111227c406c8527177d006e01281430562073c00880230062165c1df8065009e006c479890f1216219c44f8477120600e41948bbf004e040c55e401b839e001c00d80d901ce172c2dc8069070a0a4c1c38b7c80d32184443886d0176049a00dc8b312ea24ac43880b7024d004601280cd028e00ac00882fd04b50046012802b17f203340a08147004600c4008844b1222036407385c50b7a00cc1c682570232291c468809102a2006a019c11b02e6067c0a888d100372ee44f34011819a051c2cd85970a3200cc1c6854d023200441828303003500460378011002e026422c8b2c8067166c066811b077e0f1c57d82550022005c04c8459036d00ae012814700c500960128063005600cc018807d009f0ac4034800704de165c02e8531159a07940d64033806200ac03e80310056009403182b104de165c049808480570194012c033004600c4012814f029200ac027806b15a224444cb894b0186068459d406b81020ab406e8b9b172a06241d2816e809f00fc0a782b10292008c018826f077e165c02e83c9078e2e6c03780b5019601ac027899512662634093404f80620f1c1e4803f00de032c02785870265013e21d89d4805700940a78033004600c402780bd01ee001c03e824f00ce02d41168087005621d449e89b5117e04ac59d402b8052121c001810701d2172c06983ad0652291401581e311a6094c41881e681a7144c21d8964817b013c01281490066008c01880d3049e019c05e80f78a3e102a05ec149172a045c1e580bd136e10b44da40bd972a001c05e810701d2172c2dc81e710b61f745df87f2817b2494451886b017a2482069cb95132e27c421789f2809f00940a782b1029200cc0118007006209bc1df85970a721564070818b035e013c08680f70201013e1e383c901a601bc02184fd164a161c02781a7132a24cc093c329024d06be01180250292053c1588033077e09bc00385970ab214e4070818b0492024c3e040f781ee06bc0ac815d119903de08380e90b8a174407b81af928e10bc4a441a7832a041c07485c50ba203dc4a082e5128506862e5810713ea22244a5832900722d9401581e31376094c4ec416f827e0dec5bd83dc820322e44c8887313260404499410d9216219c47d889f121a02f61a880bc820305bc10140c7821a040447a4025806200cc012863700f9009631b80c7056209bc2cb8025010b0214099c43b086a27ba012c00700ba0094049c58716e500962ac83c7079201045da853116fa01bc1be809317ae2b340d28024818f001c12b8543077e141c46a81e7012f08b417a4087920210ec4904085932210b44c9406b921610ec47d40338046277c018803300c60ac4032859b010d01960f681f304b1018e1778256806700c4019808700660e241bc8b5916ea09240318421146d018e2718bcf08461622019c02304de00ca029c90d10ce227c0998906809f240c5e8890480670e241c6814f0296096c03d803300a6013c033830305e9014e00b8057165a116417a404f86fa01bc125809703660c22019c14f071a01ac03181bf0b35008e019828304ae008c0a181470066013c29d83c90a7e001c01883b317f220ec4ec891113e222244bb8b45021201d44f280e906a6239c2e589e70b7211fc0b9402387660194019804f0a7e0cd4018848908ba096457489890342008c12489d9132e24444e2810d01d207540e140238066013c19a806500460e2c1bf81290911008e0278033079201740038031070e14fc0298259107612e401140658066013c29d853f00ba00c424080650492113419a883b13b2244408480e90b96183404289e503b62b6c4f3408590760e1c5ed40658066120c240844d009e14ec1e4853f066a01740188085071613fc1be837f06f62b6c12c81b30c8a01942248425140624945178a29021213aa032c151018e0094032806e818f010402b824f015b2444078894a810b00cc22b8acc80cb024c1b6404f84b20e3422b8333076612244c48b590066152c12b82b100ba165c26f82f708e100ce0188033009e09240328379010a0464063891113e22ec41c680ad13da14cc0a3810b11a22224074812b8932172a063c2e704de2f2c5a580ac810b01941bc80330492013c01880851766021e4cb89f1087227b2042c26f00ca0de40278bb3015901960198249009e001c018838916962d3c1ec8b7d088e165441d404f8066001c0188257056209240f884ff06fa0dfc1bc83b304b2013c1c68335091e1234226845503662d54042859513b224444f2810901d2172c30681db13ce01142328064810b0a7426f806580ca0092019c033066a02141bc83b3091e12340438ac304b1021e1bc833508aa06cc5aa8204810b00cc19a8213000e0e2c02781f116122a9422683d908ba2df422381cb0b2a20d40d788308107279c488897712960e544f9407d932e01c621d89f080670e241c6837d06f20ccc1d98b47091900c601882830065015611f82370e15012e19083c08067012c018803306f22ecc019837906fa012c01881f7071a0ccc52d8b091536082c1898a42806700c4038804b00aa154c118838907162d2c5a7804f060e00cc524870d088e156c56384c310b5) (q (ReplayFast.packedGroup 6 0x2712049c0730136278408980dd028627c44ee8bbf05ba16cc4ec85bd04c6271410d8b91014a024c5e184b0811f2ce45df4075818201d41a88555011d0a660fb829e852700040584279876e0a64387427389c6162a137c3bb016109b640484791001099e1588b0f056215d452f4255831a2dca121c2bb11b5070e1fa81c284830fa4153867307a1018603089e08423127c265856d065e096a077c32706420c944f689e713ca03bc108405580aa2e2a0d8c38106e206c200fc799046e1cfa003c007003d062600381888477001c5d04051800e0142119c00709090456003811483cf001c0f34231800e099a0e8c00703a102260038088843f001c10f422b800e17c2070c00701c108a60038b98844f001c1d54219800e2e1a10bc00716d908560038b828423001c5a2420d800e299a105c007074d0816003844283f3001c5cf4171877205c205bc0b7068507c61538a6883db0a9410840df89f6037a0f5c51708c507961bd8af316e900de01b8bdc83bb105c13941db81620eec37a41d984960e220d0c1a109f1075e50a84371421007e00f8ad4839f01844f089c5043623420e6c35f06c62382034c06904f1066e1ba83110a2e186c320819a838715dc23a41c183821da41b7878683830dac3bb40ab8cb202ac32b84930c6906fe239830b0c721d520dbc3670bbd013e239804e83630e0438c41af84661c92027c459009d022e24e808b066e0d6a027c04f0955066e5f28a7a82770b2c09d819b0a3e2aea0d6cad30aca131c1e741a58ab606920d3c0eb073106961bd844682ff1ed421040e581ca066a0b8c171085605fa0d0c1d503be27120cdcb83062a0a820c5c07500ee218a0bfc17f13dd062628f850282b707e44ee82e113c101ee0ad807b1345060e1bb833d170905fe4f58439132505c64f789e9086626420b7c2b90dcd057e0af84a682db29ac2cf848a82c30dec21483de82bf10ec21b89b082bb108451d415b82ba056c0ac88d882bb255c0af88aa82af0b4438b414985aa2dca099c2b9057a1b82095c569084e159a086c3e90219049e15a861c821b0f942b386630c4629443274107887e16841a340a1899a2cc4050410382362aba080c5230b19036e3a580db12c205644744061842e085410c88c080bf19942b4404b80c2017c220815d0095018608f806081eb13041ae40538a4a014a034c1e500d1039e44d820d1379036e0ae81611155034e50f89b2805f0aec01740cb800e1d12024c35101820122063ca3f13e502f611b823f0e11028e0668ba2812723444f9817113c1024655489a0810f0cc41ac408581e22442041c0070c9902061f483a280f724dc0b688ba80db01ec04c406b82722fa2031c00700c500761a4801c80d306940e6403380da2d8a008c03300210196196831880c72d141ac4053859a09d2027c47b08fa1eda008c01111e2040c47e403b807600e4498401d803a1eea025c161114900de11b86da8067041c06340318192044c3df402b91a225dc0b1894a804b0dbc1b586a88037249407889688023042408380ff126900060188011003600044f88023886e27b2000c01b16b2009400080c90046090c52381f5030a277c015401b8022009400080c9007e00c408d801b02e601bc1d083c709f6067c0bc8185030605f4041802b84de036a00dc02b039e009408d8011000203240118031033e05e40c1817d029a006c488888913ea252c060812680372dcc1374011804a00040648065049d0006012801b17f200440188001029a00cc12b804b010a00c41c48379116a00dc2e585b9009e00c408c838906f222d401b806300a6067c0a8806a80c7232421b88ca80a7019c01880370b9616e41c4837d071a13341a5830907b20b9a025c885086e220a019c025002200040a6801b17f2001c01880330a6a20ec29740338062009400d8bf900460044000814d0066046c0258151033a05ec0b98053010e018c1df85430e562a9c52f404b8062008c012801100362fe4000814d0066012c4888063809e16dc2e48b3b1295012e012811b033e019c00385070096000412b404b8a8610f2019c007110e1f4c444852f00d2078c0eb81dd10fa21e443b817f077d000601281430562006c5fc8011004600c40008b7507120e341bc803302a2066c0ce809100c6012c0c089df17da111413789f2809700c404280370b9616e4027803104de14b404088c91152012c4634085921210dc485408180d600da019c0250022006c5fc800107120de427f8b590286008c0038031090a00cc1138080806f2cec074810b128900ce0118031110e2224034824303ba094c43b40018286008c018811b000205440ce817300c600cc1378037078e01040374033828600c4225891101b209b401940378562008c01883bf010e242c44f847706a200da031c87110c2219c44080d900ee09b45c740018236050c15880230062067c05a8063000202041df80f480030ac4011803101020efc2cb80fb070e0a4c01b889f119e22a446188c5065203fc0f18000806f009c01b84cd0b6e172404288f3121e240c081815680c7046c0cf888711120efc07a85f503c601a200dc01b00c5014e485835100a5021e042806b01e222a2042cb3b01d204244a0406b8b8a172c2de85b901460da4266401b802200940a1801b00d50206225891101b2039c2e585b9009d01a6034886680d7) (ReplayFast.packedGroup 6 0x1c42017c0a3005d01b61c4814f071a0df403641158c8a00dc01141138e4e0dac38d411184920154011407781b6111c52181cb00ee037a085c36b0ddd02b6056802282130c9c1114103823a15145d840ff895213da076c2bf06c903862cd8ab081af02e419140d584fe0a0400c406d95fa01b2066c379046100be01786e50dd1030e061878b07e21e1a061c3f907e61e6a025c04b11b9030628a83770aee198c2b4849109260e0a05ec425147501c61248070817711c4571846c815b02f405640b5854e3002051c2bf026502762ae809c812313ec0cd408f8226074201ec4ff09f60de411982748073075c010c021142e10b450a40218042255448b80d701fe00e401e8091027a050446b888d011e2852048c03d0072008405a8151150a024201ec02112aa245c4bd80a3007a2682051c97b007202d4010895502c6059446b84e7140d00f60a980f08073084c01c80a3007902d648b802101e22552051c0b50042255448b80d701fe2eb446b80a302a205ec4bd8b3f0d41028e48b802112aa040c5d18023019a08e418f888c807302d40108955122e035c07f8039014616b418e8321141a0e7c5aa803c816b030c05a89a0814700f405a802112aa245c06b80ff0072028c2d640b5816a02ec5d1818511ad028e1e28321064a283417b8a08807b268421d8a1480432854010842d142d008642380ed0302044c1d4810b13f2075c2f18917004203540848b33141a00f419080e10182028c44640e193f207540ef81e3139a27740708a18818303042d6410b81da0604423811481db268456b8b950295038642380d1000a284448b80ed13f2046412e8299140e283413280e1042e25ec4aa839302ca11e2076c27b04ad00a60858029064e1ee2072c11d00620f2a06ec3f9067a0ddc12040db888e2d34521805705f22b8a055c59701b1003e19f8341001d02862048606813b0dfc17640998a0a0a4a03fc3e9025501d639c836b0e6901be16d802f134d016e15f816e80b30a543d983f10f51015e07c8b1480a316442b840498492008a022c3c5022e0142021c3e90a0a02aa009c01303b1010600980e4807f004c10340058026001201ac013062d00c60098286805b004c16240258026092a00cc01300dd005e44c80a111d500561de8197087d004e03f8025002a0104012807f002a005c00984bd00ae016c1278019004608fc33886948027004c012807f002a015c02d8058802f01fc01a8013804a01fc00a8031007e01d402b80450086004c02d824f0132008c171823f044a1a4c2068017009200b404a4059849e008c11f856f0d35010602b805b049e1a7411f80228033015c02d824f05fe008a00bc045007e12ba00ac0410da600540098017003209c42b783670d55010636a80150026005c00c827100820164364836717ea1aaa02cc10d05561a62020c05900ae0104345408b825a04ea03fc111004a01fc0458045007e01d4016840d0092012a045c02500fe011401f807500960dac16b868a80ff0acc03f80fa80970d8450d4041833e00b601f8045135a01d4020815906c22572012c0250abe00b42cb403597ea00d2016c02d0b02161c2ac807f05d9009601281250689009602580250032005c0098015029a09c2012c09d06d61b0c01284cf0ae61a8c0458692813b1644058836b0d7d012e369836b0d8100b60b38125007e010406e86c102d21a0c157804b005a1a8c09c86b107d2036a016c041007e1a0c025801500260a2c09f802d0d5e0ff401f8045053a1ad433f804300821f0434f81951272261c4d488bd037a06ec190830f01760274076416981ba0494360816707c21abc0bb8a8f0d4605c4022804107d205a408f83b10c5a18ac3118aad0cda18c40c8818f03262be421f4191856612520bbc3f102e30f8c35840dd82ce03740b8836b07c61b220b8c1710d0a0d9c575868082e3100414240dd824a0dac06e83e90da50376022803f01b905a616b819082cf04942cb414d86ce23543554125802e0ac41ec8b2c8223000435e403180ae016c1098237006103be1f9865a81bb073420d4007873a001a06cc249045e008a056c1af0e81029e0b889e913d610bc4c740a5880607c204dc12107ee0f541eb862b0f79022e25f81fd054a022c0f6409382960534042c0cd033d01f61bd80fa80ef089c544407580ea01dc0a882ae80eb01d403bc8a3008203c44574075832a22fa038c70d0045013617480228093061c1574031849a008a015c327022216ba011c071132e00c403e80230056252c4bb816713e601242798888809324440388997006201f401189770056032403a8ba313e227b40248b52804727c40268071132e00c44a581411222222407f807700e2265c03a89f1174a008a026c071009a265a03ec071132e00c40564077811e234203ac07d0062252c0a88084809b00c44a580d7122100c64888029107600c400188d1009a17e405a80cd04be22244ec810913e209a45df81a10b6e03bc2d5404d806223444f08911013601d40a88177030203e44bb89f301b201dc04989dd051a0b74052812513b201342eb85d904c6179c2e189c5044a029c10d8a8b07f21cda049c151028e222410189f080eb026c4f089110226067c05a80cd1112024c4bb80d902d227c41a8820300ea17544f983cd09620ebc0d140a582d20a3416e812513b2176413185c31722))) (q (q (ReplayFast.packedGroup 6 0x83c00b82a302b6269c0028a1d02a2067400c8a23003605f40bc895b13020e440828221156a03ca00dc8dd06c602da00cc1511122009c0028a1d0232008c0bd81850302260400188dd0316256c04a8105046a073c09d831d03d1001e00b82a302b6269c0028a1d023202140a88a210856288c0c08006802f01344fe400d961a1434058400792b603c448d4005802e00141418838800b046c00b8aaf001a2e9400280ff03cd001608d8017155e065c0118005001a0ee40c980010032001c156802f011202aa003c11b155e008c5d28bc1010a008416f802302362124512889111ba083c03980d7048a16dc03085c9000e256c59d891a803304041cd80fa802f005c0ce83c301a9005e0a88197006208b45aa8331000200640a3806504a601bc0f28087074206a41098025015206dc00b4019800a065c0a880190062046c019822d02e6006c04d81bb00020ee40c9801f006a019c0b383770295006e04d895104c6108400d4067806a04fc0a9814b02ee0f9c0e1401f806200045aa8331023600cc1168173000a0d5c057846b003d00c629e8197000a151c0ce803080cb051c1a6401f8032007a031c153057a056200fc3ef032e0194222842110ba28bc00f8039006a059c1888164803f051c0314019832e000400c853d096e067400f806706ae0cc40724067834200d4010401f833a065c00c853d096e0034139814716ae051c0cb82890062091c19880a68033065c0068a970a4a2d840c080690c8a08b4059825a800b01b40068b4f156207dc08e80c9020600140f38199109203fc0ce802e801b007c0fa827b00f6150c29e85450042006404183c501a2019c0ce8143084611840de800d081a031c376401980f6007c2a18021078a097c0a385450a7a07d408d81930256067c0a1801903e607bc01186d7037a23b44b4892501ce226c03980b901190066159827b003205cc1988087081a097416b834d08de1dd4529876e80f701ec00f811b033e0b5c169816f037602ce0a3806f81aa09fc1238331010e029a00fc06f003d006e00d809b0889007e08d807b033e04ac0fa827f05a605cc20684f5004600d400f40ab8092015405583f507d2041a03dc19d00f5029e011834d036101ee06881f50506098412e883916ee08ac10c80cd095212d433b406f8a8601ec5d182d702dd01b60fb807b023900ee0b4836b00230004376400d91da260c0b183fe801302cc0ca800d0012029c051400d86f6028a004c51f017a00d405980a300fa06ec0b784fb00da0afc2ad852b160605140a18901026e269c43a806f045209ac0fc82130022266c01d898b01d207542e285b10f5e0714004800d0276181205ec4fb014604e42958b0280db028c03e806c814f156c176405f898a0fb402f4013962e0b2409a80df038e004a051c0a3016600d408983e907ee01ac02286330cea199c1dc80ed006a04cc01c871301b21ae40af40a38166029c01a806b006e028a03fc62d0cde01fa059c6dd06d61b7a053c07d0225022e0b88116806b022c01b80350556029c00081ae814f029c0b78035011602cc1028449017902ce1518a94814f0ed4045403581160a8c01a409b86f60e845ba8be70112087c1e5408b85560a9c051407b8a862ddc07d816e80d70fa404d405383fe0b0c26d84ec808b2a0c2cf807e80830b0409088dd150a260201bc2cf006e05c416684ef16362d440358157028604d409c824901660124088811507d226d45fd8a20806f0b3401b8b51040a01aa01bc037007e04b409c8205084500fe1668040806f014c16682490ab212b401f8b07028604d409680b3008a029c01b818700aa0fa41fb80d280a70b34124805301162d44256803f160e150c1518143026a04b4059807b014d022e102808a80f700dc0c3805507d201ea045c08b00a601ac070842280d701ac58d40ef8776042c0ed409382e2024a021c3e906ee03bc313861b00860e5c0b581be837b000406141bb82de00e20dbc77907d204fa0d7c72707d204f2024c1870091047619a811d0031068e0a687570eb61d7428484c10411068609f836702c903862a18b7480a3014407040ab80a202aa00fc051003d066e02881b6809f0144027419780a20efa0c8c05117d9063e0288bcc830f0144386417780a21e8a0b8c0510b3505be028859282d30144381416780a21e9a0b2c0510f310566028874882a701443e5414d80a21d920a5c0510f6104fe0288782827b0144397413b817e2afa099c0510b2d04ae0c38a4680f709e403d40ad89b22ff42034097832a090a038c0510b2e01c2036c06d0e610146028809711aa070204bc55703cd024e12480ac80db0dac390405180da014203cc2a503fa2952028c0790562000402880b080f30ac45878a5e80db2354133852d00f20fc41c7809306760f9c311863115ce064c15883d902960bd4116806c812700041dd852d05620f642a98bd914be1df43b882010efe1484108407991aa025c04980790b2200043d94079812e0f641c7829305621664049872b000212ec3d5812b16b20e34108825705f61eb413d80788257024c3d58779056208b417a825704b62d5413d81ab15ba11443d640978126025c08bc6450221025e049877b06de1eca049c5f701260ac42524093822e134c04b82b104ae0464049812587b603ea04bc4190562235404b8b74822f022421440a38002) (ReplayFast.packedGroup 6 0x188c1e9801b001613c428b8127051e1bfc37182b300ed002e003812300060ddc37580050dfa1a1c344800b04a20a0c12c800f035626243048453177a00ba00dc0030dd6001437e85090dea001c260820907d20fc43438689016203bc288810f15cd005e00a86f50006001c1f483f1006e005c3824015803600dc00a401b800e0f3400a80c3003e0054058801b0f0e000c0038035038200143cf84c117020dd407d401b800e0f3400d81a308be00143af401b800e005400180350102006c16b8771000a0a0c0ee401b8006001c01a80dd019e1424263801b079d007e00f80210776001c00183eb0a2214141f4803501ba011435d86b70c66195c0aa40218a5a05c43228092803f001c001875b00861d5a00bc035018100560998007079a016400183e902b9001e0038089000e000c2958035040a1d7400b80150f660b5c098841f031d005e00382050eba1be415b8379002e19d407d87b315ee1e2a00ac0210cc62944029874300ae1eb4264878a800f001c0018035003e047c01086630f861e6c00a80b102e200943ae899f004619143a14025800600d401086690c1e14145f980e2802b001c141801517d61d7200ac007000600d400f811f004219bc2d1866d0b42198c3e1899f0e86008c00a8be1031a0522011c0030f6601640f8401f8006001c01a801f006e1d7401080230b3e180c3198014802f000c0b68726802b001c37c81950f360ff400180350d8a1b1c15b82f105e600543bc80050f560094014802b0162009c00b402b8a5a022a014c007000608f405140278a4a156407e823b0292015200bc1df002e16ba012c325065203d200ac1df006a0fb402f801515ce031401580178be6005a011c66b0bde19a400f85250f360b5c3c580c3006e1d7407d837d01221eb426f8b4701761d0c0dc84dd03fe0ad402a821c803f000c01a87b302660164010866314a21f0c05a801f0eb900860018ad30c761eac0028778803f2c5c0884007800e007c08f80210dea000c09c875b014a01f43d44021825e007e3da81c0800f001c097821f174e0dec5ba838b03ca0d52003c07d003e001c3b38705056e000c01a837b0ab6062404c8731003a198c3e18af5023e0582003c00306f6156c28a805b000e06940c486ff0132135453e86de800f000c01a8415153219d42cf8ad30042001c3da8005023e07c43af4021800600d41bd855b14ae062405840078006016c3a7816d000d007e09c8160803b000c2b281ad0037001457f401783be09f2004c0350005001e0048002800b116c0d98adf06fe00b453b4003800a05a400d814d002e052c00381530006056414b816480070b540014007802e052c00d814d000a05a40108290800b000c16b800305a601c2001c003003a00140b8801f1092079a001c01b029a05a415b801d02e2006c00b80050006054c2918273000d000e00b814b003605340b481210522000c4c04021854a04f200fc01b029a001415c82b502a60b640ac401d80ba001200dc01b0b4a05a42ae8005055a00740a98133057e00e400183790452095a00ec0cd0009006e01b8028802f0224002c005023e059c0b2801b02a6104400b81830295005e00b81390009006e01b801782ca001408f8167029a005c00d814b080a0cf45c686270c5619ec00e815305ae00140b380fb012219f45a0825500a1007628a84d9057215fa00dc12f0009005e0a6816902ca059c00b814b067a02843168aad0045005e00b815902ca009c0b381690826001400d8429026628bc00e8b470635006e00281250f81005e0a6816902ca059c010815302ea01f40a54005800a052c0b287b5033500161e6800502a600c416b801b002e2ac400f401b800a054c018816505ae059c1f883770ab205c40128b7317ae036c07581b9003619f2012c03102e200140a9816502b21374019814d03fe0ad416b816707e20ddc292855901f60a0c5b98bd7041a03ac0dc801b0cfa2d040e4808f030e08742f68a83067604fc42180248067001401b8152806300140a98169006205c40198121007e0532019c03102e20a0c002815301f605a40ca8037029a0adc09e804702b20b5401e896c806300140a98645009100a658b8070804701e409e400582ce0594208800500520564011816905a615d40cd813302fe288a014c2130aea01c2002c57505720012011c16709b2104428a82bf0afe19d45418023029a00a4050814b034a1ed433e813f053604f2017c51f03120a0c1ba81a704ed00a619c833d027e1ed40a5402782ce0c2c1888a430cf9008626c81670822145415f857f0cf217bc010402389b2059c2088515057e15fc33c85ef162e0564010c1fb0279007e0b3826f0cfa05941fc814b03420ddc027849680370c4426b81ea803300d401d4017960a14641398ab101ee0a0c5eb83b3036a1542003c03b02b205340b2814b013e0102002c063162e0532001c003000a269c17589fd17a60014151814e800b05045108891000a05440bd81791446080c46e40058546000c0688a4704ad000e00c8023000e224400b82a302b6269c0028a1d148e032400188dd01ae16dc2d985bb0b6a16f430b801b003e012c01080291235008642481e103a628944e7846904162d6a00fc327004602fc0138b2f046e08d40e783730212098c1a889648037005c151815b134e001450e84311445006601180071122)) (q (ReplayFast.packedGroup 3 0x2fba004c009055a003a008c0090016001c0358002801f00e45878170801b002c006800700060024148845f000a1d7c0568756801b003433a859f000600d400e83b5013100360058007081e054400182c715420afc32a8a99001a142c1028215013a1d043d081290025002e005800f0022107c09881908023002c1bc801102de003c1c780f904da032a008c00b050604cc28e400f8016002400180070022043406687048017001c00180150dea0fc41f480170dce002c38280c105521b7a005c0150dea005c3738003000e0fa41f883770ab20064040807f008a1bac55686190c66195c00286fd0a121d8412086630936) (ReplayFast.packedGroup 1 0x200340058003002200243b3855903ce1c4422f80050ebe142400382d5012e01d2003c00b02a2001c1e6841d02e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16039 : (runProg 6 (evenMask 217) (s16039,get4 s16039 0) p16039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h48 h64 h78 h86 h90 h91 h96 h103 h106 h110 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s16039 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6168 u64 64) u74 74),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1062 117),Z7730,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u48 Z2410 48),Z3614⟩,⟨⟨(R u65 Z212 65),Z6822,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u91 (R u90 Z1423 90) 91),Z2694,Z4076⟩,⟨⟨(R u4 Z551 4),(R (R Z7081 u64 64) u74 74),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u106 Z1746 106),(R u121 Z2942 121),(R Z5051 u120 120)⟩,⟨⟨Z738,(R Z7369 u64 64),Z738,Z738⟩,(R u121 Z2121 121),Z3243,(R Z5702 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6330,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,(R (R Z7793 u64 64) u110 110),Z1161,Z1161⟩,(R (R Z2448 u103 103) u112 112),Z3732⟩,⟨⟨Z302,(R Z6899 u74 74),Z302,Z302⟩,(R Z1499 u89 89),(R u117 Z2738 117),Z4243⟩,⟨⟨Z615,(R (R (R Z7169 u64 64) u74 74) u110 110),Z615,Z615⟩,(R u40 (R u4 Z1825 4) 40),(R u121 Z3036 121),(R (R Z5147 u86 86) u103 103)⟩,⟨⟨Z811,(R Z7452 u64 64),Z811,Z811⟩,Z2222,Z3337,(R Z5807 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6528,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u32 Z1200 32),(R u57 (R u53 Z2512 53) 57),Z3787⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z6970 u64 64),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,Z1567,(R u53 Z2758 53),(R Z4548 u103 103)⟩,⟨⟨(R u78 Z680 78),Z7227,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u53 Z1891 53),Z3096,(R Z5281 u120 120)⟩,⟨⟨Z940,Z7567,Z940,Z940⟩,(R Z2266 u42 42),Z3385,(R Z5864 u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6719,(R u68 Z167 68),(R u68 Z167 68)⟩,(R u91 Z1374 91),Z2634,Z3868⟩,⟨⟨(R u65 Z431 65),(R Z7018 u110 110),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u32 Z1609 32),(R u117 Z2845 117),Z4923⟩,⟨⟨Z714,(R Z7287 u110 110),Z714,Z714⟩,(R u40 Z1984 40),Z3175,(R Z5577 u120 120)⟩,⟨⟨(R u4 Z989 4),(R Z7659 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2345 u110 110),Z3493,Z6034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6232 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R Z7747 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2414,Z3632⟩,⟨⟨Z225,(R Z6828 u64 64),Z225,Z225⟩,(R u90 Z1435 90),(R Z2715 u120 120),(R Z4107 u120 120)⟩,⟨⟨(R u4 Z560 4),(R Z7113 u74 74),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1761,(R u57 Z2951 57),(R Z5064 u86 86)⟩,⟨⟨Z742,Z7421,Z742,Z742⟩,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z3258,(R Z5724 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6344,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,(R Z7816 u64 64),Z1178,Z1178⟩,(R (R Z2452 u103 103) u112 112),Z3738⟩,⟨⟨Z321,Z6905,Z321,Z321⟩,Z1509,(R u117 Z2743 117),(R Z4472 u103 103)⟩,⟨⟨(R u78 Z626 78),Z7173,(R u78 Z626 78),(R u78 Z626 78)⟩,(R u40 (R u4 Z1837 4) 40),(R u121 (R u91 Z3040 91) 121),(R (R Z5179 u86 86) u120 120)⟩,⟨⟨(R Z859 u89 89),Z7471,(R Z859 u89 89),(R Z859 u89 89)⟩,Z2228,Z3352,(R Z5813 u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z6600 u64 64),(R u4 Z146 4),(R u4 Z146 4)⟩,(R (R (R Z1230 u86 86) u96 96) u120 120),(R u121 (R u117 Z2550 117) 121),Z3803⟩,⟨⟨(R u68 Z365 68),Z6977,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u91 Z1590 91),(R u53 Z2763 53),(R Z4636 u120 120)⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z7235,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,(R u117 Z1914 117),(R Z3100 u122 122),(R Z5308 u120 120)⟩,⟨⟨(R u91 Z958 91),(R Z7587 u64 64),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u106 Z2284 106),Z3415,(R Z5870 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6746 u74 74),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u91 Z1384 91),Z2649,Z3876⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z7031 u110 110),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,(R u32 Z1617 32),(R u57 Z2917 57),Z4978⟩,⟨⟨Z719,(R Z7291 u64 64),Z719,Z719⟩,(R u40 Z2033 40),(R Z3182 u64 64),(R Z5654 u103 103)⟩,⟨⟨(R u68 Z1004 68),(R Z7678 u110 110),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u48 Z2351 48),Z3505,Z6066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6288,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z7762 u64 64),Z1100,Z1100⟩,Z2418,Z3689⟩,⟨⟨(R Z254 u14 14),(R Z6855 u64 64),(R Z254 u14 14),(R Z254 u14 14)⟩,Z1470,(R u53 Z2721 53),(R Z4124 u86 86)⟩,⟨⟨(R u4 Z566 4),(R (R Z7117 u64 64) u74 74),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1782,(R u57 Z3002 57),(R (R Z5111 u86 86) u120 120)⟩,⟨⟨Z757,(R Z7430 u110 110),Z757,Z757⟩,Z2196,Z3291,(R Z5741 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6400 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1182,(R Z7832 u64 64),Z1182,Z1182⟩,(R u48 (R u40 Z2459 40) 48),Z3758⟩,⟨⟨(R Z332 u103 103),Z6917,(R Z332 u103 103),(R Z332 u103 103)⟩,(R u90 (R u78 Z1545 78) 90),(R u117 Z2748 117),(R Z4524 u103 103)⟩,⟨⟨(R u78 Z631 78),Z7189,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1859 68),(R Z3073 u64 64),(R (R Z5189 u86 86) u120 120)⟩,⟨⟨(R Z890 u26 26),(R Z7482 u64 64),(R Z890 u26 26),(R Z890 u26 26)⟩,Z2235,Z3359,(R Z5833 u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6646,(R u4 Z156 4),(R u4 Z156 4)⟩,(R u57 Z1253 57),Z2582,Z3833⟩,⟨⟨(R u68 Z377 68),(R Z6981 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1595,(R u53 Z2807 53),(R Z4695 u120 120)⟩,⟨⟨Z705,(R Z7253 u110 110),Z705,Z705⟩,(R u40 Z1939 40),(R u57 (R u53 Z3116 53) 57),(R Z5534 u103 103)⟩,⟨⟨(R u4 Z973 4),(R Z7628 u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2316,Z3422,Z5970⟩⟩,⟨⟨⟨Z175,Z6767,Z175,Z175⟩,(R u91 (R Z1388 u89 89) 91),Z2665,Z3880⟩,⟨⟨(R Z514 u27 27),(R Z7038 u74 74),(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R u32 Z1629 32) u64 64),(R u57 Z2922 57),(R Z5010 u103 103)⟩,⟨⟨Z725,Z7304,Z725,Z725⟩,(R u48 (R u40 Z2047 40) 48),(R (R Z3207 u110 110) u122 122),(R (R Z5659 u103 103) u120 120)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7684 u64 64) u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u48 Z2402 48),Z3546,(R Z6098 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R Z7768 u64 64),Z1137,Z1137⟩,Z2439,Z3718⟩,⟨⟨(R Z277 u86 86),(R (R Z6880 u64 64) u110 110),(R Z277 u86 86),(R Z277 u86 86)⟩,Z1476,(R u53 Z2729 53),(R (R Z4176 u86 86) u120 120)⟩,⟨⟨(R u68 Z589 68),(R Z7143 u74 74),(R u68 Z589 68),(R u68 Z589 68)⟩,(R Z1816 u103 103),(R u121 Z3026 121),(R (R Z5134 u86 86) u120 120)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z7442,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,Z2215,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z5748 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6486,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1193 32),(R Z7848 u64 64),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u48 Z2467 48),Z3776⟩,⟨⟨(R u4 Z340 4),Z6934,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u32 Z1557 32),(R u117 Z2752 117),(R (R Z4538 u103 103) u120 120)⟩,⟨⟨(R u78 Z635 78),Z7199,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u53 Z1874 53),Z3084,(R Z5231 u120 120)⟩,⟨⟨Z917,(R Z7488 u64 64),Z917,Z917⟩,Z2242,Z3376,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z6698 u64 64) u110 110),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),(R Z2607 u122 122),Z3860⟩,⟨⟨(R u1 Z392 1),(R Z7005 u110 110),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1599,(R u53 Z2820 53),Z4732⟩,⟨⟨Z710,Z7263,Z710,Z710⟩,(R (R Z1972 u104 104) u110 110),(R u121 (R u117 Z3142 117) 121),(R Z5540 u103 103)⟩,⟨⟨(R u4 Z982 4),(R Z7642 u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2321,Z3446,Z6018⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6806,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u91 (R Z1393 u89 89) 91),Z2670,Z3884⟩,⟨⟨(R u91 Z538 91),(R Z7066 u74 74),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u65 Z1700 65),(R u121 Z2936 121),(R Z5032 u120 120)⟩,⟨⟨Z733,Z7351,Z733,Z733⟩,(R u121 (R u106 Z2112 106) 121),(R Z3233 u64 64),(R Z5683 u120 120)⟩,⟨⟨Z1023,(R Z7696 u64 64),Z1023,Z1023⟩,(R u48 Z2406 48),Z3594,(R Z6142 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6174,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1064 117),(R Z7731 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u48 Z2411 48),Z3615⟩,⟨⟨(R u65 Z214 65),Z6824,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u91 (R u90 Z1424 90) 91),Z2707,(R Z4080 u103 103)⟩,⟨⟨(R u4 Z554 4),(R Z7107 u74 74),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u106 Z1749 106),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z5052 u120 120)⟩,⟨⟨Z739,(R Z7396 u64 64),Z739,Z739⟩,(R u121 Z2126 121),Z3244,(R Z5703 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6334 u110 110),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1174,(R Z7795 u64 64),Z1174,Z1174⟩,(R (R Z2449 u103 103) u112 112),Z3733⟩,⟨⟨Z303,(R (R Z6900 u64 64) u74 74),Z303,Z303⟩,Z1500,(R u117 Z2739 117),(R Z4380 u103 103)⟩,⟨⟨Z618,(R Z7170 u74 74),Z618,Z618⟩,(R u4 Z1827 4),(R u121 Z3037 121),(R Z5157 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z7457 u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2224,Z3339,Z5809⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6532 u64 64),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1202 32),(R u57 (R u53 Z2518 53) 57),Z3789⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z6971,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,Z1568,(R u53 Z2759 53),(R Z4552 u103 103)⟩,⟨⟨(R u78 Z681 78),Z7229,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u117 Z1903 117),Z3097,(R Z5288 u120 120)⟩,⟨⟨(R Z941 u27 27),Z7576,(R Z941 u27 27),(R Z941 u27 27)⟩,(R u106 Z2270 106),Z3386,(R Z5865 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6730 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u91 Z1375 91),Z2639,Z3873⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z7019,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u32 Z1611 32),(R u117 Z2847 117),(R Z4933 u120 120)⟩,⟨⟨Z716,(R Z7288 u110 110),Z716,Z716⟩,(R u40 Z1986 40),(R Z3179 u64 64),(R Z5581 u120 120)⟩,⟨⟨(R u4 Z990 4),(R Z7663 u110 110),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2346 u110 110),Z3495,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6234,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,Z7752,Z1087,Z1087⟩,Z2415,Z3635⟩,⟨⟨Z228,Z6837,Z228,Z228⟩,Z1447,Z2716,(R Z4108 u120 120)⟩,⟨⟨(R u4 Z561 4),(R (R Z7114 u74 74) u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1765,Z2999,(R Z5065 u86 86)⟩,⟨⟨Z743,(R Z7422 u64 64),Z743,Z743⟩,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z3259,(R (R Z5728 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6346 u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1179,(R Z7817 u64 64),Z1179,Z1179⟩,(R u48 Z2455 48),Z3739⟩,⟨⟨Z328,(R Z6913 u110 110),Z328,Z328⟩,(R u32 Z1515 32),(R u117 Z2744 117),(R Z4500 u120 120)⟩,⟨⟨(R u78 Z627 78),Z7176,(R u78 Z627 78),(R u78 Z627 78)⟩,(R u68 Z1848 68),(R u121 (R u91 Z3041 91) 121),(R (R Z5183 u86 86) u120 120)⟩,⟨⟨Z864,Z7472,Z864,Z864⟩,Z2230,Z3353,(R Z5824 u120 120)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z6634,(R u4 Z147 4),(R u4 Z147 4)⟩,(R (R (R Z1232 u86 86) u96 96) u120 120),(R u121 (R u117 Z2551 117) 121),Z3806⟩,⟨⟨(R u68 Z366 68),(R Z6978 u110 110),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u91 Z1591 91),(R u117 Z2784 117),Z4648⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z7237 u64 64),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,Z1924,(R Z3101 u122 122),(R Z5309 u120 120)⟩,⟨⟨(R u91 Z961 91),Z7595,(R u91 Z961 91),(R u91 Z961 91)⟩,(R Z2293 u112 112),Z3417,(R Z5871 u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z6747 u64 64) u74 74),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u91 Z1385 91),Z2660,Z3877⟩,⟨⟨Z493,(R (R Z7033 u64 64) u110 110),Z493,Z493⟩,(R u32 Z1618 32),(R u57 Z2918 57),(R Z4998 u120 120)⟩,⟨⟨Z720,(R Z7292 u64 64),Z720,Z720⟩,(R u48 (R u40 Z2038 40) 48),Z3183,(R Z5655 u103 103)⟩,⟨⟨(R u68 Z1006 68),Z7679,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2356,Z3527,Z6074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6294,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R Z7763 u110 110),Z1129,Z1129⟩,Z2419,Z3690⟩,⟨⟨(R u78 Z256 78),(R Z6862 u64 64),(R u78 Z256 78),(R u78 Z256 78)⟩,Z1471,(R u53 Z2724 53),(R (R Z4148 u86 86) u103 103)⟩,⟨⟨(R u68 Z577 68),(R Z7126 u74 74),(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1813 u103 103),(R u57 Z3010 57),(R Z5114 u86 86)⟩,⟨⟨Z758,Z7431,Z758,Z758⟩,Z2198,(R (R Z3311 u112 112) u120 120),(R (R Z5743 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z6434 u110 110),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1184 32),(R Z7844 u110 110),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u48 Z2461 48),Z3759⟩,⟨⟨(R Z333 u103 103),Z6920,(R Z333 u103 103),(R Z333 u103 103)⟩,Z1553,(R u117 Z2749 117),(R Z4532 u103 103)⟩,⟨⟨(R u78 Z632 78),Z7190,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u68 Z1860 68),(R Z3074 u64 64),(R Z5192 u86 86)⟩,⟨⟨(R u90 Z899 90),(R Z7483 u110 110),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2238,Z3372,(R Z5834 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6682,(R u4 Z157 4),(R u4 Z157 4)⟩,(R u90 Z1325 90),Z2585,Z3854⟩,⟨⟨(R Z384 u104 104),(R Z6991 u64 64),(R Z384 u104 104),(R Z384 u104 104)⟩,(R u91 Z1596 91),(R u53 Z2808 53),(R Z4716 u120 120)⟩,⟨⟨Z706,Z7255,Z706,Z706⟩,Z1942,(R u57 (R u53 Z3122 53) 57),(R Z5536 u103 103)⟩,⟨⟨(R u4 Z976 4),(R Z7632 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2318,Z3424,Z5984⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6781,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u91 (R Z1389 u89 89) 91),Z2666,Z3881⟩,⟨⟨Z515,(R Z7041 u74 74),Z515,Z515⟩,(R (R u32 Z1630 32) u64 64),(R u57 Z2927 57),Z5021⟩,⟨⟨Z728,Z7330,Z728,Z728⟩,(R u40 Z2053 40),(R (R Z3209 u110 110) u122 122),(R Z5661 u103 103)⟩,⟨⟨(R u68 Z1013 68),(R Z7686 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u48 Z2403 48),Z3586,(R Z6100 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6310,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R Z7781 u64 64),Z1146,Z1146⟩,Z2440,Z3719⟩,⟨⟨Z281,(R Z6882 u64 64),Z281,Z281⟩,(R Z1495 u89 89),(R u53 Z2735 53),(R Z4184 u86 86)⟩,⟨⟨(R u68 Z590 68),(R (R Z7144 u64 64) u74 74),(R u68 Z590 68),(R u68 Z590 68)⟩,(R Z1817 u103 103),(R u121 Z3027 121),(R (R Z5140 u86 86) u103 103)⟩,⟨⟨(R u78 Z785 78),(R Z7443 u64 64),(R u78 Z785 78),(R u78 Z785 78)⟩,Z2216,(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z5792 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6492 u64 64),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1195,(R (R Z7850 u64 64) u110 110),Z1195,Z1195⟩,(R u48 (R u40 Z2469 40) 48),Z3778⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z6942 u110 110),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,(R u32 Z1561 32),Z2753,(R (R Z4539 u103 103) u120 120)⟩,⟨⟨Z637,Z7200,Z637,Z637⟩,(R u53 Z1879 53),Z3086,Z5234⟩,⟨⟨Z924,(R Z7511 u64 64),Z924,Z924⟩,(R u48 Z2248 48),Z3380,(R Z5858 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z6700 u64 64) u110 110),(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),(R Z2611 u122 122),Z3861⟩,⟨⟨(R u1 Z398 1),Z7006,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1603 u96 96),(R u53 Z2821 53),(R Z4904 u86 86)⟩,⟨⟨Z711,(R Z7264 u64 64),Z711,Z711⟩,(R (R Z1974 u104 104) u110 110),(R u121 (R u117 Z3148 117) 121),(R Z5555 u120 120)⟩,⟨⟨(R u4 Z984 4),(R Z7648 u110 110),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2334,Z3462,(R Z6026 u64 64)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6816,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1394,Z2671,Z3885⟩,⟨⟨Z541,(R Z7070 u74 74),Z541,Z541⟩,Z1712,(R u121 Z2937 121),Z5035⟩,⟨⟨Z735,(R Z7361 u64 64),Z735,Z735⟩,(R u121 (R u106 Z2115 106) 121),(R Z3234 u64 64),Z5686⟩,⟨⟨(R u53 Z1027 53),Z7703,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u48 Z2407 48),Z3595,(R (R Z6154 u74 74) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6206,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1065 117),(R Z7732 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2412,Z3619⟩,⟨⟨(R u65 Z218 65),(R Z6825 u110 110),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u91 Z1429 91),(R Z2713 u120 120),Z4092⟩,⟨⟨(R u4 Z555 4),(R Z7109 u74 74),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u106 Z1752 106),(R u57 Z2947 57),(R Z5053 u120 120)⟩,⟨⟨Z740,(R Z7397 u64 64),Z740,Z740⟩,(R u121 Z2128 121),Z3246,(R Z5717 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6338,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1176,(R Z7796 u64 64),Z1176,Z1176⟩,(R Z2450 u112 112),Z3735⟩,⟨⟨Z304,Z6901,Z304,Z304⟩,(R u32 Z1502 32),(R u117 Z2740 117),(R Z4408 u120 120)⟩,⟨⟨(R Z620 u14 14),(R (R Z7171 u64 64) u74 74),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u40 (R u4 Z1831 4) 40),(R u121 (R u91 Z3038 91) 121),(R (R Z5161 u86 86) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7459,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2225,Z3341,(R Z5811 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6542,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1205,(R u121 (R u117 Z2538 117) 121),Z3799⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z6974,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,Z1569,(R u53 Z2761 53),(R Z4633 u120 120)⟩,⟨⟨(R u78 Z686 78),Z7233,(R u78 Z686 78),(R u78 Z686 78)⟩,(R u117 Z1905 117),Z3098,(R Z5303 u120 120)⟩,⟨⟨(R Z942 u27 27),(R Z7577 u64 64),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u106 Z2271 106),Z3412,Z5866⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6733 u74 74),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u91 Z1376 91),Z2645,Z3874⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z7021 u64 64),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u32 Z1612 32),(R u40 Z2878 40),Z4936⟩,⟨⟨Z717,(R (R Z7289 u64 64) u110 110),Z717,Z717⟩,Z1995,(R Z3180 u64 64),(R Z5582 u120 120)⟩,⟨⟨(R u68 Z999 68),(R Z7666 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2347,Z3498,Z6042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6266,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z7753 u64 64),Z1088,Z1088⟩,Z2416,Z3637⟩,⟨⟨(R Z249 u14 14),(R Z6847 u64 64),(R Z249 u14 14),(R Z249 u14 14)⟩,Z1450,(R Z2717 u120 120),Z4116⟩,⟨⟨(R u4 Z563 4),(R Z7115 u74 74),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1773,(R u57 Z3000 57),(R Z5071 u86 86)⟩,⟨⟨Z744,Z7423,Z744,Z744⟩,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z3260,(R Z5730 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6348 u64 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1180,(R Z7827 u110 110),Z1180,Z1180⟩,(R u48 (R u40 Z2456 40) 48),Z3741⟩,⟨⟨(R Z329 u103 103),Z6914,(R Z329 u103 103),(R Z329 u103 103)⟩,(R u90 (R u78 Z1532 78) 90),(R u117 Z2745 117),Z4512⟩,⟨⟨(R u78 Z628 78),Z7185,(R u78 Z628 78),(R u78 Z628 78)⟩,(R u68 Z1853 68),Z3052,(R (R Z5187 u86 86) u120 120)⟩,⟨⟨(R Z885 u26 26),(R Z7473 u64 64),(R Z885 u26 26),(R Z885 u26 26)⟩,Z2232,Z3355,(R Z5828 u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z6638 u110 110),(R u4 Z153 4),(R u4 Z153 4)⟩,(R (R Z1233 u96 96) u120 120),Z2560,Z3823⟩,⟨⟨(R u68 Z371 68),Z6979,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u91 Z1592 91),(R u117 Z2785 117),(R Z4679 u120 120)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z7246,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,(R u40 Z1935 40),(R Z3102 u122 122),(R Z5521 u103 103)⟩,⟨⟨Z966,(R Z7596 u64 64),Z966,Z966⟩,Z2295,Z3418,Z5962⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6752,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u91 Z1386 91),Z2661,Z3878⟩,⟨⟨Z500,(R Z7035 u64 64),Z500,Z500⟩,(R u32 Z1620 32),(R u57 Z2920 57),(R (R Z5008 u103 103) u120 120)⟩,⟨⟨Z722,Z7298,Z722,Z722⟩,(R u40 Z2042 40),Z3199,(R Z5657 u103 103)⟩,⟨⟨(R u68 Z1008 68),(R Z7681 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u48 Z2362 48),Z3538,(R Z6086 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6298,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R (R Z7765 u64 64) u110 110),Z1134,Z1134⟩,Z2420,Z3691⟩,⟨⟨(R u78 Z263 78),(R Z6868 u64 64),(R u78 Z263 78),(R u78 Z263 78)⟩,Z1472,(R u53 Z2725 53),(R Z4160 u86 86)⟩,⟨⟨(R u68 Z580 68),(R Z7135 u74 74),(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1814 u103 103),(R u57 Z3011 57),(R (R Z5127 u86 86) u103 103)⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z7432,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,Z2207,(R (R Z3312 u96 96) u120 120),(R Z5745 u103 103)⟩⟩,⟨⟨⟨Z88,(R Z6448 u64 64),Z88,Z88⟩,⟨(R u32 Z1187 32),(R (R Z7845 u64 64) u110 110),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u48 (R u40 Z2463 40) 48),Z3762⟩,⟨⟨Z334,Z6923,Z334,Z334⟩,(R u32 Z1555 32),(R u117 Z2750 117),(R Z4536 u103 103)⟩,⟨⟨(R u78 Z633 78),Z7191,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u68 Z1864 68),(R Z3075 u64 64),(R Z5224 u103 103)⟩,⟨⟨(R u90 Z905 90),(R (R Z7485 u64 64) u110 110),(R u90 Z905 90),(R u90 Z905 90)⟩,Z2239,Z3373,(R Z5853 u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6690 u110 110),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u90 (R (R Z1335 u74 74) u89 89) 90),Z2599,Z3858⟩,⟨⟨Z387,(R Z6997 u110 110),Z387,Z387⟩,(R u91 Z1597 91),(R u53 Z2817 53),(R Z4720 u120 120)⟩,⟨⟨Z707,(R Z7256 u64 64),Z707,Z707⟩,Z1957,(R u57 (R u53 Z3123 53) 57),(R Z5537 u103 103)⟩,⟨⟨(R u4 Z978 4),(R Z7639 u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2319,Z3441,Z5994⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6792 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u91 (R Z1390 u89 89) 91),Z2667,Z3882⟩,⟨⟨(R Z517 u27 27),(R Z7042 u74 74),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u1 Z1663 1),(R u57 Z2928 57),(R Z5025 u120 120)⟩,⟨⟨Z729,Z7341,Z729,Z729⟩,Z2083,Z3211,(R Z5662 u103 103)⟩,⟨⟨(R u68 Z1015 68),(R Z7687 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u48 Z2404 48),Z3589,(R Z6110 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,(R Z7790 u64 64),Z1151,Z1151⟩,Z2443,Z3721⟩,⟨⟨Z295,(R Z6883 u64 64),Z295,Z295⟩,(R Z1496 u89 89),(R u53 Z2736 53),(R Z4188 u86 86)⟩,⟨⟨(R u68 Z592 68),(R Z7165 u74 74),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1818,(R u121 Z3028 121),(R (R Z5142 u86 86) u103 103)⟩,⟨⟨(R u78 Z786 78),(R Z7449 u110 110),(R u78 Z786 78),(R u78 Z786 78)⟩,Z2219,Z3317,Z5795⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6518 u110 110),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1196 32),(R (R Z7851 u64 64) u110 110),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u48 (R u40 Z2472 40) 48),Z3780⟩,⟨⟨(R u4 Z345 4),Z6943,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u32 Z1562 32),(R u53 Z2755 53),(R (R Z4540 u103 103) u120 120)⟩,⟨⟨Z639,(R Z7201 u64 64),Z639,Z639⟩,(R u53 Z1885 53),Z3088,(R Z5254 u120 120)⟩,⟨⟨Z930,(R Z7565 u64 64),Z930,Z930⟩,(R u48 Z2249 48),Z3382,Z5860⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6708 u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u91 Z1372 91),Z2613,Z3862⟩,⟨⟨(R u65 Z424 65),(R Z7008 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1607 32),(R u53 Z2822 53),(R (R Z4910 u86 86) u103 103)⟩,⟨⟨Z712,(R Z7277 u64 64),Z712,Z712⟩,(R (R Z1976 u104 104) u110 110),(R u121 (R u117 Z3149 117) 121),(R Z5562 u120 120)⟩,⟨⟨(R u4 Z986 4),(R Z7651 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2342 u110 110),Z3465,(R Z6028 u64 64)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6818,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1418 u26 26) u27 27),Z2677,Z3886⟩,⟨⟨Z546,(R Z7071 u74 74),Z546,Z546⟩,(R Z1734 u42 42),(R u121 Z2939 121),(R Z5043 u120 120)⟩,⟨⟨Z736,Z7365,Z736,Z736⟩,(R u121 (R u106 Z2117 106) 121),(R Z3235 u64 64),(R Z5694 u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z7704 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u48 Z2408 48),Z3596,(R Z6162 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6218 u110 110),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z7740 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2413,Z3620⟩,⟨⟨(R u65 Z219 65),Z6827,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u91 Z1430 91),(R Z2714 u120 120),(R Z4105 u120 120)⟩,⟨⟨(R u4 Z557 4),(R Z7111 u74 74),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u106 Z1755 106),(R u57 Z2948 57),(R Z5061 u86 86)⟩,⟨⟨Z741,Z7420,Z741,Z741⟩,(R u106 Z2164 106),Z3247,(R (R Z5721 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6342,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,(R (R Z7814 u64 64) u110 110),Z1177,Z1177⟩,(R (R Z2451 u103 103) u112 112),Z3737⟩,⟨⟨Z307,Z6902,Z307,Z307⟩,(R u32 Z1504 32),(R u117 Z2741 117),Z4420⟩,⟨⟨(R Z621 u14 14),(R (R Z7172 u64 64) u74 74),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u40 (R u4 Z1836 4) 40),(R u121 Z3039 121),(R (R Z5168 u86 86) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z7460 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2226,Z3351,(R Z5812 u120 120)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z6568 u64 64),(R u4 Z145 4),(R u4 Z145 4)⟩,(R (R Z1229 u86 86) u96 96),(R u121 (R u117 Z2544 117) 121),Z3801⟩,⟨⟨(R u68 Z361 68),Z6975,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1573,(R u53 Z2762 53),(R Z4635 u120 120)⟩,⟨⟨(R u78 Z692 78),(R Z7234 u110 110),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u117 Z1907 117),(R Z3099 u122 122),(R Z5307 u120 120)⟩,⟨⟨(R u91 Z954 91),Z7586,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u106 Z2282 106),Z3413,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6736 u74 74),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u91 Z1377 91),Z2646,Z3875⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z7030 u64 64),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,(R u32 Z1614 32),(R u57 Z2914 57),(R Z4975 u120 120)⟩,⟨⟨Z718,Z7290,Z718,Z718⟩,(R u48 (R u40 Z2032 40) 48),(R Z3181 u64 64),(R Z5583 u120 120)⟩,⟨⟨(R u68 Z1002 68),(R Z7672 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u48 Z2350 48),Z3501,Z6062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6278 u110 110),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,Z7761,Z1090,Z1090⟩,Z2417,Z3641⟩,⟨⟨(R Z250 u14 14),Z6854,(R Z250 u14 14),(R Z250 u14 14)⟩,Z1469,(R Z2718 u120 120),Z4120⟩,⟨⟨(R u4 Z564 4),(R Z7116 u74 74),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1779,(R u57 Z3001 57),(R Z5072 u86 86)⟩,⟨⟨Z756,Z7429,Z756,Z756⟩,Z2189,Z3263,(R Z5731 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6386 u110 110),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,(R Z7831 u64 64),Z1181,Z1181⟩,(R u48 Z2458 48),Z3756⟩,⟨⟨(R Z330 u103 103),(R Z6916 u64 64),(R Z330 u103 103),(R Z330 u103 103)⟩,(R u78 Z1536 78),(R u117 Z2747 117),(R Z4520 u103 103)⟩,⟨⟨(R u78 Z629 78),Z7186,(R u78 Z629 78),(R u78 Z629 78)⟩,(R u68 Z1854 68),Z3072,(R (R Z5188 u86 86) u120 120)⟩,⟨⟨(R Z888 u26 26),Z7481,(R Z888 u26 26),(R Z888 u26 26)⟩,Z2233,Z3357,(R Z5832 u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6642,(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R (R Z1234 u86 86) u96 96) u120 120),Z2581,Z3830⟩,⟨⟨(R u68 Z372 68),Z6980,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1594,(R u117 Z2787 117),(R Z4680 u120 120)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z7247 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,(R u40 Z1937 40),(R u57 (R u53 Z3110 53) 57),(R Z5528 u120 120)⟩,⟨⟨Z970,(R Z7604 u64 64),Z970,Z970⟩,Z2299,Z3420,Z5966⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6762,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u91 Z1387 91),Z2663,Z3879⟩,⟨⟨Z506,(R Z7036 u64 64),Z506,Z506⟩,(R u32 Z1623 32),(R u57 Z2921 57),(R Z5009 u103 103)⟩,⟨⟨Z723,(R Z7303 u110 110),Z723,Z723⟩,(R u48 (R u40 Z2044 40) 48),(R (R Z3205 u110 110) u122 122),(R Z5658 u103 103)⟩,⟨⟨(R u68 Z1010 68),(R Z7682 u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2401,Z3540,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,(R Z7767 u64 64),Z1135,Z1135⟩,Z2421,Z3696⟩,⟨⟨(R u78 Z269 78),Z6876,(R u78 Z269 78),(R u78 Z269 78)⟩,Z1473,(R u53 Z2728 53),(R (R Z4175 u86 86) u120 120)⟩,⟨⟨(R u68 Z581 68),(R (R Z7136 u64 64) u74 74),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1815,(R u57 Z3013 57),(R Z5130 u86 86)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z7433 u64 64),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,Z2210,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z5747 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6478 u110 110),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1191 32),(R Z7847 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u48 (R u40 Z2465 40) 48),Z3763⟩,⟨⟨(R u4 Z335 4),Z6929,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u32 Z1556 32),(R u117 Z2751 117),(R (R Z4537 u103 103) u120 120)⟩,⟨⟨(R u78 Z634 78),(R Z7198 u110 110),(R u78 Z634 78),(R u78 Z634 78)⟩,Z1871,Z3083,Z5226⟩,⟨⟨(R Z913 u86 86),(R Z7487 u64 64),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2241,Z3375,Z5855⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6694 u110 110),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),Z2602,Z3859⟩,⟨⟨(R u1 Z389 1),(R Z7000 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1598 91),(R u53 Z2818 53),Z4727⟩,⟨⟨Z709,(R Z7261 u110 110),Z709,Z709⟩,(R (R Z1971 u104 104) u110 110),(R u121 (R u117 Z3136 117) 121),(R (R Z5538 u103 103) u120 120)⟩,⟨⟨(R u4 Z980 4),Z7641,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2320,Z3445,(R Z6014 u110 110)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6794,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u91 (R Z1391 u89 89) 91),Z2668,Z3883⟩,⟨⟨(R u91 Z531 91),(R Z7051 u74 74),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u65 Z1689 65),(R u57 Z2929 57),Z5028⟩,⟨⟨Z732,(R Z7342 u64 64),Z732,Z732⟩,(R u57 Z2095 57),(R Z3232 u64 64),(R Z5676 u120 120)⟩,⟨⟨(R u68 Z1016 68),Z7695,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u48 Z2405 48),Z3591,(R Z6114 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1153,(R Z7791 u110 110),Z1153,Z1153⟩,Z2446,Z3726⟩,⟨⟨Z301,(R Z6889 u74 74),Z301,Z301⟩,(R Z1498 u89 89),(R u117 Z2737 117),(R Z4212 u103 103)⟩,⟨⟨Z599,(R (R Z7168 u74 74) u110 110),Z599,Z599⟩,(R u4 Z1822 4),(R u121 (R u91 Z3029 91) 121),(R (R Z5143 u86 86) u103 103)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7451,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z2220,Z3331,(R Z5803 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6526,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),(R Z7852 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R u48 Z2477 48) u64 64),Z3784⟩,⟨⟨(R u4 Z346 4),(R Z6945 u64 64),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u32 Z1563 32),(R u53 Z2757 53),(R Z4544 u103 103)⟩,⟨⟨Z651,Z7225,Z651,Z651⟩,(R u53 Z1888 53),Z3095,(R Z5266 u103 103)⟩,⟨⟨(R Z938 u27 27),(R Z7566 u64 64),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2250,Z3384,(R Z5863 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6712 u64 64),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u91 Z1373 91),Z2623,Z3866⟩,⟨⟨(R u65 Z428 65),(R Z7015 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u32 Z1608 32),(R u117 Z2843 117),(R (R Z4917 u86 86) u120 120)⟩,⟨⟨Z713,Z7285,Z713,Z713⟩,(R u40 Z1982 40),Z3158,(R Z5573 u120 120)⟩,⟨⟨(R u4 Z987 4),(R Z7656 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2344 u110 110),Z3488,(R Z6030 u74 74)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6821,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u91 (R u90 Z1422 90) 91),Z2691,(R Z3930 u103 103)⟩,⟨⟨(R u4 Z548 4),(R Z7080 u74 74),(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1736 u42 42),(R u121 Z2940 121),(R Z5047 u120 120)⟩,⟨⟨Z737,Z7368,Z737,Z737⟩,(R u121 (R u106 Z2119 106) 121),Z3237,(R Z5698 u120 120)⟩,⟨⟨(R u53 Z1038 53),(R Z7728 u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u48 Z2409 48),Z3613,(R Z6164 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16039 ok16039)
