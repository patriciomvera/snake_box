import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s15338 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 139654889193556) (lf 548875) (lf 548875)) (lf 1450033) (lf 15101272273) (lf 112159246352414)) (node (node (lf 112711552835723) (lf 1022424879364341808) (lf 112711552835723) (lf 112711552835723)) (lf 17047216314) (lf 7584211047) (lf 138553901244518)) (node (node (lf 3825410069) (lf 891800697216483350) (lf 3825410069) (lf 3825410069)) (lf 1663171) (lf 7986798647) (lf 125356809224292)) (node (lf 88859811120682653817520134) (lf 64327403610181) (lf 3309873) (lf 123151745450038))) (node (node (node (lf 106501) (lf 124805308317708) (lf 106501) (lf 106501)) (lf 12148170915) (lf 65427989127207) (lf 1035923580867362862)) (node (node (lf 927837190414786694) (lf 1044959922616074328) (lf 927837190414786694) (lf 927837190414786694)) (lf 55531042086981) (lf 16040911023) (lf 138550142418974)) (node (node (lf 12550627467) (lf 1044923084815794202) (lf 12550627467) (lf 12550627467)) (lf 130306960629901) (lf 1777849) (lf 138553498894432)) (node (lf 11879653543) (lf 1777753) (lf 3457357) (lf 1008918479200059468))) (node (node (node (lf 1630343) (lf 124805308383252) (lf 1630343) (lf 1630343)) (lf 34638441930791) (lf 15638257865) (lf 112159246417996)) (node (node (lf 11879587985) (lf 720657313769357326) (lf 11879587985) (lf 11879587985)) (lf 98531217821732469624815622) (lf 16175177937) (lf 16912957470)) (node (node (lf 34636696838159) (lf 936853186835775550) (lf 34636696838159) (lf 34636696838159)) (lf 13893198023) (lf 17114833137) (lf 1135039059170557998)) (node (lf 12550758563) (lf 53332555767885) (lf 3490145) (lf 138553499009120))) (node (node (node (lf 1646761) (lf 124806919094328) (lf 1646761) (lf 1646761)) (lf 104466155389082) (lf 1859755) (lf 16912539732)) (node (node (lf 810731505810817156) (lf 8117504219226196017166) (lf 810731505810817156) (lf 810731505810817156)) (lf 13490512069) (lf 1859795) (lf 963865989312331822)) (node (node (lf 1315106069458231300) (lf 8117504250012521594950) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 132505178579145) (lf 3162383) (lf 1080989266974998628)) (node (lf 26941189316623) (lf 139653010866382) (lf 3252619) (lf 8486466156383682871372)))) (node (node (node (node (lf 1138821) (lf 1135039062526001248) (lf 1138821) (lf 1138821)) (lf 97318524526737) (lf 843875) (lf 131950455947294)) (node (node (lf 7527046280383705464964) (lf 1044959919931719728) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 516153) (lf 8523735143) (lf 1144046255808168048)) (node (node (lf 10805780631) (lf 1044923084547358742) (lf 10805780631) (lf 10805780631)) (lf 44535388872717) (lf 2023639) (lf 963882481986748492)) (node (lf 1035920284480454790) (lf 102762974726248130400518164) (lf 3506487) (lf 1080981565829988406))) (node (node (node (lf 1155205) (lf 1022421578413490188) (lf 1155205) (lf 1155205)) (lf 101716973740197) (lf 128108608413863) (lf 16912908421)) (node (node (lf 3288473615) (lf 720658413146783756) (lf 3288473615) (lf 3288473615)) (lf 125907840311491) (lf 1974385) (lf 16912908318)) (node (node (lf 6241345557) (lf 828759099197292592) (lf 6241345557) (lf 6241345557)) (lf 8707854109071898132620) (lf 16980484317) (lf 1144039661221429348)) (node (lf 12416524453) (lf 12691792317210304249880) (lf 3375445) (lf 1008919578711687246))) (node (node (node (lf 79791760605869320014184452) (lf 1044959918052671508) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 34638307581975) (lf 909421) (lf 1035940073541779532)) (node (node (lf 10134659219) (lf 7305586271203111387150) (lf 10134659219) (lf 10134659219)) (lf 8486430125394151096454) (lf 132506789224625) (lf 138552290164766)) (node (node (lf 123156108083344) (lf 990899680899203140) (lf 123156108083344) (lf 123156108083344)) (lf 8781587041621250719886) (lf 2072801) (lf 139650460450942)) (node (lf 95119232770189) (lf 15101305037) (lf 3424615) (lf 1144040761672581222))) (node (node (node (lf 9597722763) (lf 124808529707088) (lf 9597722763) (lf 9597722763)) (lf 4228309039) (lf 7584194637) (lf 138552827101189)) (node (node (lf 47830836387863) (lf 828750302298963988) (lf 47830836387863) (lf 47830836387863)) (lf 14027399365) (lf 2007157) (lf 112162267037772)) (node (lf 99517413531813) (lf 8855446076609906966672) (lf 3490079) (lf 1144046258828066928)) (node (lf 105015240155303) (lf 193520556802136) (lf 3416479) (lf 1144052857508446284)))) (node (node (node (node (lf 1597575) (lf 9372026979807314968678) (lf 1597575) (lf 1597575)) (lf 797232803100295312) (lf 1859747) (lf 95669055447086)) (node (node (lf 25840603766799) (lf 1022425979815510078) (lf 25840603766799) (lf 25840603766799)) (lf 175926021652528) (lf 8523735087) (lf 112161729380382)) (node (node (lf 12416393365) (lf 792721505682587674) (lf 12416393365) (lf 12416393365)) (lf 100344827939109294114897932) (lf 2023641) (lf 117659287601236)) (node (lf 3825541159) (lf 12618104419007622332438) (lf 3547567) (lf 138553766740022))) (node (node (node (lf 1105927) (lf 1022435872064864268) (lf 1105927) (lf 1105927)) (lf 134702591025317) (lf 9076843046387410583718) (lf 131950455947318)) (node (node (lf 5436219409) (lf 828750301762093068) (lf 5436219409) (lf 5436219409)) (lf 1026932878448541828) (lf 13577312605488510992432) (lf 131948911968286)) (node (node (lf 172045) (lf 972874287273410608) (lf 172045) (lf 172045)) (lf 44535523106831) (lf 14093884496544902529086) (lf 139654889570430)) (node (lf 1342097980609806346) (lf 1810643) (lf 3473751) (lf 123157785346132))) (node (node (node (lf 1646727) (lf 1022425977131155478) (lf 1646727) (lf 1646727)) (lf 12416622761) (lf 1958125) (lf 1008919575289135182)) (node (node (lf 10403111059) (lf 855771899660582926) (lf 10403111059) (lf 10403111059)) (lf 1646665) (lf 679987) (lf 138552827101214)) (node (node (lf 123156108083344) (lf 1044956070567280732) (lf 123156108083344) (lf 123156108083344)) (lf 62128917192783) (lf 3514795) (lf 1080976072835465292)) (node (lf 130303739076749) (lf 1843415) (lf 3457387) (lf 8855365009061525962828))) (node (node (node (lf 10403045515) (lf 1022408385884373028) (lf 10403045515) (lf 10403045515)) (lf 8523341871) (lf 16175177933) (lf 1026943869403299936)) (node (node (lf 83573018345606) (lf 990879888884596756) (lf 83573018345606) (lf 83573018345606)) (lf 15638077641) (lf 2007221) (lf 131953476337776)) (node (lf 8412490009117514285188) (lf 5704933443) (lf 3227941) (lf 126456320278582)) (node (lf 131403519221903) (lf 15101272273) (lf 3441023) (lf 1144052857642664014)))) (node (node (node (node (lf 1335443) (lf 1022395190134030348) (lf 1335443) (lf 1335443)) (lf 1080961229026295952) (lf 107598678076773038304280612) (lf 125355869397092)) (node (node (lf 81605370723237347941498886) (lf 1022431477910601798) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 14161584323) (lf 16175194319) (lf 131952938975262)) (node (node (lf 14564139161) (lf 891800697484918810) (lf 14564139161) (lf 14564139161)) (lf 121510062301325) (lf 2007257) (lf 1008923975818674262)) (node (lf 3825606697) (lf 14564384919) (lf 3162439) (lf 1144046255204073526))) (node (node (node (lf 581639) (lf 124805308334094) (lf 581639) (lf 581639)) (lf 1098979476296319124) (lf 13282160193960348811304) (lf 113262181015630)) (node (node (lf 14026940559) (lf 936836692819181580) (lf 14026940559) (lf 14026940559)) (lf 56630687883331) (lf 16175194345) (lf 117660227125278)) (node (node (lf 1279072873453092876) (lf 936849888300892216) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 14027448519) (lf 2089207) (lf 138550948773934)) (node (lf 11611234443) (lf 1728667) (lf 3277145) (lf 138552827920470))) (node (node (node (lf 1384593) (lf 1044959918455324698) (lf 1384593) (lf 1384593)) (lf 105015911211163) (lf 1958115) (lf 1144027564110495822)) (node (node (lf 14161240211) (lf 990879888481943566) (lf 14161240211) (lf 14161240211)) (lf 7047028805) (lf 2007219) (lf 138554572144670)) (node (node (lf 8338730055520019054755) (lf 8117504232420335550502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 101553901350691461164236816) (lf 3260681) (lf 1026943872423198816)) (node (lf 1062946280693907596) (lf 1761487) (lf 3482023) (lf 1080976068271833164))) (node (node (node (lf 13624369291) (lf 1022424878693253158) (lf 13624369291) (lf 13624369291)) (lf 69823216607263) (lf 15906676909) (lf 1144037459715145824)) (node (node (lf 1253401) (lf 792721505414152214) (lf 1253401) (lf 1253401)) (lf 13758980291) (lf 8523800679) (lf 11543412790)) (node (lf 56628003266595) (lf 1728707) (lf 3309863) (lf 1026932871938015286)) (node (lf 8781442908838841073806) (lf 15101206689) (lf 139647037456389) (lf 1144039658134208596))))) (node (node (node (node (node (lf 286739) (lf 8486529212276024311894) (lf 286739) (lf 286739)) (lf 7583703087) (lf 15101272225) (lf 9060384798)) (node (node (lf 112711552868493) (lf 1022425978875985968) (lf 112711552868493) (lf 112711552868493)) (lf 139650796044462) (lf 8523751535) (lf 1144040757645852677)) (node (node (lf 5972893717) (lf 936836693490270230) (lf 5972893717) (lf 5972893717)) (lf 1663115) (lf 7986667575) (lf 16912957612)) (node (lf 127005338427555) (lf 48933972254741) (lf 3408183) (lf 125351037141046))) (node (node (node (lf 172037) (lf 1022408384273760268) (lf 172037) (lf 172037)) (lf 12148170899) (lf 57731273252903) (lf 138550143148078)) (node (node (lf 927837190347636870) (lf 1044959922884509788) (lf 927837190347636870) (lf 927837190347636870)) (lf 97926090784102505085681668) (lf 17114718415) (lf 1144009971319816222)) (node (node (lf 102264984453258) (lf 828753601639153702) (lf 102264984453258) (lf 102264984453258)) (lf 8707854109071898132676) (lf 1108019664322756792) (lf 1144037462198173792)) (node (lf 12416524455) (lf 53332287348821) (lf 3457359) (lf 1080976073238118476))) (node (node (node (lf 204817) (lf 1022413882368851988) (lf 204817) (lf 204817)) (lf 34638441930775) (lf 16175145189) (lf 963882479503720524)) (node (node (lf 14027202705) (lf 720658413281001486) (lf 14027202705) (lf 14027202705)) (lf 98531217821735768226848774) (lf 16175177905) (lf 139650460008478)) (node (node (lf 1288063580369010710) (lf 972881983854805054) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 13893197967) (lf 2089201) (lf 12080283702)) (node (lf 12550758539) (lf 6510321749) (lf 3514795) (lf 1144037463137697888))) (node (node (node (lf 7379454317793767374980) (lf 124807321747518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 102816283967642) (lf 1663147) (lf 1035945568885194757)) (node (node (lf 98966046916740) (lf 720658413683654676) (lf 98966046916740) (lf 98966046916740)) (lf 14027399367) (lf 1859763) (lf 1026916384095633454)) (node (lf 99517413499043) (lf 132506252353741) (lf 3277077) (lf 1144039661758300260)) (node (lf 91277957943849737030778894) (lf 1843297) (lf 3449251) (lf 8855401037858544992332)))) (node (node (node (node (lf 1204357) (lf 1135039062794436708) (lf 1204357) (lf 1204357)) (lf 132503030849709) (lf 1876195) (lf 16911679493)) (node (node (lf 918828891447050372) (lf 1022421581366280248) (lf 918828891447050372) (lf 918828891447050372)) (lf 516145) (lf 7449927759) (lf 139654889250942)) (node (node (lf 12416393367) (lf 8560181045397803286550) (lf 12416393367) (lf 12416393367)) (lf 51132727140365) (lf 17114783975) (lf 1008918478260535372)) (node (lf 1035923583015338118) (lf 48934106488855) (lf 3522871) (lf 1026943867054456886))) (node (node (node (lf 1220741) (lf 1022424876948422668) (lf 1220741) (lf 1220741)) (lf 101716973740181) (lf 135805189808295) (lf 16912908423)) (node (node (lf 5435957263) (lf 720660612170072076) (lf 5435957263) (lf 5435957263)) (lf 918844288368394372) (lf 62129722695761) (lf 139650057355294)) (node (node (lf 221197) (lf 855780696961564720) (lf 221197) (lf 221197)) (lf 8707854107422429315212) (lf 139104597410012) (lf 1080990365949755494)) (node (lf 15637749925) (lf 14564384969) (lf 3424597) (lf 1035941176475959374))) (node (node (node (lf 1187975) (lf 124805308399638) (lf 1187975) (lf 1187975)) (lf 93696104730989123407757334) (lf 893003) (lf 138552156414028)) (node (node (lf 10403094675) (lf 720660612304289806) (lf 10403094675) (lf 10403094675)) (lf 8486466154191170060422) (lf 16174948529) (lf 123151745450014)) (node (node (lf 15033704600) (lf 990900780410830918) (lf 15033704600) (lf 15033704600)) (lf 1712209) (lf 1974497) (lf 927853685504589900)) (node (lf 97318390243469) (lf 16980386013) (lf 3457383) (lf 138554572750960))) (node (node (node (lf 10403029131) (lf 124809066578008) (lf 10403029131) (lf 10403029131)) (lf 4228309023) (lf 7315693645) (lf 138552827502678)) (node (node (lf 47830836371475) (lf 855771900063236116) (lf 47830836371475) (lf 47830836371475)) (lf 14564270277) (lf 7852564565) (lf 12081004628)) (node (lf 125906229469349) (lf 8855446076609906933904) (lf 3522847) (lf 139654889635966)) (node (lf 97318524477583) (lf 193520556802128) (lf 3359103) (lf 1080977167783460942)))) (node (node (node (node (lf 1204363) (lf 1144052859253276774) (lf 1204363) (lf 1204363)) (lf 1080961229026328744) (lf 1876069) (lf 12081004677)) (node (node (lf 25840603750411) (lf 1022431477373730878) (lf 25840603750411) (lf 25840603750411)) (lf 4765294659) (lf 7449731119) (lf 11543412766)) (node (node (lf 14563877013) (lf 828750302701617178) (lf 14563877013) (lf 14563877013)) (lf 112713566560397) (lf 2023609) (lf 123156845822036)) (node (lf 7046766631) (lf 14564384979) (lf 3195205) (lf 1144039658134208566))) (node (node (node (lf 122887) (lf 1022438071088152588) (lf 122887) (lf 122887)) (lf 134702591025301) (lf 9076870067985174806694) (lf 16911876101)) (node (node (lf 9731956877) (lf 855771899526365196) (lf 9731956877) (lf 9731956877)) (lf 1026932878649892996) (lf 13577312605488510795824) (lf 16911876126)) (node (node (lf 6241296397) (lf 990888685782925360) (lf 6241296397) (lf 6241296397)) (lf 12322920481182758551622) (lf 1720444884832141374) (lf 102266258767918)) (node (lf 11745468587) (lf 1810635) (lf 3490135) (lf 126456320278612))) (node (node (node (lf 1187973) (lf 1022431474689376278) (lf 1187973) (lf 1187973)) (lf 12416622745) (lf 1941731) (lf 1035941170838618117)) (node (node (lf 12013723795) (lf 882793497424855054) (lf 12013723795) (lf 12013723795)) (lf 4899528773) (lf 111830139851395718072385586) (lf 138553498271774)) (node (node (lf 2617548835) (lf 6789194543922755797030) (lf 2617548835) (lf 2617548835)) (lf 62128917192781) (lf 3547567) (lf 1008919578309034062)) (node (lf 792728653582860428) (lf 1843407) (lf 3285391) (lf 963882476215369804))) (node (node (node (lf 11476787339) (lf 1044959919126413348) (lf 11476787339) (lf 11476787339)) (lf 8523341855) (lf 16175177901) (lf 1035951066443415557)) (node (node (lf 963853893275631750) (lf 1044923084413141012) (lf 963853893275631750) (lf 963853893275631750)) (lf 8560262142083443769540) (lf 16980549861) (lf 16912908460)) (node (lf 8412526037914533249156) (lf 1761491) (lf 3309861) (lf 16912957494)) (node (lf 105015105872015) (lf 1843417) (lf 3473791) (lf 1008923970718318676)))) (node (node (node (node (lf 1597587) (lf 1022398488668962828) (lf 1597587) (lf 1597587)) (lf 1080961228892078224) (lf 9003074085041039229124) (lf 131952939163760)) (node (node (lf 96216999387275) (lf 1022435876628267088) (lf 96216999387275) (lf 96216999387275)) (lf 13624729795) (lf 16175194287) (lf 16912842782)) (node (node (lf 7969822190145161576596) (lf 936836693758705690) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 130306155323533) (lf 2007225) (lf 1026938374328189014)) (node (lf 7046832169) (lf 135804250415255) (lf 3211591) (lf 139654889193526))) (node (node (node (lf 1171591) (lf 1022413881966198798) (lf 1171591) (lf 1171591)) (lf 9002839869819446395028) (lf 13282160193960214593576) (lf 16912957573)) (node (node (lf 10805715085) (lf 972865489838211084) (lf 10805715085) (lf 10805715085)) (lf 56630687948871) (lf 16175194321) (lf 123157785346078)) (node (node (lf 17044242358287) (lf 972878685319921720) (lf 17044242358287) (lf 17044242358287)) (lf 114912858267791) (lf 2089199) (lf 1144016571611463726)) (node (lf 11745452195) (lf 1663131) (lf 3318163) (lf 1144031965579558998))) (node (node (node (lf 1646737) (lf 124805576917028) (lf 1646737) (lf 1646737)) (lf 102816351084699) (lf 1958091) (lf 123154362794068)) (node (node (lf 10182981044251920580612) (lf 1044923084010487822) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 5973352521) (lf 2023651) (lf 139654889193502)) (node (node (lf 1351717) (lf 8560118009296671146032) (lf 1351717) (lf 1351717)) (lf 132505178595533) (lf 3293449) (lf 1080987067951743072)) (node (lf 1062944631225090188) (lf 2089175) (lf 3391859) (lf 138552155996236))) (node (node (node (lf 1155085) (lf 1022431475763118118) (lf 1155085) (lf 1155085)) (lf 140200551866543) (lf 16980484301) (lf 1080990361923141637)) (node (node (lf 1677910037) (lf 828750302433181718) (lf 1677910037) (lf 1677910037)) (lf 1679563) (lf 8523800663) (lf 123156845822006)) (node (lf 56628540203047) (lf 1728659) (lf 3326247) (lf 1080976068271767606)) (node (lf 8781505959783715651726) (lf 1843361) (lf 11543830558) (lf 1144040757645852756))))) (node (node (node (node (node (lf 548899) (lf 1135039061854912598) (lf 548899) (lf 548899)) (lf 11216124826914795094032) (lf 1859683) (lf 117656804573214)) (node (node (lf 774698310208405636) (lf 1022431476434206768) (lf 774698310208405636) (lf 774698310208405636)) (lf 17047216302) (lf 7584211023) (lf 1144040758250029158)) (node (node (lf 5973155865) (lf 972865490509299734) (lf 5973155865) (lf 5973155865)) (lf 1679437) (lf 2089207) (lf 139650460385406)) (node (lf 783718705347707014) (lf 102762974726248130400632900) (lf 3424567) (lf 131948912214070))) (node (node (node (lf 303109) (lf 1022413881831981068) (lf 303109) (lf 303109)) (lf 12550824099) (lf 108203214782563847118798886) (lf 1144009971924451374)) (node (node (lf 1187857) (lf 720654015100207116) (lf 1187857) (lf 1187857)) (lf 97926681079912863791333380) (lf 17114718383) (lf 12483723294)) (node (node (lf 1812111373) (lf 855775199403425830) (lf 1812111373) (lf 1812111373)) (lf 8117504253868195217548) (lf 1040507) (lf 1080989266438127716)) (node (lf 15637749927) (lf 103971162662587912732344344) (lf 3178833) (lf 138552156831820))) (node (node (node (lf 335889) (lf 1022424877485293588) (lf 335889) (lf 335889)) (lf 31339772698647) (lf 15638241449) (lf 1008918475777507404)) (node (node (lf 1204243) (lf 6124994650483552600078) (lf 1204243) (lf 1204243)) (lf 127007486173379) (lf 16175145169) (lf 112155823800350)) (node (node (lf 10551816850382935736334) (lf 990896382364319806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 13893165199) (lf 2089185) (lf 125356809289828)) (node (lf 97318390292645) (lf 6510321741) (lf 3539297) (lf 1080990366889279590))) (node (node (node (lf 1006739467) (lf 124807724400708) (lf 1006739467) (lf 1006739467)) (lf 855786745484361882) (lf 1071986468854513834) (lf 1035945571099918422)) (node (node (lf 98966248267908) (lf 720660612706942996) (lf 98966248267908) (lf 98966248267908)) (lf 14564270279) (lf 1728691) (lf 138550143451182)) (node (lf 125905692565667) (lf 8855446076609906966728) (lf 3326231) (lf 1080990366486626406)) (node (lf 105015240155307) (lf 53332555800657) (lf 3187075) (lf 9371909871923351961676)))) (node (node (node (node (lf 1138823) (lf 1144052859119059044) (lf 1138823) (lf 1138823)) (lf 132503030833321) (lf 1892579) (lf 16912539678)) (node (node (lf 918828891648401540) (lf 1022424879901212728) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228325425) (lf 7449927727) (lf 139654889267326)) (node (node (lf 14563877015) (lf 8117504223624242528278) (lf 14563877015) (lf 14563877015)) (lf 51132458639373) (lf 17114783959) (lf 1144026467081896012)) (node (lf 2751782949) (lf 12618104419557713788998) (lf 3350935) (lf 1080987063388209206))) (node (node (node (lf 1351813) (lf 1022425976460066828) (lf 1351813) (lf 1351813)) (lf 99517816152213) (lf 9076870068535266394310) (lf 123154362794038)) (node (node (lf 3288473613) (lf 747685508469276684) (lf 3288473613) (lf 3288473613)) (lf 8412634141899923931268) (lf 62129454063665) (lf 12482691102)) (node (node (lf 6241345549) (lf 891809493980594224) (lf 6241345549) (lf 6241345549)) (lf 8707854109071898083468) (lf 2089087) (lf 1144040760733057126)) (node (lf 12416589993) (lf 14564384921) (lf 3359063) (lf 1080977172749746254))) (node (node (node (lf 1253511) (lf 1022413882503069718) (lf 1253511) (lf 1253511)) (lf 93696104730988573316399126) (lf 614443) (lf 1144026464598868044)) (node (node (lf 12013707411) (lf 747685508603494414) (lf 12013707411) (lf 12013707411)) (lf 8486466157489772093574) (lf 8892402629997261095088) (lf 16912121886)) (node (node (lf 15033704592) (lf 990906277968969808) (lf 15033704592) (lf 15033704592)) (lf 53331750412365) (lf 139654890127584) (lf 112162266316876)) (node (lf 130304007577765) (lf 16980353229) (lf 3309929) (lf 139654889685118))) (node (node (node (lf 11476770955) (lf 124809335013468) (lf 11476770955) (lf 11476770955)) (lf 8523341879) (lf 16175177957) (lf 1144031962157006934)) (node (node (lf 47832447049751) (lf 936836693356052500) (lf 47832447049751) (lf 47832447049751)) (lf 15638012101) (lf 2072821) (lf 123157383315552)) (node (lf 125906229502117) (lf 8855446076609772716176) (lf 3178789) (lf 112162668904502)) (node (lf 105015240155279) (lf 1843421) (lf 3383707) (lf 8486466157483194499150)))) (node (node (node (node (lf 1335435) (lf 1144052859924365424) (lf 1335435) (lf 1335435)) (lf 8855234388183685070992) (lf 57731139018789) (lf 12483657861)) (node (node (lf 43433863667727) (lf 1022431477776384068) (lf 43433863667727) (lf 43433863667727)) (lf 5033730115) (lf 16175194343) (lf 123156845821982)) (node (node (lf 12416458905) (lf 855771900465889306) (lf 12416458905) (lf 12416458905)) (lf 121509793849485) (lf 16577667257) (lf 125355869110356)) (node (lf 3825541157) (lf 14564384967) (lf 3260741) (lf 138553900974134))) (node (node (node (lf 188423) (lf 1044959917515800588) (lf 188423) (lf 188423)) (lf 828761849185206420) (lf 1908841) (lf 16912539702)) (node (node (lf 10805715087) (lf 882793497290637324) (lf 10805715087) (lf 10805715087)) (lf 1630279) (lf 13577312605488242360368) (lf 112162668904478)) (node (node (lf 761877) (lf 1044931881311469616) (lf 761877) (lf 761877)) (lf 12322920480632667160590) (lf 1720444884832075838) (lf 1144009971319881774)) (node (lf 11611234467) (lf 1810587) (lf 3539287) (lf 16912957524))) (node (node (node (lf 1384581) (lf 124805308432410) (lf 1384581) (lf 1384581)) (lf 101716906541208) (lf 1941707) (lf 138552290164741)) (node (node (lf 14161207443) (lf 891800696679612430) (lf 14161207443) (lf 14161207443)) (lf 5436416069) (lf 2007267) (lf 138553766739998)) (node (node (lf 11208532131) (lf 8560081975002093977638) (lf 11208532131) (lf 11208532131)) (lf 62128917192721) (lf 3178761) (lf 1080977172347093070)) (node (lf 1062946280693907620) (lf 2089185) (lf 3375473) (lf 1026932871938080844))) (node (node (node (lf 13624270987) (lf 1022413883576811558) (lf 13624270987) (lf 13624270987)) (lf 34638307647519) (lf 16980484325) (lf 1035951068658057312)) (node (node (lf 117657945956486) (lf 720660612841160726) (lf 117657945956486) (lf 117657945956486)) (lf 5302231115) (lf 16980549813) (lf 139650057732222)) (node (lf 1368103) (lf 14430134467) (lf 3326245) (lf 139650460008502)) (node (lf 7010555477762724118670) (lf 15101272225) (lf 3506559) (lf 138553498271828)))) (node (node (node (node (lf 1597603) (lf 1022399588180606988) (lf 1597603) (lf 1597603)) (lf 1466419) (lf 9003074085041039229092) (lf 16912842885)) (node (node (lf 783705509597364358) (lf 1022438075651555408) (lf 783705509597364358) (lf 783705509597364358)) (lf 14161600707) (lf 17114718439) (lf 102266258702366)) (node (node (lf 1269787) (lf 972865490777735194) (lf 1269787) (lf 1269787)) (lf 121509793800333) (lf 1908953) (lf 1080981569856733270)) (node (lf 7046897705) (lf 14430036119) (lf 3293511) (lf 927853685907243084))) (node (node (node (lf 1237127) (lf 1022421578547707918) (lf 1237127) (lf 1237127)) (lf 1098977826827436180) (lf 15638257893) (lf 16912957575)) (node (node (lf 11879456909) (lf 990879888347725836) (lf 11879456909) (lf 11879456909)) (lf 98530627489893313900199942) (lf 16175194289) (lf 126456320278558)) (node (node (lf 34636696870935) (lf 990893083829436472) (lf 34636696870935) (lf 34636696870935)) (lf 16040730831) (lf 2089151) (lf 918829987132964910)) (node (lf 12550791339) (lf 120960373571738) (lf 3375457) (lf 1035951072080609376))) (node (node (node (lf 1384601) (lf 124805711134758) (lf 1384601) (lf 1384601)) (lf 104466155454634) (lf 1958059) (lf 126450682986501)) (node (node (lf 810731505810817156) (lf 7674638246268285353998) (lf 810731505810817156) (lf 810731505810817156)) (lf 7047094345) (lf 2023635) (lf 98967724851246)) (node (node (lf 1315073083908046852) (lf 8117459212916736180292) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 132505178595529) (lf 3326217) (lf 1144037462735044704)) (node (lf 1062946280693858444) (lf 2089167) (lf 3424627) (lf 1144026463994544204))) (node (node (node (lf 5167521805) (lf 1044959919260631078) (lf 5167521805) (lf 5167521805)) (lf 12819316910) (lf 16980484269) (lf 1080990363466727526)) (node (node (lf 3825410071) (lf 855771900197453846) (lf 3825410071) (lf 3825410071)) (lf 13758980235) (lf 8523800631) (lf 125355869110326)) (node (lf 88858040197222780681601030) (lf 51133264076869) (lf 3162411) (lf 138552155930678)) (node (lf 8781505959783715618958) (lf 15101305041) (lf 95666571690014) (lf 138554572144724))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052858179534934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 97318524526761) (lf 827491) (lf 123154362794014)) (node (node (lf 918813498284261508) (lf 1022435874480783408) (lf 918813498284261508) (lf 918813498284261508)) (lf 139650796044462) (lf 7584210991) (lf 138554572333168)) (node (node (lf 10268893333) (lf 990879889018814486) (lf 10268893333) (lf 10268893333)) (lf 51132727140421) (lf 2023655) (lf 112161729445964)) (node (lf 8486285992611741450374) (lf 102762089264516544363790356) (lf 3473719) (lf 139646433132598))) (node (node (node (lf 565253) (lf 1022418279878557708) (lf 565253) (lf 565253)) (lf 12550824083) (lf 108203214782563297027211302) (lf 125356405981191)) (node (node (lf 1140973581) (lf 720657313635139596) (lf 1140973581) (lf 1140973581)) (lf 97926681115943860034904068) (lf 16040714415) (lf 123157382692894)) (node (node (lf 221205) (lf 990883188224786470) (lf 221205) (lf 221205)) (lf 8707800064226900869260) (lf 16980549853) (lf 138553767329892)) (node (lf 11879653541) (lf 12691792317210438467608) (lf 3244369) (lf 1144026468021420108))) (node (node (node (lf 598033) (lf 1022431474555158548) (lf 598033) (lf 598033)) (lf 30239992635415) (lf 8855486620552901755048) (lf 1035940071326973957)) (node (node (lf 1543675923) (lf 7010438366023221690382) (lf 1543675923) (lf 1543675923)) (lf 7896134315035445444742) (lf 16175145137) (lf 138552155930654)) (node (node (lf 10805772432) (lf 936856485370658884) (lf 10805772432) (lf 10805772432)) (lf 16040714383) (lf 2072817) (lf 16912957620)) (node (lf 97318390292621) (lf 6241820749) (lf 3457381) (lf 138553901662310))) (node (node (node (lf 1812045835) (lf 124807858618438) (lf 1812045835) (lf 1812045835)) (lf 1564735) (lf 7584194661) (lf 1080981567373705302)) (node (node (lf 1237015) (lf 792721505279934484) (lf 1237015) (lf 1237015)) (lf 15638012103) (lf 1108019663920054450) (lf 1144009974407479342)) (node (lf 125906229436579) (lf 8265082710607389065360) (lf 3522845) (lf 138554572701808)) (node (lf 97318524510351) (lf 1585320401323098192) (lf 3219847) (lf 1135030265090670668)))) (node (node (node (node (lf 1204359) (lf 1135039062928654438) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 1859779) (lf 139647037456414)) (node (node (lf 1171471) (lf 1022431476971077688) (lf 1171471) (lf 1171471)) (lf 466993) (lf 8523735119) (lf 95669054717982)) (node (node (lf 10805780629) (lf 747685509408800794) (lf 10805780629) (lf 10805780629)) (lf 100344237589254090412032012) (lf 2023657) (lf 1026933976281677902)) (node (lf 3288670247) (lf 12618104419557713788950) (lf 3522881) (lf 1080989262411497526))) (node (node (node (lf 1613957) (lf 1022431474018287628) (lf 1613957) (lf 1613957)) (lf 101716973625493) (lf 9076870068535266394278) (lf 126450682740741)) (node (node (lf 5435957261) (lf 792721504743063564) (lf 5435957261) (lf 5435957261)) (lf 1026930679425286276) (lf 13577312605488510992464) (lf 125351036895262)) (node (node (lf 761883) (lf 936845490254381104) (lf 761883) (lf 761883)) (lf 1695823) (lf 1720444884832141422) (lf 1144046258291196016)) (node (lf 15637815465) (lf 1008925627905540248) (lf 3424599) (lf 138552291049550))) (node (node (node (lf 1384583) (lf 1022421579084578838) (lf 1384583) (lf 1384583)) (lf 1515577) (lf 109412288176133264657432618) (lf 963883579015348302)) (node (node (lf 14161191059) (lf 792721504877281294) (lf 14161191059) (lf 14161191059)) (lf 8486466157489704943750) (lf 958547) (lf 139646433132574)) (node (node (lf 123156108083344) (lf 990910676015480920) (lf 123156108083344) (lf 123156108083344)) (lf 62127843434573) (lf 3162371) (lf 1008918478797406284)) (node (lf 130304007577741) (lf 138553499295948) (lf 3342697) (lf 927853679062138956))) (node (node (node (lf 13624254603) (lf 127558583844968) (lf 13624254603) (lf 13624254603)) (lf 4228243487) (lf 16980517101) (lf 1026943869269082208)) (node (node (lf 84023517546404981246148614) (lf 972865490375082004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 14564335817) (lf 2007269) (lf 125356406571108)) (node (lf 6641602578041397330052) (lf 5839167571) (lf 3195173) (lf 123157785346102)) (node (lf 131404458762415) (lf 15101304993) (lf 3408255) (lf 1135039061318041678)))) (node (node (node (node (lf 1597579) (lf 15235022971) (lf 1597579) (lf 1597579)) (lf 1080961229026328720) (lf 107598678076773038304280644) (lf 12483657863)) (node (node (lf 81605370651179753903570950) (lf 1044959921273897028) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 13356277955) (lf 17114734831) (lf 125355869110302)) (node (node (lf 14563942553) (lf 882793498230161434) (lf 14563942553) (lf 14563942553)) (lf 114912724033677) (lf 2007273) (lf 139649520484436)) (node (lf 7046766629) (lf 16577667287) (lf 3342661) (lf 138554572144694))) (node (node (node (lf 319495) (lf 1022399588314824718) (lf 319495) (lf 319495)) (lf 1098979476296319140) (lf 62129454243941) (lf 139647037456438)) (node (node (lf 11879456911) (lf 891800696545394700) (lf 11879456911) (lf 11879456911)) (lf 56630687899719) (lf 13577312604388730732592) (lf 12482936862)) (node (node (lf 761869) (lf 855785095008075832) (lf 761869) (lf 761869)) (lf 14027448523) (lf 14093884496544902529086) (lf 1080966176828162094)) (node (lf 12550774955) (lf 1728715) (lf 3178841) (lf 1035945574522470486))) (node (node (node (lf 1253521) (lf 1022413882771505178) (lf 1253521) (lf 1253521)) (lf 105015911276699) (lf 1941675) (lf 138552290631758)) (node (node (lf 12013756563) (lf 936836692953399310) (lf 12013756563) (lf 12013756563)) (lf 5973286981) (lf 2007251) (lf 138553900974110)) (node (node (lf 12013838499) (lf 8560118003799113007142) (lf 12013838499) (lf 12013838499)) (lf 101553901283135817486237712) (lf 3211529) (lf 123157382692948)) (node (lf 8707655931444491223180) (lf 15101255887) (lf 3457393) (lf 1035940071327039564))) (node (node (node (lf 11476885643) (lf 1022421580158320678) (lf 11476885643) (lf 11476885643)) (lf 69823216672799) (lf 15906676941) (lf 138553498591328)) (node (node (lf 117657878806662) (lf 747685509140365334) (lf 117657878806662) (lf 117657878806662)) (lf 13893214411) (lf 16443547829) (lf 112161729380406)) (node (lf 56628003282983) (lf 14430134419) (lf 3162407) (lf 112155823800374)) (node (lf 8781505959783715651750) (lf 1843409) (lf 3539327) (lf 1144037459110920276)))) (node (node (node (node (lf 7158066364012550996100) (lf 1022401787203895308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550840499) (lf 9003056068993060733092) (lf 1008901983103090734)) (node (node (lf 927820697673220230) (lf 1044959922079203408) (lf 927820697673220230) (lf 927820697673220230)) (lf 1613893) (lf 16040911055) (lf 1008901980485435422)) (node (node (lf 12550627475) (lf 990879889287249946) (lf 12550627475) (lf 12550627475)) (lf 130305886822541) (lf 1908921) (lf 1026943871886327904)) (node (lf 11342766245) (lf 9076770979996205891734) (lf 3342663) (lf 112162668970060))) (node (node (node (lf 1368199) (lf 1022431474152505358) (lf 1368199) (lf 1368199)) (lf 1098979476296204436) (lf 16175145191) (lf 927853682484691020)) (node (node (lf 14026940557) (lf 1044923083876270092) (lf 14026940557) (lf 14026940557)) (lf 98531217785703672605851654) (lf 16175177961) (lf 131953878499358)) (node (node (lf 34636696870927) (lf 1044936279357980728) (lf 34636696870927) (lf 34636696870927)) (lf 14027448463) (lf 2089213) (lf 1144009971320127534)) (node (lf 11745452171) (lf 1810525) (lf 3473761) (lf 1080987068354396256))) (node (node (node (lf 1646745) (lf 124806382223408) (lf 1646745) (lf 1646745)) (lf 104466155454618) (lf 1859787) (lf 16912121861)) (node (node (lf 83572884127876) (lf 8117450176030667472910) (lf 83572884127876) (lf 83572884127876)) (lf 7047159881) (lf 2023603) (lf 95669054783534)) (node (node (lf 10773348921001831055364) (lf 8117504248913009967172) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 132505178595473) (lf 3244301) (lf 1035953270701211748)) (node (lf 1433647) (lf 17114521807) (lf 3473779) (lf 8412679180088710447180))) (node (node (node (lf 9887797105876965343236) (lf 1022421580829409328) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 139650796044462) (lf 15906480301) (lf 138553900974085)) (node (node (lf 5972893719) (lf 882793497961725974) (lf 5972893719) (lf 5972893719)) (lf 1695947) (lf 7986798679) (lf 139649520484406)) (node (lf 88859811084653856798556166) (lf 51133264076821) (lf 3457327) (lf 1080977167783411766)) (node (lf 8781505959233624260750) (lf 15101304993) (lf 12080701470) (lf 1144046255204073556))))))
set_option maxRecDepth 524288 in
private def p15338 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27d60db89a093e701b404244318a0e10c24dfc9bf071d26ee21a82b5085910c621e842d0862114425089bb030a055420e41bf852e0b1a04dc1bf013607ea2f2c4750bc927c6038809c93bb042c0784997835a09524c4c11101c1261e0de825c92cf24641c5891c92cb01c405145ed819e0382048c46b012117a60b682368bcf0a841d1836f09d6259a2f2c4f312e9178e03889dc8bbf01c404f4537869a14da2ecc1af088d105e06880f081230a8420b40078122001a2ebc2970595001e00385548ba70e8c1f44075807601d22e7c40b13e1173601489968b8700a44c3429b80820a6a29bc48b12c9109629285368813102421245c1807e17a22ddc5250b8116b60888988882f101c20b415f804a057a0aec02502b90a9601382a48547009c151407f804201fa077c03501dd036e01180da813300cc04c417f806e05fa0c0c037030105f601b817c854f009c1534161804a058215fc039057d0b0601c82c0857b00e415e42c380720b0a299c5250a6516562f685ac8b23174c2ca458b8b22162a2b5c5910ad5159e2c885668b67170c2d945698b8615a2227c5d9089d16ae2ec85d68b2f178c2d5458d8b1a165a2cfc58d0b9d164e2c6859e8b0316ec2e6457d8b7616022bcc5bb0af115ce2dd85728aef179c2c941b18bca06c2003c5e5000d15762f2857689a7177c26941b18afa06c2024c55d0091156e2ad80488aaf155c02445558aaa01224e5c52513951066203841893d300f44f449dd807627724d3c03f134d26ee20589ba934b01044d249c7807a271a4d9c48f136526660158998803b069400e40dd805603720c2c03f0309061e01f8186831300fc0c4418b807e062a165c04105950b3e02082ce8593010416442c780820b1a166c041059905c6016817092df00fc4b7458f879a163a045c0290115021e014808682b310440ac40e38056038a06fc02b01bd028e01d80a28867103421940f3807a03ca07bc03d01ed03d601e80f4814300ec050409d8076027204fc03b013d02260148088811b00a404640e180560382078c03d01e1039601580e4883b102c20e441f8816107a218c40d086110be206842e885b1034216416f805a05ba0b9c02d02e50ab601782ac855700bc15542b1805e0ac2157c02f055d0ace01782b2883711b420d49b9807e26e24b6c02f12d914de13c85368a9f0bfc1a440078a9e001a03ac09d00e601d423243778596103c14e84e686eb0dd41bb801e884b12242124537891a13e429b49f1882211840b981d6922f045c0a848ff916623ac099894491a7234c47f813b122d27be48f890702762362280c409091a14040bd842493db049442a49eb87ea053a4f0c02b005a13c44bc45a38bb2168a2f5c18d10f9106e20584ef0886106a2e3c5eb0bda27822b0c5d90b8d025e01985e50ac2025a2f4c1e9030d176e2f485db09a5193e198838b0c9d27a608680f08b0b178c2c245dd8bc61774269466f8bca15822f0c66f0ce2018a2acc3a9009215642dc45718bc215c2126c503049916be2f185ae93cf030c03145cb8bb2172a4f2c4e308c9278e4da846493c316f41f549ab881226aa4efc4f9091214ba4eec0b7013d276e22f84e107790936076824c93b310dc25849d785da018a17ec14d04c625a411282fc93ab1564024414d88c607040e1814c8ba3120c297444f8ba2113a4e0c2ff1381274e1bc801e93a306f423249bf937e16ba29ac5250a69273e0e1812104c5273602d805f0291272e2478534939312644ce45c189fa14ca2a8c5510b81271e06880f6938b120c4e1c4fd0a5d085e1d1838e8427085c02c82129383126423249bf8bc617c2298c52509f2122429844278812109a4dec2f7136126ee0d2819f083926e62068411030d0bf611383030602007a17cc2fd05f2007a4dbc1e9043117262e485f0936b103c208801e936713ec29745a18bb216822eac96b0ba926c623f899c935f120c4d6c5250a6117262f185c893570aec21349a9817a08621c6c36f071914be292852e8aff17642bf49a7830a12840c445598ba615624d2c297059108fe016819f02aa05ca11ac23509b208fa4d1c0c102a1033e06780cd09cd268610f825c872f00ac27880e487270e4c1cb84e6885300ac0888062803b10a4173801c933f13c411c43418342067c0ea429b85360d0416682cb06720a5c191434185c20b8c191429b86820a6a4cec1b708c9007601f801c81bb032c06e499b824609641dd84649333032c08880dc932f02140438995836611fc4c9c2fb08c900760c4801d0595264608a8146931f01041738062931b103428584e6931713c411e4989819608bc06e4987810a021c4c2c47f03a9021601480848adf179c2b74981833e26024c1c115029d260601f8155031116662f2859892ff06dc0ed81d504c601ac05e808692fb149427e82770a6d25ee178806287cf015c1d7436992ee0f9a1b2c36500b60da24bcc21f047925d6205841a901f115c295476585f60ef22c7c47b05f614ac26b83bc8aa7154c2c7472b901e13b439589750a551cae3e287650e5525de4b585bc92eb11f4395497381da050a3b2c1b70eca087c1da826292e30aa400f496f844a06224b6c29705c213bc157496b8bda17aa4b4c3bd09ca098a4b3c3c1070905361de837906f6007a0a5c14b00ae053214dc29b059d259617a82bb0665258e02b805d0435) (q (ReplayFast.packedGroup 6 0xdc414a83810362113a148c45908c201a414081fe832b093c23084e3081610343af87630e8a09741338290820321bc16c885b082a065c012846103b62acc26d84e30816135443082370a46286c3b086270eb20584420856f02021d142ab897f06aa1f92073c85b004a102c20684110a3e176428e8a79035e263c43082d105e221ac10c8867032a21a408280390512218c2e081ed10ba20e42b9815c818f039c0e5885f018e21bc28f889e818f1f8c43280e70396217c23e84d508c22acc29580c7113f0a3c4304895895a21a2063c2d90336009c2068a910a422254117886b130221041c1885d024e00dc42a806b018e036c2b189d5014a02c404387e5863221a23f1c0e70396217c2a3840b081a103c15782ed05d20b84437886910ce2604256885d08461caa073c47d08c207644108a2701ce08bc54d40e788fa11840ec82011042135429f854709b6117c27084e30816103411c889f10d6148c21a85d905ce0bb4178886710ca21a4193830901ce1f7e083884a81cf039c1c5839f0fc21f943ef87e3090229344ef489f82262aba44ac22f0a422104081886a818f031406389b5007a212a439c895112e0b5444f45eb953a17ac4394ab5816601a404e4ab3805a00a40ed4aad88c2138c205841109aa07640ea8a7b1559289e2058411144d2ac606f8238955f037c065812b10a92ab611c81729557102c2078a96820f041c06480de93472a9408789a303b12aa60878150954f09143a14aa587fe2a8e08780bb02a12a86430828f10bd2a7e18c8086953b065c0c98870912b0b7416c8894953704c44204a99822a0ffc0a880c10176076254bc31d05612a2e42088898262208243ec00d0096021a43ac22f1521075e0208461081a103c1fe82e3059629040ed81d9005a06a406181d71516018a1a0c34103111fae3f58889031e21f23f5c19b032621d21cac2e507291f463e882a10fd52a5606580e2949b119c5264a9385d22a12548c40b082229fa446c88f111a0c244134a8f8026021a546c41510c9214601c803510a12a2e0858a8989b61384206840f073e0ce41644a87881a10440c44a858816103c1574395881a103c1ca82ca950309144254a7b805629ea53ec11101c91fe6205840d0ff21ffc21b87fa8b9f29f426d84d50b9e2a040a88a790a452a0e205840f05d60aba540c5cf122d29f653e811500a60542520c0bf1481075e08c8063035a06a40eb4a7f835205ca53ec5cf13051dbe136876e94f7032c03589b494f3102c206805f00ba111a2e7c059018202ec2e74a7789e614aa4fec4f713f929d623c897494e70a5c15745918b2216e2538c1a3031129be064810701e529b60aa816e94d702f40424a69844a070412e4a6788fe076a532c12113c5298e289851b09cd298605a89f094bf030448b4a5d89ca0ec41dc814d04c9296e4978941051a24e252cc3b905f9295e035826089a70a1412e444f889e134a52ac43d0a45294e1ee836494a310d410084b092e709dc4b94a4d949a17ca527c21f12f208dc08880de949b16ac2584a4b86e6139a4fec47913f9035606a80d309cd292603480b3010a021c514809d05ee129c51e4a4794861552196c32d08aa0c9218ac321062a1192522c2250382098a2bdc42302fd0b0e211817f0586164c2bd4a438aba05f40ef809c8acb164c2b2457d87fe052a102c55b0afa0812520c31906d928fe05f836a8f5b01743d64a3d88fe28223ccc0c10f32086251dc47d147313d42954a3785f60ca206bc0d709cd055e0ab8172946b067c0c24a3389de1072518c0cb01bd28be0358086945b09140a98180945713141b5409980ca0262514c0690166027a513c1a702e528960d4817093af00bc4eb4a23815224ba510c0ab119d287629e82848ae702ac2b9855a8b03156c2c0843a941f147c26645d785c2175a0aec15302b927960e581708a4f149c2798553855e0c8a148c5310bee154c14847698b8e14d2051c3b3076a028c1df83ed143a14a41e68769143e1d6a3b4c769143e283c2fa855107d628841f089e5050a288a4f2c1bd094e27941314a2384c206dc3784a2187b21d423b4c769143f087c4fbc26313ee097a50ec3ed0146153250dc11301c928660db82608f1b045c3c683ae942f13641314a15844e098a509c0bb0119272e24f8464838712444d640a394260f2c1da83dd07b6052c358826b0a7a09844e58915038606f447e80a311a304ec4684a1387aa0f6c1df88090d6220140768503042e1ff21f4c9c711f9085e1d183e9042d1eb602b82188b2b06f413243e987d216542de47a38f5a0d343d14a1180ae037a507c6b10b7709dc2dd4a0d84f214ca505c1b303f528260d984648eab05b411e47518ea20d343aa45e989ee17a2503c4f712e910c62778430940b01a400f4a03891e25f2500c21f04c527f60b6841c93c7070c13049cb81ee271c069825e92ef03b4281821786de085a086c10d01e91cde13a87368f3301740a447978242047c12c89e28f1b016c0a7478980ae0db23c2c21f04711ac635885490f2d1ac635884ed0f2d1dee25384648d631e3435883c30f091ac63c289fd0f321e5c3c686b104e61dfc3bd87888eff13ec1d1853312ee0fa23bdc7990d6209cc1ec877f139617d42a883eb069a1dec4ffc3cd08f614aa4fec53f0f2d27ee0db825c93f3087c27349f7837a0a12039c0730145) (ReplayFast.packedGroup 6 0xa9616c82a4935b13ec4d6409189d6024252fc40314bd291e01b8a468acb01042b240d983260362216c50b0859107e0aa841e95870d442594ac186a611a42594995881a12844ca475b83aa07640b1801f0eb601ac1de4abf86a62af61e283ea9413251409b88b28e970d4c3a541cd88c607e20e2c1c5039a11924f2c1b7042126ee1dd8796895f129c50440d381a603da199c227023e097a17ac2f5095e26ec19945b181aa03da213c4270b6106ee0dd89e493472a54071822704bd1f0e03c81228ea7118c0fd45cd92fe06dc4e8849b04160c0c4d181d9145217340fc80bf130208fc21e86268e9f1d4c3a7475b88c60c041818ab3003d1d4e3ad834f0ea51dbe3b787c2935b123c4d64abb89320d6c26649d189362742173c49b05cd2ae625289d0956f048408f89b4956312944ca4aaf876a21b2194c47106b60ca2556c13111552a7e13d8986885b12742164a0988fa00045044a9d8406121c2594a9b881e0bb21b1c36308e20f2451b4a9989360a1216fc2df03912a3e2cd84e693cb060c4f242a5882a0a9253bc12511791cb639484370e5929d6283842c94e7136426f852294db0a144fa4993807e010421946df84061b7a0b6c3d502da264a52cc057151d280606780e2932715243e64979894e0bfc232490b8026037a192c32d05c20c923aac02d0052074a00bc0170036048a194c2f7065113de27b8754900f0a2c4a247f188e2264a0b6c54b02d91f8e02e805704211cc648a88eb024a22ca0b6c3d502d91a2e36c82030d4116560888a30863f06dc5004313837a09820b3c4f702cd0a6e189831f08c908a613d859482db0fb452c87310a9220543b584f10452041c3f180cb1462293c02f816d02c620344bc847f09e21a34345812107a21b6c4da801f100e0de44fc83d30a1e141c3cd87f110260a6c07684370576242a4bcc80d0fd20acc1e382a1129108a63b584f1043e1a3434589790472058c2898121023e26d400f8379045129662a4868d0d160bf20edc2d1010d05f60be806b03b51cc62a4873094af02f40464a51850a0992407c80f04c528965128932949b10f420ec507085d059e23b897502ce107251ac4ef087a10c420fc41d083e0b8414b847705552896473812912211b9e373872e9447044c07041878346061a510c0bf074d274e0fb81f5094e177a060c0c1028d1b9e10186e692e3099427380d70242274a0b3c16712e1109e2e58426940f01ac04549e9843e27a40658979144a08e24f4c21f149e05c402e81a9156115fe2bf858693cb12840fb8a51085d27660de89a093930bec23887969367087c4e7811f06e626d44fc49a585f626c24d1c473036e0752173c1b308e61192163c2e7058d263e10189d892ff11cc17f89c888d711ac23387d880db022c0368a568a0310dc28042a385ae0a8a073c04f01cd25ee2298aac8a4f11ec293437780820dda4b9c05714610586229816092db0ec452c407f815a01fa15fc2d9057d15ee1fd814a831b064c2bd415d831a0572063c453018d02660538098913f069c4f248178156288a3f2c0b11441102627c84088b5b00ac2d642bd80d20af23f1c10f14611d8e1708a72837f0b840df476185c226922cdc2230b3505fe088817e85ab0f9416a475f817e023219cc2e306720b320bfc17f04611d660b78a0702e102e605c833f0bbd1d1625383488c4f11cc26645f781be0394009800b02d202122e7c0bd074d170605f8319145d030e0d780c280f301e403b84648b37088400f415582aa28d2227c11f003d0b5616a837d060e0a8e22782a28b23079c2c6c0b700e915d617182c883fb043c0a341f583fa11740fa447588ea29da27ac9a109ea203a2b9c3bd06e60f822b5c9730ad617dc4be439d873a0c8a192c325065211dc5394565936a25b414b84e7044a007a2aec5bb12e615a42fa43a780d602121cec47f010a0cb2161c96b136503ce1ce80f2839327542dc83a681b3027c04e832f03be0b0a06bc0d901ad057e0e48464800b00140af44ab87f205220eec0bf153d074e0e9845703b903be0778565058112060098084889f16441d242ed85da0aba21dc16f14ea05ca210c31d010d0bae17583ae880b0b94163440180d202cc04343e780d6170a119c0cb04650e4e278821f0725002e005800f00c50026004800d00c50d561aa80de8463033c06f4229846208a4273438181aa27a21b8c0e106ab0e5c06742d180da01bc232419f833e29b215fc29308460afa15ec0b301090a9e177840106d90a561698293057a0a8c2bb859a83e30a6415841e783ce07c4232429187de05220c0c579030108ce08980de83af016c1f341b187c20bfc1de4195868a177a061c0c312f505fe1198a7c82fb07540ed80bd010d0586230840b0822031c0438059017a05cc0ea410180e226d2063c461018d039e01d804b03fe0862000c47d09aa151c2a4852b08c2138c00080e71532268c11c40e788c22acc2e740c783b6289c0ec400188fa1354230852b0816103c06381db00022a5c4324001818e216c23e84d508c22acc2a4854703aa076c05e80e710de065c10088170a7e14ac2718405081a104420a82d9020206b4290821910d6077c0ca823d04a6058451881890ada15d4131885d0aba167c2c6815302fe10ec2bd817d09021084433804103ae21a42558291136a021c064830510960a9415382470002))) (q (ReplayFast.packedGroup 6 0x2174437819708161d8c0838735145a212a03dc86f05ba216c0cb885d006e009418e855b0af201ec0a98461035a10a41708867031a15f40ef8a6704210c76541886b01fe1f7a080ca8b108200ec01780b300d20c7407d810110950c7601d802f00d202cc420886910de176442d8197063a02c442f8ab503da0ea4080c10110aa04a4210886c8753218c42d81eb10ba054c03480b310960924521856d02b90c76200886f0bb2216c0cb802510d20b743b589d50b720c74541886d10820b7443583e506fe0ea23b5c40b00721d8c433475d89b613541d085228bb3176426d84d51506148a2ecc87510821764444831d08011766420813510d91326205840d099217622bec40b081e0ac20fec0bb03f9023e104845f09c2023c2be873f15560ef239fc855025620822bec08f0af91cce02681508afb15f44ed472d807a0344165408f84122a4c0474705908221b40998820811f0824047864f950a0fec4e6408f84122a0c047820908b2117c205864f0ec60d22327c86910d6193c10484db09c2103426a876110ce0cc438282cb01a20e7c425838b0fda1cb439a823d0a451cb62058a9a8e0b1c14420882102662aba382c20901961cb2327c86910d6023c22c845f007a0104382884b0692193c433472d950a017c06f470589b6138401e8041073d1bfe01d8a048d570c641e746a392160212223c3190ebd00ae01d802a85d3103420789848597104420780290f9107ae0d081eb137108e60f689f0841315ec432420789c6135411c8a2683ef06bc263844682e307fc0c481fa818309b4399402d818200b4165826b0d55030e01d803f03fd00b616580c104d200b435180c0805b00b427187c705d20304133845908c2102c20684110dfe26040fb81ff15aa082c1038209113e00ec4fa817114f2030c4eb845f08a60c9c060802d0f4e0a2444646ff805a138c26a82368deb09ac36142e980020304133846109c6097438240c181820b2e3cd80010dfd06262068411034206220b8c02d159902d605a81fc82132154038c84b027620e2015c02b0822103c03880cb003d0306060876b00021bd2060c4d5005a138c11b840b08220304027817100021a32060c4e308c203040848263081a135401682371302116439d87cd00022b5414081f683c3222c43b8245109d042627184610212134c39d4109805a138c3e384d50472032c4da8071081a08dc4c0845908c207e456a8209020e07f44308a8110b90306206841103be062c060827f05d221da060c40d0822077c0c582cb03c2077c016828511160914431884f021203020f0c1df0e5a1cfc142886310fe29840f0883c8e7f077c23084e314a11cb6206841103be062c16542e98d7a05ec39d402d805a147c2a5872c805b00b42058763005a2a1439f8001005a08f428f840d00b6018417485470436260c39a889510211cfe016823d0a3e1034409873f00b60b844c187358e6a219a39fca8500591cd642e842310dd1cb60b683fb0ff221ba165c28510ed08f6206841114e108be206840f05960f64164402d805a0444117854708c2138c5188ad0805b08bc2a384e309aa00b411e876a805b1484117854708be102c229840d082226040d48171005a132c44f820b064e1cb43fd87870e7e1f740bd873510f51cb622f8453064e1cb43978131108a0a843f4472f905620c41c1881a805b08bc2a38411081606a40b88a9104a600b428f845908c2138c22984cd03b202fc34687cd00c6098c0358ad28e5b102c406422f8822102c39681a902e200042a68a8f0e5a2a44117851f112e212429088a107061ffa396c72f0eba1fe40b6854d00021cb23aec51f112e1d743ffc8010e2d1d7628f883508c2138c3ae87cd0a42098c4508595070621223aec51f09c6114c26a852b0ffe08f42a4875c906b0f0c451852111420e0c42487ff8b2a2164437812b154a20d2397c7ff0a9a000439747ff82da1ffa440ca8d10dd2006000880090f32204443473590f20c2441146a38e6a09ac35140098012021256ac40b0822069a569c05b06c2021a568c2630f99283e22c8453141d27b64f68840951b2a3442d488190860e0c4404acf8816103402d8059088d1cb6205840d0e592b3626d84d50a460fcc2a641a7834e05c244ac86f112a217a080c0d102012a3e0b687f8887f0bbc1b5441f92960cc44a64317887e29d20f3c4ef087a107a03ac1e700e90a5e17b8317052e0d222bfc47d0a55078e126857f03c5285e23e81b7142e14aa4f1c09d13e2278a4c2c2e30595112e27f8984862313c422f8303151d0c3e188844b061d2a760d58170942b08940e082649357052c47e4985891626aa2f4c0e3152a285227bc31f043e13dc2ca85e88f9301ac00f47c789e200b4015823a8a1713c411b817f047910b61a984691539107e285849d085a107c21745d38786174a3e2c1b713090f2617d83c906451ef623183228f6f125425087408f670fbc1de47ab817a28ba1c2c36f07460e12213c427072114d624185348937126c3f8477188e2274235ec6bd0f7a15243e346bd8f661dc43e283c30d791dc62a387c68d7b2b343e486bd0ee21ecc2fa85510ba60fac3db83510f552b3629f87c68f570f643d547718b761dc2172c2e505952b2e2848522959313ec2e843358b460cd2563c0f501e2142406a4ac5817a086a3bdc2f706b60c8a16cc1bd0ef5) (q (ReplayFast.packedGroup 6 0x12c43e8291061a053c4a34291809a012c0a788b8842300ec108423983f607ac00880510cae08e4156863f009a012c0a4887d078a08f645e894d04770c244a442398022014417d847b0aa508464708209809a012c020814f083d07ee0f581fb08ea195c10482110c960d34026804b02920f144a642118096003423b8a3709ee0212104c4750c7907ee23a862a83ef010401e837303ed07ae32883e103d6196a0fbc509073d07ae1b98041007a14241cf804d0096004402780510cee07b432282ab03ee178415083c703d507de28e85e483db13b44ff41eb808200ec4af88df066225720eec0530382113a085c10b158d067e01080a70aa906562e385348087044c021418d80a62adc5254189890a16ac2d1834f05e906061a9834f0f51045e1c484cf070d043e2508a4d033e28d2034c46d088628ca02ac14111f1014e08b805313c2043c30a405380d2014c02a811704321d54309412588ce09c4248898f0baa14c208bc5470c3a11cc55981b70c75043e034805300aa08643aa4101892a0c5a034c10113c218ec034810113c21852080c61300d218a2077c483096103660fd89a703e9032648a88d111f902b64788a77123d01f609588a680e30f7404f4069836611f45594047807e00ec231845b03fd001620a800505490116139873a8087286c27882308053071c4f940038052000c0a5884a800700a44258003004a0a7c22f845307f2214c055883708020ffc1914029805201141fc8042808b000c02280a5004a0a7c22f84e108a60c8c51783bc808b00a400180a508be13840228a13145e00043d983ce808b009414f84530792010e0a5802980060114052840b0822010c0148869015602c441c885f113e08e41d440298006029402183a7000217044368029019604d44204029881a0b2c0148051007e010434088390e6a02a4264885e8087000c012829f0816114c20884d5008e01a401488390152217c44f808f1102010c000875f063214aa034c0470006117c270801301b1011e00180a508c2138c43480ab016220e442f81eb057a2174000826300d2218c124877280872154038840b0da900a60148411081e1bfa001c101015a032408b810f02ba0ba40018883109a02b4443838b10be029455480ad014e20ec0528025053e210c43c812500fa215c14a832f0bbd000e087811702ba0ba40648101014e0294012829f08161034047818d000606244c1884b107221ac437885d0e6a219c124838b10c6200c0f68a8d13e221d44f64003831a032408080a7014a000c0f589831071000e0c6810f011e045c0ae82e90192010c0238045014a00940ca898310d6217439a886705260e2c16080ef0b3a000c0c04195831a0324052898310950636087808f022e054a0aec4db09c205741cf415389aa136c291410f822e032408080ad014e02bc052802509c613544348853107e221444d81eb10f6260c4478245029e043c423820704760e0c3a141178202045c0578869015a297c4424117814a032448b82ef0192040405680a7014a20e442f833f09960daa064c10101920fc4057840310d1032608080af09b6138408b839f07ae03241fd8868822f040408b8153032a07740c683f9109507761fc886a832b009414f845f08a60ff4195418d87c602b40538043008e0094205840d07f220e442f8867011e07ac149838b0e6a0b043f088030b320a842db83a482a7045c08080af004a0a7c22f8453064e21a4429889911360e2c1f7889b004a2274186837d0fa5045e08080a7015e103420782e9059e0d1441f4101903a045c416815310420294012829f08be114c1ca83ef07f220c41958833105e0c1c1be80ab103206543628101103d05761718a8882a7045c416840d081e05741748153059d057608b882d072a2084206840f139a0b245448153868a20bc05588188203029409e813b105220640808345105e028405881ed1049045e0a98025052620744108043053e063440c81dd105e02c441281eb1046045c0ae83e307de0fd4419872f10620c1c1c582a2822f2074012829f09c6135408a8117040e209c397823b154d05760ae882083bb20841fc814a831b208405280ab015220bc41283f902a2023c26d84d5022a045c2914153903a20840a9838b10620fd4410810f02bb02940a74153804a0a4c0a9882f1042043c02180a5004a057441982d513d620c20aec10f0521054e41080a5021e12aa034c06903da0272080c33b019103660ee83bc819310342078574811f0bc4264407f881610443f5889f0bd501ee11e87ea804b0824327808f0412102c207883905da0092033c40b081a07da017c12d10a90096549886f0bb2216c206841110d20b740808a8310d6009442f88950eba00bc2b88a7102ba2172017c0b1005621542af85a700ce00bc43640678816103c54b82b110420c14033807e805f2a0c43583e506b20c1418584011041009654184db09aa148c080803b081e10440178869004a02bc4108069003e03244258a8310d6176442d81eb10ba054c05b886f05ba06b421482e110ce0e2c06c40258bb2216c0f5885d02a602dc0808a8310d600ac437886905ba065c012803b005e11842718411081e01ec4108069003e032442580ff148e0924122886310c207b40d6821904c6150c140407b90ba00dc437886905ba216c0cb8025063a156c2bc807b10c2) (ReplayFast.packedGroup 6 0x15140eb82a70a42039c29e853b07ba075c3c6808700de08d420a442180a201341d74235933e08d42718102864f22bc14788b0832f24cc147893c81cf12a41f9853d0a760184290853f0842114c271846108be2a0c1ff80c701ce267c0898197064e044c518803888430be41f981d7122e10841da807c88430fcc0eb841f922e04c220cc06b076a0fd201cc3cf13b500d601a8038833f12a40eb843f0a22148428e8043079e067a03ec07d155a239220ac3f1073909061208358880722f4095891e872b21b4097885485e30e54178419f833e23fa1cec93905122502040c08101060e72120c24107ad071e0e381cf08c90ffe229846103b10ff645f813712a10fd61ce808687af23cc09a8950826304c4453813711e104c609a813111790a3606b87c2836706cc0394241895a28920cfc24114b6067c1eb828d026622ba0e8c2110d59057e10186dc820707440af40398072040a1f8c4a90e9e0d443a543ef84ae139a124c8e311d6050446042438486092449143e988ae1ef21ebc933095a254201bc035006d0f2e147819e8753080c3474359925e0a3c49c40c981920d64465814111e909061e588ec8163090447b40a9875202c405443cb91ce12b4479419f925212b449f4099833e19bc04c4037806e00cc46240ab81562392057c8e7024e2442055c8e302762302053c0a7015e02ac45240a79172029c46b40b3807602cc03143a9902e1f9446e43a5896e112425a43898942264a054c0a911ad040e01988c881f7040c07d8904870f080c308438588e21dea1bac47909de25d21b4c855024e2102116c45308be0c9a0cec28f12610646278822d09cd063e0c8819d0336063c4ab419d8322254c0c9895a832306440ce819912a9073627d81cc80fb049c03e4359819204fc09e88c283c705ec15d81e2866b08ac4cc4311852a26c20f1c095092609340f18587089a0cd2178c45f08b20d220d2c2f1145505560aa81a506210d3e1d1836915910c364a3830d11710d36459813111d50cee2758418863b06043d187be830306043d083510f39030e22b845101850186030805d075d05de18e811d02ee1c7c19d872907a21a5c38d855d0df90d16278821f101d0c760bb871f0e02186439383cb054105de38a8727078605dc133833b0e521a5c3bf871b063a151c39241778e021bbc10f825f14d205da19dc33b07aa1c7a19dc72706761b8c34b826f07c6150439282130296080c29e892a86771c0434b83db0e3609ec1f186fd04d603b4377821f0452052c1f440538602014a18ec31d07860fac2de896b0b761bf218ec35107b21c3a12ac05704a90c5e20782cf11210abe02f878885330a64157431182f208840c2430f88f228ca175c11305d50c260de81f885fb022c046801314210be6288804285eb01ac09142c383520952010c54907a6008432a83d10cd218cc32f82c302da09b44d642c386de0aec27f85f10b5e0e44076860a839b03b44df897c827307343a240e9819e288a010c67f00421524339402180420f0c32e40218cfe03a432980210ace17142a3867b022f0d441f540218042198c08b865c804319fc17c8647079a0084011837302721d9208bc0e90ca60bd4341802700460e8c08b82c30b5103a633f82f90c8e0bd4341802700460f6433184fb0cba0e8c08b85a912d61744074867a8273047409c42f985ea1a0c33f82f90be6151c33d89c50c5d0be633f8021004e168418783530a8e19ea17ac53f0cfd014e029831085d3014c3ad42e180a626ea0b3c05302cd0b5602989708593014c4e442c180a626ca15cc0530b350ade02985648563014c52e42ad80a625b2152c05306e90a8e0298796829b014c0a642a180a60bf214ac05305f1007e029801e80c7014c031429387aa0a02148c3d5029508e624b8a98846f112c2e489ac832f014c17789e6800b065c00241dd80ee0772108c26d0de90826278878483f713c44fc417989e208da0bbc4f113d101e603c899a81cf00fc073414f89e2293a075c1cb0b9d03a624c835b08e20bec1e6832906460a7c0128a49069211d43b1409380a62adc4ed4007807601040a781fb05fe0d2424c800700621a1a003c14f000e024c020803b01d20bfc1a4849f0e8a03ac30f86750cee10942f985cb02ee11d433841778a0218b2075c14f000e024c020803b05fe07ec008805102f2277c2fa855104120c8c0bb80eb0cd50826003809302f2277c2fa8551157e190c2e9864082f3053c020803b05fe0d2424f8681000e053c020803b01260bfc1a4849f0cca2b242f985ab0e8a18840fd801100a210b4324832302ef27fc27982ae81d7174c33040e9808200ec17f834909321d1430386050bfa182456485f30b5610b4300860d01d213a44ff40e9808200ec17f83490932182456485f30e8a17f42d5842d0c0207ec191829f0be2165c30183c30709024e1ec814e806313b429540078d1a001c0f6864c800f053c104849f0d0a126434484a70c4a17e4307867906a60f6433683c5008200fc018803b007a24344ac896111c203a4075817902ee0adc15c8093000d082601d80410a9e053a0fdc45108aa0d220a7c1fb029e0bec10841eb808200ec01e88c3066224020a7c14f03d608e4026804b0076052432083c304122362108c04b001a004402882af0739053e0f5823903f600440288305055a0d341088305009a)))) (q (q (ReplayFast.packedGroup 6 0xabc29541e1801e013406f40c18182218a0c5c6b1081a10440c5844903c10ea61d48698860f07d4215830688931afc39b86b0887f009414f8a07144205c221ec31707c1106e4e083e0827b04f447c42e185c2130c2324403952a1c12122c937048a24921ffc41500f9041618c8364818f0414063893a87e3103417f89ca87df032c17a43e5836e27ca1bac1291195076e05e802903b50d7e07280e300ae12021aec4e5073d072e0e5840286b3245409488ea855f11f423d8a0681f703ec15780ff11c50d5e05e81ef03b50d3e16d8558816302c447d43479236049c476415f82be1bc218ac74f07c60fc43a84029817a00a418a425580b2095208cc119075d0c9e02587328617244c49e812911d10b3602f82cc85fb128453a40c184e203020dfc43d037e10c2034c06908360aa400f418988d206220dfc1bf06e90ba628384ef14a90b860de89e48567248409388f2813300cc04c409b934e026a157c0fb11dd0a8e27885b084d309a434e41d385620ef20c8c3ff0322074a0b7c1a902dd0a5e18989e28517115422d84cc808b01140e8423d8062153211dc45708ba133205bc4cb0a9901d61a380b7098601d2104c3a7026107fe0ff894483e31f9c1e387f4820b03fc08241dd817e08ec3af4105820a23ea0cec8f9071624b20cbc3c30ff905a628b850f09cd058605f8a2e81fb250c4a283e51281031e07e890480cb019426a84530a56153403283e101261354229852b0e06024c01680c704160a0c26a84530a560d5c43140c7804a0a7c1c289db08c2114c0be809702d21384207897b141e0ba4129835d06be002a04bc16100d6031a032c09700ca065c1508165023a1c8c38c86950aba1bea0cbc09700ca11d40b280310a8e115423d8197077a0dec0f8812f05fa037c157823d0e15065e032847502ca151c018847b140e04c406580df00be0abc159832105020c2c504416589da15fa04bc065012e11ec0184097812e0a8408f806503ba00c423e8165033a082406f8595032d067608f819d0413082428983b903f5067606f859512c606720b2c03108fa05920eec097054201942378a39152a10fc5038130832f0abc4b1835907ca065a0cec19d127504ce483894b0716253a079c35307820d3a04bc065012e03cc3dd803108f611f435c82730e3a1c44384848306a60f043b440f3806211ec23e80f30e2e1c341d183c1129d03ce018847b08fa11d407981d1026503ce018845508fa11ec079811d077a15cc26e837b025e037c0bf842902ef0a041444165940e2a54098413389f614cc2f885970d2605dc2f3869081e709cc2ae82810dee1be41e08944812f151c032c54d00ca1c8421f809680d3059403440978f820196145829708920a8408f812109520ab41dd83e1065e12641518327098629ac2c882e113a211941a480a7128a1f8c0ee80f3129e22f446c8133120e01942d28141012d0c9e15081971266146c28983ef100d0a8e24c84cb09820b844038932852f0a2c22482a107c212641dd82ad05460c9c23887710fe20c8c51b8ab5052e0772193c11f140e112c0fd8513064e130c10482d90fc6037a225c3c50dd10a8e22482a107c212641dd82ad0996130410682a304b6298c14444498e060a2e145843f92fe0f821abc2710e710a2e14583e105fe0b9c1418945008a1b020dac1b5003d0a2e1e187b485130d5c145828912510d5e49b828f12550c9e09b8326841f1eb44cb4133865e253416d80a706920b142eb813306ad083625d84c108c9018e106820f00c510b62388aba83cb07940f784648853258c25787ac884b2354480813b1231039e012829f147e039c1b2431786e61d920cac273032906860d089b6861b103418b40af88b202ba160c4dd008509be27882c080ab24ac02a88ce84d309a4356404584de0112183c4a70ea61d12077c9af0baa03ba11ec23d060e0c3220fc911124212b448d423584061b82097c23511e204bc4724235826a08d21a1c32103ae12b41fe43218642253218dc25705010c2e185830702650c2e3d3826d0ed908ee18d8342826708ec45e40ad815a0c2c455813311c90c2e0968129114d0c1e185830711690fbe04983ee85730ae44c541e384ea078a20ac3b502610f2e17b874486870b44042432b91b6248409d8908864304dc45c42eb85d6253203ac34300e90bae1e588ec851b2444467813b11f1090648188d70276246a116c1fb01d107fe483814111b104f6495813d1221075e4578137126500e61ee8038833f11dc51b406f895a0d6201cc039046600e41f9806f076a075c1d3841e80730fcc290851d0952075c21f853b00de00e40cf811305d60be406f84810459067e0eb8917033e01f4042832106d20b420cfc1d7122e12a4030821b087e090201cc3f303ae01bc046853f122e12a4030821b0a7a00e40cf41cb825e04dc455417188a6117c19140e788a6117c19540af88c205c2037c0e700de020c2a28521122e02bc50d82f909c605e40e58aa0815f0f74073806f0a8a146428885210a3a14f429d8083122e12a4030842103fe0da421f80af156226a211ac127123d02be11a8359095a02ba0ffc0830bbe0a342308a8712f607fc4d4428d88fe0a3406b8a6906210f2e094891a854f0ae44cf423594b60f2c49a406f87ba039c0378113146214f450c85450a7e075c48b8a6f14520324360406f8952) (q (ReplayFast.packedGroup 6 0xf40a18132859f037c098414385a613ec16784830a5e17d42b48147008200ec01e81e105aa032405582670252050a16ac11d0ad618d2169c54907a219aa168ca17068a021407080ac859f030c34342cb81da18da021c043133d07e61da81fe8187151c020854b02021a0406183b50c6a150c306826b0cee1a34003848906961da41e1866081870b2c02081010076151c2a5860d007a0c9c15186810276108c19580c9007e08e406181bd098e07e209dc03f007600f409d42cb8a8e18f209dc8f7119a04ec48742c18232069430b4119870e186a023c27b008d030e311868102f618d2023c0470186046215fc67d06a219d215cc041007a137c1ae41eb807a07ac48142a58a0e0e220a3c04d0096051a151c041007600f4212429f890a2b0a0e0c2f708fe019a0acc1c102b1055e0ab81688313168c0c485370d790a6e1e0877e84e309cc3ba419586a60652047c50d011d02be057839b0219076e0ed86070d761a9c28280c50a7a0ac20edc6bb03b61a52060c4f101822b2a0edc6a703b61a7c278821f063e08841dd83e1095e1b4a0edc1df050a1a544fa86a68057012c028836d000d00a60ed8029005509464ee8a728467023c07b418d831a1fdc29f87f4831b14b40c687b10eae29b4389418d8eae1c4c3d88781043e2a7c3fb86cb063e0474278865b0aba1fcc284818c844314240bf41b9850a09820b1c22102c506d60dc81b48347068c4e9423188e601ea0b1c16302f108be28482a50189050e4b381428003000420d422d80020b82014c0010051076e00081da841b00041164075800201d2105c0010545081e000849a82d300040b441c78002071a0eec00103b90816000820c83f7000453141e580020792081c001020507d6000831081d3000407441d580020be2085c00102150716000829a834b000416c419b80021dc20c5c0010389061e00082c080870004021417f8002292a0b8c0010a1505b600089bc82c30004500415d800217320a9c00113a104660008ab88227000455841098002163207cc00105a9039e000897881b700043f840d780020b9a06ac0011349033e000817e818b00040fd40c180020e4a05fc00105a102de0008370815f00041c0409b8002035a04bc0010461024e0008354811f000406a408b80022922041c0011479020600080ce80ff00044d8407b8002267203cc00100f1019e000846480c30004273402588020092024c4d10009009601280c8805f00040fd85ec802b023452b8059002900b6000802c802b1004045808d03ea005404d402d94ae073c1ab402b839e295a013c16d0d9d009607a8a5901ed002e14080c8800b13fc21340038a86294a000c0810016000c04b80030002002c017827104660e52001c0011516002c177802f00060f6451f852109962a82001ca8b00020da451080bf145e0c14396800300160bbc0178025004e1184229840d0822103c172842100c20ebc08c885110ce25ec07c82d3040e023c1a0886f00fe132c2ab8049147e00142c9832f057e21c2000c00b012608cc4ed800b005e00ac04982330e7e044c07283ab00ce009414f84e308a6104429081790bee01643ac800101060f3a015c00b0a42024c017846114de00b450d873f00560bc41f080390a7a150c4d080af031500b600585210126138c2058411005a01ea04bc2330e7d024e0058025053e138c2908a8b06d2267c1da8171012e10fa03dca1b0015019e28e800b810201ec0058093016e054c1da80cb09c6102c208840303c2037c0bc805f00ba2a74033897a816f01ec2ca800a8127078453d400b8e7e002c0a9807b09c6102c208809300022a740bc835e8127002c23084e304c6102c2088747005b05e444f8aa08017276c39f807b08b21184271840d0822002c000853f0a8e0af4131835f005a09445388ac503f20a14060400b80f621d4017846108a6002c18c844703aa132c52980b680171184271802f00f6147c1318a7d079e094400580830e05002e08880df0026041c43a8025053e1184206840f0d46002c2e182f301260f6c1ee82ce8127118427182630a9a082c55a81090d8101ee03d8081805e052a03dc4db09aa061c291840d0102066c38289db0e5a057419c843f000203ec035886b005e103c0b0854307ba039c02882cb0126031403d80eb05721d1a03dc8510006009416b802700f627542b188410706036a0b0c72d02ba058421f8001004a00bc14f854d070a0f820c3c19b0e0a276c04080bf087e000401784c5034a0f742a6408183361c144ed806b0e5a009414f84db08be13841fa805b010208bc1cf408183361c144ed843f004a0a7c035845f07ea020443e80bd10be016c39680fb000621ac16b802709b6138c206841109aa0ddc428830d0a4621bc03d8895009208142cf81df0872061c39a430d817a016428f897a84e31aac000844683370ed41b440058ade15dc002402f83360fec2a583ed07e60fdc1388705089a00ba138c025053e05c443e809283370fb44ed844f07f60094013829f08be1034207872d00d60ed41f7800307a20f4c1ea8a29059e00b4428854b07e60fdc07d817107ea02f4567885f10e621bc0cd8895040a16040ef82710fa20a1c41e889306620c32227c3fb089e0fb4017c821005e21b2227c3fb076a1c142a583f3089b28c42ca8a7902a504e6253813888970144025836c8893) (ReplayFast.packedGroup 6 0xf3417f806d095e005414085290349005600a83fe80db01b41ee8549050a151c018814b079a084c05f80f281fb0ed406440f381c21eac1a640bf87ba00c4106804480db0f742a482850062052c1e680bf008a2994079806d010e27d412a828881e715240a583fe817f1524018814b076a0382018c549029603cc1ee82ff09da00c41de84dd01fa02fc51d84af02c206ba07ec2ff00620ef427280f307ba15240a583d902be061205fc3dd0a9200c4079814b0502053448a8945022e04b40ea88b301fa0cf40ee403187ba03cc0188a3b017e039e108827103a102fe1ec89c70a920f740798281023a13b42a3814b05fe23f40b284a703120abc00a82bd05ea077405f8a6b01ce0d2404d83e9060e175a0c4c549029628220b2c21312560ea437381890aba1b7c0da403187ba15240a5803082bf15240af40f38a8e05942a4814b07ba0f640798549043e057e021805281e715240a584ed02be03cc376415f85fe06f40ae84490bd204c2079c21302be24cc1e186ea81d30f0407981950d7100c6276854907b200c4029851101d204c4157812e830b06143a441c189f20702106c1b708fa15241da83e101ce020a0dac6b101da0ea20c2c2730d49017607a80f700ba006c00c8185036907de0ed83c30d9904161f6810480871444290804282cf059c48a41f580fa0c641a341eb8f2207ac2a3878e83d707ac3c9853f0f2107ae3c881eb0a921e2a0f5c1eb0f221abc0ca81ed0ef107ae1e1878280cf12e425f806683cb0c4c0de89d283c71aa406286c0834701640d14115822a0b0a0f0c3ed0a9906ae11f89810a0e03120abc1ab018a055a034c06900a5075e1e7805283a715ec483403b807603120e0c43701dd06d621982c7085d06be1418116829b1dbc0a6418d898607920c4c2350e39000e1fb800282d705ac4a2409789ae025a0c3c1870419057600f896881e311cc0ae40b588e20c8a047c0f1011e03d2056c08b039602d4056409789ba025a056c57b015905b61118178805706bc015416b826a23aa0a6c14b122a05340a58167825622ca0a6c14b03b6022c0708149820e2a8c0644147818a0a02024c1e301da0aec024414386e6042c1cf413b894605b209cc1210019049e0f4841c824b07bc142412385ee069208cc1190a8614fc3e541198a720464252835307b60f7429f87b90f5e06242df8abc82330f5429f87c0822f0d644a240e1922a049c47540c381360bd2058c70701c21f74061848302321e7c3ed81b708fa03843ee80b10e7a030c10184a90be616ac08b87d508d604943eb8549031a0a7c1f887ce822f1e7c27b874c816302c42fa85510f3e1c1c3ed8549031a1f6c23e80c300620efc09181170f9d048e0de80e68163030c07080b10fb904664e1877681f3087c278822081c314fc3ed40c38fb2151c3ed40b1938a1dda042c44502d628ca041c2851431003e007808280ff0f540ed4007800e06d2034c007045d0196003806880c7001c0e94053800e0192028c00700c5013e00382a6809b001c0fa404b800e014a023c00702cd010600380f8807f001c164403d800e09ba01dc007056100ae00389d6803f001c0a64011800e0a82007c00705290036003801e8017002c1218244801702c447e4009855a001e004853f00120134025800f0292002c0068007076a0f340f0808700f90026004860c801f00242a4860c80170fdc061801108960f340048011001e002c27a85fe801f030c008844b001e0034091858e80230fdc061804b00a20dac1ee80c30a99002e00480c307ee012c028836b0016003c006812304b2112c19e81c10bf5002e00583f9064e002e026800f01be01f4097831910f90026061804b00a20024008800b07ba0daa005c00b0022011c026804b00120524061803b007a013c0158215007e046402a403f8a7a0042015c0110a7a002c0db8011009a012c0048149001e003401d803d019227d41dd83b501c204c41fa887d0a760712008c00b009a012c004814901860034027805100220ed4003802b06d60cf406a80850436010401f838703ad00fe01f803b06110106004804b00a2030c00883b5000e0dac1ec811d0d12199c2ae863080230024005804d00960524061803b007a01442a684ed00fe0a3400880a3000e00ac50b836b066e11ec1604011809a012c0048149007600f406482850186002401d804d0096052401e854d09da01fc1468011048212b4195851d0016010401f813913ee0ae41f0407f809a012c0048149007600f4064800b0186003c027821b043215fc18f81ef01c200a403e401180160024061804b00a20dac19e8337089601fc23d81a5070d002e026804b00120524007800d0246002c04380108017003c0068123001601340258009029204ea005c04d009600240a4800f001a048c005801181be01f2005c00f001a048c01e804d009600240a4803b019214f4143803d009a012c0048149001e0034091803b0016030c0288a410482032429e82a300820a941e583e103ee14740f08639057e108c159400b809a012c0048149001e003409181e1025d0026007800d007600f40a383d500160fb40a18147009a012c007800d05a20fdc1f68143028e013400783bb059e01340258011009e014443e80090a4e15fa005c1230015050e1f983f705a60f540a3814307a6196416581ea82870b4c1f681470082))) (q (q (ReplayFast.packedGroup 6 0x5d4002872b003a036401d80cd04ee280c24785f1039a16141d0824b049e0ba201dc01d01b2036c07186b101da007c1b780d702ea00143958505037e079c087827b0075007607186b104d6036c00f80d709d6101c07186b101da0dbc0ba80050e56140c00e824d0b0616242ed85b30a4a25dc06683d50229001615d848b00090076358811309e2087400f84eb0826101c0ba80e301b6035c1b780ed0a06040c08582b5085600741c880610b6a0a742c584050496093c291410b822613c410e810b019a00244c6410b8d62044c278821d01c6036c06b801f06de14b424781cd074604542838a7500c208cc220829907da00ec1dc83fb050a07cc469837d13dd040e071836f0d6203b4281845d094212740ae80cd141a09e404a85250bde17d42ed8569043a051408e8a5080230fb400840fd843e05e204ec76305d21d82009c013013901fe0fc80c880e703f400ac3d500fe150c0398159002a16ac07181db0106040c0968351074a10d44fe80be8207020c2a1807302b200542d580e3022e121c560809f027603ca03fc54300e6056400a85ab01c6045c243806308ce12cc07983d503b62b041a8809f025a04ec041401580fe150c071801506a2040a00ac5bf07d60f8c00a407381e609ec039410387ba04b2058c4ef0096110c0a840878232021a049c3c5016101ce28280f3007602fa02fc911125604fc467404981b61ac407180cf01ae0124395402980522594132404982f61234024404b800e148a014c1bd00e5009e08381fe800f146c013857b02ce042c00383b507620c7c0fd822b009614f429d83dd00fa28a401480c91416017a025c31f0502039c0704007800e009c1298513012615ec09840078a26009c025816702da001c06281fb077a088c17a4007809613941b9837b06f2001c08184510a7600040a84103820605c20b7c28103360a120b3c513004e059c03640b1878602c20b6c0270af6146c28983ed04a6024c03280270a26059e00480c480970edc0254015802a07da0b2c0150de5058600a819682bf00540f8415d802a1eda0acc0150d15054600a854c829b00543b94143802a1b42096c0150d91045e00a86a0822b00544044113802a1d9a086c0150d9903f600a86da81e7005436040e9802a1b5a071c0150db1036e00a880481b3005440540d7802a1fba067c0150e81033600a8814818700543e540bf802a1aa2056c015079d027e00a86c6811b00543be4087802a1e92042c0150dc9020e00a869a80c7005436a401f802a1ff2006c01f142a018c13283010606089c00640718296019609780c30261009e00a80270e8d017e13480e0804f005402f802700ca07840388a450a7a28640b74071876a019628d8027002216b4289809b0352017c042851f04aa04540568a69001a05cc21d82a9010e04c2013c05f04aa027c038808d004e020c0d0806503f5009e0d682550436083c00889991322021405f83ff02d6021c0e7826d0226009c11e40bf802209544c8899904d605aa046c0710022266402f82550a26146c04d80850a3e02fc0de808d14d2261c0f281a3001a25bc06c82fd058a177a05fca1d00222644289851b01360214534800d06f207ec12d80be80e3005402f8255010a144c28d83ed03c2260c1da853d0012042c03880c903c5027e00a805f04aa021428f8089015a29a4199800d13ba0de40fd80cd07da07844c183dd013e03f2066c015066629a4006830106f21ac412a83bd04b60cd44c880bf035a083c10d830f03d60ffc1eb8087086e26543ca40bf87ce04c2056c05f011b020c00481fa811300543594083802a089c1128085001a0c0412b8082810b00541818a650242020e0ae853d03c10196272837b06f2273c0ac800c80bf017c2a185130a36147c12a807b011208ec1458085011a026c03583e7074e28bc0418065050a29a453f408d8476095413082390476036c313808c8113095425e81ad045a0eec1d98010810b09542a580851332260c1ff40858a3e017c11d807b04aa152c13182271306262403e4083840e035c044407b802a1d1a02fc015098212ec02f874700f61bca02fc05f0a960bfc17d825506cd017e28d85130a96150c29082e302860054290805b00be15341b0801502a2075a036c0150e0501161cc810c80630dd44604025945225940e5401b815a27ba00cc1f5025d00562a380310a9200540f6836509da052c00d80190a1201140368161004901b6276822107b60c6a022c365062a2502018c0150a9214fc1f0401b8a92005429f83e106e6142402581470036088c10f85470032052c01883bd05ea2822018c0150a920f341b2831d1281006e2768220803300542a480190a7e0f840738a1f0a1200f200cc0150032163c2a4854706ca052c00d8025862a0d1a00dc4ed04ce05844d1850501cd00662a483b5029613b42248a9507fd005600a854902960f7417f854700322a5407280e314fa10a406689f702ed006601883b500620f642a4814b07ba0f3417f8019095e020c1418045029a006c01281668037151c1ee8031079a1afc36186b701d21ad200cc019002a144c0674019802a151c2a4801901be052c17f842907ba287c0bb40198a9200c40a583cd0a8e0f7400d801906f6088c0b68a1f050214a40b4806d010a1794155805b04360a22036c5490296069c144401587b21524018814b07ba) (ReplayFast.packedGroup 6 0x841f1800f138e00dc00680cb07da23644a7892701fe064c0e4809902660cbc16680de804f04dc0538027117500a601e8002804f03fc00183ed06420b6c1ea828503d222b400a83e307fa040c0c9802105be1564076838b078e22dc192808c8047000c0078015138e00341f68a09004e04dc01a401d80060f541f68281002f039c504400f87a2000a006c00307f6001c001802307a2271c1f983f7002e0f5408d800f001a00741d38a2f07ca073c1e481c50056049453989fa801b008c00183ed07aa0a04073800d11fd003e011800307a2271c1fb801507da04c4045800e8047000c1f6812e802f005c1fb8002802f000c1fd8017003b000c1f68130802f029402b805900b6000c1f683e3017602f4059801705d6289400a801d07a20fcc01980f501f6006c0558129083e147c01181990615005e02d805900ae02cc05e80bb002a105c007c00307da002400f400d80d601ec00b804e801704441cb800b0a121454029400b812e00ba001c007011e052c01480030a0a01ec278808103aa148c083800300f6003400584a500f601b40b1800f010d002e13e815500150066056812f00620062014c08f00720ed41ee80290296036c03e4039811e000c282807b09e201c2014c029076a052c1a34023804604a448e837f069d00c61da82fb005200c403d8165011e06dc06181b8806300a41a5814b0062023c1d884f1076a147428881d5018a00e400a80af01ce0324045873080730bec13f80d701e20362018c14b00620ed40148007007200ec50f80e7122a005407081070256032404588b2807701ec12f8a7300ba0a2201cc03105f600a40804031811e00a61ed808500520ec41dc84dd09ae0f74001853d029601940e58a6f006100a604280390076000c1a5807b09e214140258061044600a41da801705ea0cb40cf82ec80530214001807b0a0a082c01d83dd05f61d941df814b002a000c29d802900fe01b451481b314ce11fc0c581d880770f7404280030301007e00f81fe806b22a40a088a48013002401a805e80130fb402f800907aa2a544b983b9028e28bc2878342806b0fb41dc83d50502095c0b481fb07ae01bc01d400987da00fc1f78257001205a41e9806b01960eec083804101520f8c1f981fb018e2a544b98419013a011c0a780c50356141c0c78021006a01bc147893e806b00d449a8931033a0b7a020c3ed011602e401fc343007b0ee41ea831b02d1003604280030299001601f8a0680030004001808e80030eec00080d1008a06dc03380e304a2033412e400180be052c04280050a22148428c800107560eb40bf805104ae0a22000c1b700920002002c05f010a01240db8001036e0034284811f02420bec1b980d3076a0e7c15b8004801b142402f8085009206dc0be800706e600f4058800d014629cc269403b926604d44734031802a28a41f780c8805314f4047401f826a092200ec03111b1005600e801500bd007604480f3016a018c2038015021a13ac00e8143003e027c039826d0536076a00fc36f00e609b427e8525007602842f985f10b9616bc2ee805f03b60e8c1c6838f056a091c05b80e9046e10240968435009a007c17b8123019e04241a4401d81e603e405f4015817e01cc04484fd04da26bc2f98561016a018c23380f3021a007402080e9002a10d4014404188ce10dc014c083067602440ad87c5013d005602080f3043e005401489f6808303cc00a828513ea020a014c50709e2026c10f806109420bf420e829d030604e200ec0f3043e13c400a8073011213f413689af0be616ac05a806308ce120c100801d01de03a421a8507020627d401481bd03760102081c28503de049a05ac0b501050286039826d09fa270c0e1848f022e04b417f80a0816b03cc27b80be800712a40014005816a0012080c16f0009019e033800481ef0d8c00240f1831a0012071c23100090006000800481b712a4082407580ea001206cc23b0009035e103800481a70814002405180a20012067c42d0009033611c80048187066c00240b782020012051c0f1000902860a98004812b0ca4002403f807e0012049c6270009023e2548150810b150c002405f8a96001202ec4c70009015625f8004809b1264002404988e6001201dc471000900a62548212803f0d6c00240038a7a000a009c09302bd000e29d801307aa052c1ee89f5003e000c00383150739004e00989d902c9004e0098084803f29a44fd82270099004e0ef80130426007c29e8a18803f14f400981df0f5a141410989f5016e0f543cc853b0776071c20a4013800a080c0ef8015002614f41488055027a0f744b240138a7a005414881df0026017c1ed89c68027004c1ef80290142136402b808e802703d407b80570025007623381c0801b143c0ab4005801a00141e88150801b0f6c002c6b101c6030c00280cd07aa036c076800d04f6007413589aa803b034c4e38228801b003400e8048801b033c13a8005019a036c07683dd093a033c28280d700ba025429e80a3118e2594006401d800a0f7406640058186036c0768503000a007c08a8161042d00162dd80db003e0dbc07685030be216bc1c883d30a5a036c06b800505761caa002c0d7019a280c2f885af003e141c06d80ed01ae140c1b7800507220ad4218843301b2101c2758102800b038c06d80d7003e0dbc35880ed0a06)) (q (ReplayFast.packedGroup 4 0x24003800304ae033400280cb076a01e40058055001e010c0608052800b000c0668007001200040038003076a00140984011802a04c4045801e801f2a54003400d876a001e001805f0296001c09783ed0031001e00383ed0019001e0068003010a07540078281050a06f41d9800700ce29cc4fb400f8296041c00780150192000c04285090a1e0f84026833f00ea024c06c826100d9003e0068003029600440038015001e041c06481d507620314291805d0116064403640118296041c00a80c900f6039402b8296801f1364278825f00f5003600781fd0019003e001805f003a0034007801114de000c00a81b10292006c1db810100250076045800c80230054083801b062e004a007c00301090036001800d012a003c00180f6801f000c042843c801b00240098009020e00540a5801a8013017c001c00307f6002400183ed0396022c0068107002a032400882928013000c1fd800307aa0034065800f05ea0fdc00e8285001200b40f780d50b9d0076006800f000e032c17a801d01d603f454a401d800e0a22007c003001a0fb400e800f07a6178c02085df004a015c4ec80dc801f000c00789c707da00840e981371151008600183ed07aa003c4e383f70642008c01483fd05ba0024081828503d200dc0ef80a707760fcc01388bd0006) (ReplayFast.packedGroup 2 0x2bd8003010a00041408001000e00141f783b5002d00160008007076a0014073816a800b0a04000c005001a002c0088009001a002c0038001082e015c104400b800a001c1dd800d0012001c001800b001e136426f825b030e019c291400f94d20024003825d001e01dc0218068800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15338 : (runProg 6 (evenMask 217) (s15338,get4 s15338 0) p15338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h14 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s15338 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5788 u62 62) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1182,(R u128 Z2497 128),(R Z4076 u79 79)⟩,⟨⟨Z264,Z6462,Z264,Z264⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u53 Z2807 53),(R Z4704 u62 62)⟩,⟨⟨(R u4 Z560 4),(R Z7195 u16 16),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u117 (R u109 Z1914 109) 117),(R u57 Z3014 57),(R (R Z5109 u22 22) u29 29)⟩,⟨Z941,Z2150,Z3550,(R (R Z5466 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5970 u16 16),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u121 Z1270 121),Z2622,Z4236⟩,⟨⟨(R Z332 u79 79),Z6682,(R Z332 u79 79),(R Z332 u79 79)⟩,Z1729,(R u117 Z2845 117),(R (R Z4935 u62 62) u79 79)⟩,⟨⟨(R u109 Z645 109),(R Z7305 u16 16),(R u109 Z645 109),(R u109 Z645 109)⟩,Z1970,(R u128 (R u124 Z3097 124) 128),(R (R Z5176 u22 22) u62 62)⟩,⟨(R u68 Z1002 68),Z2242,Z3675,(R Z5525 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6110 u16 16),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1346,(R u124 Z2700 124),(R Z4476 u106 106)⟩,⟨⟨(R u68 Z377 68),(R Z6886 u16 16),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1789,(R u128 Z2899 128),(R (R (R Z4977 u29 29) u62 62) u79 79)⟩,⟨⟨Z722,(R Z7455 u16 16),Z722,Z722⟩,(R u111 Z2014 111),(R u128 Z3292 128),(R Z5308 u62 62)⟩,⟨(R u117 Z1067 117),Z2359,Z3762,(R (R Z5570 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6306 u16 16),(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R Z1497 u94 94) u125 125),(R u117 Z2748 117),(R (R Z4584 u62 62) u106 106)⟩,⟨⟨(R Z490 u106 106),Z7023,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u68 Z1848 68),(R u121 Z2942 121),(R Z5064 u22 22)⟩,⟨⟨(R (R Z890 u22 22) u26 26),Z7819,(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,Z2068,Z3382,(R Z5404 u26 26)⟩,⟨Z1135,(R u111 (R Z2452 u79 79) 111),Z3854,Z5675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5848 u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1211,(R u57 (R u53 Z2518 53) 57),(R Z4108 u79 79)⟩,⟨⟨Z277,Z6486,Z277,Z277⟩,(R u32 (R u30 Z1607 30) 32),(R u53 Z2817 53),Z4720⟩,⟨⟨(R u68 Z577 68),(R Z7200 u16 16),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1937,(R u124 (R u121 Z3028 121) 124),(R Z5129 u22 22)⟩,⟨(R Z967 u91 91),Z2162,Z3578,(R Z5477 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5994,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1316,Z2649,(R (R Z4306 u26 26) u62 62)⟩,⟨⟨(R u4 Z340 4),(R Z6749 u16 16),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1744,Z2859,(R (R (R Z4950 u26 26) u62 62) u79 79)⟩,⟨⟨(R u14 Z659 14),(R Z7423 u16 16),(R u14 Z659 14),(R u14 Z659 14)⟩,Z1974,(R u128 Z3198 128),(R Z5182 u22 22)⟩,⟨(R u68 Z1010 68),(R Z2268 u60 60),Z3707,(R Z5535 u29 29)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6162,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1358,(R u53 Z2721 53),Z4496⟩,⟨⟨(R u65 Z415 65),Z6910,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1814,Z2904,(R (R Z5010 u62 62) u79 79)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z7464 u16 16),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2026,(R u128 (R u124 Z3302 124) 128),(R (R Z5339 u26 26) u29 29)⟩,⟨Z1108,(R u109 Z2376 109),Z3787,(R Z5580 u29 29)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6326 u16 16),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u32 Z1558 32),(R u53 Z2756 53),(R Z4613 u62 62)⟩,⟨⟨Z500,(R Z7071 u16 16),Z500,Z500⟩,(R u68 Z1857 68),Z2946,(R (R Z5076 u22 22) u26 26)⟩,⟨Z901,Z2080,Z3465,(R Z5414 u26 26)⟩,⟨Z1160,(R (R (R Z2477 u16 16) u47 47) u64 64),Z3875,(R Z5707 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5865,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1229 u96 96),(R u121 (R u117 Z2551 117) 121),(R Z4124 u22 22)⟩,⟨⟨Z289,Z6574,Z289,Z289⟩,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R u53 Z2821 53),(R (R Z4909 u22 22) u79 79)⟩,⟨⟨(R u68 Z586 68),(R Z7295 u16 16),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1950,(R u128 (R u124 Z3084 124) 128),(R (R Z5148 u22 22) u106 106)⟩,⟨(R u4 Z978 4),(R Z2215 u47 47),Z3620,(R (R Z5497 u62 62) u91 91)⟩⟩,⟨⟨⟨Z88,Z6010,Z88,Z88⟩,Z1329,Z2663,(R Z4356 u91 91)⟩,⟨⟨(R u4 Z353 4),(R Z6782 u16 16),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1763 u106 106),(R Z2881 u64 64),(R (R Z4962 u79 79) u91 91)⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R Z7429 u16 16),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,Z1984,(R Z3233 u64 64),(R (R Z5192 u22 22) u62 62)⟩,⟨(R (R Z1044 u22 22) u29 29),(R u111 (R u109 Z2322 109) 111),Z3721,(R (R Z5544 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6206,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u124 Z1435 124),(R u117 Z2737 117),Z4528⟩,⟨⟨(R u65 Z424 65),(R Z6937 u16 16),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1818,(R u57 Z2928 57),(R (R Z5027 u62 62) u79 79)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z7484 u16 16),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z2038,Z3337,(R Z5359 u26 26)⟩,⟨Z1121,(R u111 (R u109 Z2428 109) 111),Z3806,Z5659⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6350,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 Z1562 32),(R u117 Z2782 117),Z4652⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z7078 u16 16),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u68 Z1863 68),(R u124 (R u121 Z2976 121) 124),(R (R Z5084 u22 22) u26 26)⟩,⟨Z913,(R u57 Z2091 57),Z3491,(R (R Z5426 u29 29) u91 91)⟩,⟨Z1165,(R u111 Z2485 111),Z3883,(R Z5752 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5954,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1233 u96 96),Z2582,(R Z4168 u22 22)⟩,⟨⟨Z304,Z6630,Z304,Z304⟩,(R u65 Z1694 65),(R u117 Z2835 117),(R (R Z4917 u22 22) u79 79)⟩,⟨⟨(R u68 Z592 68),(R Z7300 u16 16),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1965,(R u128 (R u124 Z3090 124) 128),(R Z5158 u22 22)⟩,⟨(R u4 Z987 4),(R u111 Z2222 111),Z3642,(R Z5505 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6042 u16 16),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1337 u94 94),(R Z2691 u60 60),(R Z4380 u29 29)⟩,⟨⟨(R u68 Z367 68),(R Z6787 u16 16),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1779,(R u128 Z2890 128),(R (R Z4970 u29 29) u79 79)⟩,⟨⟨(R (R u14 Z674 14) u16 16),(R Z7438 u16 16),(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,(R u111 Z2008 111),(R u128 (R u111 Z3243 111) 128),(R (R Z5233 u29 29) u62 62)⟩,⟨(R u117 Z1059 117),(R u111 (R u109 Z2334 109) 111),Z3729,(R (R Z5557 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6286,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1487,(R u117 Z2742 117),Z4552⟩,⟨⟨(R u65 Z431 65),(R Z6942 u16 16),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u4 Z1834 4),(R u121 Z2934 121),(R (R Z5052 u62 62) u79 79)⟩,⟨⟨Z859,Z7619,Z859,Z859⟩,Z2056,Z3355,(R Z5397 u26 26)⟩,⟨(R Z1126 u94 94),(R u111 (R u109 Z2438 109) 111),Z3830,(R Z5668 u106 106)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6418,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1573,(R u117 Z2786 117),Z4672⟩,⟨⟨Z546,(R Z7190 u16 16),Z546,Z546⟩,(R u117 Z1903 117),(R u57 Z3010 57),(R (R (R Z5092 u22 22) u91 91) u106 106)⟩,⟨Z930,(R u121 (R u109 Z2126 109) 121),Z3505,(R Z5448 u91 91)⟩,⟨Z1178,(R u111 Z2489 111),Z3970,(R Z5778 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5802,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u32 Z1191 32),(R u128 Z2499 128),(R (R Z4084 u79 79) u106 106)⟩,⟨⟨Z270,Z6466,Z270,Z270⟩,(R (R Z1603 u79 79) u96 96),(R u53 Z2808 53),Z4705⟩,⟨⟨(R u4 Z561 4),(R Z7196 u16 16),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u117 (R u109 Z1917 109) 117),(R u57 Z3015 57),(R (R (R Z5113 u22 22) u29 29) u62 62)⟩,⟨Z956,Z2151,Z3574,(R (R Z5467 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5978,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u121 Z1271 121),Z2623,(R Z4248 u62 62)⟩,⟨⟨(R Z333 u79 79),Z6694,(R Z333 u79 79),(R Z333 u79 79)⟩,Z1734,(R u117 Z2846 117),(R Z4936 u79 79)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z7412 u16 16),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1971,(R u124 Z3102 124),(R Z5177 u22 22)⟩,⟨(R u68 Z1004 68),Z2243,Z3684,(R Z5528 u29 29)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6122,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1347,(R u124 Z2703 124),Z4480⟩,⟨⟨(R u68 Z379 68),(R Z6902 u16 16),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1790,(R u128 Z2900 128),(R (R Z4978 u29 29) u79 79)⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z7456 u16 16),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,(R u111 Z2018 111),(R u128 (R u124 Z3295 124) 128),(R (R (R Z5317 u26 26) u91 91) u106 106)⟩,⟨(R u117 Z1069 117),(R u14 Z2361 14),Z3763,(R Z5571 u29 29)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6314 u16 16),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1498 u94 94) u125 125),(R u117 Z2751 117),Z4601⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z7038 u16 16),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u68 Z1851 68),(R u121 Z2943 121),(R Z5067 u22 22)⟩,⟨Z895,Z2070,Z3417,(R Z5407 u26 26)⟩,⟨Z1155,Z2454,Z3861,Z5676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5858 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1212,(R u121 (R u117 Z2538 117) 121),(R (R Z4113 u62 62) u79 79)⟩,⟨⟨(R Z279 u78 78),Z6498,(R Z279 u78 78),(R Z279 u78 78)⟩,(R u32 (R u30 Z1608 30) 32),(R u53 Z2818 53),(R Z4730 u62 62)⟩,⟨⟨(R u68 Z580 68),Z7276,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1939,(R u121 Z3036 121),(R Z5131 u22 22)⟩,⟨(R Z969 u91 91),Z2198,Z3579,(R Z5488 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5998,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1317,Z2659,(R (R Z4308 u26 26) u62 62)⟩,⟨⟨(R u4 Z341 4),(R Z6764 u16 16),(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1760 u106 106),Z2871,(R (R Z4951 u26 26) u79 79)⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R Z7425 u16 16),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,Z1975,(R (R Z3209 u94 94) u125 125),(R Z5183 u22 22)⟩,⟨(R u68 Z1012 68),(R u124 Z2276 124),Z3710,(R Z5537 u29 29)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6174 u16 16),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1366,(R u53 Z2724 53),(R Z4508 u62 62)⟩,⟨⟨(R u65 Z418 65),(R Z6917 u16 16),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1815,(R u128 Z2905 128),(R (R Z5014 u79 79) u106 106)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z7470 u16 16),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,Z2030,(R u128 (R u124 Z3307 124) 128),(R Z5352 u26 26)⟩,⟨Z1114,(R u109 Z2377 109),Z3789,(R (R Z5582 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6330 u16 16),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u32 Z1559 32),(R u53 Z2759 53),(R Z4616 u62 62)⟩,⟨⟨Z506,(R Z7073 u16 16),Z506,Z506⟩,(R u68 Z1859 68),(R u57 Z2954 57),(R (R (R Z5078 u22 22) u26 26) u106 106)⟩,⟨Z905,Z2081,Z3467,(R (R Z5417 u26 26) u62 62)⟩,⟨Z1161,(R (R (R Z2478 u16 16) u47 47) u64 64),Z3880,(R Z5713 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5868 u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1230 u96 96),Z2560,(R (R Z4126 u22 22) u26 26)⟩,⟨⟨Z295,Z6578,Z295,Z295⟩,(R u1 Z1663 1),(R u53 Z2822 53),(R (R (R Z4911 u22 22) u79 79) u106 106)⟩,⟨⟨(R u68 Z587 68),(R Z7296 u16 16),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1957,(R u128 (R u124 Z3085 124) 128),(R (R Z5150 u22 22) u106 106)⟩,⟨(R u4 Z980 4),(R u111 Z2216 111),Z3633,(R Z5498 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6014,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1330,Z2665,(R (R Z4361 u62 62) u91 91)⟩,⟨⟨(R u68 Z361 68),(R Z6784 u16 16),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1764 u106 106),(R Z2883 u64 64),(R (R (R Z4964 u62 62) u79 79) u91 91)⟩,⟨⟨(R u14 Z670 14),(R Z7430 u16 16),(R u14 Z670 14),(R u14 Z670 14)⟩,(R Z1998 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z5208 u29 29) u91 91)⟩,⟨(R u117 Z1053 117),(R u111 (R u109 Z2323 109) 111),Z3722,(R (R Z5546 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6210,(R u68 Z164 68),(R u68 Z164 68)⟩,(R u124 Z1436 124),(R u117 Z2738 117),Z4533⟩,⟨⟨(R u65 Z427 65),(R Z6938 u16 16),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u4 Z1822 4),(R u57 Z2929 57),(R (R Z5040 u62 62) u79 79)⟩,⟨⟨(R u1 Z814 1),Z7567,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2044,Z3339,(R Z5366 u26 26)⟩,⟨(R Z1123 u94 94),(R u111 (R u109 Z2429 109) 111),Z3823,(R Z5663 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6394,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u32 Z1563 32),(R u117 Z2783 117),Z4653⟩,⟨⟨(R Z543 u91 91),(R Z7080 u16 16),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1865,(R u121 Z2977 121),(R (R (R Z5086 u22 22) u26 26) u62 62)⟩,⟨Z914,(R u121 (R u109 Z2121 109) 121),Z3495,(R (R (R Z5429 u29 29) u62 62) u91 91)⟩,⟨Z1172,(R u128 (R u111 Z2486 111) 128),Z3884,(R Z5754 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1234 u96 96),Z2607,(R Z4176 u22 22)⟩,⟨⟨Z310,Z6654,Z310,Z310⟩,(R u65 Z1698 65),(R u117 Z2836 117),(R (R (R Z4919 u22 22) u62 62) u79 79)⟩,⟨⟨Z595,(R Z7301 u16 16),Z595,Z595⟩,Z1966,(R u128 (R u124 Z3091 124) 128),(R Z5159 u22 22)⟩,⟨(R u4 Z989 4),Z2225,Z3644,(R (R Z5508 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6054,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1338,(R Z2692 u60 60),(R (R Z4414 u29 29) u62 62)⟩,⟨⟨(R u68 Z371 68),(R Z6788 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1782,(R u128 Z2893 128),(R (R Z4972 u29 29) u79 79)⟩,⟨⟨Z716,(R Z7439 u16 16),Z716,Z716⟩,Z2010,(R u128 (R u111 Z3245 111) 128),(R Z5234 u29 29)⟩,⟨(R u117 Z1062 117),(R u111 (R u109 Z2336 109) 111),Z3756,(R Z5558 u29 29)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6294 u16 16),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1490,(R u117 Z2744 117),(R Z4564 u106 106)⟩,⟨⟨(R Z464 u26 26),(R Z6944 u16 16),(R Z464 u26 26),(R Z464 u26 26)⟩,(R u4 Z1836 4),(R u121 Z2936 121),(R (R Z5056 u62 62) u79 79)⟩,⟨⟨Z864,Z7641,Z864,Z864⟩,Z2059,Z3357,(R Z5399 u26 26)⟩,⟨(R Z1127 u94 94),(R u111 (R u109 Z2439 109) 111),Z3835,(R (R Z5670 u62 62) u106 106)⟩⟩,⟨⟨⟨Z228,Z6426,Z228,Z228⟩,Z1594,(R u117 Z2787 117),Z4693⟩,⟨⟨(R u4 Z548 4),(R Z7191 u16 16),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u117 (R u109 Z1905 109) 117),(R u57 Z3011 57),(R (R Z5095 u22 22) u91 91)⟩,⟨Z935,(R u121 (R u109 Z2128 109) 121),Z3506,(R Z5450 u91 91)⟩,⟨Z1179,(R u128 (R u111 Z2490 111) 128),(R (R Z4052 u22 22) u79 79),(R Z5782 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5812 u62 62),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1205 u22 22),Z2507,(R Z4088 u79 79)⟩,⟨⟨(R Z275 u78 78),Z6470,(R Z275 u78 78),(R Z275 u78 78)⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u53 Z2809 53),Z4708⟩,⟨⟨(R u4 Z566 4),(R Z7197 u16 16),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1924,(R u124 (R u121 Z3026 121) 124),(R (R Z5114 u22 22) u29 29)⟩,⟨(R Z964 u91 91),Z2157,Z3575,(R (R Z5469 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5982,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u121 Z1279 121),Z2635,Z4252⟩,⟨⟨Z334,(R Z6716 u16 16),Z334,Z334⟩,Z1735,(R u117 Z2847 117),(R (R (R Z4938 u26 26) u29 29) u79 79)⟩,⟨⟨(R u14 Z657 14),(R Z7414 u16 16),(R u14 Z657 14),(R u14 Z657 14)⟩,Z1972,(R u57 (R u53 Z3116 53) 57),(R Z5179 u22 22)⟩,⟨(R u68 Z1006 68),Z2264,Z3689,(R (R Z5530 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6138,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1349,(R u124 Z2707 124),Z4488⟩,⟨⟨Z387,Z6904,Z387,Z387⟩,Z1803,(R u128 Z2902 128),(R (R Z4992 u79 79) u106 106)⟩,⟨⟨(R Z731 u47 47),(R Z7457 u16 16),(R Z731 u47 47),(R Z731 u47 47)⟩,(R u111 Z2021 111),(R u128 (R u124 Z3296 124) 128),(R (R Z5334 u26 26) u29 29)⟩,⟨Z1103,(R u14 Z2363 14),Z3764,(R Z5577 u29 29)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6318 u16 16),(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1499 u125 125),(R (R u117 Z2752 117) u125 125),Z4604⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z7053 u16 16),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u68 Z1853 68),(R u121 Z2944 121),(R (R Z5071 u22 22) u62 62)⟩,⟨Z897,Z2077,Z3430,(R Z5408 u26 26)⟩,⟨Z1157,Z2465,Z3866,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5862 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1221,(R u121 (R u117 Z2544 117) 121),(R (R Z4116 u62 62) u79 79)⟩,⟨⟨(R Z280 u78 78),Z6502,(R Z280 u78 78),(R Z280 u78 78)⟩,(R u32 Z1611 32),(R u53 Z2819 53),(R Z4732 u62 62)⟩,⟨⟨(R u68 Z581 68),Z7279,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1942,(R u121 Z3037 121),(R Z5137 u22 22)⟩,⟨(R u4 Z973 4),(R Z2210 u47 47),Z3613,(R Z5490 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6002,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1322,Z2660,(R Z4344 u91 91)⟩,⟨⟨(R u4 Z346 4),(R Z6780 u16 16),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1761,Z2878,(R (R (R Z4952 u29 29) u79 79) u91 91)⟩,⟨⟨(R u14 Z661 14),(R Z7427 u16 16),(R u14 Z661 14),(R u14 Z661 14)⟩,Z1976,Z3211,(R Z5186 u22 22)⟩,⟨(R u68 Z1013 68),(R u124 Z2278 124),Z3716,(R Z5538 u29 29)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6186,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1367,(R u53 Z2735 53),Z4512⟩,⟨⟨(R u65 Z421 65),(R Z6933 u16 16),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1816,Z2908,(R (R (R Z5019 u62 62) u79 79) u106 106)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z7475 u16 16),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,Z2032,(R u128 (R Z3314 u96 96) 128),(R (R Z5353 u26 26) u106 106)⟩,⟨Z1115,(R u109 Z2382 109),Z3799,(R (R Z5586 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6334 u16 16),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u32 Z1560 32),(R u117 Z2780 117),Z4620⟩,⟨⟨Z512,(R Z7076 u16 16),Z512,Z512⟩,(R u68 Z1860 68),(R u124 (R u121 Z2973 121) 124),(R (R Z5081 u22 22) u26 26)⟩,⟨Z908,Z2082,Z3488,(R (R Z5419 u29 29) u91 91)⟩,⟨Z1163,(R u128 (R u111 Z2483 111) 128),Z3881,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5871 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1231,Z2576,(R (R Z4134 u22 22) u29 29)⟩,⟨⟨Z301,Z6606,Z301,Z301⟩,(R u1 Z1666 1),(R u117 Z2833 117),(R (R Z4914 u22 22) u79 79)⟩,⟨⟨(R u68 Z589 68),(R Z7298 u16 16),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1959,(R u124 Z3088 124),(R (R Z5151 u22 22) u106 106)⟩,⟨(R u4 Z984 4),(R u111 Z2220 111),Z3637,(R (R Z5501 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6022,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1335 u94 94),Z2666,(R (R Z4364 u62 62) u91 91)⟩,⟨⟨(R u68 Z365 68),(R Z6785 u16 16),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1765,(R Z2884 u64 64),(R (R Z4967 u29 29) u79 79)⟩,⟨⟨(R u30 (R u14 Z671 14) 30),(R Z7432 u16 16),(R u30 (R u14 Z671 14) 30),(R u30 (R u14 Z671 14) 30)⟩,(R Z2003 u47 47),(R (R Z3235 u47 47) u64 64),(R Z5221 u91 91)⟩,⟨(R u117 Z1056 117),(R u111 (R u109 Z2325 109) 111),Z3724,(R (R (R Z5549 u29 29) u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6234 u16 16),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R Z1441 u91 91) u96 96),(R u117 Z2740 117),(R Z4545 u62 62)⟩,⟨⟨(R u65 Z428 65),(R Z6939 u16 16),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u4 Z1831 4),(R u121 Z2932 121),(R (R Z5045 u62 62) u79 79)⟩,⟨⟨(R u65 Z840 65),Z7576,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2050,Z3351,(R Z5369 u26 26)⟩,⟨(R Z1124 u94 94),(R u111 (R u109 Z2430 109) 111),Z3826,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6402,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1570,(R u117 Z2784 117),Z4656⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z7173 u16 16),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u53 Z1874 53),(R u121 Z2979 121),(R (R Z5087 u22 22) u26 26)⟩,⟨Z917,(R u121 Z2123 121),Z3496,(R (R Z5430 u29 29) u91 91)⟩,⟨Z1176,(R u111 Z2487 111),Z3885,(R (R Z5772 u62 62) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5962,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1235,Z2608,(R (R Z4182 u22 22) u62 62)⟩,⟨⟨(R Z328 u79 79),Z6658,(R Z328 u79 79),(R Z328 u79 79)⟩,(R u65 Z1700 65),(R u117 Z2843 117),(R (R Z4923 u29 29) u79 79)⟩,⟨⟨Z599,(R Z7302 u16 16),Z599,Z599⟩,Z1968,(R u128 (R u124 Z3095 124) 128),(R Z5161 u22 22)⟩,⟨(R u4 Z990 4),(R u111 Z2233 111),Z3649,(R Z5521 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6066,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1339 u94 94),(R u124 Z2694 124),(R (R Z4416 u29 29) u62 62)⟩,⟨⟨(R u68 Z372 68),(R Z6789 u16 16),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1787,(R u128 Z2894 128),(R (R Z4974 u29 29) u79 79)⟩,⟨⟨Z717,(R Z7440 u16 16),Z717,Z717⟩,(R u111 Z2011 111),(R u128 (R u111 Z3247 111) 128),(R Z5248 u106 106)⟩,⟨(R u117 Z1064 117),(R (R u109 Z2346 109) u125 125),Z3758,(R Z5567 u29 29)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6298 u16 16),(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1495 u94 94) u125 125),(R u117 Z2745 117),(R Z4569 u106 106)⟩,⟨⟨(R Z487 u78 78),Z6976,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u4 Z1837 4),(R u121 Z2937 121),(R (R Z5057 u22 22) u26 26)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z7799,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z2062,Z3359,(R Z5402 u26 26)⟩,⟨(R Z1128 u94 94),(R u111 (R u109 Z2441 109) 111),Z3837,(R Z5671 u106 106)⟩⟩,⟨⟨⟨(R u14 Z243 14),Z6442,(R u14 Z243 14),(R u14 Z243 14)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u117 Z2788 117),Z4696⟩,⟨⟨(R u4 Z554 4),(R Z7193 u16 16),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u117 Z1907 117),(R u57 Z3012 57),(R (R Z5096 u22 22) u91 91)⟩,⟨Z938,Z2147,Z3517,(R (R Z5452 u62 62) u91 91)⟩,⟨Z1180,(R u128 Z2494 128),(R Z4056 u79 79),(R (R Z5784 u62 62) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5816 u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1209,(R u57 (R u53 Z2512 53) 57),(R Z4096 u79 79)⟩,⟨⟨(R Z276 u78 78),Z6474,(R Z276 u78 78),(R Z276 u78 78)⟩,(R (R Z1605 u79 79) u91 91),(R u53 Z2810 53),(R Z4716 u62 62)⟩,⟨⟨(R u68 Z574 68),(R Z7198 u16 16),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1935,(R u124 (R u121 Z3027 121) 124),(R (R Z5128 u22 22) u106 106)⟩,⟨Z966,Z2158,Z3577,(R (R Z5472 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5986,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u121 Z1280 121),Z2639,(R Z4291 u26 26)⟩,⟨⟨(R u4 Z335 4),(R Z6733 u16 16),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1738,(R u117 Z2848 117),(R (R Z4945 u26 26) u79 79)⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R Z7419 u16 16),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,Z1973,(R u128 Z3196 128),(R (R Z5181 u22 22) u62 62)⟩,⟨(R u68 Z1008 68),(R Z2267 u60 60),Z3691,(R Z5531 u29 29)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6146,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1355,Z2715,Z4493⟩,⟨⟨(R u1 Z389 1),Z6908,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1813,(R u128 Z2903 128),(R (R Z5000 u62 62) u79 79)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z7462 u16 16),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u111 Z2023 111),(R u128 (R u124 Z3301 124) 128),(R (R (R Z5338 u26 26) u29 29) u62 62)⟩,⟨Z1105,(R u14 Z2366 14),Z3780,(R (R Z5579 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6322 u16 16),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1553,(R u53 Z2754 53),Z4608⟩,⟨⟨Z493,(R Z7070 u16 16),Z493,Z493⟩,(R u68 Z1854 68),(R (R u121 Z2945 121) u125 125),(R Z5072 u22 22)⟩,⟨Z899,Z2078,Z3458,(R (R Z5413 u26 26) u62 62)⟩,⟨Z1158,(R (R Z2475 u47 47) u64 64),Z3868,(R Z5691 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5864 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R u121 (R u117 Z2550 117) 121),(R Z4120 u79 79)⟩,⟨⟨Z281,Z6510,Z281,Z281⟩,(R u32 (R u30 Z1617 30) 32),(R u53 Z2820 53),(R (R Z4904 u22 22) u79 79)⟩,⟨⟨(R u68 Z583 68),(R Z7294 u16 16),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1946,(R u128 (R u124 Z3083 124) 128),(R Z5142 u22 22)⟩,⟨(R u4 Z976 4),(R Z2212 u47 47),Z3619,(R Z5495 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6006,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1328,Z2661,(R Z4349 u91 91)⟩,⟨⟨(R u4 Z347 4),(R Z6781 u16 16),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1762 u106 106),(R Z2880 u64 64),(R (R Z4960 u79 79) u91 91)⟩,⟨⟨(R u30 (R u14 Z662 14) 30),(R Z7428 u16 16),(R u30 (R u14 Z662 14) 30),(R u30 (R u14 Z662 14) 30)⟩,Z1977,(R (R Z3232 u47 47) u64 64),(R Z5189 u22 22)⟩,⟨(R u68 Z1015 68),(R Z2290 u106 106),Z3719,(R (R Z5540 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6198,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1394,(R u53 Z2736 53),Z4520⟩,⟨⟨(R u65 Z422 65),(R Z6934 u16 16),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1817,(R u57 Z2917 57),(R (R Z5020 u79 79) u106 106)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z7479 u16 16),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z2033,Z3317,(R Z5356 u26 26)⟩,⟨Z1118,(R (R Z2400 u78 78) u106 106),Z3800,(R Z5653 u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6342 u16 16),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u32 Z1561 32),(R u117 Z2781 117),Z4650⟩,⟨⟨Z517,(R Z7077 u16 16),Z517,Z517⟩,(R u68 Z1862 68),(R u124 (R u121 Z2974 121) 124),(R (R Z5082 u22 22) u26 26)⟩,⟨Z911,(R u57 Z2086 57),Z3489,(R (R Z5424 u29 29) u91 91)⟩,⟨Z1164,(R u111 Z2484 111),Z3882,(R Z5748 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5895 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1232 u96 96),Z2581,(R (R Z4136 u22 22) u29 29)⟩,⟨⟨Z303,Z6622,Z303,Z303⟩,(R u65 Z1689 65),(R u117 Z2834 117),(R (R Z4915 u22 22) u79 79)⟩,⟨⟨(R u68 Z590 68),(R Z7299 u16 16),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1963,(R u128 (R u124 Z3089 124) 128),(R (R Z5156 u22 22) u106 106)⟩,⟨(R u4 Z986 4),(R u111 Z2221 111),Z3641,(R (R Z5504 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6034,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1336 u94 94),Z2667,(R Z4368 u91 91)⟩,⟨⟨(R u68 Z366 68),(R Z6786 u16 16),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1773,(R Z2885 u64 64),(R (R (R Z4969 u29 29) u79 79) u106 106)⟩,⟨⟨(R u30 (R u14 Z672 14) 30),(R Z7435 u16 16),(R u30 (R u14 Z672 14) 30),(R u30 (R u14 Z672 14) 30)⟩,(R u111 Z2005 111),(R Z3237 u47 47),(R Z5231 u29 29)⟩,⟨(R u117 Z1058 117),(R u111 (R u109 Z2332 109) 111),Z3725,(R Z5554 u29 29)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6246,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1485,(R u117 Z2741 117),(R Z4548 u62 62)⟩,⟨⟨(R u65 Z430 65),(R Z6940 u16 16),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u4 Z1833 4),(R u121 Z2933 121),(R (R Z5049 u62 62) u79 79)⟩,⟨⟨(R u65 Z845 65),Z7586,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2053,Z3352,(R (R Z5375 u26 26) u106 106)⟩,⟨Z1125,(R u111 Z2432 111),Z3829,(R Z5667 u106 106)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6414,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1572,(R u117 Z2785 117),(R Z4668 u62 62)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z7189 u16 16),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u117 Z1900 117),(R u121 Z2981 121),(R (R Z5090 u22 22) u91 91)⟩,⟨Z924,(R u121 Z2125 121),Z3498,(R (R Z5444 u91 91) u106 106)⟩,⟨Z1177,(R u128 (R u111 Z2488 111) 128),Z3886,(R Z5773 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5966,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1268 121),Z2610,Z4228⟩,⟨⟨(R Z329 u79 79),Z6666,(R Z329 u79 79),(R Z329 u79 79)⟩,Z1712,(R u117 Z2844 117),(R Z4930 u79 79)⟩,⟨⟨(R u109 Z644 109),(R Z7303 u16 16),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1969,(R u128 (R u124 Z3096 124) 128),(R Z5172 u22 22)⟩,⟨(R u68 Z999 68),Z2239,Z3651,(R (R Z5522 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6078,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1340 u94 94),(R u124 Z2697 124),Z4472⟩,⟨⟨(R u68 Z373 68),(R Z6791 u16 16),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1788,(R u128 Z2896 128),(R (R Z4975 u29 29) u79 79)⟩,⟨⟨Z719,(R Z7442 u16 16),Z719,Z719⟩,(R u111 Z2012 111),(R u128 (R u124 Z3291 124) 128),(R Z5276 u106 106)⟩,⟨(R u117 Z1065 117),Z2348,Z3761,(R Z5568 u29 29)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6302 u16 16),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R Z1496 u94 94) u125 125),(R u117 Z2747 117),(R (R Z4581 u62 62) u106 106)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z7012,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u4 Z1838 4),(R u121 Z2938 121),(R (R Z5058 u22 22) u91 91)⟩,⟨⟨(R Z887 u22 22),Z7804,(R Z887 u22 22),(R Z887 u22 22)⟩,Z2066,Z3375,(R Z5403 u26 26)⟩,⟨Z1129,(R u111 Z2444 111),Z3839,Z5674⟩⟩,⟨⟨⟨(R Z251 u22 22),Z6458,(R Z251 u22 22),(R Z251 u22 22)⟩,(R (R Z1601 u91 91) u96 96),(R u117 Z2789 117),(R Z4701 u62 62)⟩,⟨⟨(R u4 Z555 4),(R Z7194 u16 16),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u117 (R u109 Z1911 109) 117),(R u57 Z3013 57),(R (R Z5101 u22 22) u91 91)⟩,⟨Z940,Z2149,Z3540,(R Z5460 u91 91)⟩,⟨Z1181,(R u128 Z2496 128),(R (R Z4060 u26 26) u79 79),(R Z5785 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15338 ok15338)
