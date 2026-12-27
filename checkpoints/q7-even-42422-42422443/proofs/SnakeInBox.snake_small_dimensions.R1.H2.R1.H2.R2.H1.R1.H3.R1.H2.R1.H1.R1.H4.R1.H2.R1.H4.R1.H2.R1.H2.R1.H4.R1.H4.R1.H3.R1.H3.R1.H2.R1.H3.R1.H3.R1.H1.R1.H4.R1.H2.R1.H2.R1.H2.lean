import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s20759 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1035953265466703926) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 6789077437138304417806) (lf 3825606697) (lf 3825606697)) (node (lf 1744981) (lf 972868784883204134) (lf 1744981) (lf 1744981)) (lf 3227961)) (node (node (lf 7379454317793767374980) (lf 1035953273251348580) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 8559964871516177481748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1859779) (lf 139649520558124)) (node (node (lf 10182981044251920580612) (lf 1022418280818081818) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511025036863824265240) (lf 7674584207470803320854) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1859787) (lf 139653412601863)) (node (node (lf 270359) (lf 124809335308356) (lf 270359) (lf 270359)) (node (lf 1468213065706651654) (lf 7674593220167616217120) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 17114783959) (lf 102266258800686))) (node (node (node (lf 1597575) (lf 963886880972767290) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 6493974567954688507918) (lf 3959808043) (lf 3959808043)) (node (lf 134704738771141) (lf 7674701315354766327856) (lf 134704738771141) (lf 134704738771141)) (lf 3424597)) (node (node (lf 3020038157) (lf 124803965485068) (lf 3020038157) (lf 3020038157)) (node (lf 132503030849709) (lf 7674584206371291693076) (lf 132503030849709) (lf 132503030849709)) (lf 1892455) (lf 139650057429044)) (node (node (lf 1253401) (lf 1022435873407041568) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 7674674279463350894614) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 17114718383) (lf 963869287846936620)) (node (node (lf 1319065) (lf 6789041407241773760524) (lf 1319065) (lf 1319065)) (node (lf 7047028805) (lf 936836688792485920) (lf 7047028805) (lf 7047028805)) (lf 17114783935) (lf 8486529190285791756334))) (node (node (node (lf 1105927) (lf 16107880560) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 8560036925811680657422) (lf 97318390292645) (lf 97318390292645)) (node (lf 1108004270019068054) (lf 8560226100085774745656) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3457393)) (node (node (lf 3288473615) (lf 124804099702798) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 855765297222090772) (lf 12148170899) (lf 12148170899)) (lf 66528037642341) (lf 14228168788)) (node (node (lf 12416458905) (lf 1022424878693253158) (lf 12416458905) (lf 12416458905)) (node (lf 12819308721) (lf 8560262110191096102934) (lf 12819308721) (lf 12819308721)) (lf 2023669) (lf 1144016571476688940)) (node (node (lf 95119098552483) (lf 5903651734897633214476) (lf 95119098552483) (lf 95119098552483)) (node (lf 14698504331) (lf 7969930276531855818784) (lf 14698504331) (lf 14698504331)) (lf 3195149) (lf 1144016572013559860))) (node (node (node (lf 598057) (lf 8855464092651374805076) (lf 598057) (lf 598057)) (node (lf 34637904994319) (lf 7674701296663068655630) (lf 34637904994319) (lf 34637904994319)) (node (lf 1126020867820175514) (lf 990910678028714046) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3473789)) (node (node (lf 14027202705) (lf 1022425976996937748) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319124) (lf 7231817313704694988822) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1049465172316979368) (lf 14362402936)) (node (node (lf 10805747853) (lf 1022431476971077688) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 855768595756974106) (lf 13624729795) (lf 13624729795)) (lf 8121131109) (lf 1144040760732860460)) (node (node (lf 88859811120682653817520134) (lf 7674674273965792755724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107839632) (lf 936838887815741476) (lf 16107839632) (lf 16107839632)) (lf 3227941) (lf 1026919679140855860)))) (node (node (node (node (lf 155659) (lf 126451891093558) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 7674521152677973508110) (lf 11879653543) (lf 11879653543)) (node (lf 48933972254741) (lf 990896382766727206) (lf 48933972254741) (lf 48933972254741)) (lf 3391803)) (node (node (lf 1812062219) (lf 1144040764490956900) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959233624260750) (lf 6051252713483388846100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 13134604255219359170628) (lf 11678048302)) (node (node (lf 12147925139) (lf 1022431474957811738) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 7305658333195195957270) (lf 12416622745) (lf 12416622745)) (lf 16175177957) (lf 17046634501)) (node (node (lf 1812127759) (lf 124809335324742) (lf 1812127759) (lf 1812127759)) (node (lf 127008023060679) (lf 792721499374354464) (lf 127008023060679) (lf 127008023060679)) (lf 13872496543863466164312) (lf 14362722350))) (node (node (node (lf 1335443) (lf 8855464078357723643962) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 7231844330904412749838) (lf 11611234443) (lf 11611234443)) (node (lf 121510330671253) (lf 7969930285327948841008) (lf 121510330671253) (lf 121510330671253)) (lf 3391845)) (node (node (lf 11611021453) (lf 1022431474018287628) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 7674593213570546450452) (lf 11879686313) (lf 11879686313)) (lf 9076870068535266394310) (lf 125353251864630)) (node (node (lf 5972893719) (lf 1022413883442593828) (lf 5972893719) (lf 5972893719)) (node (lf 4094074925) (lf 1044917583901851670) (lf 4094074925) (lf 4094074925)) (lf 1657386792662138928) (lf 8855247897879028072492)) (node (node (lf 87650737709102135901454371) (lf 6051198665889813790732) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490512069) (lf 7231979448788838760480) (lf 13490512069) (lf 13490512069)) (lf 2081008) (lf 1144040760867078190))) (node (node (node (lf 581639) (lf 2080986) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 990888684574605326) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 1044939574134423612) (lf 1777753) (lf 1777753)) (lf 3473779)) (node (node (lf 5435957261) (lf 936826794463068174) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 7674701299961603538964) (lf 1482805) (lf 1482805)) (lf 66528037642313) (lf 15436144742)) (node (node (lf 12550627475) (lf 124809335062566) (lf 12550627475) (lf 12550627475)) (node (lf 1564849) (lf 7010483408616565243930) (lf 1564849) (lf 1564849)) (lf 2023651) (lf 963886880033243180)) (node (node (lf 99517413531813) (lf 6493974566855176880140) (lf 99517413531813) (lf 99517413531813)) (node (lf 182524299526212) (lf 8560262115688654241824) (lf 182524299526212) (lf 182524299526212)) (lf 3244303) (lf 131953475846196))) (node (node (node (lf 1384583) (lf 1035944470581657684) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 7674728318260832927758) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832845012) (lf 8560226106682844512324) (lf 14832845012) (lf 14832845012)) (lf 783720902088310828)) (node (node (lf 1812111379) (lf 1022401787874983958) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 6125039690877872898070) (lf 34638441930791) (lf 34638441930791)) (lf 909355) (lf 1035953267547095140)) (node (node (lf 87971266199692) (lf 124807723647036) (lf 87971266199692) (lf 87971266199692)) (node (lf 55531042054213) (lf 7674737332057157451802) (lf 55531042054213) (lf 55531042054213)) (lf 958549) (lf 98967723868206)) (node (node (lf 8486285992611741450374) (lf 7969930265536739541004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704933443) (lf 990906278237306916) (lf 5704933443) (lf 5704933443)) (lf 3309863) (lf 1144040761269731380)))) (node (node (node (node (lf 548883) (lf 116560715481146) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 5903651735997144842254) (lf 12416524453) (lf 12416524453)) (node (lf 12544308436063486509076) (lf 7969930279830390702118) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3350935)) (node (node (lf 13624254603) (lf 1022398488668962828) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 720657308266528788) (lf 62125695688721) (lf 62125695688721)) (lf 130307766132901) (lf 139649654759470)) (node (node (lf 14295670933) (lf 1022408385615937568) (lf 14295670933) (lf 14295670933)) (node (lf 11584834534455804051498) (lf 6789194535126662774806) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1957999) (lf 981880387821486124)) (node (node (lf 221199) (lf 124809335406672) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 990888685782564896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2089211) (lf 131953073193006))) (node (node (node (lf 106501) (lf 139650459959354) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 8560009904213916385294) (lf 12550758563) (lf 12550758563)) (node (lf 9002984002601856041108) (lf 855785088431390776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3408231)) (node (node (lf 96216999387275) (lf 1022398488803180558) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686353) (lf 7969786154746709934100) (lf 16174686353) (lf 16174686353)) (lf 1908841) (lf 17046757430)) (node (node (lf 3825475609) (lf 1022431475628900388) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 8560145016600784257046) (lf 4228341815) (lf 4228341815)) (lf 16175145169) (lf 11543167020)) (node (node (lf 11476983971) (lf 8559955859918876213260) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 7305793446681575456800) (lf 14027399365) (lf 14027399365)) (lf 3514795) (lf 12080037940))) (node (node (node (lf 1630343) (lf 17047519332) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 7674674275065304383502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441764505) (lf 1044949469739221052) (lf 119311441764505) (lf 119311441764505)) (lf 3424633)) (node (node (lf 9731956877) (lf 1044959917650018318) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 7969930269934786052116) (lf 33538661720085) (lf 33538661720085)) (lf 132506789404901) (lf 1106040)) (node (node (lf 14698373275) (lf 1022424879364341808) (lf 14698373275) (lf 14698373275)) (node (lf 1515681) (lf 8560009910810986151962) (lf 1515681) (lf 1515681)) (lf 2056403) (lf 1080981569856733228)) (node (node (lf 8412490009117514285188) (lf 7674566187574735667212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7583965257) (lf 6789194542823244169252) (lf 7583965257) (lf 7583965257)) (lf 3277077) (lf 954862085102796852))) (node (node (node (lf 1384581) (lf 125358957052004) (lf 1384581) (lf 1384581)) (node (lf 131403519221927) (lf 990906276760911886) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973352481) (lf 8560226107782356140102) (lf 5973352481) (lf 5973352481)) (lf 11543814188)) (node (node (lf 10403111059) (lf 1022424877619511318) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 7010483406417541988374) (lf 34638307581975) (lf 34638307581975)) (lf 1958125) (lf 139653278367749)) (node (node (lf 120956615032972) (lf 15235514428) (lf 120956615032972) (lf 120956615032972)) (node (lf 125907571876035) (lf 6493992592248802672672) (lf 125907571876035) (lf 125907571876035)) (lf 16443547829) (lf 8486313017503677579310)) (node (node (lf 1384489) (lf 6493920524759159963662) (lf 1384489) (lf 1384489)) (node (lf 14295916739) (lf 792724797909237798) (lf 14295916739) (lf 14295916739)) (lf 3244337) (lf 139650459451446)))) (node (node (node (node (lf 1335429) (lf 126456320278586) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 7674539167076483022862) (lf 15637881001) (lf 15637881001)) (node (lf 121510330785989) (lf 7969822198936891752496) (lf 121510330785989) (lf 121510330785989)) (lf 3162439)) (node (node (lf 11476885643) (lf 1022407284762116108) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 7674566191972782178324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9003074085041039229092) (lf 98964972961844)) (node (node (lf 83573018345606) (lf 1022421579755667488) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998078634) (lf 990888685111476246) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16175194343) (lf 1144009974406823980)) (node (node (lf 516119) (lf 127558584336488) (lf 516119) (lf 516119)) (node (lf 5973286983) (lf 7674674284960909033504) (lf 5973286983) (lf 5973286983)) (lf 25502318652) (lf 1026938374462406702))) (node (node (node (lf 1155205) (lf 131955623329876) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 7305658328797149446158) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 7674701319752812838968) (lf 119311441649815) (lf 119311441649815)) (lf 3285391)) (node (node (lf 95667109314694) (lf 1022407284896333838) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959857203) (lf 7674674278363839266836) (lf 3959857203) (lf 3959857203)) (lf 66528037642343) (lf 1026922978548154426)) (node (node (lf 10805780631) (lf 1022413883576811558) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 8560181045397803286550) (lf 17114325179) (lf 17114325179)) (lf 8892402629997261095088) (lf 963872586381869100)) (node (node (lf 55528894341157) (lf 6493929530858903093260) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 7674737335355692335136) (lf 15638077641) (lf 15638077641)) (lf 3227913) (lf 7822257255745224917044))) (node (node (node (lf 204817) (lf 1026938377012543572) (lf 204817) (lf 204817)) (node (lf 1062946280693858444) (lf 120955809005582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311240331416) (lf 7674737351848366751806) (lf 119311240331416) (lf 119311240331416)) (lf 3375485)) (node (node (lf 10805715085) (lf 1022413882368851988) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 5903651740395191353366) (lf 101716973625493) (lf 101716973625493)) (lf 132506789388457) (lf 116556286296071)) (node (node (lf 14832378011) (lf 124809335144496) (lf 14832378011) (lf 14832378011)) (node (lf 4765294659) (lf 7674638252865355120666) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 1026915281094344748)) (node (node (lf 1368103) (lf 7674584201973245181964) (lf 1368103) (lf 1368103)) (node (lf 7583965257) (lf 7674674287159932289060) (lf 7583965257) (lf 7583965257)) (lf 3326231) (lf 139652339499060))) (node (node (node (lf 1646737) (lf 17047437526) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 6493929535256949604372) (lf 105015105872015) (lf 105015105872015)) (node (lf 811075) (lf 1044956073788506192) (lf 811075) (lf 811075)) (lf 1035922481355735084)) (node (node (lf 14161240211) (lf 124809334931478) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 990879889018322966) (lf 31339772813353) (lf 31339772813353)) (lf 1941675) (lf 1080990363332509798)) (node (node (lf 4228128795) (lf 1044959920871243838) (lf 4228128795) (lf 4228128795)) (node (lf 1026930679425286276) (lf 8560027928508030550048) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8121147495) (lf 11677384750)) (node (node (lf 7046766631) (lf 5682272792713718054926) (lf 7046766631) (lf 7046766631)) (node (lf 14430134419) (lf 7674674288259443916838) (lf 14430134419) (lf 14430134419)) (lf 3408183) (lf 2080822))))) (node (node (node (node (node (lf 155655) (lf 1080989262411497526) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 675618013457858574) (lf 7046832169) (lf 7046832169)) (node (lf 48933972369477) (lf 120957419618342) (lf 48933972369477) (lf 48933972369477)) (lf 3277113)) (node (node (lf 1138699) (lf 125358956281956) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 6493947549655459119124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1859747) (lf 95666437537838)) (node (node (lf 83418980840614172431630340) (lf 124804905009178) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 6494001593950499291158) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1859755) (lf 139653412872294)) (node (node (lf 4228128783) (lf 1044959921273897028) (lf 4228128783) (lf 4228128783)) (node (lf 12027736542807803314182) (lf 7969741125347505913888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577781975) (lf 837765196256067630))) (node (node (node (lf 1204363) (lf 8855392020763685584954) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 6789122473134578204686) (lf 11745468587) (lf 11745468587)) (node (lf 119311307415701) (lf 990896383437815856) (lf 119311307415701) (lf 119311307415701)) (lf 3211609)) (node (node (lf 9887652990688889487364) (lf 1022421578413490188) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702697) (lf 990882087907393556) (lf 11879702697) (lf 11879702697)) (lf 57731273252903) (lf 102263507337270)) (node (node (lf 1677910037) (lf 124809335013408) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 8560117995003019984918) (lf 33539064504365) (lf 33539064504365)) (lf 1974385) (lf 981883686356418604)) (node (node (lf 1319057) (lf 7674485122781442850828) (lf 1319057) (lf 1319057)) (node (lf 5973352521) (lf 972865486348320800) (lf 5973352521) (lf 5973352521)) (lf 17114718399) (lf 8855464071760653877294))) (node (node (node (lf 122887) (lf 2080982) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 792711603769704462) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076770979996205891734) (lf 8560262128882793775160) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 5435957263) (lf 1022421578547707918) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 936830091722719252) (lf 12550824099) (lf 12550824099)) (lf 62129454227529) (lf 1753223)) (node (node (lf 14563942553) (lf 1022425978204897318) (lf 14563942553) (lf 14563942553)) (node (lf 12819308705) (lf 1044956069896192022) (lf 12819308705) (lf 12819308705)) (lf 2007267) (lf 125355869110316)) (node (node (lf 99517413499043) (lf 6493947545257412608012) (lf 99517413499043) (lf 99517413499043)) (node (lf 119860392116362) (lf 990906277968871456) (lf 119860392116362) (lf 119860392116362)) (lf 3244301) (lf 116560312827956))) (node (node (node (lf 79791760605869320014184452) (lf 1026937271326900308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 7969849201842958352398) (lf 34637770711055) (lf 34637770711055)) (node (lf 9224362949183415074970) (lf 8560262132181328658494) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506557)) (node (node (lf 7674638256168252850316) (lf 1022431474555158548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 7674539171474529533974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1080992019110232232) (lf 17047404549)) (node (node (lf 14832378005) (lf 124809335210040) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 936833390257602586) (lf 14161600707) (lf 14161600707)) (lf 8121131093) (lf 139649520435244)) (node (node (lf 88859811120685952419553286) (lf 8560117989505461846028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131955422724240) (lf 120957285400612) (lf 131955422724240) (lf 131955422724240)) (lf 3260709) (lf 1144039661758087220)))) (node (node (node (node (lf 286731) (lf 139653412601910) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 7969669057857863204878) (lf 12416524455) (lf 12416524455)) (node (lf 12544308436063486623812) (lf 8560145025396877279270) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3522875)) (node (node (lf 9597722763) (lf 139653278531684) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 6125039689778361270292) (lf 1450033) (lf 1450033)) (lf 13134604255219359170596) (lf 1026916381478387758)) (node (node (lf 14295408787) (lf 124809334964250) (lf 14295408787) (lf 14295408787)) (node (lf 101716906541208) (lf 7674593214670058078230) (lf 101716906541208) (lf 101716906541208)) (lf 16175177901) (lf 17046634503)) (node (node (lf 4228079639) (lf 1044959921408114758) (lf 4228079639) (lf 4228079639)) (node (lf 127008023044291) (lf 7010555469509138186272) (lf 127008023044291) (lf 127008023044291)) (lf 13872496543863466164280) (lf 14631157806))) (node (node (node (lf 1597587) (lf 1026922977675739194) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 7674566188674247294990) (lf 11745452195) (lf 11745452195)) (node (lf 9003002018649834406084) (lf 990906279042613296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424613)) (node (node (lf 774698310208405636) (lf 1022435872064864268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 8560036929110215540756) (lf 11879686289) (lf 11879686289)) (lf 9076870068535266394278) (lf 131950321729590)) (node (node (lf 2214797333) (lf 1022418281489170468) (lf 2214797333) (lf 2214797333)) (node (lf 1423171021246464044) (lf 7231979443291280621590) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1657386792661942320) (lf 810742498980167724)) (node (node (lf 11208532131) (lf 6493920523659648335884) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 7674701306558673305632) (lf 14027399367) (lf 14027399367)) (lf 3162371) (lf 1144046258425298990))) (node (node (node (lf 1171591) (lf 126459138850916) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 8560081961807954444302) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120901717) (lf 936857579513495612) (lf 8120901717) (lf 8120901717)) (lf 3252619)) (node (node (lf 3288604689) (lf 1022431474152505358) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 8560145015501272629268) (lf 33538930286629) (lf 33538930286629)) (lf 66528037642281) (lf 16107217008)) (node (node (lf 14698111123) (lf 1044959919260631078) (lf 14698111123) (lf 14698111123)) (node (lf 1564833) (lf 7231844337501482516506) (lf 1564833) (lf 1564833)) (lf 2023635) (lf 1144030865128063020)) (node (node (lf 125906229469349) (lf 6789122472035066576908) (lf 125906229469349) (lf 125906229469349)) (node (lf 182524299526156) (lf 1044956070567280672) (lf 182524299526156) (lf 182524299526156)) (lf 3178773) (lf 12080578612))) (node (node (node (lf 1646727) (lf 1144040763417215060) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 8560172033800502018062) (lf 97318524510351) (lf 97318524510351)) (node (lf 729169) (lf 8560262135479863541828) (lf 729169) (lf 729169)) (lf 810742494416699399)) (node (node (lf 5570207763) (lf 1022405086409916438) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930775) (lf 6493974572352735019030) (lf 34638441930775) (lf 34638441930775)) (lf 811051) (lf 1035953267681312868)) (node (node (lf 990879889287708812) (lf 124807857881148) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 6778691653) (lf 7969930273233320935450) (lf 6778691653) (lf 6778691653)) (lf 958517) (lf 963869287981154350)) (node (node (lf 1035920284480454790) (lf 8560226075896518934540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5704933395) (lf 8560226089090658467876) (lf 5704933395) (lf 5704933395)) (lf 3457325) (lf 1080962874669400116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362820666) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 6493947546356924235790) (lf 15637749925) (lf 15637749925)) (node (lf 121510599237843) (lf 8560226090190170095654) (lf 121510599237843) (lf 121510599237843)) (lf 3547567)) (node (node (lf 10403045515) (lf 1022399588180606988) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672361) (lf 7010483405318030360596) (lf 62125695672361) (lf 62125695672361)) (lf 128108474179749) (lf 139649654775854)) (node (node (lf 7822230218758660702340) (lf 1022413883174158368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11584834534455804051482) (lf 7010555464011580047382) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 7584211047) (lf 8486285994806401679404)) (node (node (lf 516123) (lf 1044959922079203408) (lf 516123) (lf 516123)) (node (lf 1646665) (lf 8560081971703559094304) (lf 1646665) (lf 1646665)) (lf 2056411) (lf 17047076910))) (node (node (node (lf 172037) (lf 14363033684) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 7674584203072756809742) (lf 12550758539) (lf 12550758539)) (node (lf 9003002017000365523092) (lf 936849882932019256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457383)) (node (node (lf 783705509597364358) (lf 1022399588314824718) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 990888684977258516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62129454243941) (lf 12483338298)) (node (node (lf 5972959257) (lf 1022435873675477028) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 7674728322658879438870) (lf 4228341807) (lf 4228341807)) (lf 16175145137) (lf 139649519894572)) (node (node (lf 12013854883) (lf 5682272791614206427148) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 7674728328156437577760) (lf 14564270277) (lf 14564270277)) (lf 3383707) (lf 98964100005940))) (node (node (node (lf 57349) (lf 131956831289446) (lf 57349) (lf 57349)) (node (lf 8707655931444491223180) (lf 8560117990604973473806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311374647496) (lf 120960775290940) (lf 119311374647496) (lf 119311374647496)) (lf 3449251)) (node (node (lf 10805715087) (lf 1022405086275698708) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 8560226080294565445652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 128108608659657) (lf 2080901)) (node (node (lf 981886983751221386) (lf 936845486160740400) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1450145) (lf 6494001596149522546714) (lf 1450145) (lf 1450145)) (lf 2056371) (lf 117659287879724)) (node (node (lf 8412526037914533249156) (lf 990879888347234316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 925777) (lf 8560081973902582349860) (lf 925777) (lf 925777)) (lf 3293461) (lf 119861130199092))) (node (node (node (lf 1646725) (lf 126458468679782) (lf 1646725) (lf 1646725)) (node (lf 105015240155279) (lf 8560226076996030562318) (lf 105015240155279) (lf 105015240155279)) (node (lf 193519952724000) (lf 8560262136579375169606) (lf 193519952724000) (lf 193519952724000)) (lf 954857687928700972)) (node (node (lf 12013723795) (lf 1022425977131155478) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 7231844335302459260950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1941731) (lf 139653278638180)) (node (node (lf 120957017686156) (lf 127558583386172) (lf 120957017686156) (lf 120957017686156)) (node (lf 125908377182403) (lf 6789140497428692369440) (lf 125908377182403) (lf 125908377182403)) (lf 16443416757) (lf 810743598491795502)) (node (node (lf 2751782949) (lf 7010429358823966933006) (lf 2751782949) (lf 2751782949)) (node (lf 14295916691) (lf 990888686185218086) (lf 14295916691) (lf 14295916691)) (lf 3260721) (lf 1785910)))) (node (node (node (node (lf 1597573) (lf 131953878499386) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 990876589946519566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510599237829) (lf 8560118009296671146032) (lf 121510599237829) (lf 121510599237829)) (lf 3293511)) (node (node (lf 13624369291) (lf 1022408384273760268) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 7969714097152671875092) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 8707908163813707907236) (lf 139650056749061)) (node (node (lf 963853893275631750) (lf 1022424878290599968) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078618) (lf 8560081966206000955414) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16175194287) (lf 810742494550982700)) (node (node (lf 516111) (lf 5534662810227242549260) (lf 516111) (lf 516111)) (node (lf 7047028807) (lf 7969822190140798730272) (lf 7047028807) (lf 7047028807)) (lf 25502318652) (lf 1026940573485662254))) (node (node (node (lf 1220741) (lf 14228062292) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 7674593210272011567118) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415255) (lf 8560145035292481929272) (lf 135804250415255) (lf 135804250415255)) (lf 3375473)) (node (node (lf 1187857) (lf 1022408384407977998) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 7969822183543728963604) (lf 3959873587) (lf 3959873587)) (lf 62129454243913) (lf 1080966174076698682)) (node (node (lf 12416393367) (lf 1022418281623388198) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 7969930271034297679894) (lf 17114325167) (lf 17114325167)) (lf 974931) (lf 981886984891351084)) (node (node (lf 88253503491431971867082756) (lf 7010438364923710062604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 7969885240535582031904) (lf 15638143177) (lf 15638143177)) (lf 3260681) (lf 963872586918740020))) (node (node (node (lf 335889) (lf 1035945576267300948) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 1044913185855340558) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 7969930293024530235454) (lf 121510733373595) (lf 121510733373595)) (lf 3391869)) (node (node (lf 11879456909) (lf 1022418280415428628) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 6493947550754970746902) (lf 134702591025317) (lf 134702591025317)) (lf 1080992019110461640) (lf 14631485573)) (node (node (lf 10403094669) (lf 1044959919931719728) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 7969786158045244817434) (lf 13356277955) (lf 13356277955)) (lf 9224480056518695862450) (lf 1144039661221216300)) (node (node (lf 56628540203047) (lf 8560036924712169029644) (lf 56628540203047) (lf 56628540203047)) (node (lf 16107839688) (lf 990893084097576996) (lf 16107839688) (lf 16107839688)) (lf 3424547) (lf 1035947773143072820))) (node (node (node (lf 1384601) (lf 1035953272982913124) (lf 1384601) (lf 1384601)) (node (lf 131403384938639) (lf 6789077440436839301140) (lf 131403384938639) (lf 131403384938639)) (lf 811043) (lf 1080958476085460999)) (node (node (lf 7748434236364146507923) (lf 1044959918186889238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 8560009908611962896406) (lf 66524279136309) (lf 66524279136309)) (lf 1958115) (lf 126452763656294)) (node (node (lf 270363) (lf 1022425980218163268) (lf 270363) (lf 270363)) (node (lf 8412670170696942895236) (lf 6494001599448057430048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121147447) (lf 117659421556782)) (node (node (lf 3288670245) (lf 5903633721598635327502) (lf 3288670245) (lf 3288670245)) (node (lf 14698569923) (lf 8560118003799113007142) (lf 14698569923) (lf 14698569923)) (lf 3424567) (lf 139652204494902))))) (node (node (node (node (node (lf 286727) (lf 125352379449398) (lf 286727) (lf 286727)) (node (lf 7046897705) (lf 7010438366023221690382) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369429) (lf 1044926379994873894) (lf 48933972369429) (lf 48933972369429)) (lf 3309881)) (node (node (lf 1006739467) (lf 8855473108646722584676) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 7674539170375017906196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1876069) (lf 837765197128482862)) (node (node (lf 10182981059645083369476) (lf 1022424877887946778) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308765289616048152) (lf 747680005542428694) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1663147) (lf 139654083944560)) (node (node (lf 270351) (lf 1022431477910601798) (lf 270351) (lf 270351)) (node (lf 118210990497987) (lf 8560036935707285307424) (lf 118210990497987) (lf 118210990497987)) (lf 66528306077753) (lf 1144016571610906670))) (node (node (node (lf 1335435) (lf 1144030866067587130) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 720654009731645454) (lf 11611234467) (lf 11611234467)) (node (lf 134704738771093) (lf 7674728336952530599984) (lf 134704738771093) (lf 134704738771093)) (lf 3318163)) (node (node (lf 9731940491) (lf 1022424876948422668) (lf 9731940491) (lf 9731940491)) (node (lf 11879702673) (lf 747678906030800916) (lf 11879702673) (lf 11879702673)) (lf 108203214782563847118798886) (lf 1089590)) (node (node (lf 2214797335) (lf 1044959918857977888) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 855766396733718550) (lf 4094124085) (lf 4094124085)) (lf 62129454063665) (lf 8412526040109193527340)) (node (node (lf 1335331) (lf 8559928838321111941132) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 120957016965152) (lf 7047094345) (lf 7047094345)) (lf 1148555360443678910) (lf 1144039661355434030))) (node (node (node (lf 188423) (lf 16107913328) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 7674638246268285353998) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004270018969750) (lf 936853181466918972) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3359091)) (node (node (lf 2214731789) (lf 1022424877082640398) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 120956211658772) (lf 12550824083) (lf 12550824083)) (lf 62129454227497) (lf 1785991)) (node (node (lf 14564139161) (lf 1022431475763118118) (lf 14564139161) (lf 14564139161)) (node (lf 1564857) (lf 6493974574551758274586) (lf 1564857) (lf 1564857)) (lf 2007251) (lf 11543707692)) (node (node (lf 125905692565667) (lf 7010456379322219577356) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730061) (lf 8560226086891635212320) (lf 5033730061) (lf 5033730061)) (lf 3260685) (lf 14362771508))) (node (node (node (lf 1187975) (lf 1144039663905570900) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 990896381156114446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1126020317460381850) (lf 1044956072580546622) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3539325)) (node (node (lf 1204243) (lf 124809334915092) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 990876590483390486) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1080992018976014504) (lf 17047404551)) (node (node (lf 14832377997) (lf 1044959920468590648) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 7231979445490303877146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121131061) (lf 810743594062610478)) (node (node (lf 127005338427555) (lf 936825693676208140) (lf 127005338427555) (lf 127005338427555)) (node (lf 131955422724240) (lf 7674701308757696561188) (lf 131955422724240) (lf 131955422724240)) (lf 3309861) (lf 8855473082258443518004)))) (node (node (node (node (lf 548875) (lf 139654083772470) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 990874390923231246) (lf 15637749927) (lf 15637749927)) (node (lf 12544308436063486623764) (lf 7674728331454972461094) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3244349)) (node (node (lf 10403029131) (lf 139653412749414) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 6493974571253223391252) (lf 62125695688749) (lf 62125695688749)) (lf 13134604253569890156580) (lf 1035923580733145134)) (node (node (lf 117110136283283) (lf 1044959918455324698) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 7969741119849947774998) (lf 1531963) (lf 1531963)) (lf 15906676909) (lf 783720896786710572)) (node (node (lf 221207) (lf 972891875365814352) (lf 221207) (lf 221207)) (node (lf 963880284776317062) (lf 7674638256163890004000) (lf 963880284776317062) (lf 963880284776317062)) (lf 13872496543863466033208) (lf 125356003328046))) (node (node (node (lf 1597603) (lf 1144039662160740410) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 7969714093854136991758) (lf 12550791339) (lf 12550791339)) (node (lf 8117540287063797563540) (lf 8560226095687728234544) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3457381)) (node (node (lf 1171471) (lf 124809334849548) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 6789194534027151147028) (lf 16174686381) (lf 16174686381)) (lf 9076843046387410583718) (lf 8926462006)) (node (node (lf 3825410069) (lf 124805576097828) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 7674701301061115166742) (lf 1564735) (lf 1564735)) (lf 16175194289) (lf 1144013272941756460)) (node (node (lf 11476967587) (lf 7231790286609372577804) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 990896382364074016) (lf 14564270279) (lf 14564270279)) (lf 3227907) (lf 139649654652974))) (node (node (node (lf 1237127) (lf 131956697071716) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 7010591488410552565774) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900403601361141784) (lf 972891874627551292) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3375481)) (node (node (lf 5436088337) (lf 1022435872199081998) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 7674728321559367811092) (lf 33538930286613) (lf 33538930286613)) (lf 108807456308923179341512744) (lf 16107233392)) (node (node (lf 12550627467) (lf 124806381404208) (lf 12550627467) (lf 12550627467)) (node (lf 12416589985) (lf 7674566195271317061658) (lf 12416589985) (lf 12416589985)) (lf 2023603) (lf 119861130133548)) (node (node (lf 125906229502117) (lf 7010483400919983849484) (lf 125906229502117) (lf 125906229502117)) (node (lf 182524299477004) (lf 747687702123823140) (lf 182524299477004) (lf 182524299477004)) (lf 3195157) (lf 17047126068))) (node (node (node (lf 1187973) (lf 1080980466855444564) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 7969885230639977381902) (lf 105015240155303) (lf 105015240155303)) (node (lf 729121) (lf 7969930297422576746566) (lf 729121) (lf 729121)) (lf 94566925910060)) (node (node (lf 10134659219) (lf 1022408384944848918) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 6789122477532624715798) (lf 31339772698647) (lf 31339772698647)) (lf 614443) (lf 1080989263820882020)) (node (node (lf 120957017735316) (lf 124808529051708) (lf 120957017735316) (lf 120957017735316)) (node (lf 97926681115941660810297348) (lf 8560226083593100328986) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852564565) (lf 981883686490636334)) (node (node (lf 1035923583082487942) (lf 5534689832924518449166) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14430150867) (lf 1044956070835716132) (lf 14430150867) (lf 14430150867)) (lf 3457327) (lf 12482723894)))) (node (node (node (node (lf 1138821) (lf 14631256122) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 6789095451536813932558) (lf 12416589993) (lf 12416589993)) (node (lf 119311307530437) (lf 1044956070969933862) (lf 119311307530437) (lf 119311307530437)) (lf 3260741)) (node (node (lf 11476787339) (lf 1022401787203895308) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 7231844334202947633172) (lf 62125695672337) (lf 62125695672337)) (lf 130307497435301) (lf 98965106638900)) (node (node (lf 1237015) (lf 1022418281220735008) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 7674638250666331865110) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7584210991) (lf 8855220876281263800364)) (node (node (lf 4228046863) (lf 124809335472216) (lf 4228046863) (lf 4228046863)) (node (lf 4899528773) (lf 828750296393383968) (lf 4899528773) (lf 4899528773)) (lf 2056379) (lf 8855392014166615818286))) (node (node (node (lf 303109) (lf 14631469140) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 8560027918612425900046) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 120958627577912) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309929)) (node (node (lf 79174434898054) (lf 1022401787338113038) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 8560081965106489327636) (lf 1466419) (lf 1466419)) (lf 66527500755045) (lf 12483354682)) (node (node (lf 5973155865) (lf 124809335046180) (lf 5973155865) (lf 5973155865)) (node (lf 4228309039) (lf 990899680227917846) (lf 4228309039) (lf 4228309039)) (lf 132506789224625) (lf 102266124582956)) (node (node (lf 8338730055520019054755) (lf 5903633720499123699724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 990899680899006496) (lf 15638012101) (lf 15638012101)) (lf 3178761) (lf 139650056765492))) (node (node (node (lf 139271) (lf 16107110512) (lf 139271) (lf 139271)) (node (lf 1062946280693907596) (lf 855761998687207438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311374647448) (lf 1044953867785797692) (lf 119311374647448) (lf 119311374647448)) (lf 3187075)) (node (node (lf 11879456911) (lf 1022407285298987028) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 8560262109091584475156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 132506789404873) (lf 2080903)) (node (node (lf 10805797013) (lf 1022431476434206768) (lf 10805797013) (lf 10805797013)) (node (lf 104465954111648) (lf 8560036932408750424090) (lf 104465954111648) (lf 104465954111648)) (lf 1859795) (lf 139652339433516)) (node (node (lf 8412526040113556504708) (lf 8560009903114404757516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663569) (lf 828752495416639524) (lf 663569) (lf 663569)) (lf 3326229) (lf 1035945574119817268))) (node (node (node (lf 1253521) (lf 131956026818672) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 8560262105793049591822) (lf 131403519221903) (lf 131403519221903)) (node (lf 827491) (lf 990910679236673616) (lf 827491) (lf 827491)) (lf 119858311241772)) (node (node (lf 14161207443) (lf 1022431474689376278) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 7674566193072293806102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056429) (lf 139653278367751)) (node (node (lf 2214813719) (lf 1022424880303865918) (lf 2214813719) (lf 2214813719)) (node (lf 125908377215173) (lf 738678303845810208) (lf 125908377215173) (lf 125908377215173)) (lf 134705476960436) (lf 1144013273075974190)) (node (node (lf 3288670247) (lf 7674512145478718750734) (lf 3288670247) (lf 3288670247)) (node (lf 14698602707) (lf 8560081975002093977638) (lf 14698602707) (lf 14698602707)) (lf 3309873) (lf 15301640246)))) (node (node (node (node (lf 1138823) (lf 12483231802) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 8559982882616152113166) (lf 3154485291) (lf 3154485291)) (node (lf 134705007239381) (lf 855780690384879664) (lf 134705007239381) (lf 134705007239381)) (lf 3342663)) (node (node (lf 7453250302387237781643) (lf 1022413881831981068) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 8560009907512451268628) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 9003056068993060733092) (lf 139650057412660)) (node (node (lf 117657945956486) (lf 1022425977802244128) (lf 117657945956486) (lf 117657945956486)) (node (lf 1126004372998013082) (lf 828744798835245078) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 17114718439) (lf 98967589650476)) (node (node (lf 1318945) (lf 5903597691702104670220) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 8560118000500578123808) (lf 5436416069) (lf 5436416069)) (lf 25502318652) (lf 1035947772740419630))) (node (node (node (lf 1351813) (lf 17047388244) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 7969741115451901263886) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108004270019068102) (lf 7674737348549831868472) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3408241)) (node (node (lf 1140973581) (lf 1022413881966198798) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 990893083023835156) (lf 12550840499) (lf 12550840499)) (lf 62129454243881) (lf 102263507845178)) (node (node (lf 14563877015) (lf 124805710315558) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 990906277297782806) (lf 140200551866543) (lf 140200551866543)) (lf 811091) (lf 8855274919476792344620)) (node (node (lf 88255274414891845003001860) (lf 7674521151578461880332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 990900780410650656) (lf 1663051) (lf 1663051)) (lf 3293449) (lf 981886985428222004))) (node (node (node (lf 598033) (lf 119860995489876) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 7231979438893234110478) (lf 34637904994343) (lf 34637904994343)) (node (lf 1126020867820241098) (lf 990906279982137406) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3416479)) (node (node (lf 14026940557) (lf 124804502355988) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 693636810013884438) (lf 828761849185206420) (lf 828761849185206420)) (lf 1080992019110461608) (lf 125358687969380)) (node (node (lf 14832328853) (lf 124806918275128) (lf 14832328853) (lf 14832328853)) (node (lf 13624713411) (lf 7674674281662374150170) (lf 13624713411) (lf 13624713411)) (lf 2007157) (lf 8855473077860397006892)) (node (node (lf 88858040197222780681601030) (lf 7674638245168773726220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027391120) (lf 8560118002699601379364) (lf 14027391120) (lf 14027391120)) (lf 3178789) (lf 8486529193584326639668))) (node (node (node (lf 1646745) (lf 1080989269256700004) (lf 1646745) (lf 1646745)) (node (lf 131404458745999) (lf 7010438369321756573716) (lf 131404458745999) (lf 131404458745999)) (lf 1876195) (lf 94566926450732)) (node (node (lf 1220629) (lf 1022405086678351898) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 6789140491931134230550) (lf 66524279136297) (lf 66524279136297)) (lf 1958091) (lf 139653412601861)) (node (node (lf 2214780943) (lf 1022431477776384068) (lf 2214780943) (lf 2214780943)) (node (lf 1026937276495052932) (lf 6789149504627947126816) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986798647) (lf 95665565122606)) (node (node (lf 3825541157) (lf 6124994650483552600078) (lf 3825541157) (lf 3825541157)) (node (lf 14698569875) (lf 855775192826740774) (lf 14698569875) (lf 14698569875)) (lf 3473719) (lf 126458199326774))))) (node (node (node (node (node (lf 548871) (lf 139653278367798) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 7231799294908138962958) (lf 11342766245) (lf 11342766245)) (node (lf 46734814781461) (lf 7674701309857208188966) (lf 46734814781461) (lf 46734814781461)) (lf 3359035)) (node (node (lf 1812045835) (lf 1035953266674679908) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 8559982885914686996500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 57731139018789) (lf 11678031918)) (node (node (lf 10182981059645284720644) (lf 1022425977399590938) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622761) (lf 7231871356900223533078) (lf 12416622761) (lf 12416622761)) (lf 9224444023323630321834) (lf 139654083960944)) (node (node (lf 516129) (lf 1022435875957178438) (lf 516129) (lf 516129)) (node (lf 127007083520195) (lf 6789194540624220913696) (lf 127007083520195) (lf 127007083520195)) (lf 66527500640313) (lf 116559910174766))) (node (node (node (lf 1597579) (lf 117660227403834) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 7010483402019495477262) (lf 12550774955) (lf 12550774955)) (node (lf 134705007206597) (lf 7674737344151785357360) (lf 134705007206597) (lf 134705007206597)) (lf 3490145)) (node (node (lf 11610988683) (lf 1022425976460066828) (lf 11610988683) (lf 11610988683)) (node (lf 16174686383) (lf 7010510426915794632724) (lf 16174686383) (lf 16174686383)) (lf 131407277777063) (lf 1105974)) (node (node (lf 3825410071) (lf 1022408385884373028) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 936831191234347030) (lf 4094124077) (lf 4094124077)) (lf 1657386792662138960) (lf 8486313016404165951532)) (node (node (lf 2617548835) (lf 5903624713299868942348) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 1044923081459990560) (lf 7047159881) (lf 7047159881)) (lf 2089201) (lf 8855473078959908634670))) (node (node (node (lf 319495) (lf 1785976) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 7969786151448175050766) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108003719927611542) (lf 120959030247484) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3424627)) (node (node (lf 3288473613) (lf 1022425976594284558) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 1044916484390223892) (lf 837768498751226002) (lf 837768498751226002)) (lf 66527500738633) (lf 15301910628)) (node (node (lf 1269787) (lf 1022435873809694758) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 6789122479731647971354) (lf 12819243169) (lf 12819243169)) (lf 2007219) (lf 17047060524)) (node (node (lf 125906229436579) (lf 6125039685380314759180) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436383245) (lf 990910676015448096) (lf 5436383245) (lf 5436383245)) (lf 3293453) (lf 14631206964))) (node (node (node (lf 1253511) (lf 8855473099850629562452) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 8560145012202737745934) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832853205) (lf 7969930296323065118788) (lf 14832853205) (lf 14832853205)) (lf 3383707)) (node (node (lf 1543675923) (lf 1044959918052671508) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 8559982887014198624278) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 909387) (lf 17047437445)) (node (node (lf 14832279693) (lf 124807320944700) (lf 14832279693) (lf 14832279693)) (node (lf 1613893) (lf 7674701303260138422298) (lf 1613893) (lf 1613893)) (lf 958565) (lf 6862999539014284247086)) (node (node (lf 783718705347707014) (lf 7674728317161321299980) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1728595) (lf 7674728330355460833316) (lf 1728595) (lf 1728595)) (lf 3162407) (lf 1035926878395613236)))) (node (node (node (node (lf 286739) (lf 17046634550) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 8559964868217642598414) (lf 11879653541) (lf 11879653541)) (node (lf 12544308434414017740820) (lf 8560181054193896308774) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3309885)) (node (node (lf 11476770955) (lf 1022395190134030348) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688745) (lf 6789122476433113088020) (lf 62125695688745) (lf 62125695688745)) (lf 130307766132933) (lf 95666438078510)) (node (node (lf 12147957909) (lf 1022407286104293408) (lf 12147957909) (lf 12147957909)) (node (lf 34638710399003) (lf 8560036930209727168534) (lf 34638710399003) (lf 34638710399003)) (lf 131957302001836) (lf 963865989312004140)) (node (node (lf 4228079631) (lf 1022435876628267088) (lf 4228079631) (lf 4228079631)) (node (lf 1035937878814244998) (lf 7969786161343779700768) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 113643491687329514818043960) (lf 126455514972206))) (node (node (node (lf 7158066364012550996100) (lf 1144046259230605370) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 990879888481452046) (lf 11745452171) (lf 11745452171)) (node (lf 9003002018649834406036) (lf 8560262124484747264048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3359079)) (node (node (lf 9961448974183116652550) (lf 1044959917515800588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686377) (lf 7674638249566820237332) (lf 16174686377) (lf 16174686377)) (lf 9076870067985174806694) (lf 17046741046)) (node (node (lf 5972893717) (lf 1022424878559035428) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148527) (lf 990896381692985366) (lf 34638576148527) (lf 34638576148527)) (lf 16175177905) (lf 837764092583657516)) (node (node (lf 12013838499) (lf 7674512144379207122956) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 8560145022098342395936) (lf 15638012103) (lf 15638012103)) (lf 3416479) (lf 837768490630168628))) (node (node (node (lf 1368199) (lf 15301804132) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 7231952417295469838350) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441764553) (lf 120960238354492) (lf 119311441764553) (lf 119311441764553)) (lf 3408249)) (node (node (lf 5436219409) (lf 124809334865934) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 7674737328758622568468) (lf 31339638464533) (lf 31339638464533)) (lf 108807751456828358694338600) (lf 1089656)) (node (node (lf 14698111115) (lf 1022421580829409328) (lf 14698111115) (lf 14698111115)) (node (lf 1515697) (lf 990879889286758426) (lf 1515697) (lf 1515697)) (lf 2056419) (lf 1035945573582946348)) (node (node (lf 6641602578041397330052) (lf 7231844329804901122060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 8560036937906308562980) (lf 1712209) (lf 1712209)) (lf 3227925) (lf 8855392017465150701620))) (node (node (node (lf 1253509) (lf 139652204789844) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 7969930266636251168782) (lf 97318524477583) (lf 97318524477583)) (node (lf 663585) (lf 990906280519008326) (lf 663585) (lf 663585)) (lf 837764097616855084)) (node (node (lf 10403094675) (lf 124804636573718) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508519) (lf 720658407778156566) (lf 65424767508519) (lf 65424767508519)) (lf 1630363544824922154) (lf 125353252028516)) (node (node (lf 120957017735308) (lf 124809065988156) (lf 120957017735308) (lf 120957017735308)) (node (lf 117111478853827) (lf 6125057710773940551712) (lf 117111478853827) (lf 117111478853827)) (lf 16443547861) (lf 8412526041208705155118)) (node (node (lf 1035923583015338118) (lf 5903624714399380570126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 6789194543922755797030) (lf 14698586323) (lf 14698586323)) (lf 3211569) (lf 102262634922038)))) (node (node (node (node (lf 1204357) (lf 125356808634426) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 7010456380421731205134) (lf 15637815465) (lf 15637815465)) (node (lf 119311307530389) (lf 7674674293757002055728) (lf 119311307530389) (lf 119311307530389)) (lf 3342661)) (node (node (lf 13624270987) (lf 1022405085738827788) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 7305631310497920057364) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9003074085041039229124) (lf 12080685108)) (node (node (lf 10256632912558071889926) (lf 124805307662368) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11584834533905444192282) (lf 7969786155846221561878) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7449927727) (lf 783720901215895596)) (node (node (lf 188431) (lf 1044959922616074328) (lf 188431) (lf 188431)) (node (lf 5436416071) (lf 7010591498306157215776) (lf 5436416071) (lf 5436416071)) (lf 3113076) (lf 119861130149934))) (node (node (node (lf 565253) (lf 125358553464916) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 747675607495917582) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804250415303) (lf 1044936275599523896) (lf 135804250415303) (lf 135804250415303)) (lf 3359083)) (node (node (lf 95667176464518) (lf 1022405085873045518) (lf 95667176464518) (lf 95667176464518)) (node (lf 3691421747) (lf 7010591491709087449108) (lf 3691421747) (lf 3691421747)) (lf 57731273498697) (lf 954865384510095418)) (node (node (lf 10268893333) (lf 1044959919126413348) (lf 10268893333) (lf 10268893333)) (node (lf 12819325103) (lf 7674737329858134196246) (lf 12819325103) (lf 12819325103)) (lf 16174948529) (lf 7822257251347178405932)) (node (node (lf 1351717) (lf 6124994649384040972300) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 8560172043696106668064) (lf 14564335817) (lf 14564335817)) (lf 3211529) (lf 102266661453876))) (node (node (node (lf 204807) (lf 2080888) (lf 204807) (lf 204807)) (node (lf 1062944631225090188) (lf 936826793187835918) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311374549144) (lf 7674728344649111994430) (lf 119311374549144) (lf 119311374549144)) (lf 3219847)) (node (node (lf 14026940559) (lf 1022408384810631188) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 1044956069761974292) (lf 101716973740197) (lf 101716973740197)) (lf 132506789388489) (lf 116557159006292)) (node (node (lf 10805797005) (lf 1022435874480783408) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 6789194537325686030362) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 1035947772606201900)) (node (node (lf 8412526040113757855876) (lf 7231862344203410636812) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7583965201) (lf 7010591500505180471332) (lf 7583965201) (lf 7583965201)) (lf 3162391) (lf 1080981570393604148))) (node (node (node (lf 1384593) (lf 14631485560) (lf 1384593) (lf 1384593)) (node (lf 105015105904783) (lf 5903633724897170210836) (lf 105015105904783) (lf 105015105904783)) (node (lf 843875) (lf 8560262142076933308496) (lf 843875) (lf 843875)) (lf 1026915281966759980)) (node (node (lf 12013756563) (lf 1130517865746268182) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 7969714098252183502870) (lf 1515577) (lf 1515577)) (lf 1941707) (lf 139653278654564)) (node (node (lf 2214813711) (lf 1022431477373730878) (lf 2214813711) (lf 2214813711)) (node (lf 954873085387358340) (lf 7674584212968361459744) (lf 954873085387358340) (lf 954873085387358340)) (lf 2023543) (lf 837765192095285294)) (node (node (lf 3825541159) (lf 8559955861018387841038) (lf 3825541159) (lf 3825541159)) (node (lf 14430134467) (lf 828753594928267302) (lf 14430134467) (lf 14430134467)) (lf 3424565) (lf 16107044918)))) (node (node (node (node (lf 1204359) (lf 17047175226) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 6125039686479826386958) (lf 3959791659) (lf 3959791659)) (node (lf 121510599237781) (lf 936845484885508144) (lf 121510599237781) (lf 121510599237781)) (lf 3457357)) (node (node (lf 1155085) (lf 1022418279878557708) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 7010501419716539875348) (lf 11879702701) (lf 11879702701)) (lf 9003074083391570215076) (lf 139650056749063)) (node (node (lf 117657878806662) (lf 1022431475360464928) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126002723126591642) (lf 7010591492808599076886) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040911023) (lf 7822230229749414133804)) (node (node (lf 270353) (lf 6493893502061884063756) (lf 270353) (lf 270353)) (node (lf 5973286981) (lf 855771894291857440) (lf 5973286981) (lf 5973286981)) (lf 17114783983) (lf 119858445353006))) (node (node (node (lf 1613957) (lf 15302574180) (lf 1613957) (lf 1613957)) (node (lf 11068316684945203691532) (lf 990883187016384526) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 972895731106496662) (lf 7969930289725995352120) (lf 972895731106496662) (lf 972895731106496662)) (lf 3441009)) (node (node (lf 2214731791) (lf 1022418280012775438) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 8560117993903508357140) (lf 12148170915) (lf 12148170915)) (lf 66527500755017) (lf 139650460065850)) (node (node (lf 14563877013) (lf 1022421580158320678) (lf 14563877013) (lf 14563877013)) (node (lf 139650796044462) (lf 8560226081394077073430) (lf 139650796044462) (lf 139650796044462)) (lf 13651122103079349665842) (lf 837764096744439852)) (node (node (lf 88255274414894044227608580) (lf 990874390789013516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504387) (lf 8560181050895361425440) (lf 14698504387) (lf 14698504387)) (lf 3326217) (lf 8855274923874838855732))) (node (node (node (lf 598041) (lf 8486529211176512684116) (lf 598041) (lf 598041)) (node (lf 26941189316623) (lf 7305766415188206534670) (lf 26941189316623) (lf 26941189316623)) (node (lf 1126020867820241050) (lf 8560226103384309628990) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3441021)) (node (node (lf 14027071633) (lf 1022424877485293588) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319140) (lf 7010456384819777716246) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8855486620552901755048) (lf 126458199597158)) (node (node (lf 14832328845) (lf 1022424879901212728) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 8560117997202043240474) (lf 14161584323) (lf 14161584323)) (lf 991349) (lf 1035922480349102124)) (node (node (lf 88859811084653856798556166) (lf 8560081960708442816524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131955422724240) (lf 855774093315112996) (lf 131955422724240) (lf 131955422724240)) (lf 3195173) (lf 8855464075059188760628))) (node (node (node (lf 1646761) (lf 139653279301732) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 7674521155976508391444) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1892579) (lf 139649520541740)) (node (node (lf 10182836929063844724740) (lf 1022408385213284378) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 738672806287671318) (lf 66524279136281) (lf 66524279136281)) (lf 1958059) (lf 139653412855910)) (node (node (lf 4228128791) (lf 1022435875822960708) (lf 4228128791) (lf 4228128791)) (node (lf 1630279) (lf 7305658338692754096160) (lf 1630279) (lf 1630279)) (lf 17114783975) (lf 139649654112302)) (node (node (lf 7046766629) (lf 6493929531958414721038) (lf 7046766629) (lf 7046766629)) (node (lf 8043744303020015894674) (lf 882796790993616934) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178809) (lf 131955757547574))))))
set_option maxRecDepth 524288 in
private def p20759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199e07881188cbb158c22585888cab16dc2f3829c8ca70fd422e465186d61222325c21709c5192606a80b68c8b11f468844dd8b261372321c03d196519062858d0684db013c1364639865e332231ac3b707b918be1a88b8a891311d424440ff806603fa0dec035037906ee01a81ba86db00dc1b640a38062028a08bc045022d040e0198102815f010c05741df808e077a0f0c04703c1077602381dc820f00cc08341bf806a06fa0f1c04703c504160198104820300cc080438380920e0a1c0c0490701129623b84a48c53197431445bd8cce16f2315c6670c5d185631c86148bc718e42f145c58c7217122f9c6390be5004e32580128b9f192c2e746258c8619020d4c6530351188632986508bef194c2fb461d8ca6188230bc6530c55184630886168c1f184430e45f58c4a18d22f4c6250c1d179e31285f48bcb18942f445db8c4a17922d5c6550b5516fe32a85e68a7f192429f45bd8c8a14fa0d4c5db0351018e2df80628b6f16f403145b58b6e018a2d6c5b500c5004e2d68012891711d4245448d88ea1232689c04b1a25331e0268cc698fb012c63e4d0188fe3402678c22319e133460278cd084e308241384cc3840e330a662c04f1989337e23e8cde894f01442534ce1809a338265ec593197932ee2ca8cba9963081c6584c978432325a0f3c04f03cd07a602781e883d7013c0f541ef809e07ba1c8c05107210e3e028838e871b01441c645a58b2216920f6c04f03d9074601e81d088c3164c230445f8b26117a190c595064111962c9846488bb164c22e44638b26118a0dac48303690d9624083648173012c05c44af88fe12ba08dc04d0235047e026811e823b013408e40b7809602da059c04b016502d602580b4815700e405541138076044a08cc04d0231126623e8498893b11f424e44ad88fe12b2255c47f095512a623f84a8839f00f40e741d7807a075a0e9c03d03a5075601e81d486f300fc1bc4377807e0dda1bec03f06f90dee01f837a8637165418d449b88fa126a24fc47d093d34560258d1499c7164c6714637809e18da657c03f195d16ae2d580129a3b032c0678b989a37025c28343f78a0608cc118855b07ee0fe40174d198a06140404e8cd69a2f05cc0b6808d0155345606b8d13812e02d2688c4830a06074c1294b4f969e2be40c48a2e9a1f11dc28b857d03b61292686c5670b312f365ea8aff05da2f322f5c6430bd5322601d803d11ba24b4167895c8c0f088464445b38b66181a685c2c70ab53426110832f0621341e1568258991b00ec01e8c8c9a0b06e44964d0383e6252a67cccf900c5340628c84aa99ff0fbc23384328c5b190c31645b98c9616e40314c9f8c56194c32f465782760202136c26d03d1175e32a85d68b7716ec03145cd8cae17322e0c5c1193e0a7267ec72d064a1d0267dc063014633e667b85b68bf7194c2fd46478ca6191c29f4cf78cae170237bc0df010116ee2dd81010c7217422f0c64b0bc11bce37986f7010133d60a2808099e70ac4157808099e30a84677c51b050910d62b48596885b10b42a284348c270384040460b8c26182a676c29f050133ae14f82848c67190c3194ce985760cc41884ce78a4616a2672c3e10cb131fe15d84f709ea13c463f8311028e0cb4232854b0b49338e280855508c531f606a80b498f70ed4040431f8b2a31ec18f8c7d05860b1466d4cc19982018a63dc5950a0a08c41198c7a8c03192c3004cd98426138a302c6250c091f462ca855905860b1466c84648cb715a43e845af8b5e196a2d9c5b30cb2166218ec595045a0cdc18e46278a8e156421743198b2a08b419e8521063215342d245b18b62189a670c0f1023d11562ca831c88a7114c03e8454888b0fc41f9802e887f11142a5843e99bf083410384988c6f11fc24181e889df16cc31b84ee8b3b167427786590cce18da66ec595063d336e1e08cd9877e00ba66bc481090600ba30fc6430c3d3356294865b0cba18f2669c20503fe2f5a668c1b303dd333e27f84f104a13336156825099970aec1884cc984420aec18b4cc7827a04622f6c6430bd933160f3851f03d5330e02781e70a3e3252660c6390b75129e1ad838e84e3013c253827103d10b9e01e82070356074a16ec2dd0a8e0b9a65fc04f041209b40f34cbd87ea117a65dc2bd063132d62a6855908792eee65a8bbb072e2f0265cccb9170e08145c94cb98402080c5ce4cb7996e2f241d28bc0996f0e9c1d18bc4996b0e641d18bb8996706ac0e881cf0ae20b82658c1ab03a132b60288cac995f11f42408378995708241038250976f32ac5db839d17892ec65d88bbf072a2eda5d8c39b07422ec2656c361071932ae1d283a1176532a62ca82270a0d2dbe5b78b8503e62de25b7c1f903fe2dba653c1f504062e12652c20303fe2dc2651c04f04160202650c2010601327e32b85ee993b14c41f24c9b80a20ebc0404c9988fe16442bf855a97170d141a78b8a992f0ee429884e28bbf195c2ef4c95840e013c0d581ea992709b4648c04f041207b230cc6550c31323e1dc808087c3199c30343db87b601e41f044dd89ba1192641c5951905323615e82e4892f11f424b4c8b822205b2304c65d0c11322615c8310990f165418c4c85876a138a641c227063932062af859898ff0aec18a4c7d88c6156418f4c7b88c613761fd83fd005d136e26d807f09b9) (ReplayFast.packedGroup 6 0x323e1d48d488c6303846474629891618a4318499788da265a743c09319ad095e28182569d0b399c495895d05a2236a465c0bf11953a0e1c98de71cc1095e12b8dcf04a93a06292891e9cff04bc490485f8972217a73ec15f02ca23f273dc2cd025a03fa73cc3b71bd521a623f8e7906d621a273cc4c1096a0dac4334e6388fa11fc3ee87e109721f7a730ce6113060e744c94d039cc6340c49b4e7785a236fa73ac53309b539560688e549ce700f401c82569ce333042c38603060939be0628e6d810e028a6e7c47d0906373a735c13f083e1162734c0cf0182232a727c47d08fe161c72747eb8fd61f9a733ce6711ba0b2c46a4e67859a0b3c49648d7927a0b3446b4e6592da11c44b74e6383fe07e44934e61874a0e844be4e5b9cb616d272fc0c5019a22a272ec5b90b6a170c6eec5cd1bb9396e2e681069cb310a41be4e5785b238ca72ac08b01650a6629282989ca7263c490846b123d263e237846d131d39460a283ad08b1214e23f88e711c6236446b852511c2128c429486988fa11fc436886390c612cc4344e4f8fce1f843f5c4b30fd539363ef87e5896a1f92719c47d090638ca725c9630b0e2652724c4871235216e065865490b311f423f885b096a2162723c5490aaa11fc240838f0885391623e84830426074a721c47d0902106c1bd464580da01dc06e80e10c8939062fa85b68533097c14c4e3f87620de271ec2ed11d538be01d8e2e9c770ec46f34e3983d60a0271bc2e7050138d606e83dc9c6708440e94e31922a243c16788d29c5f03bc0468cd69c5b053c0a5802e9b2715c46c94e2b89e213e41424e2983660b1a713c2e71c36389628684969bb704f46ed4e2381be0f72710c0f50231387e07a811e9c3b082c0f54e1b8356073a5f8c26317e135c62a68547092e0d6c66f42c3858635c26a0c4af1a8212a2704c49f0426125a2b0c5611c11386629b83548fa315643e842318a0a08c411984dc9b5f0fb46d74d398b2e34e42c44e178276047270ac62b0cb1384e33086250a4d1f4623283c10fa110160638297014633dc2f742d58bee188432382d5080a16326a8cd5106ee0d6c21e4e11876a0de2707c1ab03cd3836314863c9c170fb422b4e0989821222703c6290c9d0426160810905c108a612c8255038608a40174e0587de119c6be4e038ad60c942cc4d938a1a364a1fbc59507ed03d607a80f30ab5380611581e50a3e0a026ffcdf50b5937f607f8dfb860237e630285d29bef00940168379015615bc0e2850d093137d62df81dd04b602ca6f9c0c50062011407385ba9be315c424f45d98c1e17622f3c51d0b490a662db85e7053137be271807b08ad37b6209855a9bd703841f24de980ea115a6f3c0dd07c537962a0854b085d18463a9844b0e91175630885d49bc7050c22b4dad89ee141412845db860e0d52181c2191b5906f60d3805900b6179430285db03c20c0c25a81bc9bc31054210855a8a7f18cc29f4dc981a237226efc49306f103de07b855a8203039c08045c7835e074a030c49309c9017e02f805d00c206ec2ed85d30b8e377607f80090145375e02f805d0016003c6eb4ddb8872046a6ecc5c30145375e0518db30201375607481009ba717340804dd18116034405a4dcf841e074a66accd50b2d37362b9811105c20b946e5c21103a131ee01f8c7a9b93022c0554c4d87ea11025d1cc4d08de2e8a6e3c573088a10c26e2c0c1017e2e326e1c0cd018628820f1c1f503c5251e4c389470946265a6e0c5690b31166e69c859a9b7f069c0dd4dbd848e07426ddc8e705a224da6dcc139023936de06980b69b6b06245134db38b8a17426d8c0f1023536be2b9855a9b5b0eec2724607864a181a6d5c22304a936a611182849b4f0a2c0ce83549b4b0dac2464da3839a0b926d0c15d02b22a4a1fbc2bd07ee32ea6bac1111ae9367e28e84ae9b3b00f401d82dc9b3715c424b4d99811600ba6b2c5211ac9362e19b8d8a9b2f073416e4d95826e04626c9c1cd0931099e133818905e9364615e831a9b1f15cc08884309b1b08cc22a4d8b845a32ea6c4c223053e09522dec5bd0cb1361e03f807b08b136162af85969b07141412a431385760c4a6c0c13d023935fe10581ec9afb15cc088842e9af70ea41bc4d798ade0de26bbc3ed085d35d62b982e09ae70d246434d718462321a6b7c07507c935b615e82e09ad716042d24d2f9a5e16926b4c3490b49359e09c81189acb0cec2d24d638b9a16d26b0c1cd1abf143424f4d5d80ea11626a9c3391aa5356e21981430766115a113c227190d356615e855a9aaf159c2cb4d55812a02e26a9c227197535461af83769a970cdc6924cdf895212b4278851f19be352c0f34d4f8a3e12a26a6c1af039d0c7e0a8831e9a9706ac24c4d4986b60e326a3c51d0afe0eb41dd84a89a8b14742bf84af095208342724d4387da10aa058c22f01620a126a0c20d03cd1936315864c9a7f16bc2cb4d3d812602ca69dc0ed023134e62d7864e9a6f03c469ac13b023134ce1138cdc9a6308642714d2f89fe1152696c285050e08ac0f54c638bce16da5a0cbc9168205fc63142b985720c4a695c093017134a62db85e70535349e25a86509a4b08b46434d23822e175c2d64d218ade125a68fc09318f9344604980b49a0f037c1ef42a3854a0a8c0404cc981ae02da659c21709bd2e2e15582a90101)) (q (ReplayFast.packedGroup 6 0x10ca7bbc44b0ca21632768c5651da13dd61d984329ee7020418580a9039a093a7b8c36708653dbe11182509edb11042c184a69a03358c08147d38fa634043ed4f6b84460a0a7b4c07700ea0c2a124c2410492141a687c0ef1df914fe23b853f1a1d135626a85830a320e242544f2b9d523502772c0f3023d16ce2d983109c070c9c7a04d518422333a26ec4fd05050fee6c981cd06ee35841da802d07f60d6c6a08d310c96118e795846285ab158c17d83251c063b9432f84eb05a9006e1fa8d9306ee35841da801b004200b41df8d5109b915862b185970b7a198432f862d0c421582789c51d0afe3c4a7b3c63b095d33ae2908cea9ecb0ec41f14f6180ea0aca6a8cea91ec235422dec4750b7a355a7a2c2231e893d8e64a82808ac3158c26085609b83087c1938dc119ca0c42693c5631a4d3d8674484469ebf076c2524f238c8e197c2cb44118c4218742b184111e4616227aecd6b09fa194a7adc18514a93d6627f82549eaf142424b4eed9dd63bb422e4f55829e0f042324f45853e09546e88da899e30ab42858cf104463d126e0c3271b813d4e0b68173011a054a7a8c3330c0d3d3e0a981689e9b14742834f4b8a8611f465882de9e9306bc2ad4f479ba20a0a7a2cdd104a93d0e2c0855a9e83087c7724f3f87ea119279ec03d00760b9279dc5211ad5194617b836b0ac6185c30e8da50ca206dc2c382dd01fa104276fc51b1dbd3ce61d984589e6f15142234d9182a2364279ac45d0a961692799c4d10a71349615e833d867a3492798c51d09513cbe01f803d093d3cb674683b71ab93cae127816705b93ca622f8f278a02156a22fc2bf08bd3c96762855a9e4712c41b384968ac3162420185609e43013c02884ae85ab15ec15b82d4894b144c25c857909491e6e286849a8edb1db46c9879a9e3f03a407f440f806600dc2074d0b805600b46854f1d87ea156a2fec4ab0bfa12ba773c2bf1dcd3c6e28e857f0955044e077811285ab158c16a4f199462065c57d4ee7844a3b9a78bc03d0072093a78ac5e709b53c4e0ec84aa86ef35841bb8d929e2300ac0a94f0f81ee054a6d1c5711b4534062c18d009e1b036c0554f0b968a06345754af982b60b641274a299452065c5794a2d95ee065c5164aef944a065c5774a2f945e065c57c4ec783023b1a784cf0715da065c5114f07830206145004f0594ee065c4f74ef5933a065c4da47d183b63bd2118c2310fa23372706ce0d0a513c0e28a85289e0305cc06d8d169dff3aa424e4efd827e044a31dc051071600ba315c62b0c753bee25c888898fb0a0463e82889df332d466384469def382427184969deb15e428984b9094a19342c54ef38932321424f4ef184621f4419045fd875e1392132c2210576076c17982650bda17f2777c4b10a51336e70b811d026e0b82245c5670915117e2ac82c119b611921feceeb1c5a117c23083fd1ddb0f040174eeb87f60efc22e4ee9805e01446a04363805a0d8c6a04ee7838606d2231c2dd1b5a093c0ad84629dcb1664674cce519d13b8e10c84e49dc312d46874edf8446142c2834629896618a476f46079c0633943034edf8966343a42fc4c110bd3b4617d857b0b151136097844c9bfb04b46fe4df3824a37ca6f7c3bb1bdd190e10386429a8314746a04e8b825a3b4237bc04d0ded39de0968e8a83e707cc73b41a988f606a276ec1431d3d371e0868dc69d4704dc751406184260182758c2191d6136fe0f98dbe8c8b13cc322425789e6095a6dec20f1b7937160618dc49b87033c6e1426d841209b2707c2071c1d390e1d98e428bcf15fc2f34d618ae23582661c1ab1985129e1d484a6996300f46584d418afe3502762c2c11d8936ae1508daa99eb085467a4edb86f2009c0554ed9841e073a76bc21709c9366e2b7849c815f073c6cd81d0801b0034057427b845e09ec68d4ed581ae3442769c0d51a79375e6eb805e9da30b3c0834ecf9a8a136a766c02106f13b2e06e80aa8c63085c3184ec9813602642834ec7830a280a762c2bf005d3b0e24a83789d8300b40e84d5981ae0f7237bc1390ded34ce2ca8d58995334cc6548ebf829a052466b453b8896163429d840a9bd30eac1c7428780f237a213fc28709fe09fa75ec5210a3a1e3a715c223053e38ac12a4ebb8a420cec116835305091236330862d09190dee240847d06f539060698d108203048c08044cf896a0c1207cce41099d03de07c80f69d730eb40404eb78a460f6a759c02b1d650dde1da837684b31814182424f849e13e412c4eb587761162759c4390719371e011801f002e00a46e34ddf876a377a2ecc1170bb20e0a6e9c1431d1d188e01481e6889b11346e986229d6305141854eaf8776115a756c1cf1c4a074a755c3af07193aa61ad83a906ed0e061cb83809d4f119c1f784629d4b034c05a4e35876e38d2751c0ed0235326e1098c9a9d430fbc22f4e9f876e115a74ec1af058d005600a801d01010b6e16d82d70ab5377667b8ddc9d3704b41668ca11bf337e40834e23876e388a74cc35d06f132761dc8c9c9d2f08642704e95811e02442834e1b840e386a2ddc0330b753a4e019812f074616ea748c3ed088d3a3e01c80d901013a361db83e484d709ac13a85069d1703a416780fe8bcb01d403e83dc80c30ed403045b78b6e181418041e18bca0782744c0f1198d352610c82110931) (q (ReplayFast.packedGroup 6 0x1db610781d08ed7249474089128eab24d424389808e9b155423e84810a860ecc217837c86e3246c4528905018a04ac1b8474584aa1c5608480a719ad1c460788e868e0f0b341678be28e0b0ee42ba43f780ae3cf41fb46e58abe12e47098596899b157c26646e38b020fd432e46638a3a15fc790464d807a326a30ec3ad1d66376a2f5c64d0c3a17aa32ec04d00a2111a2f5c7070e0a17aa328c54d1df11936417861d90360ce440d884102a217222fec0ed1b2917d60288eb88bdb034c7b483548bd7054411845c99e7e13f46b545bd827636c2006c0630b72183c2e4800d070516c60598d3d1b1916ae1d583908b37015c2c9850107823c922c4c5931e4e11922bcc0570b260fd42c08f291e7d15d623f847d09c10bf621a8c9f05f915b6111856c8ae7084c0e8457186e610ca2b6c52119d90f26046802e86d7164c78e409f80ae00f401d82e280af027c1b583c88027173c009805701fd12962bd84b50c9a3b821e4c573079212942d38838894b0f2425285210ae620cc19d8d6a894b027c25284c10ae61e1c6c283d30a2a384a2b1cce51a1914ee00d83270e65139e2858daa879b006c3fc43c98ae620f404f836b894a10d432f855d0c420dac30e86510a75027e42b85a7013e15cc41d409f90aa10d4330862d0c3e1894252836b07a60bf41e683c9036e027c273852b051608e41278744894b12942b8884e894b15cc2528571106d15861d784eb84261392252c4a50ae2205c2b8801b0fe9129627584a50672179a29ece0f039217f2252c4a509d715c442844a58ae213ac29e830d094914f6275801b089615c42ae84cd100113ae22584ea8a330ce46c844eb8aba150427584cd09de2062275c5710a8213ac277c339197613fc2d244eb8b4e20a2266c579097234e2252c5a71052006c401447b894a38542cb44799c1e0b7223bc1270b6d11ce06980b288c7201c00d882c8823218443684b510cd103e42f8862881b10ac0b1843088173b2478743fb9b6604021f5c09302a509a62b78498836308240d8826903cd0fa61d9803f0096035467a4321858a0c821eac12f01d234021dec0c91d250e2608885731ad90dde2458c9f1aad0dc667c8e6e862f039c2dd43158aae3d2a17fc5090a310bf62b68da485ab0eec6984267808e37fa11fc29f1edd076609585ba811315fc798401b85aa022400d85630af60aec11f85a70fae165c330865f0cb217b42fd862107c2197425884b90faa14742bf84ab03b2179c6b2832d0eda1daa11fc0890036100422985a704ce112c044801b0ac610042bd82fd0ae2165c32f86590c420f8432e858d0962364c11f875109721d3c28e857f0956337c6b28e0f1dfd08fe15d821f064e370463f82e9047e126464a8c0085fb112c044801b0ac615ec15d85970cbe196433185fb0c423ddc1f085b10cba21f425884b907a621ec239851d0afe12ac2f38d6503b20cb43cc82f502ea18e2133c01b0ac615ec15d88750ac2165c438865f0c4219742588d931c061d3211fc57f1e62323c24b41a9897212d43ef40898036022437186e510f20fa41f583e70b52158c200857b0576112c2cd87d90b2e198432f86590bd618841f0858d0b120bfc32884b110fe14241b885710eaa1264208821f064e37040db80ff062a0ba411f85cb010e06a42d540898b52148c2b1857b057616f4225859b04ce13ac23b85970cbe196430e862107c21034205858d0b120e8417e84cd0bea0bfc2e980ff01d20222133c57b0ac60aec791408986620c5a00dc3770b4e0ddc38885811aca0fd42c98563080215ec15d844b0b36006c23f851d0bce0d141968dc1086a197c2fd86210cba12c42558f3103b2383c1c482f5022a110422c807b027e079c16e81b30ab615d4754849b0a1a1c7200dc5630896166c1bb87110af60aec1338561086a197c310865d0b1a132c26484b905fe16046b283f51eaa0cc421a865907c2197c2fd861d0b02100415d8dc11efa006c11085150c72051c79f80b907b60ef4277853d08f211ec206840f01d203fc2e585d10b56330404483d51191006e389877100361e82133c3310ac6112c2cd87c90576370438883770b0235942b184010af6118c38a83fb03b6145c11082bb0b2e198432f86590bda17ec1f0826687f71d741fd88848e2b158c2bd8d571eee197a231c4010f4e1c543ed83fb0f450dde1bb85630896349a1bbc5a911021c441fa856308020dc4701874686e30ddc01085090ae23cbc15683771ac2364c0e6837109b23e0423148818896158c4408d278b361f32440c5630af6165c32f8f7710a11346268849a8fb712d46938e070cb91d5e03c8d5c838b07146d647119092169c42485810ac615ec15d844b0b3621142b085970cc2197c32c85ed0bf618841f0865d096212e47c687570a3a12ac0ec8711065e1db6110851504cf099c31c47118eda380c388475785761e7444087db065e364c6e087569f1f355c70a8ee09f1b16046b2464d8c9a197265ac5910b02156c2238cb51f1704f4710459b8af60bec192859b0b19342615d8d08862308841884f89993e165a6cbc1111b2d3e1e1ad83789f0b15bc7124f8387a614aa7b9c23b08093cce0888d93039a358416e83b5060e0c245c58f728a331464799464f9a7e193a7c0c3091ee53dde3108f769eff119c7504f7d808e011417a4f7b8ab603dc1634f7986f2) (ReplayFast.packedGroup 6 0x118c34e84e0826f155c4ae847f0a860b7c1708c950d41040e16c85570a860be447781030bfa0b82081c349129a040c06080c711823744450410385b2257409b82f911de0d244a6820108fa1f8c2b387c1020617c47a0829682070b644ae8349129a08042fe88dd025a1a7c34d847d0c02173c25b85b9060a25cc1c9801b0aea040c03d80e5023112de34d87e3096e16e217cc13705b225742ab847d08fe120c2a1804505da049c49e81eb03de09e46498c9503e20834460894d05be25cc060869b0fc61e9c25b8d28826f0b644ae846308fe120c17c8137127a07ac0f782791926325403d88c1129a24b47428d3b11de06244818e2f114208e40428404826f0b644ae82c908fa120c17688ef0ac6046403d813703a6399a2b1c2c905b2257423e847f090612040768e671c8a074c4b9807f09460e3c4b54463809a013c23142fd85fa0aec27d850309e611fc37882570d260a7c2b182508d27140c2ab8775064a1a4c3c246f18a06155c4378d4b0d27218c66e457385b225e41a4882e85fb131c15d82d90aae150c16f8693013f120c23e854305b2155c16f86f103a201fc2b9887f05fa11fc2a182d90aae0b7c64a82e1013e13ec281848109c204243c28cd705060a0404985fd071e1bd437e81750696209237ec8ed11f6128c47942fd85b2150c2ab82df0de206dc170847d064e1d6c08882fd0e951bc62a182d90aae0b7c0db850309e6181c37882548deb23fc47482ed12011bc62ab809f0a861c52303c47d08fe0a2c14f82ad0f4a1eac43887c90c0d1a4e23f8c9509f6140c23e848300d2012c34981d1053e0a0a340ce3d1221181e706848a898f11fc15d87a905b2155c2a184c712ba181c34082e1062a1a862fe84628d0311fc3b0847d1112120c0ea8d050fd1181e23f84fb0a0613cc14f825104aa158e64a8f46898f11fc2ab8d4b10321bfc38182d90a0613cc2a18327064a1d843f4829f0e8912fe0dc892a85770aec23f848304b607bc23e84bf03b624fc1a484c7105a3e3c41844c7927a24e4281855719ba158c263889b04761a02263c93d05b224ec2ab847d0906150c263815b05c207543968237124d158e2ab850319ba0b6449d84f3046a39cc12a84c70aae140c66e82d90a861a840ad8d6c898f056c46b44bf857611fc38186ff09c22062231c8ef05da24f2188c5030aae35ca15dc2bb061a11fc241825b03de076c26342bb897e0aec23f848304b607bc23e88890c0e1fa437a84630ac60c42231c47f0de2118c00d888c8deb11fc38182d9129624fc1a487d68de30b6423f83251109131e19f893e897f11fc241825b03de0b6423e87710f4224ec49f820506920d2c49c8911127a032c09884c7097e1c24445870b096e21b225fc4b5097e1bc437a886c898f1dc423e847f0dfa1c04444888d098e21b619386548f43096c16c847f03b621b400d87a10c0e22163f481110fa90b66401834517c6232416c832f110a24fa16cc2d909f60d3c2818803068a0a0423e847f0f521e943d6c4b50f59232616c85570a060d14643847d08fe20b440c84b5106122165f185570a060d1464384fb069e200c140847f1192255c4b3834508fe13ec1a7850310060a042ab8c8711922f8c4ab894f04be230c0ed888509e60c9c3b08e5504a92f8e16c847d08fe201c40584b5101d255e197888491930b6427d834f0a06200c1a2828108fa11fc3d487a5096a21b2442c81903b61e1216cc5570a060d1464384fb069e200c14082d9129625cc4ad897904ba1e143bf830f05e2243469b88fa90e311f423f87a90f5612cc3d2486d911a203c0ed87ac90cb21944c24825904a2472435c47d090238fa432c99309462512412c91109462492246c567091a355a40bc3a1074e25fa401c47f090638723fdc47f09020e3a3edc8a51156102444847a188fa11fc40b88648ec71ac438181db0d251c6624389328e0b1fd4492453b8f42255a270c5030aae200a252c7b5064a1fc2231c86b03b61fea16cc47f090608640f584b109f6140c2ab847d09b61384382886d00fa0eec185834f06a20d146438281094a0b643ed853b10e206dc1bb888b08c6219229dc7630e8214ec3a542d98aaa11f423f854308620b644388718894b15546c7847d08fe1f6c19387f1105a1e1440c8831094a209238cc7630eb61d8438c8f8f0e6522061dd82170ae921fe23e84830ed921f64898237122d21be4378cfc90e3140c2798ccc90df0ca419387c090db11f423f821910d91a8627d85010aae13cc3e086a119521cb2436c3b509c1219e23e848106f9218e34886931d7d218644b89130472243a340c6810cfe3afa42fc25503a1214647488b502fa23f2427c3bb0ae920be279850304a220bc4ad483b80f201dc2ba48399d0a0ca40b0892d129a08e4450483792b224d411c88ac90670d9c218482f8a86155c16f8965126e25cc16582370e590e4623f848108720e423c3c4230f0d20a61948d04902f21ac25a886e90073afc66e47f59c92243a3efc16102aa34623edce65122d1f6649b82cb12e51f5e2ab809f0a0611f427984830a860b7c084857319ae029c12a47a788fa11fc3d347d58aae150c1704799890612043cc47c98a2a144c3d447a78fc612cc3f447a39f1212223d0c8d9081225423b8c47f0ee11e667168ce28f0f0ecc1bd47718ee21304259888c8ee311f423f8efb1115)))) (q (q (ReplayFast.packedGroup 6 0x25442f8892f00be2414074814112be04b428b80ff0ba618142e885e305361804267823712d1133e23e847f0e4a1c9c6df84cf128204dc4c146018be2185a267c14112be04b426745f180be2414074814112be04b428b80ff0ba6181407e847d094a0b9c4a8894119420ba41a58974810f021c06380a28a2f05041a1895e80bf017c349891a80bf017c05f851680bf05044af829b00be0d0e1668968853711f423f81f1040a08044c189510a6a0ee426f405f868625d414d85c30be218041a4814101fa155c2a182e3125e257c09689510c2e017c452815f1301017e019823901463774335800b00be16d230bc50309e60942300c14101fa11f424184a512a218040ea82e7046a19144a0829704b6097c69e88c48c0305041b8c0fd0fa90a6e0a0895f025a18042e7830501fe041c22580e712fe3a24478414186e2050414d891b068a25d41a1c1830a2d0a6e1a1895102820dc414d8cf702ae25a4452823b018e028c04285179daa23121a1c1410536173423e84830686229401c808d1b7a24bc4b482d102ae246c09580ff01ca039c66b804d11e10d0e14d8cf70686145c4628085014608d443f8607125d145e1a185170536185c497834d123604ac6ee8607847a25a21a1c0c50685145e1648e330a2d122e1398d3c8283122c48d829b19ee24140a088a50c0e0d344a84607818e181c736448b920a04ac34d4141920a122c340895102821a6e4b480e90536173407f82c905a238cc497414182820dc406e80390536177c097812312fe23c41db8ca30dee2504108892f12d208dc0f9468186e200e4074829b0b9a085434080ff025e048c4bf88f1076e1bda340c48308fa36f428bc92f05a225a2245c91b120a37440bb88c486e30a6c2ef80331006250402385730a2e25440fa869b123604ac340825b04be231472a869f0d36200c4a0851712a207d4023848b0066229430383708d3f145c4a88803128200cc023829b0bbe15cc0fa869b123604ac340825f118a096c695468192fa1a042458d288d37145c4a8829b0bbe200c4a0857319ee1a6c452816513011a6e3038e6d120a1a4e0ac89808c0f11f424182350472372c49745178536177c40189410ae633dc28b88c50d26229404280a3046a21fc303892e8d27120c23e8dbd125e200c4a0829b0bbe17344b482d103e608d4786808d120a03a407f812b0685145e14d85df100625042b986170a2d18fe16880fe8c2f012c10a829b19ee11f4241803d1c6607446de82c9046a22946ee8e6d0246241438888f08a2f0a6c2ef8803128224bc28b88a50c0f25a411e81f28a2f372428b89688ae725f423e8483019e030c0648951118a22946de8dc912d224bc28bc23503e5122e1c985168537200c14d4343869a246a14dc941053623c4091848b008e00cc1a18079017616d428b80d701be181a28bc47d08fe185a1a1c29b11e213ec281834f068623142b989750502062c69e8904868706542b9897485370a6c4ba8343068225421a1c29b12ea145c06583428a2f25040fa829b12ea2504023803308fa11fc31f85b50726145c74b89828c7f04ac1a1c3431235185e74b8e608537250430b89410bde0d3c4a881f50c7e25f4067829b0d0311f423f85230a4a136c4c1463f92820d3c4a881f5008e00cc23f8c971306145c34085b5019618fa340c12b0c7f0d4448d461784ba0d3c4a8448b83ea07e44a8848b130515ce2b983430c0f23140be891a8ae70d0c48d81751a2224122b1c04703f216d228bc393102e0e6c25fc39112f512962ab854305c2373a245c47d08fe39d21bbc1f705da077218ac7d912c90c4605f80cb11790bf601d87de85b312d4259885482070bf40ba81771165027e0818311062a027c196850309e60cc419a878505b20ddc14f825086ef040c04f831506220cc43e0848b05f620c218ac103065a140c2ab8c8685b313ec281847f192a373c140409f862a11fc24181ef02060c4416c82e905d623b402683770f52027c49e437786220cd408142d9894a06dc2818103065a32ec23f8483062a07bc16c83111276255c1bb860710fd0dde18a847d08fe140c081832d19760c4424181ef05b224ec4ab87a50f5212fc3d68376897f11fc18a848303de0b6449d87630fad129616c85570a860b7a18ac103065a0b6427d85030aae11fc2a183150502325416f431582060cb416c829f0629122e3a0847d105a0b6424181d5097e1f0218ac4fb0a06155c2a1831505be21fc140437792ca0ba44a5431186ee0c443f8848b101a0ab4399887f064e158a245c377062211fc40585730efe145c23e880705160b642ab8543096614a431f863d0c2e16bc2458d0d036e0b7c252457386ee0b642ab8543053e1ccc43f831105be12942b1c47d100e0b642ab854305be1a021bbc47f101611f4403880f096a0ddc2b9895b02060cb427d85030502252c12e877e86ef32542b1410388fa040c23f880f06ee39d42b9c5730ac711f440382d90a06155c27985430ac51a0668287b48ae71ac416c87d71c890dde23f8103101611f440384b50ae606dc1bb456384a20b7c39988290f69131e23f8483041207aa25bc6811229118e08380490736358a17ec8eb031222da17cc03b0906120404980ef005d0aee0438404826f11fc241820d03d5040e15d84c705fa259c16c895d08c6040c09b8c8909c104de16c813712ba) (ReplayFast.packedGroup 6 0x140c23e84f30906217c494431581d216ea008c01100be21ac4c740ed809a03b217ec0cb018a22720ddc175112905060248047128502b606688ca8023017c23f80ad037600440a08351094e0bf4298816106fa13cc27d847d09060dec0ea835307220c5465783b10a7211f423f88391c9621543af84b30eb10df62aa847d0902095c6be837c86f715542ab847d0906150c6be82df06f601fc0e843918a62058417e85550a0611f4279848306a609541c881d103aa01fc6be837a8723152417e85430aaa155c16f843d0f890bf6069878705c702d4137c08b012605c20a0c0ad00be21ac0dd84fb08fa13cc241816502c632bc03f835306a21f5429c81d31d0a099c4ad88af12ca25cc49b823b0282239a133c47f1cc6133c29a4011837602b4008805f0b560bf4721886b119a22c446884fb0aae13cc2a1835306a223041708539117e0b3472741bb8a02017a056c05f002202b445b41418a06155c23e84f30a8606dc16782e304a60e4439240ad88fa1204708886b015a248c23e84811cb102b6492891f074a234c0568897019206ec0a0812d025e24541f489208283050448783af1222069c023892503fe00d401f847d090216d42e6826711fa10a46ea4267875e244406a804b01261c44475826705e2122c48c41bb923e02b444b80c911a624941d28141121e07fc01a804b007e13ec28184f30ed614e443082530cf606ec38888eb08fa12042148316837719ec44b88d311fa39b42e1816b0b72390c73f40ad91a611f424081bb025e02b449041bb80961204241803f011600bc07288d3123e24940a0890f03fe09bc0678913075e24440d383d501fe17442f181bb046a37221eac34f1c6109be137804b0902120c01f808b005e03944698925123e0e940a0890f03fe11f41be84010b7509be23e8481009235ec48e41418ae614c42b9826f122a2494435847d09061e1c0a089210b0e0f546de816e8ae72494137891510d611f42408e431242161c1ea8e5909490f5627d84f30ed614e442a426f924a21ac48f83a508fa120c24082111c66395c0e882c911a600cc1e48921025e14c41378dbd06fa0de44898401075239f40678203123a01241ea426f806608d41d2850309e6225c12a80c91bba158c13789108a6b11fc3f58e62880b07d411d825f08090f2623e8481015b0ecc1bc409d85da37f2008c05f08fe004404e84a71239027602f847d090238fc02f8501015a16ac04e81650a61027605683c911c202740618043007e11f424088a7010a0de4298806b00fe0ecc4c3812f02b2346448384e101ca0df42008dd50ae6174411a85c50145027623f84a71309004602f80110a6a02722d5c16305f914d6280886b06fe13ec056850308fe0d2c4bb8535098e21944a2828904c61e3a29ac977132602b427d850308fa13cc23f853912aa0a14130848d8f1a1e3c2598790885310041be431782460c5a1a3c18f068e228a031c47d08fe018a04ec47d090238fc48f40638a6a32ca008c05f10ce027402f837f0a0211f423f848309020de403f801100c6212a008c05f013a248c21488d30802390c28089251242030c021801080c707ac4124011825e00cc1cb848d03fe3a4c03180110c1e0e02280c47d0902384204ec05f0a0202b40618043007e140c2ab847d09e6120c24085430bbe0bf4721815902c6027466e837d06f201ac03f83b5005e03942b982570be209522b9c4010aae11f423f848303a237342b985ab12663a4c0f58d028b5716ac4b7897303fe3a4a2b9c89111ba235411e85730c030c9439a45f1869a0b822efc16502c214c22d5c2d10ae71edc193871c8a63155423e84810a860df41bc83b3085d0bf623e848106fa0de4035874d02160bf21e4c47f094d0e462b387a281e3013407883c885370eb41c8405f80be237c2fe829a8a2f15242aa804d00a2110a14dc8f11302017c46f81630536246a25fc04b1b310dc629b8dea86870edc73542f9827e3a7a14dc05f11be05d40be890502822312076c0ed19ad0a6629884da8283012c17c413788fe12042d5405f80be05044af80fd040207f44a884a5125d017e02f897d0282257c096829911e2039c28b80ff0ba204dc2f184be826f039c022814112be04b401985cb0ba2175c6608e61022e0bb409b89408533017c4be814112be04b4019804d05360dc42e885730686231402185b50bbe0a6449782cf1cee03fc48280e5001e06ec1e4860711490f26241848100720f2214cc05f12fa15cc14d81410686231407e85570a860b840a080fd094a2544021895f025a00cc23e848305ce39140ea8941130608d414c434386e21744026814112be04b42f8892f007a1c4448280e9068603fa2f8c3710ba217c44a8805f12fa15cc14d804d0282257c0968033059e39dc07f89050006003c38885b50072177c4528239037517c6026814112be04b407e84a5125e0b3c73b80ff120a0394388806f023115ce06780cd12a20d4c48d437180be25f42f18371097f033c061857312a223144a083af841209be137863686e3017c4be829b0282257c096803309f613cc6608049008e010c4bd8941118a0dc403f83ad075e18dc4bf898304de161c4a885390a4a21521b8c03300be25f414d814112be04b466080490ff625ea14dc39307460e5c25f897e80bf05041b8805f120a0a6c0bd891a899f13043f2429b86a6)) (q (ReplayFast.packedGroup 6 0xe42b380a10d1e1ab4110832f0b660c9c214867c803300ec01c8d0d0cb20f8401f865f0c4200f417b8071014200640f385671a1215ec1a6858a807f02843478d090d5900ee01d8d57007100ee00b821d0d461af42bd80a10d0a1afc01e82f700e200640f380390ace11d402b803b007e198432f862d0c6618843238ee107ce206478d84b10912163c201844908621ada01ecd9d002d00e610e80390d7a087405080390d0a00fc00b86b91ac219bc01e8df10a121aec146851500ae1274258855f19a900e600b80a100de01b401d8039003200f401f807100e6087c1398d610de63c5c0f386a905ba1904145832f05ee3b8c3768f1b0a2a09943744273843e005c01e803f04e637c433b83270d523424305866519021bba139c01700ae00ec01e803f04e619dc24e866d096219f42af857b05ba0bdc327858a84e70c9c10f80a1003201c40f383c50c7a09cc1ef8d090c1619942cc855f07721bba1efc6a90a121aaa139c01700ae01bc036807100e6148c28a828d0a52110c25886f30dde3c6c13943c58c1216bc68485990abe1ab210fc017014200fc3458d610cd2087c19380a10d0633a419380a119021a3a1dcc03d007e005c6f885090abe215210ec3b9002f1a5c00b80a1007a00fc34386cb0ad6145436783d30b2e087433086710c4a149c25884c10f361b1a10ec0a10d0e005c36585150d2e15ac036807307be00e401f8071046a0874194828d056627746128953078a1672214c039007a0d3c12744078306065457542658afa09921f4c08519f50d360508691096212d478d868c83730bac6054017807200f432080a100de005c00c8071089a1a6433e83290852079c18586ad056e0d3437781b902322f321a6c0a10d1e00ec01e803f069a14241f4849b0dae1bec258857d03b614fc5ff84071549113622685a70d3911362d38039007a1904226448b866616ca226c67f06520284348806f00da006401e807100e6079c357830b05f62f545fb81b903b61bcc1f486fe84e71134139421f8142088410f8668889b130425a86f8888700f401f8eef093910a62af856b0d310fa6284803d007e13421dcc05719190c5e022831685a70bec15b82d2875f0114691437f87a6384a139c4b90dd1028605082730da50d3601e803f0ade142424f4347807600fc67f4273868e09cc6b2434788ce35942c086da868306344fd431196e60b445ca42fd8ab210ca139c03b007e09b62a0854b086507862ac843083772d246da8af0834f0e846f940ed82622aea050c6c1014203b436741378b023132078cc6918ee102456940ed8d4a006c35940a181420c740a88469063a01b401d803902e6344475d40a1863a0544373409787523e1a02ac0970171014e0298007000a000c000805505a2004c6ec409d84be0a5a02cccc51b52079a007c0ad001e0164475816511f1018e73488bd0186255202cc00f015a01640b081671245017638f83250e6d016600780ad00b2055c0af892280b3003c05685550aae03ec02c805d0aaa155c07d800f02ca018c0c4890a80c7059402c88ce80bb040c47e40598072120c24084be801f02b400883670aaa140c2798543013a031c07881a701da003c489840d12b2058c29d825501421d22007c1a701e203b409b809d017a02b405d801106ce11f423f80630376003c263834d11d622dc4928911104a0bc448c887b04e61fd469e8e5702d1003e0dd809d017a02b400783af069a22da007c1bb034e018c07880ed026e02b402c805d00b60044136834d1222209448e83590706176430d800f03c109b60dd80ad069a23aa0ddc1a700c603c40768137015a131c0dd8353122a11fc4908925104a161c40441bb898e0d4c25b40ed8a9215540768442834f069c04e40f1813a03c40d3c0c9015a247c063835312a903c671183b7013a031c05680bb122614dc1f140ed8756391a04ec09d114e224c056889701da22540ac88ac81db02ec0c581891146223c1e488a9016e033c139889c813b03b444980f1111e069c45480cf113a0ebc44d889101ce02b444b805b069a129444f8e850139069e056889701e2223c076805d11262244073837f00220d9c2a485550a86356471183b90fb622ac2188443115e216422640f1915a02b444b80c1113a05641a3889481db02b444b8163115902b606280bf015a397c44780ed11263b540dd40ed818a02b417e8e5f00c622bc05f888f075e226c1e488a7094603c4025871101d903c6008847d08fe00f43748487113103b606280ad112a02b406282fd017e223c72f80ed02f2228a076c273199102b617e80cd017603c4056804b01160ebc4b6894501da069c484831102f225da0d3c48308fa36f44988e2f11c607cc11a80aa81db0334078848305fa11f46de8931015a0ebc4a281a7009600e40458cd701ca016402d80bb0bba178c2e880ed11ea37d413682ed12ee0d044b040ed92da00e4076863f11c509b602d80bb05e237d2078c48305fa02fc23f8dd107d209b4461842901e205e445a4429918605fc45943e9817e374471a83c9118e004417e806311a2120c23e8dbd1172121c45d84a3069e2334468847d08fe22fc2c38886879311fc2408de8862309cc05940638772018a17ec2fd1ba20c4214cc1f1040607fc1bd405f88fa11fc14c401180be0f2400843d5830223ea1c8c39719810df61cd8cc086f7) (q (ReplayFast.packedGroup 6 0x80400585230bfe09cc0968401020e17440198d750ab2044402b815f1afa10cc2548e8915f62ce41978e3b167d1a3e1fe8f528953014425442739aea1564084838902222aac5408a9d158e011c06581310232331c03e80751afa381456a815f07ca054c4d88ad3012600c411d83a304e627da346c175150d17fe005811105ba17fc70744a9822205cc254816c8bff0a2c29185d586aa0cec2d444a98ab2044402b815f011a10cc1ad85288017077400543778222015c0b280131ba635f20eec04f0222068c0d08d7505ba32542a685591986081c25480810ae60ea46c7400b8baa0a2c151811108020ddc55f8bfb186e002c1a58c3a801704042e585bf05e209740ee818b00162d7c0ab89e30476031c1fd43778baa0a2c15182c908020ddc32182eb05da0d2c60543778222175414582a305922aac563837706962b2a1bbc12705da32842ff85bf04ba0ddc005818b150e055c7b989b08bab04442ea8a810d1704e40848118820b170c2e781048c8704b46fd81068bab10040d0810902322c3c5918b2906963a6c1748b308a4f2a7418b8afa898f14cc2d44485867e0d5222dc5930b2221221b0c2471e190bde0238043143d0a96024804716fd0a8e15182a5040607d45fd42a585462fbc0fc8c1a854707dc102820117e908260fc820516f906c65c281f71739043e4e381f7139503f616682d117ad03e64dd8b2b078e2cb204dc2cd0655016665f820900b2079c15382a503d63314027809b13e6043c15180f90a4e1a2c530847114c503e62bf85a8813732fc098819d01360604502409b8412079c14f8cbf00b20bdc07e864300660b2465882a503d6128466281b1098e013c07c85070b5613840b4845b01360d846b88a5f09a601242ea82a3027a298a07cc5590a9a00cc24284a1092a124452e8a6709520e843468a631b1e10242c386d901f11756242839901f2299c2498a5d0812041c2ea822081f308142c380f8801b010c1cb800c8d1b04f42b9468b8ae60eec6a745278102149c1d584a88d0f08240f3430f9e3e0c3c2e985e906551a1608c813b02720d52341c2c508051a066a483551db2085c24c467f95be2d240be8a16837706ec0c78179031627ea0ddc1bb02ee05d4502467d82f60d0633e8191068119f6508819715b119ee092812315190fee1fd80a28c0f2b3c5668607155119de59b8b2114fe2ccc02483950ceb04b42dd46738446143623e850d0a0d19c60a6823308aa0d2c0b74135876237aa099c12f026604d4547466f8126026414245b380663972138c4931d82377a124c1ab04e20ed42498cb11d320922106ce0f041a16ca336c07b1ec119a65098b4502fa2b6a163c025058d196e0d981ea822b04545a7817502fa286a32bca2b1702097c5c64651825a04c453b4315962a2cdc5998a7f019601241ca83148c9f317c5f2848718ad19160d984ae8c832d945b383c7138918fe31f89af018e2aba31fc0c9019e26aa163c023058d18ee027820d0101186e0d781d487870f0c30d46378a2a144c3c7423d847a18ce24387428c6301e403f82b28c5b0f4c40d461b97c208e44f246138666184a30bc037006a00c44eb4333866a0ccc3f8461386460cc43c243238eca1c3419187768c1f13ec65a4609805600b41634607872a09ca13bc2771a2a141a2fdcbdf18620b3c56045f5817202dc012807703cd15f61df857c8857156c21585f186ce00422c6c2fb0af616322f6caa706962a2a2efc07d1add17761f6846710f1176639183270f79004e7ba842e800b0e241a28cba8007001c00280030002004c6ec45b3807a0afc0f3456d82a215b22d5ce95015516761468f028b372ef42388c6e8b33036c159458f8852344218fc467063d162e0f982d10bc617441a34017802e1e622bcc0170af115f600b859a8ae7005c2fa456d802e3bc22b3c0171e65154600b8f668463005c118453f802e3bb229dc0170c7514d600b8f0087fb005c1fe445f802e117a298c0171dd114a600b8ec4863f005c18f4527802e18c2114c01704510a8e00b82a289c3005c68b44d1802e2e2a267c01719e5111600b8444897f005c66b44b7802e328a017c017005d020600b8080894b0f1c4df449d8182031c4d1449b847619521e1c23b046e276204dc09b0785122e2aa8f710021122600b84e1077111ee2c88f4288eb15542a585510a8a387a226c5210a3a07a2221c017076e184a214c0d50bd9004e0198012865f0124197409d818202721fbc2bd07ed100e2ac865087cf157c23d434782460d1a1efc0e91cf5014e11e8052878b0cec2b6434d86760d321dcc0571a65042602b810885cb015c17242e180ae0b821c8c05719b50dc64348010869b088c675434781ce03fa197c0cd07210bce0bb8a0c85bf060c0ca8af484e707d4631809c84cb274c5e183c71769021e11d808680b306ac70d8e0f053e0162110c359072a0db210fc423027e3ce210ec07900ee138a050c55f0ad6196a039c3b706e101c60198031134d01be31085fb0af60bec76882f309623c4a036c26104be302201fca49147e0974532403d80ae0b7a01dc05705820b9201cc44b104d006600b804d0cad005e00b805700320ad479e40198072159c050803b00321a0c110848b003200ec01e8327085219b200cc03b007e0c9c00c403f807e00ec00d803d002e015c2148673068e19d201fc03b007a) (ReplayFast.packedGroup 6 0x2bd465b8a9917422d3409185bd862e0a54187859b868a2eaa256c46d16d605d459d436d950a05d453f413b8b52164402b813a813b078c75b80010222015c20085230b52164404e813b8276385c1f685811b1e0d9c0088e20813b18cc16484ad0b362e9c65b8b5115f60db429381fb194e0a4c5bc830f1c1e02745d7459b82560d1406f8b411b9211c411a8b6d18a20c3c62f44ad953a2a1c0ba8a8083c704440af808d1afa0fc41f983e503c614946be83ed02223adc00085bd1bca10b464784ad059210041a286930b36118c57a8b811756128c17887fc88c700cc10180cb0256118a2cdc59b18d9078e75b86331afa0fb4088842d191e000420085bd03c60d145a0847118f11a4e54c868d959205fc53f43e5809e0f92319c0cb019e2f1211cc2390c6518fe4ea80c716f22bec4ea81fb0472375c18b460587360c5a2ffc351000117e611d85b28be72bec5d38a3113aa030411d83fb810a0fea244c18508da29d21f2c529005e06ac172436d825e048c57b429782fa060c53e427382a60b0c222848883c7329c5e48bbf0732149a082cee7014e111206fc1bb0cfe060c50e40d781be3a3408880df1eca10b2005c00b028a0edc7058272801704440b9816d011a35f4216855907e20ec47658da306f10006088805705921004291800b0a4a000406b81e302b205946ba85590bda2ae45ae89e1186603a4082808683c7035c000800b0a4a148c75b840102222ae41648b990256041c2e885c51a3a119c1c4828b021230cc0f1815f02a62784041829683c72e645ae857b02ea2c8206bc00b0a4a000406b836d07ca050c08880571aea0b742ac801303c602ec06080c714a22784025826f1d1e072405541e387ca044400585250002035c55c820308020d2c34581dd18722c845fc8101062e0bc412e85cb097616fc0f143e58222002c292800101ae2ae40198203059210045cc8d1d0256041c2e8837d187a12a46ba437d80920df206bc0d701be148c746836d86da35f206bc52301ad0db62ac8d7485eb26d44e7827987420c5a06bcd750ab209ca000c2f50016080c292828b0222015c16484010a4635d416e855901ae04b408386430ba6181418284b90002119c00380bb052209e434581dd07ca0fa213cc5d50b52383c78d879c800f0b240968401020e174c30283050992161c26085d10c2a1734019811105ba042429182591982158c003836d04f21a2c0ee8b0d08362c1a13cc5d51c1e2ba46638b828003002c164820301ae10043218d750ab20bd4292828b0222015c2918013000202ec06083e3022209e434581dd07d30fa417582ed0696301a1f4cb0b05d20d2c596427982da28ac2ea8d3c8003002c17a80d71aea1564088805708660b24101812d0802041c2e98605060a13242e885c50b9a00cc292852304b233042b18049000209e41398e3b0d1607744db8b05052f08ec05142799aea09e434581dd161509e62548bb881af35d42ac82f50016149414581110a460a5c13c80d701760fa431f45ed83460f961f28f650d31035e6ba855904f2044406b816903461a2c1a585ed0be60fa674683e88be72a140c58ac88bdb068c0888a7f0bfe0fa61f283b11b1d09e6088805702ca1a6c54c40d78516080c08882c902b2057c54c83551522269c0388279047629dc022812706022a6c20d8e8d152a035c1d083e913dd0c061d38e70852f0a2c005852505ea35d42ac811100ae148c6be84330d2617e40b981a30d1a148c088800b0a4a080c6ba85591afa0bd402b84330d2617e40b981a30d1607742ff812705920d2c2f683010c0617cc34b89af15522b2412e829704762b0a34bc11102e6068c02b8d750ab2004c29183e28d2704446ba855900ae10cc0b681710d1638ec53f8a8503160d2c564468d9d1a18fa2f6c2eb05da17b22ffce8d14fd17e60ab8e3b15310bd60c082f484b3041c18b85d3099209622c2c17f13e50bd66ba8559033a002c292828b0222015c29182f502d21a6c2c2817b15c51616291819d0af704246ba854d02220b742d483550baa168c70784ab0d250bd66ba82b50262032c0ce800b04060a2c16484010bfe00cc08386430ba6173430283050af61614264856306aa0cb417a8d3f0bf117fe088800b0a4a148c6d3827907b629fa197ccf70002028a13ccd750ab2155c2a9811105ba04241c48cc71c0a054c01385a90d22168c76442738222015c0b98e3b0865027613c81891461002e0058523021202745ce827303022c8a139ccc70232310c2ef8471188102760848d7500160e2408882c9080208042ff8273013a0cbc32182ed170a05d45aa432f8d1a2a7204ec20102220b242008523065e119c0af809d0c86040417685d1170a30144ed85c5019608ec051808302a5027609380450402148c5558a9d158e26c417680cb047600c465085b70c060e4c1ec85f315a602741f280d713ed0cbe09382010ab2044402b82c9080205cc21984a91c762b5c019864302020bb42e88b85181e0cbc60942738bfe002c29182730d2d1a6e6f38e3b0d330edc2184697822205a46ba8109051617542d48f1b1caa1a4c5078ae702ee2bea349c559198e047c6c784a7080509ce005828b0a4609cc088817308ce35d42ac85570a9a154c16e81090712015c1aa85a90b46054c205802701261a4457d8185141d1a4674481191b1e01f476142738592))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc05884e0852f0a5c2c289ec861f0c1c6ba43039442065c57542d7880e05f458942959afa1564088842d02e605b4172808d05ae0a5403c84e085af0444231429587e211140e3837885232d5c5ad8b5315062d6456d89c3008e07dc07383bc851f148c14783a9052a0c0c0a28d610ace10540328290851f0b5c291830907520eec70583a905aa0c0c18482190222015c2198061051e068c148428f82220b9429a828e85af148c14a40cb8cc61474065802e852b044402b8d7505ba156416b42918432044402b8433002631ec1b686d4851f044402b843302e60dcc2a6828f00ca1212147c3b518f600547908ccf0155032e74a8ec902d502c60328528814b2a64542817713e9027655c89e114a20fec59040018002032c10c80a50516044429180b1013a0eec0a285a906a20db41ed81691a56038a04ec5230516000405280cb0162044402b85a906a205a414184310ab2152c1728e0f013a136c2b08d9e813b148c1458001014a032c058811100ae16a41a88169050610c42ac82e51c1e0fc42aa8dc7027616441a282c90802368c24881c70522325c698806b072611140498ec90a220274149828f07a60a2c34986990cad0a4e38b871307a61b9204ec293052a0f4c349831701390a462c8851d1d9214c2141c5910432044428083b500c2321477182e50cc6147424783731d9214a2058c11101620fb4141817307520eec6f1428387de0fcc1f881110bba3494290834506a205a41f5866f07ca09fa058c0b10776051422b85a9068a3cea058c2190222363c1da8061190a16a477182e50cc61474184834506e614a40588c7a841b04b46fc830483eb08bc68d828281970e2405280010222015c2918d7505ba154c2a685570ab2084c187846701960eec27284e30b52124428e840b02d2050c0d1836c8197148c000811105ba35d42ac830f08ce084c0848389014a363c6ef8021004e032c0d18f4e81970ed404081a11e9d0296000820d0a4616a41a280a50bce0b52052c20d0a46000418485a90222015c25482e500c210c405283d30195029603c8065014a3b8c0e384448197148c106828b000210dc08885a9061212a417280611b8e015c21883ed02360d140af816504323274326836d00d6032c05381c30889032e1c9811105ca000414584011b9202ac0128dcd09a6325434981f5062a032c060c0c1145507d60fa829117010c5618b8af515c604ac18a44a9843215646c783b5190a3b8c1b6866306e612160528528886f0ea41dd830305aa051421b8e0b061d118e03284e0886f044402b82e5007615342ac82bf08660d441b9816d011a00bc0328f21199e13821d4c1111afa10b42ac806105c90db62718663010109360888d7502120b742a985570ab20afc109830f02ca09341dd85a909ca138c1aa833b0a3a07342488d410b563a5429d8286849b044416e8d750ab20c3c0b282130aae154c1c4824c841b000414581110a4635d408482dd0aa615342ab8559057e084c187816506da0eec27284e30b5207342488355067614741068e950b561544143436d8a46000408882dd1aea156418781650aa6084c2ab8389051609366c78493076a09c474c84df048a0934283851d0a3e1212187c11100ae0b5e030843283c7015c6c785f10ab5045e1cb8c7281bf01441d48080800317fc000409d937a08ec59340018222045c0b48117013a000475b8111059210040f180df05ae14941018a99169a2bd4091816d1742106c5db85bc85af037c0f18117013a000475b8111059210043198a9d16a22bec091816d174e106c5db8345062e2ebc149830e81bf078c08b8001013a051475b81110592100429185a9060e0d1406f852506da04ac231829101a237242b98235189631641878b68852306ec50c817d15c5037e06f804b01a237240408d471caa0f14110c65b192a0b920f1c09d03c6104c000852305160d142d480570d0a0b046c0843b08f613ec2d241e3822e322a0efc5910236168407a4117813a3adc00081110802148c08b8e8903be05cc20d85a9176e0b5a0efc0011d6e027408b8e8902220b2420081df0a4a080c0b9841b068a1a3434c83a1166605fc62b41df813a000475b83451d120f4c0d2cb3f02fe317a08bc09d0002051475b81110802057c04681e30952149454c84ad15ea048c07381010b96175c0d281170b362bd416f82f1145610dc5c041a58802149454c81010ba218542e585bf0406015c0358393075a0ecc009831717722ecc1f883f3088a0a4411083e5034a12cc0ef8b80895b3a2404e44a982be2f2a21bc0d1096d078e0af809d0002051475b82c90802078c29284ad0b06118c0c080570222122c47b8b3709520eb422b84371b5d160e0888a7f022205fc2f942db80ae122c0a2804f0356111400982db08ae160c64a45f3868a2b22256cd370001078e0af80011a6e0d145a1817f18c9027604e811102d2148c00085a903c6027475b8111080212b465b82d785ae14941018af513a22a64063831685af015c16484010c662a742f985270c7e012c0498ca705ae32540d58445193112b61648401095a149410186970d320e9c59d817f068a316a34cc12b020e174401980cb062e330459389bd0476000a34bc18114fd12b61e9846d18ed078e000809d0277044469b8168813b078c75b800102220b242008523013a1494101813b095a) (ReplayFast.packedGroup 6 0x15ec058400d869e0032087c36f005d035e1b7852880e30c5c1048043141100361a98523000a000c08887d5042a35d416e82bf0ab2363c139813508ce0e24084816907d602fc2a982c90692035c006800900e2377c013815280e30f4c4d78ad113ea2ae45698031008603b2006c0bf00e22a646d089ef15362a3c021813301da2a741da8249092632cc5458097094207dc131800d152d035e0888523000a000c3ea82151aea0b7415f85591b1e09cc0b4813502120e2423382c9080202fc06b82351b2e0a7c04b8e0f021e04ac08381530ba2020c2e280a307a611b44f4410f817e2eec1528259020e08242e8810f0b8a028c0428a1f03ee288a12cc133025a2e6a104c0331cb5035e2918005000604443ea82151aea0b7415f85591b1e09cc09a80bf02d215342a981090712119c02b82c90802074413884950b52035c095840b0a4219b408c84891e0e081412c818508da282a06bc0bf006605a42a6855305ba04243ea80570592148c65b82891c1e19b417b811902463c6406b82091ac50a26290840a84e7154c06d82471b7a0acc24a85ab0a4216a2076c2050601026608e82c108f5002609980ec8007148c1ed8003000a000400483d301320a241a88001000a000c00483d301320a240888b8d02d23a2458a817f04e50a260888467071204240dd81590d162d6458a818b06963082139c345184100ee1398057007603dc0db837a83cf2a345bd8b9303f212120ddc3eb02d102666e8800980060444002800107a6079c183809906a229140718b8d02d200240dd4099813229120f3ca450212079c0ac868b091e2d620f3cb8d198e06ee0be8b14813305940af828f1719024630785a480b30eec1b685a88007148c73c834f1aea0afc2a6855302220b7408487d507120854002846700ae148c1a98349012205a41f583530222148c02b8005042a1f5416e8d750aa6153415f8349012205a41c4841b08ce000c15581d100b202bc27885a50b51016603c864b00b2131a001c3530a46015c0888005042a1f5416e8d750aa6153415f8349012205a41c484670012000c1dd864b098e139402cc51d0922102a004c04d027a36c4227808080070d4c29182c900ae044400282150faa0b746ba85530a9a0afc1a4809102d204241c4841b08ce10042d4809906a602fc1a48523024606ec1a38059056608d4001800914a1048e096812b02462bb204cc297002901660a980990a420a2402c817f07a6282202cc059149906ee0dd80f982fa060c07c41bb8086041c2e68033176e16d46b281e7036308240d840918836091c6de83611b92036c15980270122023c0dd83bb0c96131c2488f4c837702bc2788289192a337c1d6857308a20e320d3caaf185a309460b81bb1629041626584c5097a221a004c131020e17442e28009014602145398a69141208140d3400993d6279c0dd89bc800704ac08385d10b8a041400180a3078e002404283d114d616ec1028a4e851f05dc5ac426f80660e9418b85631605091602780808377081413c4105830a26944cd84d31341035e08081070ca22bb200aca99134e0f1c54a400b837619fc0c1817f13f10016088828f0016364c0028d7d020a15641878172800b148c00283b71a0e0052010c3310efd005600281110016148c0b980a91d190016088800b03920a3c6c980050222015c1a880151aea05c42ac843300263b341bb4005801604441478d9302e602a40e480d70386015c002826f00260a540a2838900410016000800b051e364c08881c902e602a417180d7048a070c0538523000a00841a283a905b616a2010c11100ae35d408485590866004c1bc80210d1d07260e4830705b909be025826f08890b8e088824701ad041605381111afa10b41f883f307ca0de4035810481af015c17282dd0ab20514066c43300263b34040400b80160334069811105c50336005852301ae03320e5c1a31d19033600580cd06a6072c6be8559061f0d446ba41cb822205c474481cb002b068c0d0811100ae0d441a583891aea04242ac80130102005436a81531eba378a0e5c28f0002044402b82c9080207c4183830f01860b742ac81cb08662acc05e803101b2174404b8463182e04b41be446387a20c5c58c40c9948a292c23189fe817b02f40648a4489a70e941028316895b0404083812f162d123e0c48b14842b083c10a82dc81b30404083812d1621030e4d5899f13be27744dc80c308c5033600580d9034203341a8811100ae35d42ac8013002a02aa066c11100ae01fc18783070ab20b7421981cb1db5031624780c5019a2772247c9c901922e3205fc0bf095a123a16fc2df145512b606480c31339123e4e880bd145502fe06280cd017e268a005c48f001512a660b82eb1841123e03b811109c1002e088800b02e50df6616837d184d12165c68b9315d6118e1d28316886f11bc20342df85be2eaa1a3c033144628ac4fd8a31025a01141a38205074a358a203c18114110f66098812514f50ef62378c2a852b012c0688080816319f4334400b9b920a54088816d011a0ea414780b102220a540008523068a0d3c0058ce705b716441fd840115660ef45108aeb171a2e4c021867b01ce0f642dd8ca503f20b6c5bd43fb9b8a370c52243bd85ae29221d4c11107273a240b6431594422bac0ca862e8163044402b82dd1aea156415f843303a2)) (q (ReplayFast.packedGroup 6 0x321c0f4843308ba15bc0a980291b7a3a340de8c91190e14d411a80d0837b151c17e40d18802148c0f484330a8e15bc0da84db07a606f47848297033e06fc10280d101d9070e29181c30a460d2405183d30182061420341bf89b607bc0df41e987e60fbc7a941e383c60d140f441e5882610740f2420d882e10940f2c5e7028a1644185807f08ae16040f241e38a46083405181c303c508361a481e99ba2002a0f3ca19031a28220f2ce9103ba0e3a041c52309b6020c0828b9c83c7078c1a040fb81f612fa0f1c3d3020d002e005834083bb120468541c9871e3a420e2c6310cda115a0e1c3b71bcd041e0bd81068203386c7c282e6800f04040034093808a024a06fc18513f1032606f80c8837f061452089f7141e28d42c58a5a820f060457140bd808a02f2074c5e701971484696409b81d22a62044c17b15b5000e21083b3082a106c21180010112041c001805b08ad000e0008423083610541d984210112148c08380a7015208d471d800306ce00442c88401024205141aa80cb053e091c121824b09320de474c85070b3e156c0598609061a06040df80070ba63c242f4809b07a62c9a0dfc3d314fd041e0b6836700220d242d181c3033a071474c40898a4638ec0018dc9030a10da003c007020d016e2c085e700b5018609583d880b7129c2234059830a0222001c00305160d9c0088421082a106c211852300b601840df80a91b5a05b466781c306aa051410c80588387164419c85a1019a117420541bf8a4638ec6e480c387a6030657a81971455016e001828b0766000402d820303f6329c65c8b79028a386c05484b680b7148c71d800305160d9c00884210766105420d84230002100406180a9014e05b46fb819d06aa051425b83c51e3602cc253805b01822ee457a8a990c0a2f120cec591067216847bd40c38836108c27083670022108420a841b0846000403b82870186160423d8097019a353424c40cd8b2213c427b85a508ba0ce40b680f71ea5030e1438581088d0306292819c81773a742ad405b819e0302001c0010a4602ec1d98423080238ec001805b00c22dc40fe8eb1170d016e02d81f103ce32e4061804f028a02a4040400383e20d9c00883b30836108c2c880db069e032c0018df702da14d40d88067011a0a7c121824b089a188c283835d005d030e02d8b9303ce386c65240bb8176108c20085231c76030c5468aeb171a0f4418b40c38a4638ec21083b30836108c06d80cb09c237dc11a829f0552091c1258499012e35140f483d3037902ee061852301763a3406680cb86ce004421083b3082a106c21185910c96085c2bf86630a3a32640b684e109ca31ec07b824304960dcc228850d019632b432241bd95ea2a645d08b770b162e02061c52301763a3406180cd87ae2e32061c34f076602ec6fb8421082a106c21184010a46138414f82a9048e092c24c8097019a351422881e907ae030a0ddc20303f608040978bdc825304bc094419d8a4e0e5c5df41898c36075409dc4830ab504be0f88e27054504a60fe820517a5043e11b874281db2c045f5827917cd03a654685251539037e1e785270a4a121206cc2cd0419035e163815281a307f41678e8b0ba2178c0df8dbf090e3032064cbb7062e2bd2061cc8f1c762ee457a8a9917322f145bb8b810736040418b82cf05da06f42e940bd8092011c5844093808e010c4fe4015802a020c5ce81ff16e500561eb83cf176e149c00a82f5062e022e1e38af2810707f41028b788077373c1078f491d59001e0038afd05a22c72006c311059a0b3c5ba4007859a0b3c57f4005949a05fc500400383e209140d840018002020c0028467017a374409d80c28003148c2d483db001a000c002800102220b242008523007606740b2815906a235d416e85591b1e01840ee82a30522001c5578c1701d20fa46fe400782220034001800105920f5c0038ab1135629e45568ab50062011409480ec800f0034151800300020b2420084ad0b9a001c1d1812f062e09bc58d4007801a000c00280011832001c617403b8222020c0068003000a119c00084010a46022c0af80c501860c1c1a2803b0a9a152c2bf82e51b1e088403080b103cd00ee0618307012604442c8804b0075030e0888389021206ea045c1110b22012c0b480d1011637240e480a3061202040618e55078a08840f284451b1e035c0f140c3822215342a582e51b1e03ec0e1810e8147175472a40838106028c05ec3510d15028e002808302b2059400680030002044402b84010a460d2c1a88d7505ba15646c785ed00c2077415180990522028c06489f08147063c0c48b128133016c05e80c28107148c1ed8082811306044ff40838222000c0418dc700ae10c41f685591aea0c2408d8001001a0d1418a813505ae11c452340838a4616a404c811102d2003407185230106028c1aa85db06120a0c04440a3868a0cec23c4083813204440b4800d00020fec200852301060d5409d828303ce0f4c09a40838b220264088816906ce00440028419000200341fd846700ae0b242008523068a16842d1833902120b74205815300c2125401380830546143c34880c3046a028c2e185cf01b20f4c557408981be0224110413585ae2912058c46f08da30a204cc00508320004006852302be16a41b38011026a0c241a280b100ae02643424135849a) (q (ReplayFast.packedGroup 6 0x86c74481b7023604ec0d281c305f6071419a83310ecd07165b3819114c1070e528819116b9069602481c309822b4c74d8c40827704ec0d287e10ee618a43f341a5834a0c943c141a5864a2064314882a82771fbc3d98f510ef9048e2d284fb07da32d208dcb630322295a07cc63705250336146860081470ca4048c3250e7d01265578c1f182e0b3432140038092000c30e813d0bfa0474744834502da0fb421d841d0121018e017844506c9012600185fd0006000407c811b08763594227861d0b2210042918049019a0d241c981231d12383c1518169198e10746f380a301ca03d473080150ed6018c0ec8852819b0124001800101f2046c21d844f027a013429185e7034a169409d84f11a42075401481188093000c00080f9023610ec22783ed027a01342c88367083610840248011034a37840668189035e1a046a6411b827a3abc22b807f076606d4014811a836b3ab42b781d28247168409e85910776391410984e50ade077c07a83ed0245067e74e847a81f3000c2fe819f077603e42d080030b22148c30e8393198e3b3c20e847d01e9067e00185fd000618740008523072610742098d81196a3a141ed826707a6264a07cc0f90a46179c0cf824d09b5067e001813d033e042c08c419f8a460f6c0cf400d801a2a2454782cb1521067e001813d033e160408e419f81f2366c00085a50a22067c1e98355051614ac31e85af0b2e355c2af87e0833f0f4c01dc19f00762b0c1678be0834b13441aa419f80760b341658aa081f3000c1b380110842105409e811d087232d206bc187030a2982061c0c3051a1d0c260872a81871dbc260877280930d9c00884210b2216847c5403b97b22ae41688c32802b012402380431471000e00080150006051410a400381ae0d540cf80d7034a107c20b84250002091400a85230bce04ec0018591041e00ec73c8ead03ae16040128287053e030c05980f8818702cc06141a5833e04fc21280d70002091400a85230bce04ec08084971c4a13c427c85a50b02115c03f8ead004a0d542918c7d0389067e06b85e7048a0054001825902e60d5420e8523000204ec1078ead02e6009401482c308ce054a09dc3bb19b104d62b785e704da10cc2d283ed09e237bc24b40d7802a000c00080d7084a105c08585a10b22048c0c4833904ae02ea091c5a10b2211f42ad83391d3900c60198037006226b206bc5a1048a005400185910002148c091841d08260ce419d81dd01ae383c09a83bb09d504d62c88f1b025201fc03d826e82533ab42e3813a8247000c0b940f9824603e4506412381f205fc53240c982ea2d9204dc12314ee049c5474045808a2b8c0bc8b2c808b05fc0ba8b66802b000c00084010a460054121809b0bce0b546cd834f049e032420f81e506323da46bf8e8d0b62011431b83d3026a0f0c3a182930c9e09741308a3a808b2dbc02240c98a46179c16a800102e6083418c8f691d1a16c4064812904e60614538419d89821d7a064c52307b60f4c5e1409b868a0052022c045176e032404d40c58a46136c0624129830e0922062c1bb020a306c038c1bb0251011606280cf018e274200ac1b50006148c0ce85e709b60964022841f08360d54039801500e20d5429185e709b603e40d28d1f14d60f1c4d240718bce0d54200819f03d2148c26d83d30d1a347c0384015880200545d5819915e90116291819d008a39e41aa4035806600d401889a884e714941de4045833a01141aa4271804e3c42022c1b5033a09640018044847b0f4c41f81bf096613044044045808a05cc21180f908de347c53840838302283a022c1730846148c2f384db0106011411e82ab053e34f4061423d82e6108c1e98ba11766274411e8b76808b2edc30b8baf178a2e9c5bc8afb173a0f5c165804505d611da12cc00304b2107c0b44259800605ba0e4c17b03022b9a0d9c18d15e9041e2928106833b16842d181b500061644000852306920ce419d824f04b2107c0b7819d0776139403b8c9d1a7a030c784805907a609cc1e1871d059628cc0be8b00833b105c21281c908fe3c6c64c81b3033907262c883390b42105c21281dd027e107c13883b703920be213cc011049e22744a6895b047a24a2138c349049e0cec2d0826f00f234f413880c307a63c241e1871d04e60b2c5f4427383022c9a138c059172109be0e4845684b305cc0b48467083a143c205847f1d0a136c13383d5124906d60018523036a090c126c5e70ade366c24f8def09e235aa124c181166106d60018001036a16842b7847d0b220ce406b8417021638a42ad40d78ade11f40b980d71bd906d62d0856f08fa000c2c88001048a366c24f83bb09ee13e419c824908ae04fc0b9816901ae104c0da819c849315bc23e859107da11ec16380d71cd6042c0b7865302a5035e2b7847d02e605a423380f701ad091600182438846106c0b9421983022c5210ac211061503b6518821515f501c609583d3020a01c418b80ed05a22c9a10bc07f061508560ca8bae83d3130c26484bb110d078e2a1848a837f06fc61c8b2d05da301a0e1c801099a20120dfc1bf16420ba458541bf85d60bc45fc40d19e1a0d846af4003800600040f1815b02be09b40688145069e0d142d28f690616354427040d18006078c0ad815f037a09b46b2808d0a46070c2f383550b4a036c27f84fd0166) (ReplayFast.packedGroup 6 0x300c623826314b10856236846b174108361f7842e84172fc452142019c9a21520ffc5650b1907a625c81e883db215c1e6883c80df0adc03741e99ebe18ac2ce41e789723b420ebc54903ad07960de8b4903322b620efc20b04420c2a042c085080900ce0198d6307bd07762a18555106600420ebc5430aae155421541cf801a11c401d40c58a6e3d92022c0450189073633982231c6d0726100849a838b031c10080868387136426b8080835b06b43b640878476170404341bf89ee13f429c41bd831a064c57841bb88be0b820dac73d06521efa0d9c39b18d900860108784834f18c46f541a587620eac1b2419f864e0ca43dc40e38152038a0c4cc6118ba11c45d641719c2238fc29c415798a62e942388c4e827704ec236846f18e904ee5e3846b178504d61e38990825f0eec1db8538824700441d083951315046e689826a820f09d432440f981f228ba074c191144d037e30c83828167041c1a0818101bd02762918f2c8113027404480b301d214940d941159d8e2bba004c12b0011041e0a3867c82071b8c2bc4101839a14f207dc5130dc903e60c08185141903de2a08f3680e304bc03840e9968a2d442928b4c81b32b1455e82cb1545020e0418f1881670724059405980b20c0a044c0891e15034e29482e4819b0d8c1ff40cb86be0ffa05ec10310a1028e035806708ad01b6051811505e62d3a01fc06d007e02f461140c597562bd40c58b4c8187000c2294083830a020a046c08d0155023e0478ba6817b098c5f940bb8aae155407d40b395f606345a840a3822a2b9204ec1c9020e022204dceeb04e102260c0808880e301c40dd8bd103fe306a04ccbb1122a19d4469406d80da00fa04ac3ef1dd63de2047cb890a4a2e82031c4f71b0501862788f5880b7018404d40498bce14847b1400380060d4400181430002148c091806307da113c024841f083a106c0b281590bda0d4c1a581a300b63c5431d836d0426382412784f109f20a041e980b7007603a406c405b8b020fb42c880010802179c02d808f06360c7422a8cd109f234840c480c2811f179c2c0844f07da16442248001011e386c0c4847d1a4211ec27884f9058e0a0405983d301b206fc0658094811f10041e980bc80b7179c2c0844f07da16442248001080208d471282571906093c062847b02020f1474e81dd016e0f4c072838f01b206fc04a81a501390126001834b000601242118063089e050c291805b1e2a068c1b682130499016e0318003009205540b0810b084610942c081230002148c02d835303463a34697858107da1644047818908fa067a047c5e70b02366c1e98c4f1aca02dc06c83c301f21d0c32782610e3a028c2608a7280b7164464183530175012603183ed0246000c291834b00923c542b7805b08650126291800300c6113c0a1812303460d2c1f1835303c60fb42c880010132179c1e9804902e2374406c808f1c3606fc13f809501a6032e00081a6811f148c0d183e3000200ec06580ab004a023c0f785210509012629183e302861124000840102ae344405e8e1b054606fc13f8049012a03340d340bd8076032c027808103e201241e18727099a1caa024c0bd009103a61e1871c81a7115427c84ff0b5503360a681490586073c0ea80690ade15c401740998006018c091834b07da0264113805b03790266001812300c6113c1a9834b07a603340db852303460f8c1f684490002100404c81711ba20d3402d80d281330f4c06681b70a46113c0d183e303c60fb422480010802055c6888e2b0132034e7c28433020215741518f1b037e04ec04a40cd8b02333c2d240cb843606fc34a8080813316042c884211bc203dc74e4095964e295c0ca8c4480c7018c001828706960d4c6f18d4700fe02dc05a8521004a025471c40638006050c1a583531bc6351c1d983ad00fe01ac76e80d31d5e048c000809902c6042c0b0815500c6032c0f683d3037e1ec46278323019a0712031c6710586115428280628133378c6a383b300fe3b740008401023605940ac80e903da04d46cd8d4d06360f4c0df809903be069e191828d0e36063e192872e826b075c061411b9bc6351c1d9807f1dba148c09a80cb0002075c20081ed01870f4c15181bf0076030a069c00302863abc06984231f0a05540b0812300020a1c6f18edd06a60d2c03f8d47049e04040da83c5004a02cc1e9823d03ce317c0c78b6c81a7000c08d8de300fe351c06980b7016a0f1401281ea8237000c0a18eaf0236106c7c28523083a104c2f6815902ca048c2008de306a60d2c1a68d47049e383c1e9823d013206fc0ef81c31d362b4a08dc00302863abc09184491bc63b741a9834b069a0ecc6a38f8500fe07b415181bd044e000420081a702ae0f4c0df83d30f6200ec0db811b0ad604ee0d2813a834f01fc1368001049e06d40d6825509e2169206ccb59091e291205ec4a91629026604c81a6813b127405e8031013a19dc09380d90c0e27d20efcb27032e295a05dc171049e095c20b810b0175071658a818d16b106a629181a909821f72091c0030c3a0d2c6dc81a30876359405b85a509f617f42f3804d0286113c040852307c60fb41a9812309b615bc65a41239b7210ec2d284ff0bce18740a180010802048c2a3855d0ade321c0e28119005207ba061c04901862b4c6208e9b18a107161e981f10892)))) (q (q (ReplayFast.packedGroup 6 0x332413e80d4801f003c02a40d7801e07d206ac00f04ed033e00785aa818b003c23d40bd801e0daa05dc00f196902b60078ec88157003c76f40a7801e09ea051c00f0771028600780f4813f003c2834099801e156a011c11f023a008c03a80b481170dcc0e8408783062c7a039cb4b169a0f1c4e04071936a022c57a405f95c20f1c4d940598c92003c06a811a80a728b40c2818114150146041805901da149406b40478142165a00cc01903ca060456f4041830e079201bc0370326061c0cd8a10806f00dc0748b48806f05ec0c28a1680673b941c8401982f606f200bc0e10189004612081ac801f006400b806b00ce00cc22c81e304ae0144091804d001e013c0208011006e0d9c23e847f11f225244c4899903f20d6425186eb07061d5430c8e570b5a049c4b140338066005e0238019002e017c4cc80710a4601cc0aa816100a6242a039c017003201c4023814309f613cc0f1845906a604ba038c01900be011c008807102c222b40e5813480e300644cc8047028611f40f18459076e26441b883d31099017e0238143003211f423f84db11020eec75a852312b23a5c0f1896302aa05844b8890b038a22b200bc019002e26542a781d7008e07f44cc805f02aa058448580710a46014e1a98019115a25c44ac829900a501c623e827306e2112c441405f8a9e00640eb801703fa2664008899511ca102402f8e4b10b9017e1a8804680a7031c04340478032248c023825700a2048c026800f009e010400c8011006e23e44a48989133204940fc83590946037c2d640478032014c02f81e3027e01c423e848309020264039804702160444017810f014e0752023c019115a0264008805300be078c09f807113320e8449180ad006e256404f8e5712c604c40518077040e3a344a48523008e07244b840a38032078c23e84f3090612040e981d1021a08a204fc01900220d9c3aa82528133006413040718032248c0568011006e11f423f888109b620ec1dd884f12b2148c74b863b03e2084c4b189490262011c03886551a5220dc12d8e5504bd01c600c8011072a0e744c483c91321017e00c8923015a014c3ab8d8700be02041db826080bf004400c884f13320e8401b847f0906048409f8145027a23944b188f901ce08141d782ed03d62522029c019124611b44ca40338a2e095c028804f003211fc4cc894904ba262200cc019006615542a4805300d619746f140538032145c019825700a2013c034801106ce1554281847d09e611fc241854302ca10341a9825503a209e411c823b0cf218444a340338032095c028804f0a92155423e847f0cba028c37086dd0dbe12d44cb88248033152402984fb006600640b18098806714dc01940538032058c02980190a921554281855708fa13cc241854302ba09542c480990686017c03881d51b9a11a2038c50309e6095423e826f04f208e411d80710e85017e02f80998aae150c2aa8549003205742c48469083e394a038c011132e11b438c405382ce006602983530031014e00c85490aaa140c2ab847d09e6150c029825503fa09ac13c82e5047208ec0ac858906a23a14391405382ca006600c854909f635a404f40339ad216a200cc011006e140c23e84f303fa006412a826d04d609bc13c823904761d0c01983a10532067424385231132235414e812b0bde0cbc42d40338476004449b88e7115e36ec0fd8053025616cc1b48dd6803307f400883670a9215542ab854f08fa150c00c82e100e200cc135812905ce08d403f815f014e162423484bf017610040ee80e50536048c0a080990a46076448b88d3122a209416687d28133048c0ee840100220d9c2d48de70006033c0ec8098806707f42a180190aae152427d855509e6057c2c480330a720374234863503b900ce742850309e609442ab82e100220d9c741826712b625cc49b8033046e19aa00cc1fd0a9213ec2aa855709e6150c0af8589015609ac10880a7015211a405d81dd003204bc13840ab8aae150c2aa854902be16240fe84fb0a0613cc12882750a7203740558dc9004611a40ee8cc7017909d62a484fb04e316a41a285a483fb11fc23e84db0b4e027a019c973124a259449b88e7121a02b413881fd0065067623e847f0e860b640ce875c84df140c279825100220d9c23e826e84d7155c23e848304d60752139c47d08fe103c139426b84d60b82139c47d08fe1042129c50308fa13cc12988370e85097e4ac894904be233a087c50309e60944008836708fa25c44ac8999126a1d5408741d9802200dc056827103b2195446c423b846e08ec44c4271825604c446d426f921e1c1443e87428473004423e88a1125a08e44b9426d815a244c063889684d700441b384f30906084405740cf815a247c067891284c32644237892284bb128c36f4259810213540f5425780d601a42ba420d87de356c1064043808e010c17b8a3b08e228f2110c20503ee07f45e740ed85be1494076405580aa141a10bc07d042d045e1d283a3022d082e110820a849b0fb474882498ae61102110c25d044109165fe8c1d04be295210ac2151745090e2a08545088108f62358b8e825b04b411e8c770742319a099c53b03dd04b61d1824280130024099812c83db07b440f412d973604b40988a9a84870e741d28c6a847b0e7c1d38c6881fb03f454f82cb156d08861308a368437) (q (ReplayFast.packedGroup 6 0x5340ae802f00ce069409d4051807e0d4c19c802b006e05740778143022500fe02883390586096c0d185b10bce05440f78159007d014619c80510246169427f80d306a9014603f81170bce00ac1aa82171ed234c41f1805080ff096c2d881170851007e0cc801e80fb01f40ce405980b202d2015c841108a1fdc2d485811aca06ac09a81470692119c7bf814b02c2194c03583db1a5601fc27b85050696038c015813681c7114474480e3035204520a3c4671eb904d609a81ab104616046b28795035e051c0818f510f9d06be42a81ab026a208c2c08d650f2a18e430586651b0906ae19c8126826b215409a81aa835306d419283270e51009e05c85f5004e06a20d5c5eb108906262c085a50a4200dc69581af173e066c51241578106070403440c7818e2b442368a9882a3048c69740ef81de000c77e402d98a231542388ba6804300b41a485a70042049c0f64021805a0ab415382b106a611a429a8537027602dc01040ad8c220c9c01c402d86920d4c01b834f069202b42d381ab005a0ab415383531c3206240a8846702ad06be0c38f5a8313169c42441578312184c0ab40ad8b4e210a016c2ad055e0ac41a9834f0a5e14cc2968109022235d416e8553035e00b406780ad02d106de5498a8b04c627ba048c1b70121070608a8f09059a0132048c0910f9505ee107817a834b06946f541bd8e720c9439041bb8a0a137207bc0f7165d06e61bf8596836f0ca43e54117824613ba069cd37064234d204cc11701a6026463b41b382a211a20d6c339044d048e2bf85810a9a0ce411385a702461cc43a9874f0ea206b419e870e835b076c1f34123867216042a681230636054443b4123867215fc2c0854d02460c6c0a888728247157c2d38581024606b43bd87ff0a2a0a3425c8cd4835b169c09183390b02153418d815110ea16040f487968247153419e406f80de204440984350b020fd432f81230fda188440e87b7089607fa07dc00301c300ac070406f8a4618b440983ef09fa35ac2c0832d024620743db8d8501f61fb432f806f1031065e2c08d651b6d064e59e84a51669007e0cb801e828308b46aa40a7814e3a92083c1ff01b103ce2368c1081a70e941d381b2806f00dc6e88141003101866e8810700c102560ad80b280273bac1f7805701a6004c0e3809481b31edc3e587c300361ec2058c0f301b102b6296852f0159012e058804a8323083c2e3415582aa0832098c131032215ac3e5816110ad06462cb865907c2207442b8f5d197a058419681470f960c9415c4005800a2bb45118195172d063e1da8ece82fb06dc0c7417b848e1662071c25101c60704032412588de04920b0c5811dd6007209fc20b0489021e28a8768800b00140be8086812f025c50a8185168d025e0c8817b144500ae2fe8097005504e60ac809a824b11b453740c788de11ac54d40af818e17e2016c02f005a02ba090c1610332066c0c989f8821f066c0cc8a0c81ef065c53240638446095427a806281e71c1c5ed82d11869027e0a8810e80d304e4100404d9e0a06140c089ec80430abc09f8125054e01a40d585a70692105c0d6835310f2013475080ef01020b0c0104069835a04fc03482af05620a9c1568353069e0d2429685a70a5e114c09f81250ae6027c282804d00421a0c643409f87760ecc09f857308b617f404f80cf01ee04847ab8109002203cc01e41ad82ba0d4c2fe8349001506ae228844f00d103265d480c9165506a62578eab0955067e6698221187500762c9801c833b15bc0ce418f8aca0b4a04cc399013103b60768329031d03b607687ae833b0dd40948f56823b039c08e418d8a8e078208ec31b058a359a07ec0fd0bf503ce2ac854d0492100a06bc0d716c2066456e40c58332066c501408b823204741fc80f3018900b6016808a812f0fb404b4163964a065c52a416182c206440c68a0482c3285c0cb8ade82a70fb42208447089e0e3a0a2c233029a115200ec3f51eaa0072015cea31b02047c08e8475085e10b4015807d1af1050e2ef813a828317f40b4413983521f2a072c0e5173611ac5cc413580361fda04cc3a3074e31c200ec01d013104c600e831e825f00740dd412b803a0962094c01d0385034e00e80d2824f00742b64125803a110a091c01d0af9043e00e82308103007429f406b803a0ff2034c01d099d019e00e8444805f00740174065803a0202027c01d07ed013662e846f1759012e0878b8c803f0604513401d8daa012c026804f0166007435a81510d890076026804b0166007c00e830d02a61b8c361404f8cc61b240338065009e012c034806b06960d4c2d3827f0da20db436686a70d12157c09140dd82c60372091c4b9009e01340ed87d103722c3a04bcde51aee025c216412182de343c0b9411b945206140c08a06807300e4410410f88de08f204cc0570a520262086c98d0c8d03d611284e70a36374428582a11ed606ac12840ed864e1c6a074c52106763d12070c43f04860fb47b68d4281af064c0c68b2480ff01e403e807f01c102d600780d701690286050843b1b01025e21e856f012d039e09c866680c7093c030806303990396237846d187d038608c824c8143028466340df8bb20ca4192873a801f3554007406d8bfa01b206ec15d016503562af8d3880833c340b440218666008200cc041003101760cf805c80ab) (ReplayFast.packedGroup 6 0xec128817d10ad00160008ce6800700fc0174001805a000c00280011d6e0852001c0030eae030c2c08005000202746b28189069202dc08a813d1d6a023c237818514ad00161a580050002179c1a981a10116359c0738db90a8200a42e481971aca07bc012813f0ade02c400b8c490336296a002c00100ca390406b400180020d2c003800900660004002812102b2028a002c3531b6e3a94720833b1aca08bc2a68019009200f2000c0070002002401980c3000a006c184800d012a37440b48d2b1daa347c688833b009601e42f3804f03be01d41e280ad0021003600d8009000e00cc0618001000a00340598053069e2be2006c00d000e002401980c3003e0cec01b815d019d006e00480070066006c006801d003e0cec06d8036803f192405b8d2b199201a4044401d81a203e2006c007001200cc0618001000a14742bf85e71aca0d24006802700a6019c127401b800e000400480330186001417082dd0a9a3594067801b0a3a009c03380528037001c00482dd05c215346b28e0f000200cc0618023005604bc695815f1d6e007c06080cd01ba0d24092808504310026003800100ae0b2400285910b02359400d802b07ea040c05e801d02c23d5405d8eb71d52052c695815f056a0afc09c838502ba0e2c0998031017e00d409b80c70086037469b86670012039403d81f7008204b42db8cc104120bbc30185d1086a15a4078830501fe197c2c380eb021900d672880a11b0e016c00f811b0126013406680c100820d2410c82a301060e84057401b800a001c000801b1029008e002801b0072008c4234025908e00942258834804b0014423801b0047133440c401198b603bc011400780e201bc01280071d6e057c0b3816508ce00ac0028037014a03641668345012d001e002805d00e201bc003805f08ce00ac00880470cc206e431284b10a560a2c1278e0f01b23c6c192881909722072012c05d00e2001c2c88e55016e02e43248d5500c201dc01283c1006901be038800500de13f429086530f12204c7a887c480df01c4002807300de021c19280e301b1021e061807100ba001403984f700d600a42c8811f00de03a4007832501b23a84043801f0b4a15040aa40878696033a039c06b004a11843298f3519c20cec1a580b901f101c602e8005000e1e2c40a8f510f8d017e28a8087064a1e0202ec00501be0014048805f1b0a197c31080e300ba112c048810701d9017e0de8329064e1eea022c04500e603d40c58070808b011407b80c902f2017a064c0c9078e26ea07bc17f02ea190207acba9139a0f1c5d540f38b2e19641f086610c4a187c1e983311c06332c18984e909da3e0c0dc83cb04060aea011cb3b19c236e40118b6b178205dc53740ef82fe062c0ca8bc116d6390453740078a420cec14f80071b51038e23380fb005903760798b80819f3adc09d4095868a007a005c337001501d6292846b08de2f22015c3d30059003672a809480170034015800b00ea033c1aa8d37003e362c69540cf8016163c03a800b06aa34dc00f40758016039c0ac8e410145002e18e8145001611cc08e81208017115427f84f906360b1418e8c830b2a03740b48e550016046403a80ce81bb11542fe81410015036e68f835481a709940c0819281a33a8c06e401b908e20d400d87f2805f00bc7b540cd9dea06040c2899a80a7014c0568114818b05cc6e881148057339c010401986a2006200fc02b003e28140c28af0812b17f404a40a3821e03da032c0c502c500d6127850d03a500ae00f8187033627ea00ac07d006a028c0328269041e0052002c52300090086010802a819733c4015407d80fa00aa05ac0f5005502c6291848c815704ac01540a3825200aa04cc1bf00550236677802a80ff05c401540698a460872033c5230201018e17f802a80a302ac015404f8a4634c2020c52309c500fe28d802a8077142c01540358a1200aa017c2a1005500b62d3802a802f148c26d40158a7200aa008c55f0ad61f2a006c5a7000b0c64002802b0672048c08b85a5024e1de43cf855f0b2e197c310876903ce3af2003cdd100c5001601f834f0672096c091802b000a015c05182bd0a3200046a9804f197600f408480cd0c62032c27c8ef700210016003800500a200fc19c814503660102003c00500a200fc19c81450586096c343834f06a60c340b9816d1caa05ec0a4802f0a6a02c410d8235035a0aa4125832b0a8e18342f0800701a23cac77940078d0e001c73a8ed7070e3502003cf1b00d22b5c5f681f318290016028803f067205141a9802b000600140b9816d0c4e036c0d6808c800b014419c803f0082052401f833900a201040af834f04b63b4c1a9802b0006002420082c30d0e0c340178357000a08d40d6818d002e0d6c1b9818f017e350400a8099032200d4003800d020a067c110818314a5003604c80090b7216b43068619001a0cac034802c801b00ec07e81cf0702060c53640078362003410481b6800b0ce401f82c3005e0144020815f069e096c76983530056000c00484010d0e19b43188ed9034e046401a80bf0126019c2b784271dae04b40028221198217440038297036d019e12d803f069e0ce402880411da60b0c033802b00060d4c218835b06e6063c6a0815680830d4c641804080a30144085802b000600fc19c82c306a6048c2d2803709fa))) (q (ReplayFast.packedGroup 3 0x4e0b7816d1ba201b2003c0090002001c06c40038026005c002803b0002002c2c9802100a2362405a823f1ba202a40dd800305ce325405585e500c5004e00280cb0013000400440119a2a1192007c00f0346029c02c400180160fd400080111efd0006005809f00010046088814b029e119c0098080801b00140d081a300fa0f7400a4009801200347a88010800700ec1118cab0005000600081ec803700044214019800221ba00bc001067d00460008792801b000440f400b80022122004c0010f99001e000800b000e15ac40f8e030ff1001e2b585970cbe17dc000825b0ad61d1c3fc822300160a7c40f832501e6) (q (ReplayFast.packedGroup 2 0x6006800b000e119c0708e890ca613dc00180010b260d2c007805501f1003e1a58e89001e0064062400f82b6087c069400d8016001c233800d0696004a006c0050016001c75383bf09ee002401f8021001a01fc282846707ea164c0468dd1001e00440b585fd00890036002800700160024233803f001a) (ReplayFast.packedGroup 1 0xd800b013e001400580210012001c233800d013601ac32980e1045611247448001011a380476a8153013215dc25880d50261))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20759 : (runProg 6 (evenMask 217) (s20759,get4 s20759 0) p20759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h48 h62 h64 h78 h91 h94 h96 h102 h103 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u48 (R u47 (R u15 Z2405 15) 47) 48)
  have u43 := (R u48 (R u47 (R u15 Z2408 15) 47) 48)
  have u39 := (R u48 (R u47 (R u15 Z2410 15) 47) 48)
  have u63 := (R u48 (R u47 (R u15 Z2411 15) 47) 48)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s20759 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5494 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z6906,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2136,(R Z7592 u94 94),Z2136,Z2136⟩,Z3583⟩,⟨⟨(R u68 Z174 68),(R Z5823 u45 45),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,Z7051,Z1177,Z1177⟩,(R u121 (R u117 Z2550 117) 121),(R Z4188 u63 63)⟩,⟨⟨(R Z462 u14 14),Z6250,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1415 u32 32),Z7209,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u117 Z2747 117),(R Z4707 u63 63)⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z6614 u46 46),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R (R Z1787 u39 39) u43 43),Z7417,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,(R u121 Z3037 121),(R (R Z5224 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5542 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),Z6934,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2176,Z7654,Z2176,Z2176⟩,Z3710⟩,⟨⟨(R u38 Z244 38),(R Z5990 u94 94),(R u38 Z244 38),(R u38 Z244 38)⟩,⟨Z1212,Z7089,Z1212,Z1212⟩,Z2613,(R Z4312 u63 63)⟩,⟨⟨Z546,Z6330,Z546,Z546⟩,⟨Z1499,Z7242,Z1499,Z1499⟩,(R u117 Z2847 117),(R Z5079 u43 43)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6720,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1834 4),(R Z7447 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u128 Z3244 128),Z5298⟩⟩,⟨⟨⟨Z88,(R (R (R Z5721 u39 39) u43 43) u103 103),Z88,Z88⟩,⟨Z1103,Z6969,Z1103,Z1103⟩,⟨(R Z2238 u111 111),Z7721,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3829⟩,⟨⟨(R u4 Z340 4),(R Z6062 u94 94),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z7128 u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2677,(R (R Z4514 u39 39) u103 103)⟩,⟨⟨(R u68 Z589 68),Z6418,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1637 96),Z7285,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u121 Z2930 121),(R Z5114 u63 63)⟩,⟨⟨Z891,Z6764,Z891,Z891⟩,⟨(R u117 Z1917 117),Z7474,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3373,(R Z5339 u63 63)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5775,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1137,Z7003,Z1137,Z1137⟩,⟨(R Z2345 u111 111),(R Z7787 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3877⟩,⟨⟨(R u68 Z379 68),Z6142,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1337 u94 94),Z7180,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2716 u124 124),(R (R Z4612 u43 43) u124 124)⟩,⟨⟨(R u78 Z689 78),Z6510,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R Z7353 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2948 57),(R Z5186 u63 63)⟩,⟨⟨Z941,Z6833,Z941,Z941⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z7525 u94 94),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,Z3491,(R Z5405 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5500 u91 91) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z6911,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2151,(R Z7601 u46 46),Z2151,Z2151⟩,Z3591⟩,⟨⟨(R u1 Z186 1),(R Z5856 u63 63),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1181,Z7068,Z1181,Z1181⟩,(R Z2581 u54 54),(R (R Z4212 u39 39) u103 103)⟩,⟨⟨(R u78 Z472 78),Z6270,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1432 96),Z7220,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u117 Z2780 117),(R (R Z4725 u63 63) u124 124)⟩,⟨⟨(R u15 Z716 15),(R Z6638 u46 46),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1799,(R Z7424 u94 94),Z1799,Z1799⟩,(R Z3073 u64 64),(R (R (R Z5259 u39 39) u43 43) u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5573,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),Z6938,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2180,Z7673,Z2180,Z2180⟩,Z3776⟩,⟨⟨(R u78 Z268 78),Z6006,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1219 96),Z7101,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2660,(R Z4346 u91 91)⟩,⟨⟨(R u4 Z555 4),Z6354,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u62 Z1518 62),(R Z7255 u94 94),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2881 u54 54) u64 64),Z5084⟩,⟨⟨Z833,Z6734,Z833,Z833⟩,⟨(R u68 Z1848 68),Z7453,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128),(R Z5306 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z5731 u39 39) u45 45) u63 63) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R Z6978 u46 46),Z1115,Z1115⟩,⟨Z2242,(R Z7739 u94 94),Z2242,Z2242⟩,Z3839⟩,⟨⟨(R u4 Z347 4),Z6077,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,Z7139,Z1288,Z1288⟩,Z2683,(R (R Z4536 u39 39) u103 103)⟩,⟨⟨(R u78 Z631 78),(R Z6434 u46 46),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7298,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u121 Z2936 121),(R Z5148 u43 43)⟩,⟨⟨Z901,Z6781,Z901,Z901⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z7481,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,Z3385,(R (R Z5369 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5780 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,Z7010,Z1156,Z1156⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z7806,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,Z4122⟩,⟨⟨(R u1 Z392 1),Z6170,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z7189,Z1346,Z1346⟩,(R u53 Z2729 53),Z4674⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z6538 u94 94),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1726,Z7377,Z1726,Z1726⟩,(R u62 (R u57 Z2952 57) 62),(R (R Z5197 u39 39) u103 103)⟩,⟨⟨Z966,Z6869,Z966,Z966⟩,⟨(R u57 Z2091 57),(R Z7553 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3505,(R Z5411 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5532 u39 39) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z6917,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2162 u46 46),Z7618,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3613⟩,⟨⟨(R u65 Z208 65),Z5958,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1192,(R Z7072 u94 94),Z1192,Z1192⟩,Z2599,(R Z4250 u63 63)⟩,⟨⟨(R u78 Z485 78),Z6298,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1469 u61 61),Z7227,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2806,(R Z5065 u45 45)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z6658 u46 46),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1815,(R Z7430 u46 46),Z1815,Z1815⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z5264 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5585 u63 63) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z6944,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2186,(R Z7688 u94 94),Z2186,Z2186⟩,Z3786⟩,⟨⟨Z310,Z6030,Z310,Z310⟩,⟨(R u96 Z1228 96),Z7113,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2666,(R (R Z4368 u63 63) u91 91)⟩,⟨⟨(R u4 Z563 4),Z6378,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1565 15),Z7263,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u128 Z2902 128),(R (R (R Z5091 u39 39) u91 91) u103 103)⟩,⟨⟨(R u65 Z849 65),Z6746,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z7461,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3337,(R (R (R Z5316 u39 39) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5742 u39 39) u63 63) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u94 94),Z6986,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2272,(R Z7757 u94 94),Z2272,Z2272⟩,Z3860⟩,⟨⟨(R u68 Z361 68),Z6094,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,Z7158,Z1305,Z1305⟩,Z2693,(R (R (R Z4544 u39 39) u103 103) u124 124)⟩,⟨⟨(R u78 Z635 78),Z6462,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z7305,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R u121 Z2940 121),(R Z5161 u43 43)⟩,⟨⟨Z913,Z6787,Z913,Z913⟩,⟨(R u38 Z2042 38),Z7501,(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3417,(R Z5379 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5790 u43 43) u45 45),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1162,(R Z7023 u46 46),Z1162,Z1162⟩,⟨(R u48 Z2472 48),Z7821,(R u48 Z2472 48),(R u48 Z2472 48)⟩,(R (R Z4146 u39 39) u103 103)⟩,⟨⟨(R u65 Z424 65),Z6202,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z7193,Z1358,Z1358⟩,(R u117 Z2737 117),(R Z4689 u63 63)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z6554 u46 46) u94 94),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1741,Z7399,Z1741,Z1741⟩,(R u121 Z2981 121),Z5203⟩,⟨⟨Z970,Z6889,Z970,Z970⟩,⟨(R u121 Z2117 121),(R Z7568 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3547,(R (R Z5430 u63 63) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5537 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),Z6926,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2167,Z7638,Z2167,Z2167⟩,Z3642⟩,⟨⟨(R u65 Z218 65),Z5974,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1205,Z7076,Z1205,Z1205⟩,Z2608,(R Z4302 u124 124)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6314,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1495 u94 94),(R Z7234 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u117 Z2833 117),(R Z5072 u63 63)⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z6694 u46 46),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u4 Z1827 4),Z7438,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z5279 u43 43)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5713 u39 39) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z6964,Z1088,Z1088⟩,⟨Z2224,Z7699,Z2224,Z2224⟩,Z3823⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z6046,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z7122,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2671,Z4398⟩,⟨⟨(R u68 Z577 68),Z6402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1583 96),Z7276,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2908,(R Z5106 u43 43)⟩,⟨⟨Z882,Z6752,Z882,Z882⟩,⟨(R u68 Z1863 68),Z7468,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3353,Z5330⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5755 u43 43),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1128 u94 94),(R (R Z6997 u46 46) u94 94),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7776,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3873⟩,⟨⟨(R u68 Z371 68),Z6122,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,Z7173,Z1328,Z1328⟩,Z2705,(R Z4579 u124 124)⟩,⟨⟨(R u78 Z682 78),(R Z6478 u46 46),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u1 Z1663 1),Z7337,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2944 121),(R Z5180 u124 124)⟩,⟨⟨Z917,Z6800,Z917,Z917⟩,⟨(R u48 Z2047 48),Z7516,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3430,(R (R Z5389 u43 43) u63 63)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5795 u43 43) u45 45) u63 63),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,Z7041,Z1172,Z1172⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7838 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z4172⟩,⟨⟨(R u65 Z431 65),(R Z6218 u46 46),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1396,(R Z7198 u46 46),Z1396,Z1396⟩,(R u117 Z2741 117),Z4694⟩,⟨⟨(R u15 Z708 15),Z6594,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1761 u102 102),Z7409,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z3001 57),(R (R (R Z5211 u39 39) u91 91) u103 103)⟩,⟨⟨(R u4 Z980 4),Z6901,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2125 121),Z7582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3574,(R (R (R (R Z5463 u39 39) u63 63) u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5495 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z6907 u94 94),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2138,(R (R Z7593 u46 46) u94 94),Z2138,Z2138⟩,Z3585⟩,⟨⟨Z175,(R (R Z5825 u45 45) u124 124),Z175,Z175⟩,⟨Z1178,Z7056,Z1178,Z1178⟩,(R u121 (R u117 Z2551 117) 121),(R Z4194 u91 91)⟩,⟨⟨Z464,(R Z6254 u94 94),Z464,Z464⟩,⟨Z1418,Z7215,Z1418,Z1418⟩,(R u117 Z2748 117),(R Z4708 u63 63)⟩,⟨⟨(R u15 Z713 15),Z6622,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1789 u43 43),Z7418,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u121 Z3039 121),(R Z5232 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),Z6935,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2177,(R Z7656 u46 46),Z2177,Z2177⟩,Z3726⟩,⟨⟨(R Z249 u14 14),Z5994,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1213 96),(R Z7091 u46 46),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2623,(R Z4314 u91 91)⟩,⟨⟨(R u4 Z548 4),(R Z6334 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,Z7246,Z1505,Z1505⟩,Z2859,(R Z5080 u45 45)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6725,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1836 4),(R Z7448 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u128 Z3246 128),Z5299⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z5724 u39 39) u43 43) u63 63) u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R Z6972 u94 94),Z1105,Z1105⟩,⟨Z2239,Z7725,Z2239,Z2239⟩,Z3830⟩,⟨⟨(R u4 Z341 4),Z6066,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z7131 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2678,(R (R (R Z4520 u39 39) u43 43) u103 103)⟩,⟨⟨(R u68 Z590 68),Z6422,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1638 96),(R Z7288 u46 46),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u121 Z2932 121),(R (R Z5142 u39 39) u103 103)⟩,⟨⟨Z895,Z6767,Z895,Z895⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z7475 u46 46),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3375,(R (R Z5363 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5776 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,Z7004,Z1146,Z1146⟩,⟨Z2346,Z7789,Z2346,Z2346⟩,Z3878⟩,⟨⟨Z384,Z6146,Z384,Z384⟩,⟨Z1338,Z7182,Z1338,Z1338⟩,(R Z2717 u124 124),(R (R Z4617 u43 43) u63 63)⟩,⟨⟨(R u78 Z691 78),(R Z6518 u46 46),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),(R Z7356 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2949 57),(R (R Z5191 u63 63) u124 124)⟩,⟨⟨Z942,Z6837,Z942,Z942⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z7527 u46 46) u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3493,(R Z5407 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5502 u63 63) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z6912,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2157 u46 46),Z7603,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3596⟩,⟨⟨(R u65 Z202 65),(R (R Z5861 u63 63) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,Z7069,Z1182,Z1182⟩,(R Z2582 u54 54),Z4230⟩,⟨⟨(R u78 Z473 78),(R Z6278 u46 46),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z7221,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u117 Z2783 117),(R (R Z4727 u63 63) u124 124)⟩,⟨⟨(R u15 Z717 15),Z6646,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1805,Z7425,Z1805,Z1805⟩,(R Z3074 u64 64),(R (R (R Z5260 u39 39) u45 45) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5574 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),Z6940,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2183,(R Z7674 u46 46),Z2183,Z2183⟩,Z3778⟩,⟨⟨(R Z277 u102 102),Z6010,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 Z1222 96),Z7105,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2661,(R Z4354 u91 91)⟩,⟨⟨(R u4 Z557 4),Z6358,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7257,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R (R Z2883 u54 54) u64 64),(R Z5085 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6736,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),Z7455,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3317,(R Z5309 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5738 u39 39) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,Z6980,Z1118,Z1118⟩,⟨(R u48 Z2254 48),(R Z7748 u94 94),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3854⟩,⟨⟨(R u4 Z351 4),Z6078,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,Z7143,Z1299,Z1299⟩,Z2684,(R (R Z4538 u39 39) u103 103)⟩,⟨⟨(R u78 Z632 78),Z6442,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7299,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u121 Z2937 121),(R Z5156 u63 63)⟩,⟨⟨Z905,Z6782,Z905,Z905⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z7484 u46 46),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,Z3412,(R (R (R Z5370 u39 39) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5782 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z7014,Z1158,Z1158⟩,⟨(R u48 (R u47 Z2459 47) 48),Z7810,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z4127⟩,⟨⟨(R u1 Z396 1),Z6174,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1347,Z7190,Z1347,Z1347⟩,(R u53 Z2732 53),Z4676⟩,⟨⟨(R u78 Z700 78),(R Z6542 u94 94),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u38 Z1729 38),Z7383,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u62 (R u57 Z2953 57) 62),(R Z5199 u43 43)⟩,⟨⟨(R Z967 u91 91),Z6872,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2093 57),Z7555,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3531,(R Z5412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5533 u39 39) u43 43) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z6920,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2163,Z7621,Z2163,Z2163⟩,Z3620⟩,⟨⟨(R u65 Z212 65),Z5962,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1195,Z7073,Z1195,Z1195⟩,Z2602,(R Z4252 u63 63)⟩,⟨⟨Z490,Z6302,Z490,Z490⟩,⟨(R Z1470 u61 61),Z7229,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u53 Z2807 53),Z5068⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z6666,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1818,Z7432,Z1818,Z1818⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R Z5267 u39 39) u63 63) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5708 u39 39) u43 43) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z6953,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2187,(R Z7691 u94 94),Z2187,Z2187⟩,Z3789⟩,⟨⟨(R Z328 u79 79),Z6034,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1231,(R Z7114 u46 46),Z1231,Z1231⟩,Z2667,(R (R Z4378 u39 39) u103 103)⟩,⟨⟨(R u4 Z564 4),Z6382,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1567 15),Z7266,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u128 Z2903 128),(R (R Z5101 u63 63) u91 91)⟩,⟨⟨(R u65 Z851 65),Z6748,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z7462,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3341,(R (R Z5324 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z5743 u39 39) u103 103),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1125,Z6990,Z1125,Z1125⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z7759 u46 46) u94 94),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3861⟩,⟨⟨(R u68 Z365 68),Z6110,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,Z7161,Z1310,Z1310⟩,Z2695,(R (R (R Z4550 u39 39) u63 63) u103 103)⟩,⟨⟨(R Z651 u79 79),Z6469,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7320,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u121 Z2941 121),(R (R Z5162 u43 43) u124 124)⟩,⟨⟨Z914,(R Z6789 u46 46),Z914,Z914⟩,⟨(R u48 (R u38 Z2044 38) 48),Z7510,(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,Z3418,(R (R Z5382 u43 43) u45 45)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5791 u43 43) u45 45),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1163,Z7025,Z1163,Z1163⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z7825,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z4150⟩,⟨⟨(R u65 Z427 65),Z6206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,Z7194,Z1363,Z1363⟩,(R u117 Z2738 117),(R Z4690 u63 63)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z6562 u94 94),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1746,Z7400,Z1746,Z1746⟩,(R u121 Z2982 121),(R Z5205 u124 124)⟩,⟨⟨(R u4 Z973 4),Z6892,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2119 121),(R Z7574 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3548,(R (R (R (R Z5456 u39 39) u45 45) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5538 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R Z6928 u46 46),Z1018,Z1018⟩,⟨Z2173,Z7641,Z2173,Z2173⟩,Z3649⟩,⟨⟨(R u65 Z219 65),Z5978,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),Z7077,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2609,(R Z4309 u63 63)⟩,⟨⟨(R Z543 u91 91),Z6318,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1496 u94 94),Z7236,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u117 Z2836 117),(R Z5073 u91 91)⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z6714,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u4 Z1828 4),Z7439,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z5286 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5714 u39 39) u103 103) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z6965,Z1090,Z1090⟩,⟨Z2225,Z7703,Z2225,Z2225⟩,Z3826⟩,⟨⟨Z334,Z6050,Z334,Z334⟩,⟨(R u57 Z1248 57),Z7123,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2672,Z4406⟩,⟨⟨(R u68 Z580 68),Z6406,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1588 96),Z7278,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u57 Z2921 57),(R Z5107 u45 45)⟩,⟨⟨Z885,Z6755,Z885,Z885⟩,⟨(R u68 Z1864 68),Z7469,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3355,(R Z5331 u43 43)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5756 u43 43),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R Z6999 u94 94),Z1129,Z1129⟩,⟨Z2330,Z7782,Z2330,Z2330⟩,Z3874⟩,⟨⟨(R u68 Z372 68),Z6126,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,Z7176,Z1329,Z1329⟩,(R Z2713 u124 124),(R (R Z4590 u43 43) u45 45)⟩,⟨⟨(R u78 Z683 78),Z6486,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z7338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2945 121),(R Z5182 u63 63)⟩,⟨⟨Z935,Z6816,Z935,Z935⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R Z7518 u46 46),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,Z3481,(R Z5392 u45 45)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5802 u43 43),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1174,Z7042,Z1174,Z1174⟩,(R u57 (R u53 Z2525 53) 57),Z4175⟩,⟨⟨Z436,Z6226,Z436,Z436⟩,⟨Z1398,Z7200,Z1398,Z1398⟩,(R u117 Z2742 117),(R Z4698 u124 124)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z6602,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1762,Z7411,Z1762,Z1762⟩,(R u57 Z3003 57),(R (R Z5213 u43 43) u91 91)⟩,⟨⟨(R u4 Z982 4),Z6902,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2126 121),Z7586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3575,(R (R Z5472 u63 63) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5496 u91 91) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z6908,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2140,(R Z7595 u94 94),Z2140,Z2140⟩,Z3586⟩,⟨⟨(R u1 Z176 1),Z5853,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,Z7062,Z1179,Z1179⟩,Z2560,Z4198⟩,⟨⟨(R Z465 u14 14),Z6262,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1420 u32 32),(R Z7217 u94 94),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u117 Z2751 117),(R Z4718 u63 63)⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z6630,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1793,Z7421,Z1793,Z1793⟩,Z3067,(R Z5234 u63 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5550 u63 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R Z6936 u94 94),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2178,Z7661,Z2178,Z2178⟩,Z3756⟩,⟨⟨(R u78 Z256 78),Z5998,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1216 96),(R Z7097 u94 94),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2635,(R (R (R Z4326 u39 39) u91 91) u103 103)⟩,⟨⟨(R u4 Z551 4),Z6342,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u62 Z1507 62),(R Z7248 u94 94),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2878,Z5082⟩,⟨⟨Z811,Z6729,Z811,Z811⟩,⟨(R u4 Z1837 4),(R (R Z7449 u46 46) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z3263 u111 111),(R Z5302 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5728 u39 39) u45 45) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,Z6976,Z1108,Z1108⟩,⟨(R Z2240 u111 111),(R Z7735 u94 94),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3833⟩,⟨⟨(R u4 Z345 4),Z6070,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z7133 u46 46) u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2679,(R (R (R Z4524 u39 39) u45 45) u103 103)⟩,⟨⟨(R u68 Z592 68),Z6426,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7295,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u121 Z2933 121),(R (R (R Z5145 u39 39) u103 103) u124 124)⟩,⟨⟨Z897,Z6770,Z897,Z897⟩,⟨(R u38 Z1931 38),Z7477,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3376,(R (R (R Z5364 u39 39) u43 43) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5778 u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R Z7005 u46 46),Z1151,Z1151⟩,⟨(R Z2347 u111 111),(R Z7792 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3879⟩,⟨⟨Z387,(R Z6154 u46 46),Z387,Z387⟩,⟨(R Z1339 u94 94),(R Z7184 u46 46),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2718 u124 124),(R (R Z4619 u43 43) u63 63)⟩,⟨⟨(R u78 Z693 78),Z6526,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,Z7362,Z1706,Z1706⟩,(R u57 Z2950 57),(R Z5193 u91 91)⟩,⟨⟨Z956,(R Z6842 u94 94),Z956,Z956⟩,⟨(R (R Z2082 u102 102) u112 112),Z7533,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3495,Z5408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5505 u63 63) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z6913 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2159 u46 46),Z7606,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3601⟩,⟨⟨(R u65 Z206 65),(R (R Z5867 u63 63) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1186,Z7070,Z1186,Z1186⟩,(R Z2585 u54 54),Z4234⟩,⟨⟨Z476,Z6286,Z476,Z476⟩,⟨Z1447,Z7222,Z1447,Z1447⟩,(R u117 Z2786 117),(R Z5058 u91 91)⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z6653,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z1813 u103 103),Z7428,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z3075 u64 64),(R (R Z5262 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5576 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),Z6941,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2184,Z7676,Z2184,Z2184⟩,Z3780⟩,⟨⟨Z281,(R Z6014 u46 46),Z281,Z281⟩,⟨(R u96 Z1223 96),Z7107,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2663,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z6362 u94 94),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,Z7259,Z1553,Z1553⟩,(R u128 Z2894 128),(R Z5087 u63 63)⟩,⟨⟨(R u65 Z843 65),Z6740,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z7457 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3321,(R (R Z5311 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5739 u39 39) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,Z6983,Z1121,Z1121⟩,⟨(R Z2266 u43 43),(R Z7754 u94 94),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3858⟩,⟨⟨(R u4 Z352 4),Z6082,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,Z7146,Z1300,Z1300⟩,Z2689,(R (R Z4540 u39 39) u103 103)⟩,⟨⟨(R u78 Z633 78),(R Z6454 u94 94),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1649 96),Z7301,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u121 Z2938 121),(R (R Z5157 u43 43) u45 45)⟩,⟨⟨Z908,Z6784,Z908,Z908⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z7491 u94 94),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,Z3413,(R (R (R Z5372 u39 39) u63 63) u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5783 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,Z7017,Z1160,Z1160⟩,⟨(R u48 (R u47 Z2461 47) 48),Z7818,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u65 Z415 65),Z6182,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z7191,Z1349,Z1349⟩,(R u53 Z2735 53),Z4678⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z6546 u94 94),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1736,Z7386,Z1736,Z1736⟩,(R u57 Z2954 57),(R Z5200 u45 45)⟩,⟨⟨(R Z968 u91 91),Z6884,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2112 121),(R Z7562 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3540,(R (R (R Z5420 u39 39) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5534 u39 39) u45 45) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z6921,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2164,(R Z7628 u46 46),Z2164,Z2164⟩,Z3637⟩,⟨⟨(R u65 Z213 65),Z5966,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1198,Z7074,Z1198,Z1198⟩,Z2605,(R Z4256 u91 91)⟩,⟨⟨Z493,Z6306,Z493,Z493⟩,⟨(R Z1472 u61 61),Z7232,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u53 Z2810 53),Z5069⟩,⟨⟨(R u15 Z722 15),(R Z6674 u46 46),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1822 4),(R Z7434 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 (R u117 Z3149 117) 121),Z5273⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5709 u39 39) u45 45) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z6957,Z1076,Z1076⟩,⟨Z2188,(R (R Z7693 u46 46) u94 94),Z2188,Z2188⟩,Z3799⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z6038,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,Z7116,Z1235,Z1235⟩,Z2668,(R (R Z4380 u39 39) u103 103)⟩,⟨⟨(R u4 Z566 4),(R Z6386 u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1570 15),(R Z7268 u46 46),(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2904,(R (R Z5104 u39 39) u103 103)⟩,⟨⟨Z859,Z6749,Z859,Z859⟩,⟨(R u68 Z1860 68),(R Z7464 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3351,(R (R Z5326 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z5747 u39 39) u103 103) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1126 u94 94),(R Z6992 u94 94),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7761 u94 94),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3866⟩,⟨⟨(R u68 Z366 68),Z6114,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,Z7165,Z1311,Z1311⟩,Z2698,(R (R (R Z4552 u39 39) u63 63) u103 103)⟩,⟨⟨(R u78 Z679 78),Z6470,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z7330,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u121 Z2942 121),(R (R Z5164 u43 43) u63 63)⟩,⟨⟨Z915,Z6791,Z915,Z915⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z7512 u94 94),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,Z3420,(R Z5385 u43 43)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5792 u43 43) u45 45),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,Z7029,Z1165,Z1165⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7833 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z4158 u45 45)⟩,⟨⟨(R u65 Z428 65),Z6210,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,Z7196,Z1367,Z1367⟩,(R u117 Z2739 117),(R Z4691 u63 63)⟩,⟨⟨(R u15 Z706 15),Z6570,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1752,(R Z7401 u94 94),Z1752,Z1752⟩,(R (R Z2998 u124 124) u126 126),(R Z5207 u63 63)⟩,⟨⟨(R u4 Z976 4),Z6895,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2121 121),Z7576,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3550,(R (R (R Z5458 u39 39) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5539 u39 39) u103 103) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),Z6930,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2174,(R Z7643 u94 94),Z2174,Z2174⟩,Z3651⟩,⟨⟨Z225,Z5982,Z225,Z225⟩,⟨(R Z1208 u32 32),Z7080,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2610,(R Z4310 u63 63)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6322,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),(R Z7238 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u117 Z2843 117),(R (R Z5077 u39 39) u103 103)⟩,⟨⟨Z758,Z6716,Z758,Z758⟩,⟨(R u4 Z1831 4),Z7442,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z5287 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5716 u39 39) u63 63) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,Z6966,Z1093,Z1093⟩,⟨(R Z2236 u111 111),Z7712,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3827⟩,⟨⟨(R u4 Z335 4),Z6054,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z7124 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2673,(R Z4410 u124 124)⟩,⟨⟨(R u68 Z581 68),(R Z6410 u94 94),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R Z7279 u46 46),Z1594,Z1594⟩,(R u57 Z2926 57),Z5111⟩,⟨⟨Z888,Z6758,Z888,Z888⟩,⟨Z1871,(R Z7470 u46 46),Z1871,Z1871⟩,Z3357,(R Z5332 u45 45)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5765 u45 45) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,Z7001,Z1134,Z1134⟩,⟨(R Z2342 u111 111),(R Z7783 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3875⟩,⟨⟨(R u68 Z373 68),(R Z6130 u94 94),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1335 u94 94),(R Z7178 u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R Z2714 u124 124),(R Z4600 u43 43)⟩,⟨⟨(R u78 Z685 78),(R Z6494 u94 94),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1692 65),Z7347,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2946,Z5183⟩,⟨⟨Z938,Z6823,Z938,Z938⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z7520,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,Z3488,Z5403⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5803 u43 43),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1175,Z7044,Z1175,Z1175⟩,(R u121 (R u117 Z2538 117) 121),(R Z4178 u124 124)⟩,⟨⟨Z440,Z6234,Z440,Z440⟩,⟨Z1403,Z7204,Z1403,Z1403⟩,(R u117 Z2744 117),(R Z4705 u63 63)⟩,⟨⟨(R u15 Z710 15),Z6606,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1763 u102 102),Z7412,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z3014 57),(R (R Z5219 u91 91) u124 124)⟩,⟨⟨(R u4 Z984 4),Z6904,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2128 121),(R Z7588 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3577,(R (R Z5476 u43 43) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5498 u63 63) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z6909,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2145,Z7599,Z2145,Z2145⟩,Z3589⟩,⟨⟨(R u1 Z180 1),(R Z5854 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,Z7066,Z1180,Z1180⟩,Z2576,(R (R Z4210 u39 39) u103 103)⟩,⟨⟨(R Z466 u14 14),Z6266,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1431 96),Z7219,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u117 Z2752 117),(R Z4720 u63 63)⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z6634,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1794,Z7423,Z1794,Z1794⟩,Z3072,(R (R Z5258 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5556 u43 43) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),Z6937,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2179,Z7667,Z2179,Z2179⟩,Z3762⟩,⟨⟨(R u78 Z262 78),Z6002,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1217 96),Z7098,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2646,(R (R (R Z4328 u39 39) u91 91) u103 103)⟩,⟨⟨(R u4 Z554 4),Z6350,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u62 Z1509 62),(R Z7251 u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2880 u54 54) u64 64),Z5083⟩,⟨⟨(R u1 Z814 1),Z6733,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z7451 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u128 (R u96 Z3299 96) 128),Z5303⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z5729 u39 39) u45 45) u103 103) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,Z6977,Z1114,Z1114⟩,⟨(R Z2241 u111 111),(R (R Z7737 u46 46) u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3837⟩,⟨⟨(R u4 Z346 4),Z6074,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u91 91),(R Z7135 u94 94),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2680,(R (R Z4530 u39 39) u103 103)⟩,⟨⟨Z599,Z6430,Z599,Z599⟩,⟨(R u96 Z1640 96),Z7296,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 Z2934 121),(R (R (R Z5147 u39 39) u63 63) u103 103)⟩,⟨⟨Z899,Z6780,Z899,Z899⟩,⟨(R u38 Z1937 38),(R Z7479 u46 46),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3378,(R (R (R Z5365 u39 39) u45 45) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5779,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,Z7007,Z1155,Z1155⟩,⟨(R u78 Z2381 78),Z7803,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3881⟩,⟨⟨(R u1 Z389 1),Z6162,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),Z7186,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u53 Z2728 53),(R (R Z4646 u45 45) u63 63)⟩,⟨⟨(R u78 Z696 78),(R Z6534 u94 94),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1712,Z7364,Z1712,Z1712⟩,(R u62 (R u57 Z2951 57) 62),Z5194⟩,⟨⟨(R Z964 u91 91),Z6857,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2083,Z7540,Z2083,Z2083⟩,Z3498,(R Z5409 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5507 u63 63) u91 91) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z6915,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2161 u46 46),Z7616,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3603⟩,⟨⟨(R u65 Z207 65),Z5954,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1189,Z7071,Z1189,Z1189⟩,Z2598,(R Z4242 u124 124)⟩,⟨⟨(R u78 Z478 78),Z6294,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1450,Z7225,Z1450,Z1450⟩,(R (R Z2805 u102 102) u126 126),(R Z5064 u43 43)⟩,⟨⟨(R u15 Z719 15),Z6654,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1814 u103 103),Z7429,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3076,(R (R Z5263 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5583 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R Z6942 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2185,Z7680,Z2185,Z2185⟩,Z3784⟩,⟨⟨(R Z304 u39 39),Z6022,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1226 96),Z7112,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2665,(R (R Z4366 u63 63) u91 91)⟩,⟨⟨(R u4 Z561 4),Z6370,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1564,(R Z7261 u46 46),Z1564,Z1564⟩,(R u128 Z2900 128),(R Z5088 u91 91)⟩,⟨⟨(R u65 Z845 65),Z6742,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),Z7459,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3331,(R Z5313 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5740 u39 39) u103 103) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u94 94),Z6984,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2270,(R (R Z7755 u46 46) u94 94),Z2270,Z2270⟩,Z3859⟩,⟨⟨(R u4 Z353 4),(R Z6086 u46 46),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,Z7152,Z1302,Z1302⟩,Z2690,(R (R (R Z4542 u39 39) u103 103) u124 124)⟩,⟨⟨(R u78 Z634 78),Z6458,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7303 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u121 Z2939 121),(R Z5160 u43 43)⟩,⟨⟨Z911,Z6785,Z911,Z911⟩,⟨Z2030,Z7499,Z2030,Z2030⟩,Z3415,Z5378⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5787 u63 63) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,Z7022,Z1161,Z1161⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z7819 u46 46),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z4134⟩,⟨⟨(R u65 Z418 65),(R Z6194 u94 94),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1350,(R Z7192 u94 94),Z1350,Z1350⟩,(R (R (R u53 Z2736 53) u54 54) u61 61),(R Z4682 u124 124)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z6550 u94 94),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1740,Z7398,Z1740,Z1740⟩,(R u121 Z2980 121),Z5202⟩,⟨⟨(R Z969 u91 91),Z6886,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2115 121),Z7567,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3546,(R (R Z5428 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5536 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z6923,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2166,Z7637,Z2166,Z2166⟩,Z3641⟩,⟨⟨(R u65 Z214 65),Z5970,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),Z7075,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2607,(R (R Z4270 u39 39) u103 103)⟩,⟨⟨(R Z517 u43 43),(R Z6310 u94 94),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1473 u61 61),Z7233,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u53 Z2819 53),(R Z5070 u124 124)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z6682,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u4 Z1825 4),Z7435,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z5277 u43 43) u45 45)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5711 u39 39) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z6961 u94 94),Z1087,Z1087⟩,⟨Z2223,(R Z7695 u94 94),Z2223,Z2223⟩,Z3801⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z6042,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),Z7119,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2669,Z4382⟩,⟨⟨(R u68 Z574 68),Z6394,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1581 96),Z7272,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u128 Z2905 128),Z5105⟩,⟨⟨Z864,Z6751,Z864,Z864⟩,⟨(R u68 Z1862 68),Z7466,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3352,(R (R Z5329 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R (R Z5751 u39 39) u63 63) u103 103) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1127 u94 94),(R Z6995 u94 94),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7770,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3868⟩,⟨⟨(R u68 Z367 68),Z6118,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,(R Z7168 u46 46),Z1316,Z1316⟩,Z2704,(R Z4578 u124 124)⟩,⟨⟨(R u78 Z680 78),Z6474,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1659,Z7332,Z1659,Z1659⟩,(R u121 Z2943 121),(R Z5167 u45 45)⟩,⟨⟨Z916,Z6798,Z916,Z916⟩,⟨(R u38 Z2046 38),Z7513,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3422,(R Z5386 u43 43)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5793 u43 43) u45 45) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1169,Z7038,Z1169,Z1169⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7835,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z4166⟩,⟨⟨(R u65 Z430 65),Z6212,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z7197,Z1394,Z1394⟩,(R u117 Z2740 117),(R Z4692 u63 63)⟩,⟨⟨(R u15 Z707 15),Z6578,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1760 u102 102),Z7405,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2999,(R Z5208 u91 91)⟩,⟨⟨(R u4 Z978 4),Z6899,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2123 121),(R Z7578 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3566,(R (R (R Z5460 u39 39) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5541 u39 39) u63 63) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z6933,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2175,(R Z7646 u94 94),Z2175,Z2175⟩,Z3675⟩,⟨⟨Z228,Z5986,Z228,Z228⟩,⟨(R u96 Z1210 96),Z7086,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2611,(R Z4311 u63 63)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6326,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),Z7239,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u117 Z2845 117),Z5078⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6719,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u4 Z1833 4),(R Z7444 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u128 Z3242 128),(R (R Z5289 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5719 u39 39) u43 43) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1101 u54 54),(R Z6967 u46 46),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2237 u111 111),Z7718,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3828⟩,⟨⟨(R u4 Z339 4),Z6058,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z7126,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2674,(R Z4418 u63 63)⟩,⟨⟨(R u68 Z587 68),Z6414,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1605 u79 79) u91 91),Z7281,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R (R u57 Z2929 57) u61 61),(R Z5112 u124 124)⟩,⟨⟨Z890,(R Z6760 u46 46),Z890,Z890⟩,⟨(R u117 Z1914 117),Z7472,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3359,Z5336⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5774,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1135,Z7002,Z1135,Z1135⟩,⟨(R Z2344 u111 111),Z7785,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3876⟩,⟨⟨(R u68 Z378 68),Z6138,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1336 u94 94),Z7179,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2715,(R Z4604 u43 43)⟩,⟨⟨(R u78 Z687 78),Z6502,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),Z7351,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 (R u57 Z2947 57) 62),(R Z5184 u124 124)⟩,⟨⟨Z940,Z6827,Z940,Z940⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z7522 u94 94),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,Z3489,Z5404⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5806 u43 43) u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,Z7047,Z1176,Z1176⟩,(R u121 (R u117 Z2544 117) 121),(R Z4186 u63 63)⟩,⟨⟨(R Z461 u14 14),Z6242,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1404,(R Z7205 u94 94),Z1404,Z1404⟩,(R u117 Z2745 117),(R Z4706 u63 63)⟩,⟨⟨(R u15 Z711 15),Z6610,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1765,Z7416,Z1765,Z1765⟩,(R u121 Z3036 121),(R (R Z5221 u63 63) u91 91)⟩,⟨⟨(R u4 Z986 4),Z6905,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2131,(R Z7589 u94 94),Z2131,Z2131⟩,Z3581,(R (R Z5477 u43 43) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20759 ok20759)
