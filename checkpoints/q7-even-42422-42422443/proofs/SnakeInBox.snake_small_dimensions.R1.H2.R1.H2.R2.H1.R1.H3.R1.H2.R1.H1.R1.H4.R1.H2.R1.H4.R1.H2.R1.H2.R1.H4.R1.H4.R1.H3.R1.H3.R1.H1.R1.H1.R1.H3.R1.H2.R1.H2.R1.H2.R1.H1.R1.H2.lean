import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25304 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144013270325116980) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 112158508154934) (lf 15637815465) (lf 15637815465)) (node (lf 114912858267791) (lf 1022425977399590938) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 1153035867104346182) (lf 958563) (lf 958563))) (node (node (lf 13624270987) (lf 139646903238746) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 1008908578629353530) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 936849886958714892) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902529086)) (node (node (lf 954846693886673028) (lf 963857187716382750) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107381) (lf 963886876543598676) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701903) (lf 882786897133862932) (lf 69825498701903) (lf 69825498701903)) (lf 3408183)) (node (node (lf 10551960982613777367054) (lf 963865983809404974) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 127008023109831) (lf 1035951067114553440) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659625) (lf 1153049059096592422) (lf 128108608659625) (lf 128108608659625)) (lf 3375473))) (node (node (node (lf 1335443) (lf 102263507877946) (lf 1335443) (lf 1335443)) (node (lf 12684976269) (lf 1035945568885194806) (lf 12684976269) (lf 12684976269)) (node (lf 114912858317001) (lf 15235219550) (lf 114912858317001) (lf 114912858317001)) (lf 2023635)) (node (node (lf 113811198713999) (lf 9060712568) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973625493) (lf 963882478765523020) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 828744804337893390) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17249059040)) (node (node (lf 1677910037) (lf 1035914783767707678) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 1035944470850093140) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338129) (lf 891813891356016662) (lf 6510338129) (lf 6510338129)) (lf 3195205)) (node (node (lf 15033680024) (lf 1026916380874407982) (lf 15033680024) (lf 15033680024)) (node (lf 13490512069) (lf 1144040757646000230) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 1153049059767681072) (lf 614443) (lf 614443)) (lf 3473785))) (node (node (node (lf 1237127) (lf 113258758094926) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 8322416694) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 140752723673156) (lf 6107586579) (lf 6107586579)) (lf 8389566517)) (node (node (lf 9731956877) (lf 927828389891850270) (lf 9731956877) (lf 9731956877)) (node (lf 101716906541208) (lf 112158508515404) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905638600) (lf 1153024868229808142) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3162383)) (node (node (lf 6107389979) (lf 95665028251694) (lf 6107389979) (lf 6107389979)) (node (lf 175926021685296) (lf 9371954913417183887446) (lf 175926021685296) (lf 175926021685296)) (node (lf 107598678076773038304280644) (lf 972878684917268506) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359063)) (node (node (lf 125906229436579) (lf 918833288352202804) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980235) (lf 1022398488803180558) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 140751448506448) (lf 7584194661) (lf 7584194661)) (lf 3539327))) (node (node (node (lf 1253521) (lf 1144030862511161428) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 954865383100809274) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 6936642381429482881036) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 14161191059) (lf 918821192918990878) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 1026933971449757774) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1024091) (lf 828759098391920660) (lf 1024091) (lf 1024091)) (lf 3522847)) (node (node (lf 172045) (lf 918829989548884014) (lf 172045) (lf 172045)) (node (lf 125908377182403) (lf 1035953265466703962) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 1153049058291286042) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 1026919679409291316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 124804502634516) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735119) (lf 1153049060572987452) (lf 8523735119) (lf 8523735119)) (lf 95666437832750)))) (node (node (node (node (lf 548883) (lf 117656670355510) (lf 548883) (lf 548883)) (node (lf 3959775267) (lf 113257214492726) (lf 3959775267) (lf 3959775267)) (node (lf 8781587041621250719886) (lf 137999044821018) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 8560262142076933308496) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 123154228707424) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 102262903799866) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 7010609501709550452748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304358953199)) (node (node (lf 47832447049751) (lf 9371909846634584522782) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 116555749474388) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938719) (lf 1153040261795479572) (lf 52232909938719) (lf 52232909938719)) (lf 3391803)) (node (node (lf 12819095707) (lf 963865986091106350) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489772093574) (lf 1144037459111149664) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1049465172316979368) (lf 972878686393663536) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023))) (node (node (node (lf 172037) (lf 963882479369502796) (lf 172037) (lf 172037)) (node (lf 15906250893) (lf 123151745499190) (lf 15906250893) (lf 15906250893)) (node (lf 123709085573265) (lf 1022424880169648188) (lf 123709085573265) (lf 123709085573265)) (lf 2056371)) (node (node (lf 113811198828687) (lf 783713200205316126) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 112158239834188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 828747003361181710) (lf 66526426882133) (lf 66526426882133)) (lf 3293443)) (node (node (lf 1253527) (lf 1144001175227400222) (lf 1253527) (lf 1253527)) (node (lf 69823216672799) (lf 116556555026516) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272273) (lf 8560136009401529499670) (lf 15101272273) (lf 15101272273)) (lf 3211591)) (node (node (lf 1335331) (lf 1144009971320422446) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 1022395190134030348) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 140750106329148) (lf 1941707) (lf 1941707)) (lf 3375485))) (node (node (node (lf 204817) (lf 113258624057422) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169870) (lf 7600977394952135344186) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 140752723689542) (lf 14430134467) (lf 14430134467)) (lf 16443547829)) (node (node (lf 1187981) (lf 1035914782559354910) (lf 1187981) (lf 1187981)) (node (lf 12416516248) (lf 8265096221399022469198) (lf 12416516248) (lf 12416516248)) (node (lf 1008925627905540248) (lf 882783598598979598) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178773)) (node (node (lf 102815008776331) (lf 7600896323561772761134) (lf 102815008776331) (lf 102815008776331)) (node (lf 4765294659) (lf 1035945569556414550) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 846761398649716762) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178841)) (node (node (lf 15369412773) (lf 954862083089530932) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 1022424877082640398) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 17181376606) (lf 8389501005) (lf 8389501005)) (lf 86870479028254))) (node (node (node (lf 1646745) (lf 117656670568534) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 963872580879171642) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470204565) (lf 6936651388628737638412) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164312)) (node (node (lf 12013756563) (lf 7896134291938117009438) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 113258019897422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794701) (lf 882806691967041556) (lf 794701) (lf 794701)) (lf 3309861)) (node (node (lf 17044242358287) (lf 927837186790375470) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412634141899923931268) (lf 1144039658134208602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 1153024869706203172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 7046766631) (lf 1144013269855338548) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027648652) (lf 1130507970141470742) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040911055) (lf 7674737355146901635140) (lf 16040911055) (lf 16040911055)) (lf 95666438078510)))) (node (node (node (node (lf 1204357) (lf 8321941509) (lf 1204357) (lf 1204357)) (node (lf 1532075) (lf 1008922871206674486) (lf 1532075) (lf 1532075)) (node (lf 1712209) (lf 1022424878693253158) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1153049062452035672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 1144039658604183652) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716799950764785684) (lf 927853679464792140) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415303) (lf 1153029266142167052) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099734106302)) (node (node (lf 118208171548823) (lf 86869472395294) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 8486511196778003169364) (lf 4228309023) (lf 4228309023)) (node (lf 69825364418639) (lf 6936669408524805292054) (lf 69825364418639) (lf 69825364418639)) (lf 3522875)) (node (node (lf 87421577519247) (lf 95665028546606) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 125352647983204) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 846773493277622320) (lf 893027) (lf 893027)) (lf 3473779))) (node (node (node (lf 1220741) (lf 112159112429644) (lf 1220741) (lf 1220741)) (node (lf 846773498378748044) (lf 8053801014) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 941365585509941392) (lf 1022424880303865918) (lf 941365585509941392) (lf 941365585509941392)) (lf 9224480056518695862450)) (node (node (lf 7600842271574581174406) (lf 783713202621235230) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424645268) (lf 8486529206778466173004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 1153018271159943182) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3383707)) (node (node (lf 12416393365) (lf 837765192095285294) (lf 12416393365) (lf 12416393365)) (node (lf 140200551768223) (lf 1026938369496268886) (lf 140200551768223) (lf 140200551768223)) (node (lf 827491) (lf 1153040261929697302) (lf 827491) (lf 827491)) (lf 3440975)) (node (node (lf 12013854883) (lf 98964368441396) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 124806918930444) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 936856486981271620) (lf 1958091) (lf 1958091)) (lf 3473789))) (node (node (node (lf 1187975) (lf 1144027563976278094) (lf 1187975) (lf 1187975)) (node (lf 131403519221927) (lf 918836586618650682) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972369429) (lf 140752723771472) (lf 48933972369429) (lf 48933972369429)) (lf 8121147495)) (node (node (lf 1712273) (lf 7822257243650597011486) (lf 1712273) (lf 1712273)) (node (lf 94905178124558541550665770) (lf 8265105228598277226574) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305357) (lf 1153049057485979662) (lf 6510305357) (lf 6510305357)) (lf 3211543)) (node (node (lf 102264984453258) (lf 837765195719196718) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 117656066588758) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1153029267081691162) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359067)) (node (node (lf 88858040197222780681601030) (lf 963869284625989684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167947789) (lf 124804099981326) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 1153029269363392572) (lf 1957999) (lf 1957999)) (lf 810743599364210734))) (node (node (node (lf 1812062219) (lf 125353251864666) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 1008908577555562554) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 693631314737446924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040507)) (node (node (lf 3556974613) (lf 9371873817837565493278) (lf 3556974613) (lf 3556974613)) (node (lf 8389107771) (lf 9371954909019137376334) (lf 8389107771) (lf 8389107771)) (node (lf 1024085) (lf 1044936278552674324) (lf 1024085) (lf 1024085)) (lf 3440943)) (node (node (lf 52228882915343) (lf 927837189072076846) (lf 52228882915343) (lf 52228882915343)) (node (lf 56630687948871) (lf 8053981274) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1153018272770555942) (lf 66528037642343) (lf 66528037642343)) (lf 3424615)) (node (node (lf 11342766245) (lf 1026922976333217846) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 124804636852246) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040714415) (lf 936856480941473860) (lf 16040714415) (lf 16040714415)) (lf 1144009971790233646)))) (node (node (node (node (lf 1204359) (lf 963872583764852794) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 116556554731574) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 140754334122032) (lf 62127843434513) (lf 62127843434513)) (lf 2007251)) (node (node (lf 81604190059559036492267526) (lf 8926494832) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996995733) (lf 954875277229064268) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068102) (lf 1153040261258608652) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17249059040)) (node (node (lf 963853893275631750) (lf 8486529181489698734110) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341855) (lf 1026937271326900308) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 7305658333195195957270) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440961)) (node (node (lf 15100797081) (lf 1008901981559586862) (lf 15100797081) (lf 15100797081)) (node (lf 7047028805) (lf 1144039658134405220) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 1153030368069730352) (lf 909387) (lf 909387)) (lf 3375481))) (node (node (node (lf 188423) (lf 954876379626373198) (lf 188423) (lf 188423)) (node (lf 1062952877562298508) (lf 123153624596534) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5839167571) (lf 1022431477776384068) (lf 5839167571) (lf 5839167571)) (lf 8121131093)) (node (node (lf 3288473615) (lf 6862999530218191224862) (lf 3288473615) (lf 3288473615)) (node (lf 11437512784544503578662) (lf 1035940071998275660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622509769) (lf 936849887092932622) (lf 123709622509769) (lf 123709622509769)) (lf 3260681)) (node (node (lf 14564139161) (lf 963865983540707374) (lf 14564139161) (lf 14564139161)) (node (lf 139650795946142) (lf 117656066408534) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859779) (lf 1153018271965249562) (lf 1859779) (lf 1859779)) (lf 3211601)) (node (node (lf 10773348921001831055364) (lf 8412553066105004310580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107537483) (lf 1022435872064864268) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 972886383511928902) (lf 2056395) (lf 2056395)) (lf 3408255))) (node (node (node (lf 1187973) (lf 1035944471454072916) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 927843786141843514) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 140753059471464) (lf 48933972254741) (lf 48933972254741)) (lf 8523800663)) (node (node (lf 1812127763) (lf 837756400163045406) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 963883578008715342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389353557) (lf 828747003763834900) (lf 8389353557) (lf 8389353557)) (lf 3326231)) (node (node (lf 4093861901) (lf 7600977388355065577518) (lf 4093861901) (lf 4093861901)) (node (lf 55531042086981) (lf 123152819290202) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 972862188216320026) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)) (node (node (lf 783718705347707014) (lf 98964100300852) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 1022424877485293588) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 1153035866433257532) (lf 7584210991) (lf 7584210991)) (lf 918829990421299246))) (node (node (node (lf 11476770955) (lf 8926462042) (lf 11476770955) (lf 11476770955)) (node (lf 3959840803) (lf 102262635184186) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721043) (lf 1153018271025725452) (lf 52232775721043) (lf 52232775721043)) (lf 2056379)) (node (node (lf 117108257235091) (lf 954849989938020382) (lf 117108257235091) (lf 117108257235091)) (node (lf 499765) (lf 113258020143182) (lf 499765) (lf 499765)) (node (lf 69825498701915) (lf 1153025968144105492) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 52231030431767) (lf 954858786031042606) (lf 52231030431767) (lf 52231030431767)) (node (lf 127007486189767) (lf 139646433427546) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642341) (lf 140749837746214) (lf 66528037642341) (lf 66528037642341)) (lf 3359083)) (node (node (lf 11879653541) (lf 927853678659469366) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644899552838074382) (lf 1022420479841370138) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 1153040265016705092) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1026919680013271092))))) (node (node (node (node (node (lf 548869) (lf 102263507337270) (lf 548869) (lf 548869)) (node (lf 15637881001) (lf 954876376337989686) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 1022431474957811738) (lf 131405666967695) (lf 131405666967695)) (node (lf 958547) (lf 1153040265150922822) (lf 958547) (lf 958547))) (node (node (lf 11476885643) (lf 1026943869269082208) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 1008908579434659898) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 101164465766412) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902398014)) (node (node (lf 954862087049461892) (lf 8265105202209998159902) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685099188) (lf 1008922871206723668) (lf 12685099188) (lf 12685099188)) (node (lf 69825498701855) (lf 1153029266679037972) (lf 69825498701855) (lf 69825498701855)) (lf 3424567)) (node (node (lf 86441664369572064459407374) (lf 8486466139891008454702) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7896134315035445444742) (lf 1035951067919859808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541542600) (lf 855785096081817648) (lf 128108541542600) (lf 128108541542600)) (lf 3408241))) (node (node (node (lf 1597587) (lf 1144016568860000314) (lf 1597587) (lf 1597587)) (node (lf 12685025445) (lf 117655261069366) (lf 12685025445) (lf 12685025445)) (node (lf 123709085573325) (lf 17181376611) (lf 123709085573325) (lf 123709085573325)) (lf 2023603)) (node (node (lf 96217938911371) (lf 139646903238776) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 1008918473160212556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 6936651389728249266190) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105568)) (node (node (lf 5972893719) (lf 1035914784036143134) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705567) (lf 116556286525524) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 972878684648833046) (lf 53332690018385) (lf 53332690018385)) (lf 3227973)) (node (node (lf 15033680016) (lf 1035923580129165358) (lf 15033680016) (lf 15033680016)) (node (lf 14027399367) (lf 8322482288) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 882808893406216252) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539321))) (node (node (node (lf 1368199) (lf 1008919575154917454) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 8322482230) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 1022431477910601798) (lf 14430150867) (lf 14430150867)) (lf 7852564533)) (node (node (lf 1187983) (lf 954849988058726430) (lf 1187983) (lf 1187983)) (node (lf 12416614568) (lf 1144026463994871884) (lf 12416614568) (lf 12416614568)) (node (lf 8265118743802991411352) (lf 1153025967741452302) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3244303)) (node (node (lf 50031738740763) (lf 95665565122606) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475344432) (lf 8486529212276024311894) (lf 21475344432) (lf 21475344432)) (node (lf 107598678076773038304280612) (lf 101165405290522) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599)) (node (node (lf 12148088997) (lf 7896134304032744914996) (lf 12148088997) (lf 12148088997)) (node (lf 13893198019) (lf 1130488178395004942) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 118759604600920) (lf 8389533805) (lf 8389533805)) (lf 783713199668314117))) (node (node (node (lf 1384593) (lf 117656670388310) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 954865383637680186) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 7674512144379207122956) (lf 134704738771141) (lf 134704738771141)) (lf 17114783975)) (node (node (lf 10403111059) (lf 918821193455861790) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029082) (lf 1035941170838716494) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402709) (lf 1153018271562596372) (lf 8389402709) (lf 8389402709)) (lf 3178789)) (node (node (lf 499733) (lf 918829989817319470) (lf 499733) (lf 499733)) (node (lf 117111747322053) (lf 125351842578522) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 828759099465662500) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342687)) (node (node (lf 1384489) (lf 1035926878664048692) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 1022401787874983958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 8560262132181328658494) (lf 8523735087) (lf 8523735087)) (lf 1026916381478387758)))) (node (node (node (node (lf 548899) (lf 125353251864630) (lf 548899) (lf 548899)) (node (lf 3959775243) (lf 113257751363638) (lf 3959775243) (lf 3959775243)) (node (lf 1071971074416656526) (lf 140752723329050) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974899) (lf 140751447769168) (lf 974899) (lf 974899))) (node (node (lf 9887797105876965343236) (lf 125353251962980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 102262903865402) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 8560136003903971360780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304358953151)) (node (node (lf 84022336846697872777953286) (lf 1008893184392773662) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341791) (lf 116556286345300) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451407) (lf 140747421237268) (lf 69825364451407) (lf 69825364451407)) (lf 3440955)) (node (node (lf 10671546511) (lf 1008901980485795886) (lf 10671546511) (lf 10671546511)) (node (lf 1646665) (lf 1035953266674679908) (lf 1646665) (lf 1646665)) (node (lf 128108541313192) (lf 101166881685552) (lf 128108541313192) (lf 128108541313192)) (lf 3359091))) (node (node (node (lf 303109) (lf 112159112249420) (lf 303109) (lf 303109)) (node (lf 12684927117) (lf 125351037190198) (lf 12684927117) (lf 12684927117)) (node (lf 123709085556937) (lf 124807186989116) (lf 123709085556937) (lf 123709085556937)) (lf 1859795)) (node (node (lf 6420178585566483398790) (lf 7600842271570151194654) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 112158508269644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 6936669404126758780942) (lf 66526963769431) (lf 66526963769431)) (lf 3416479)) (node (node (lf 12416393367) (lf 1144001175227432990) (lf 12416393367) (lf 12416393367)) (node (lf 105015911243935) (lf 1144030862041350228) (lf 105015911243935) (lf 105015911243935)) (node (lf 17248821465) (lf 1153024868766679062) (lf 17248821465) (lf 17248821465)) (lf 3227975)) (node (node (lf 2617548835) (lf 1144009971320455214) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 972881985465417790) (lf 1941675) (lf 1941675)) (lf 3391869))) (node (node (node (lf 598033) (lf 113258624122958) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 7822338323837052616762) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 1022435876628267088) (lf 14430134419) (lf 14430134419)) (lf 16443416757)) (node (node (lf 11879456909) (lf 86869740535838) (lf 11879456909) (lf 11879456909)) (node (lf 101716906541208) (lf 954876378217087054) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627771322520) (lf 1153030365788028942) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3195157)) (node (node (lf 86871821664394) (lf 7822257252446690033710) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033730115) (lf 1035945570093285462) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1153024869035114522) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211609)) (node (node (lf 8412526037914533249156) (lf 954862085371232308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436448837) (lf 1022425976594284558) (lf 5436448837) (lf 5436448837)) (node (lf 15906676941) (lf 140753059119208) (lf 15906676941) (lf 15906676941)) (lf 1008893186875850782))) (node (node (node (lf 1646761) (lf 117656670634070) (lf 1646761) (lf 1646761)) (node (lf 11879702697) (lf 963872582355566650) (lf 11879702697) (lf 11879702697)) (node (lf 1098997070630109380) (lf 7969669056758351577100) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1693419988264583272)) (node (node (lf 14161240211) (lf 927828390697353246) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 1144027563506221134) (lf 1548349) (lf 1548349)) (node (lf 1024097) (lf 936849887495585812) (lf 1024097) (lf 1024097)) (lf 3162407)) (node (node (lf 34636696870935) (lf 8265069182209072152622) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412670170696942895236) (lf 126451354222682) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 140748494979108) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 3288670245) (lf 954865381221548086) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 1022424877619511318) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 891820484667686980) (lf 16040911023) (lf 16040911023)) (lf 95666572296238)))) (node (node (node (node (lf 1335429) (lf 8926494774) (lf 1335429) (lf 1335429)) (node (lf 1400971) (lf 1035944469373550646) (lf 1400971) (lf 1400971)) (node (lf 62127843434573) (lf 101166881726512) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 140753058463838) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 1144039658738401380) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 8265069198701746569292) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 7674737324360576057356) (lf 119311441649815) (lf 119311441649815)) (lf 1153061709118619838)) (node (node (lf 118208171532435) (lf 86869740830750) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 1008922873085821012) (lf 8523341879) (lf 8523341879)) (node (lf 52232641437727) (lf 7969687076654419230742) (lf 52232641437727) (lf 52232641437727)) (lf 3350935)) (node (node (lf 105014032031895) (lf 95665565417518) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047028807) (lf 1144039658134306916) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 1153024870511509552) (lf 1007725) (lf 1007725)) (lf 3506547))) (node (node (node (lf 1351813) (lf 112159112495180) (lf 1351813) (lf 1351813)) (node (lf 1062952877965000868) (lf 8322236470) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1008921229322190992) (lf 124807321206846) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2007157)) (node (node (lf 7600842271574514024582) (lf 8486285987109820284958) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638307680295) (lf 1026932872743518284) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 846777894545358862) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 14563877013) (lf 918829986595913774) (lf 14563877013) (lf 14563877013)) (node (lf 105015844126878) (lf 1035945568885227606) (lf 105015844126878) (lf 105015844126878)) (node (lf 843875) (lf 140747555454998) (lf 843875) (lf 843875)) (lf 3457359)) (node (node (lf 8338730055520019054755) (lf 7527109350565335220276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 1022420478901846028) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 972885284000301124) (lf 1958059) (lf 1958059)) (lf 3539325))) (node (node (node (lf 1253511) (lf 963886877416013908) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 918836586887086138) (lf 105015240155279) (lf 105015240155279)) (node (lf 46734814781461) (lf 124809066037336) (lf 46734814781461) (lf 46734814781461)) (lf 8121147479)) (node (node (lf 14027202705) (lf 837756398149779486) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665754) (lf 8412679181188222074958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402715) (lf 828744804740546580) (lf 8389402715) (lf 8389402715)) (lf 3227927)) (node (node (lf 1812111373) (lf 837765196256067630) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 117656066654294) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 891797394923503642) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 1008905279020679220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 1044959917650018318) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 1153030368875036732) (lf 7584211047) (lf 7584211047)) (lf 95666437537838))) (node (node (node (lf 5033385995) (lf 8926396506) (lf 5033385995) (lf 5033385995)) (node (lf 3691421747) (lf 1026922976333479994) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 1153006176397639692) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1007707)) (node (node (lf 46732801155093) (lf 7896161313535881281566) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124085) (lf 1026933973060452430) (lf 4094124085) (lf 4094124085)) (node (lf 1024077) (lf 140749837598740) (lf 1024077) (lf 1024077)) (lf 3457327)) (node (node (lf 52231030431771) (lf 9371873826633658515502) (lf 52231030431771) (lf 52231030431771)) (node (lf 98530627489893313900199942) (lf 8322416730) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 855785095410728998) (lf 62129454243913) (lf 62129454243913)) (lf 3457383)) (node (node (lf 11879653543) (lf 102262634922038) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 1022407285701640218) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144045712428351662) (lf 8560226106682844512324) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 98964972421172)))) (node (node (node (node (lf 1204363) (lf 1026922978548154426) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 1144030862041055286) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 104465953480766) (lf 62128917192781) (lf 62128917192781)) (lf 2007219)) (node (node (lf 81605370651179753903570950) (lf 139646903238768) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 954875278705459276) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 1153049057351761932) (lf 972895731106496662) (lf 972895731106496662)) (lf 2105598)) (node (node (lf 963857191877664902) (lf 1026907584512950302) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638576148527) (lf 1026937271595335764) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658228184424664121374) (lf 1153018271696814102) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473729)) (node (node (lf 15100797073) (lf 1008901982364893230) (lf 15100797073) (lf 15100797073)) (node (lf 5973352521) (lf 126452159610982) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 1153035865627951152) (lf 909355) (lf 909355)) (lf 3408249))) (node (node (node (lf 319495) (lf 963883578881130574) (lf 319495) (lf 319495)) (node (lf 1062952877964951692) (lf 125352647884854) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107603027) (lf 1022435875822960708) (lf 6107603027) (lf 6107603027)) (lf 8121131061)) (node (node (lf 5435957263) (lf 810734802667208734) (lf 5435957263) (lf 5435957263)) (node (lf 11437512784544503578646) (lf 1035940072535146572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509721) (lf 101164599984142) (lf 123709622509721) (lf 123709622509721)) (lf 3293449)) (node (node (lf 1269787) (lf 95663551856686) (lf 1269787) (lf 1269787)) (node (lf 4228358193) (lf 1144031961552732246) (lf 4228358193) (lf 4228358193)) (node (lf 1859747) (lf 846777895350665242) (lf 1859747) (lf 1859747)) (lf 3244369)) (node (node (lf 125905424130211) (lf 837768494254080052) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107553867) (lf 124803965763596) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 108863999950918) (lf 1663147) (lf 1663147)) (lf 3441023))) (node (node (node (lf 1253509) (lf 116557158940756) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 7896161328929044070458) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704818709) (lf 828740406157099020) (lf 5704818709) (lf 5704818709)) (lf 8523800631)) (node (node (lf 10134659219) (lf 837756400431480862) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559963) (lf 963883578277150798) (lf 105016045559963) (lf 105016045559963)) (node (lf 745557) (lf 6936669407425293664276) (lf 745557) (lf 745557)) (lf 3195163)) (node (node (lf 221197) (lf 7896125293534955274286) (lf 221197) (lf 221197)) (node (lf 97926090784102505085681668) (lf 123153356161114) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1153040262198132762) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539291)) (node (node (lf 8486285992611741450374) (lf 98964368736308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 1022425976996937748) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 1153040264479834172) (lf 8523735143) (lf 8523735143)) (lf 927837189676056622))) (node (node (node (lf 13624254603) (lf 9060679770) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 102262903619642) (lf 3959840787) (lf 3959840787)) (node (lf 48934106587207) (lf 846777894411141132) (lf 48934106587207) (lf 48934106587207)) (lf 14020088513050675347516)) (node (node (lf 117110136283283) (lf 954849990474891294) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 1144027563506499662) (lf 8389107765) (lf 8389107765)) (node (lf 53332690034719) (lf 7305793440084505690132) (lf 53332690034719) (lf 53332690034719)) (lf 3424565)) (node (node (lf 52231030431759) (lf 954858786567913518) (lf 52231030431759) (lf 52231030431759)) (node (lf 127008023060679) (lf 139646433460314) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 1153024869840420902) (lf 62129454227529) (lf 62129454227529)) (lf 3391851)) (node (node (lf 12416524453) (lf 112156226453558) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300615) (lf 1130506870898262042) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992432) (lf 140750642462788) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 98964972896308))))) (node (node (node (node (node (lf 286731) (lf 112159112134710) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 963883575726948406) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656582) (lf 1022435873004388378) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958515) (lf 140750776680518) (lf 958515) (lf 958515))) (node (node (lf 13624369291) (lf 1026943869403299936) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 1026922977944174650) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 1044936278015803404) (lf 52232641470487) (lf 52232641470487)) (lf 14093884496544365527102)) (node (node (lf 954862087250813060) (lf 963857189192777758) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 1026937269984641108) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1153030366190682132) (lf 52232909938767) (lf 52232909938767)) (lf 3473719)) (node (node (lf 10671579287) (lf 963865985285799982) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 123153624727648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542568) (lf 882806693846089776) (lf 128108541542568) (lf 128108541542568)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 927853682350473292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620749) (lf 117655797940278) (lf 11879620749) (lf 11879620749)) (node (lf 114912858316945) (lf 17181728952) (lf 114912858316945) (lf 114912858316945)) (lf 2056419)) (node (node (lf 113810124955787) (lf 139646903238780) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996881045) (lf 1035940071327088716) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 7305586271203111387150) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 5972893717) (lf 86869741010974) (lf 5972893717) (lf 5972893717)) (node (lf 34638307647519) (lf 116556554960980) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510288977) (lf 101165136855062) (lf 6510288977) (lf 6510288977)) (lf 3260741)) (node (node (lf 123155906756752) (lf 95665834033198) (lf 123155906756752) (lf 123155906756752)) (node (lf 14564270279) (lf 139646433460336) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 972880885953790012) (lf 1958125) (lf 1958125)) (lf 3187075))) (node (node (node (lf 1630343) (lf 1026933973664432206) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 139646433427510) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916739) (lf 1022435875957178438) (lf 14295916739) (lf 14295916739)) (lf 7852433461)) (node (node (lf 11879456911) (lf 963857187447685150) (lf 11879456911) (lf 11879456911)) (node (lf 12416614552) (lf 7896161339924160348238) (lf 12416614552) (lf 12416614552)) (node (lf 1008925627905638552) (lf 7305793436785970806798) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 95665833558062) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475328048) (lf 1026938370838528086) (lf 21475328048) (lf 21475328048)) (node (lf 130307766132933) (lf 140749837647898) (lf 130307766132933) (lf 130307766132933)) (lf 3473751)) (node (node (lf 15369314469) (lf 927840485325258804) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 124806918946830) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 140751985377368) (lf 7584194637) (lf 7584194637)) (lf 837756401035460638))) (node (node (node (lf 1646737) (lf 117656804606038) (lf 1646737) (lf 1646737)) (node (lf 7583703087) (lf 954865383906115642) (lf 7583703087) (lf 7583703087)) (node (lf 119311307415701) (lf 666609716973174796) (lf 119311307415701) (lf 119311307415701)) (lf 17114783959)) (node (node (lf 12013723795) (lf 918821193724297246) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 113257214591054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794709) (lf 846777894948012052) (lf 794709) (lf 794709)) (lf 3195173)) (node (node (lf 499725) (lf 7822347324439237607470) (lf 499725) (lf 499725)) (node (lf 125908377247941) (lf 125352379449434) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394278) (lf 1153018272636338212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 2751782949) (lf 98964368916532) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697804) (lf 1130488178931875862) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449731119) (lf 140750239809598) (lf 7449731119) (lf 7449731119)) (lf 1035923580733145134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926396470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433771) (lf 113258019799094) (lf 1433771) (lf 1433771)) (node (lf 1071971074416623758) (lf 140754333941786) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 811059) (lf 1153049061915164752) (lf 811059) (lf 811059))) (node (node (lf 13758472331) (lf 125353252028516) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 1144016568390189114) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 1153024868095590412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304358887615)) (node (node (lf 84023517438318590189256710) (lf 1026907583170691102) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341883) (lf 116556554780756) (lf 8523341883) (lf 8523341883)) (node (lf 52232909873183) (lf 1153049057888632852) (lf 52232909873183) (lf 52232909873183)) (lf 3473723)) (node (node (lf 12819095703) (lf 1026916379263713326) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 1035953266943115364) (lf 4899528773) (lf 4899528773)) (node (lf 128108407095464) (lf 1044936280431722544) (lf 128108407095464) (lf 128108407095464)) (lf 3391859))) (node (node (node (lf 565253) (lf 1008918475643289676) (lf 565253) (lf 565253)) (node (lf 15906152589) (lf 126450683035702) (lf 15906152589) (lf 15906152589)) (node (lf 123709085556881) (lf 138001326522428) (lf 123709085556881) (lf 123709085556881)) (lf 1859763)) (node (node (lf 7600770206283894702214) (lf 7822203200455068467230) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 1144026463994593356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 1153006176531857422) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 14563877015) (lf 810743596478529582) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 1144030862041382996) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821457) (lf 1153025968278323222) (lf 17248821457) (lf 17248821457)) (lf 3260743)) (node (node (lf 11208532131) (lf 963869282075590708) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1022401787203895308) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 104465953439806) (lf 1958115) (lf 1958115)) (lf 3416479))) (node (node (node (lf 598041) (lf 113258624155726) (lf 598041) (lf 598041)) (node (lf 97318524510375) (lf 918836584605384762) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 124808529166416) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 14026940557) (lf 1144001175226859550) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 954876379022393422) (lf 1531963) (lf 1531963)) (node (lf 6376087579) (lf 1153035863346249742) (lf 6376087579) (lf 6376087579)) (lf 3227925)) (node (node (lf 102265185853586) (lf 837765194242801710) (lf 102265185853586) (lf 102265185853586)) (node (lf 13356277955) (lf 1035945570361720918) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 855768597904474138) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277145)) (node (node (lf 1368103) (lf 963869282344288308) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1022431474152505358) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 855787289602146364) (lf 1941733) (lf 1941733)) (lf 86870345089054))) (node (node (node (lf 7379454317793767374980) (lf 1144031962022789206) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 963872582892437562) (lf 11879702673) (lf 11879702673)) (node (lf 972894631594852500) (lf 828747003226963980) (lf 972894631594852500) (lf 972894631594852500)) (lf 1693419988264583256)) (node (node (lf 7748434236364146507923) (lf 927828392173748254) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 1008919573745631310) (lf 4094124085) (lf 4094124085)) (node (lf 8389304397) (lf 972878684514615316) (lf 8389304397) (lf 8389304397)) (lf 3211559)) (node (node (lf 52228882915351) (lf 8486430111093989425198) (lf 52228882915351) (lf 52228882915351)) (node (lf 8412670172895966150788) (lf 126451891093594) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 1153049058962374692) (lf 62129454243941) (lf 62129454243941)) (lf 3359079)) (node (node (lf 7046766629) (lf 102260621656118) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 1022425977131155478) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718415) (lf 8560181070686570725444) (lf 17114718415) (lf 17114718415)) (lf 95665833492485)))) (node (node (node (node (lf 1597573) (lf 139646903238710) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 116555749425206) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434569) (lf 1022424879364341808) (lf 62127843434569) (lf 62127843434569)) (lf 2056437)) (node (node (lf 25840603766799) (lf 126452763590758) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740181) (lf 8412643151291691417676) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 936825694615896076) (lf 135804250415255) (lf 135804250415255)) (lf 1153061709118554302)) (node (node (lf 711652314142883974) (lf 1144001175227154462) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228243487) (lf 8486529211176512684116) (lf 4228243487) (lf 4228243487)) (node (lf 69825364418591) (lf 693636812295585814) (lf 69825364418591) (lf 69825364418591)) (lf 3375425)) (node (node (lf 105014032031887) (lf 95665833852974) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416069) (lf 125352648048740) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 1153025970023153712) (lf 892971) (lf 892971)) (lf 3539315))) (node (node (node (lf 1613957) (lf 112159112527948) (lf 1613957) (lf 1613957)) (node (lf 1062946280492531852) (lf 139646433181750) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1008921229322158224) (lf 138001460740158) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8389599349)) (node (node (lf 1187857) (lf 783713204902936606) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 1026932873280389196) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441764553) (lf 855785093800116238) (lf 119311441764553) (lf 119311441764553)) (lf 3211529)) (node (node (lf 1515673) (lf 927837185984872494) (lf 1515673) (lf 1515673)) (node (lf 139650796044462) (lf 117655261102166) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876195) (lf 1153049058022850582) (lf 1876195) (lf 1876195)) (lf 3490127)) (node (node (lf 1351717) (lf 7822257255745224917044) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1022424876948422668) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 140750643200068) (lf 1859787) (lf 1859787)) (lf 3359103))) (node (node (node (lf 1384583) (lf 116557158760532) (lf 1384583) (lf 1384583)) (node (lf 96218744414351) (lf 927843783860142138) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385285) (lf 140752723837016) (lf 5973385285) (lf 5973385285)) (lf 8121147447)) (node (node (lf 1204243) (lf 8412553054010376405022) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 8486466157483194499150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794715) (lf 6936651393026784149524) (lf 794715) (lf 794715)) (lf 3277079)) (node (node (lf 4093861909) (lf 837765196524503086) (lf 4093861909) (lf 4093861909)) (node (lf 8338874188302428700867) (lf 1144031961553010774) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 936833391197290522) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 127005338443943) (lf 1035926877187555380) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713566560397) (lf 140752723230734) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 936852082894962748) (lf 8523751535) (lf 8523751535)) (lf 95666571755566))) (node (node (node (lf 9597722763) (lf 7516930055) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1035930175722438714) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070629994644) (lf 7674584201973245181964) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1007675)) (node (node (lf 5704687637) (lf 954849988461625374) (lf 5704687637) (lf 5704687637)) (node (lf 68723570860085) (lf 1035941172315209806) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034775) (lf 846758100114833428) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 34636696838159) (lf 7896161322331974303790) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217821732469624815622) (lf 139646433362010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 936849888703545382) (lf 62129454243881) (lf 62129454243881)) (lf 3506535)) (node (node (lf 12416524455) (lf 102262903357494) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 1022413882771505178) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 1153035866970128452) (lf 62129722695761) (lf 62129722695761)) (lf 98964972716084)))) (node (node (node (node (lf 1335435) (lf 102263507779642) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 117653784674358) (lf 12550758539) (lf 12550758539)) (node (lf 101553310987325458780586000) (lf 124807724597316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056439)) (node (node (lf 81605370723245044590043142) (lf 8322482181) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103916265447589) (lf 954875279510765644) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 828743704826249230) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17249059040)) (node (node (lf 963857191810515078) (lf 1026907584781385758) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216705591) (lf 1035944470044786772) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 846777895082229782) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 10604445840) (lf 9371954891426951331886) (lf 10604445840) (lf 10604445840)) (node (lf 7047094345) (lf 1144040757645934694) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1153040263674527792) (lf 811051) (lf 811051)) (lf 3424633))) (node (node (node (lf 581639) (lf 963883579015348302) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 126451891093558) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 124807723860036) (lf 6107619411) (lf 6107619411)) (lf 8389566565)) (node (node (lf 5435957261) (lf 9371756724247253647390) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 1035940072803582028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 140749837549582) (lf 123709622493385) (lf 123709622493385)) (lf 3326217)) (node (node (lf 3959676955) (lf 1008901980485500974) (lf 3959676955) (lf 3959676955)) (node (lf 175926021685296) (lf 1008923971792142422) (lf 175926021685296) (lf 175926021685296)) (node (lf 1876069) (lf 855785094605422618) (lf 1876069) (lf 1876069)) (lf 3260753)) (node (node (lf 12148056227) (lf 837768495059386420) (lf 12148056227) (lf 12148056227)) (node (lf 13893214411) (lf 140752723214348) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 972891881070067792) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473791))) (node (node (node (lf 1384581) (lf 116557159006292) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 954865381624414266) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 7674485122781442850828) (lf 119311307530437) (lf 119311307530437)) (lf 7986798679)) (node (node (lf 10403094675) (lf 9371783745845017919518) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 9371909873022863589454) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389353549) (lf 693635712783958036) (lf 8389353549) (lf 8389353549)) (lf 3359007)) (node (node (lf 499739) (lf 918829987535618094) (lf 499739) (lf 499739)) (node (lf 117111747289283) (lf 123153624596570) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 1044919782925385754) (lf 131407277777095) (lf 131407277777095)) (lf 3244383)) (node (node (lf 1035920284480454790) (lf 1144013269855060020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 1022431474555158548) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1044938474623057980) (lf 7449927759) (lf 7449927759)) (lf 954858787440328750))) (node (node (node (lf 10403045515) (lf 8926494810) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 1144016568389943354) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587159) (lf 855785093665898508) (lf 48934106587159) (lf 48934106587159)) (lf 2089087)) (node (node (lf 117110136316053) (lf 954849990743326750) (lf 117110136316053) (lf 117110136316053)) (node (lf 1024061) (lf 963886874530332756) (lf 1024061) (lf 1024061)) (node (lf 53332690001999) (lf 7674728321559367811092) (lf 53332690001999) (lf 53332690001999)) (lf 3522869)) (node (node (lf 10551960982613777399830) (lf 954858786836348974) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118211393151171) (lf 8486529217773582450784) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642313) (lf 1153025969352065062) (lf 66528037642313) (lf 66528037642313)) (lf 3457387)) (node (node (lf 15637749925) (lf 1035940071326974006) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300559) (lf 1130507970409906202) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 1153049061109858372) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 98964972961844))))) (node (node (node (node (node (lf 548875) (lf 116557158711350) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 113255738097718) (lf 3959808043) (lf 3959808043)) (node (lf 936862535504150670) (lf 124804905287706) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974947) (lf 1153049061244076102) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 1035951068523839584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837768498751226002) (lf 1035930177198932026) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641372183) (lf 140749837533196) (lf 52232641372183) (lf 52232641372183)) (lf 115457101795695841518534718)) (node (node (lf 1237015) (lf 963857189998084126) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 1035944469373599828) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 1153035863748902932) (lf 69825364451415) (lf 69825364451415)) (lf 3359035)) (node (node (lf 10671579279) (lf 963865985822670894) (lf 10671579279) (lf 10671579279)) (node (lf 8486466154191170060422) (lf 123153624793184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 936849889374634032) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457393))) (node (node (node (lf 106501) (lf 954875280114745420) (lf 106501) (lf 106501)) (node (lf 12685025421) (lf 117656066375734) (lf 12685025421) (lf 12685025421)) (node (lf 123709085573321) (lf 17181376635) (lf 123709085573321) (lf 123709085573321)) (lf 2056403)) (node (node (lf 113811198697611) (lf 139647037456508) (lf 113811198697611) (lf 113811198697611)) (node (lf 6936804533563976614036) (lf 112157702963276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1153003977508569102) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 10268893333) (lf 86869741076510) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 1144030862041284692) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345441489) (lf 140749837615126) (lf 141302345441489) (lf 141302345441489)) (lf 3162439)) (node (node (lf 15033630864) (lf 95665834098734) (lf 15033630864) (lf 15033630864)) (node (lf 15638012103) (lf 139646433460344) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 103366441812028) (lf 1941731) (lf 1941731)) (lf 3219847))) (node (node (node (lf 139269) (lf 1026933973798649934) (lf 139269) (lf 139269)) (node (lf 91277957943850287122169894) (lf 139646433460278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 124807858077766) (lf 14295916691) (lf 14295916691)) (lf 16443547861)) (node (node (lf 14026940559) (lf 86867458834462) (lf 14026940559) (lf 14026940559)) (node (lf 101716906541208) (lf 954876376740692046) (lf 101716906541208) (lf 101716906541208)) (node (lf 977398781112287384) (lf 7674728318260832927758) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326223)) (node (node (lf 102815008776339) (lf 1144009971319881774) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 1026938371106963542) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 7010609509406131847194) (lf 134705812644005) (lf 134705812644005)) (lf 3490135)) (node (node (lf 125906229469349) (lf 927840487606960180) (lf 125906229469349) (lf 125906229469349)) (node (lf 927853687049044106) (lf 1130507969604599822) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 127555697705054) (lf 8389501029) (lf 8389501029)) (lf 954849991347306526))) (node (node (node (lf 1384601) (lf 1026938371710943318) (lf 1384601) (lf 1384601)) (node (lf 7583703057) (lf 9371900854828492554298) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771093) (lf 1153002877862707212) (lf 134704738771093) (lf 134704738771093)) (lf 16577781975)) (node (node (lf 14161207443) (lf 7822347315643144585246) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 113257751461966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389402701) (lf 855785094202769428) (lf 8389402701) (lf 8389402701)) (lf 3227941)) (node (node (lf 1302559) (lf 7896134300734210031662) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 125352647884890) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 140749837729828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 3288670247) (lf 98964368982068) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 1130506870629826582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1153049060707205182) (lf 17114718439) (lf 17114718439)) (lf 95666438012974)))) (node (node (node (node (lf 1138821) (lf 8926462006) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 116554273030198) (lf 1400995) (lf 1400995)) (node (lf 1071970524325265550) (lf 1022424878559035428) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 679987) (lf 140751984640088) (lf 679987) (lf 679987))) (node (node (lf 13758505101) (lf 125353252061284) (lf 13758505101) (lf 13758505101)) (node (lf 11363716799950764785700) (lf 1144016568390221882) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441748119) (lf 1153025967607234572) (lf 119311441748119) (lf 119311441748119)) (lf 1153061709118619886)) (node (node (lf 118207768879251) (lf 86868935524382) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 1144030862041104468) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451359) (lf 828747003898052630) (lf 69825364451359) (lf 69825364451359)) (lf 3506491)) (node (node (lf 12819095695) (lf 1035923578652672046) (lf 12819095695) (lf 12819095695)) (node (lf 5436416071) (lf 9371981942711529554020) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 140749837828144) (lf 909421) (lf 909421)) (lf 3424627))) (node (node (node (lf 1155205) (lf 1026932874152804428) (lf 1155205) (lf 1155205)) (node (lf 15906349197) (lf 7516930102) (lf 15906349197) (lf 15906349197)) (node (lf 1008921229322191048) (lf 140754334220348) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1728691)) (node (node (lf 7600842263877932630150) (lf 7895990176750040891422) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 1008918475039309900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 1153012773601722382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3547567)) (node (node (lf 1253525) (lf 810743598760230958) (lf 1253525) (lf 1253525)) (node (lf 140200551866527) (lf 1008923970718351446) (lf 140200551866527) (lf 140200551866527)) (node (lf 140752589619408) (lf 1153035863883120662) (lf 140752589619408) (lf 140752589619408)) (lf 3342663)) (node (node (lf 12013838499) (lf 98962086740020) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 101164465807372) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 140750240546878) (lf 2056431) (lf 2056431)) (lf 3441021))) (node (node (node (lf 79791760605869320014184452) (lf 113258758373454) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 918836586081779770) (lf 105015240155303) (lf 105015240155303)) (node (lf 5973385299) (lf 1044959922079203408) (lf 5973385299) (lf 5973385299)) (lf 8523817079)) (node (node (lf 1450129) (lf 7527109338470707314718) (lf 1450129) (lf 1450129)) (node (lf 32439015923739) (lf 963883575995449422) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825607806998102042) (lf 140747018584078) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162391)) (node (node (lf 102265185853578) (lf 8412553062806469427246) (lf 102265185853578) (lf 102265185853578)) (node (lf 13624713411) (lf 117655798153302) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1153025968546758682) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342681)) (node (node (lf 56628540203047) (lf 8486466143189543338036) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448781) (lf 1022435872199081998) (lf 5436448781) (lf 5436448781)) (node (lf 1941709) (lf 1153025970828460092) (lf 1941709) (lf 1941709)) (lf 86870479306782))) (node (node (node (lf 1006739467) (lf 123154228576346) (lf 1006739467) (lf 1006739467)) (node (lf 97318457376912) (lf 963872583160873018) (lf 97318457376912) (lf 97318457376912)) (node (lf 1098997070630109332) (lf 6936669403027247153164) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1024123)) (node (node (lf 1220629) (lf 927828392979054622) (lf 1220629) (lf 1220629)) (node (lf 499771) (lf 1008919574550937678) (lf 499771) (lf 499771)) (node (lf 696397) (lf 101165002637332) (lf 696397) (lf 696397)) (lf 3309863)) (node (node (lf 34636696870927) (lf 927837188803641390) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 126452159529050) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 828759099599880230) (lf 66527500755045) (lf 66527500755045)) (lf 3408231)) (node (node (lf 7046832169) (lf 1008908577555300406) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1022435872735952918) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 7969930296323065118788) (lf 17114718383) (lf 17114718383)) (lf 95666438111278)))) (node (node (node (node (lf 1138823) (lf 954865384510095418) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 116556286296118) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 124806381682736) (lf 62128917192783) (lf 62128917192783)) (lf 2007267)) (node (node (lf 43433863667727) (lf 126452763689062) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995749) (lf 927853681746493516) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 1153035863212032012) (lf 118211661586583) (lf 118211661586583)) (lf 1148555360443678910)) (node (node (lf 7895918115861830975622) (lf 1008893186271871006) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 1026937270790029396) (lf 8523341871) (lf 8523341871)) (node (lf 69825364353055) (lf 1153006177068728342) (lf 69825364353055) (lf 69825364353055)) (lf 3408193)) (node (node (lf 855771350710796430) (lf 1144009971320176686) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5973286981) (lf 1144039658134372452) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 1153029268558086192) (lf 909411) (lf 909411)) (lf 3252619))) (node (node (node (lf 122887) (lf 1144026464464650316) (lf 122887) (lf 122887)) (node (lf 1062952877965000844) (lf 123152819290166) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1008921229187940496) (lf 1022425980218163268) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8121131109)) (node (node (lf 1140973581) (lf 810734797969588254) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 1026932873548824652) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 891813890819145742) (lf 119311441764505) (lf 119311441764505)) (lf 3227913)) (node (node (lf 1777817) (lf 954858784151748654) (lf 1777817) (lf 1777817)) (node (lf 139650796044446) (lf 117655797973078) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892579) (lf 792718203121172506) (lf 1892579) (lf 1892579)) (lf 3178833)) (node (node (lf 10773132748219717271556) (lf 837768492777685044) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302231115) (lf 1022425976460066828) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 936857586492899398) (lf 1859755) (lf 1859755)) (lf 3383707))) (node (node (node (lf 1646727) (lf 1026937272199315540) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 927843785873408058) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385237) (lf 17181728862) (lf 5973385237) (lf 5973385237)) (lf 8523800679)) (node (node (lf 1543675923) (lf 837756399626174494) (lf 1543675923) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 963883577471844430) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107603021) (lf 7969669061156398088212) (lf 6107603021) (lf 6107603021)) (lf 3293463)) (node (node (lf 221205) (lf 9371783754641110941742) (lf 221205) (lf 221205)) (node (lf 1613893) (lf 1035951066443415642) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1153035864151556122) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473755)) (node (node (lf 127005338427555) (lf 98963563429940) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 1022401787740766228) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 8560226102284798001212) (lf 7584211023) (lf 7584211023)) (lf 837765197128482862))) (node (node (node (lf 10403029131) (lf 8053800965) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 102262098313274) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 828759097855049740) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 83418980840614172431630340) (lf 8265096195010743402526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107771) (lf 113258020077646) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034767) (lf 1153024868632461332) (lf 53332690034767) (lf 53332690034767)) (lf 3375413)) (node (node (lf 52228882882575) (lf 954858784554647598) (lf 52228882882575) (lf 52228882882575)) (node (lf 98531217821735768226848774) (lf 8322482266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 1044936279760633894) (lf 66527500754985) (lf 66527500754985)) (lf 3539303)) (node (node (lf 15637749927) (lf 1144016568389681206) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929432590) (lf 124806919045146) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 8560262135479863541828) (lf 62129454063665) (lf 62129454063665)) (lf 1008905281503756340)))) (node (node (node (node (lf 1597579) (lf 102263641997370) (lf 1597579) (lf 1597579)) (node (lf 11476967565) (lf 1008923970718318646) (lf 11476967565) (lf 11476967565)) (node (lf 101553901283135817486237712) (lf 12348842078) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023651)) (node (node (lf 113810124972175) (lf 8926494840) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916265447573) (lf 963882476483821644) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 6124994650483552600078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249059040)) (node (node (lf 1253401) (lf 9371972897029367824414) (lf 1253401) (lf 1253401)) (node (lf 34638576082975) (lf 1035944470581657684) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510338137) (lf 855785094336987158) (lf 6510338137) (lf 6510338137)) (lf 3547567)) (node (node (lf 123155906756752) (lf 8486529190285791756334) (lf 123155906756752) (lf 123155906756752)) (node (lf 7047159881) (lf 126452159676518) (lf 7047159881) (lf 7047159881)) (node (lf 1007659) (lf 140749300285488) (lf 1007659) (lf 1007659)) (lf 3449251))) (node (node (node (lf 1171591) (lf 113258623877198) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 126452159529014) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586627) (lf 1044959921273897028) (lf 6107586627) (lf 6107586627)) (lf 8389566549)) (node (node (lf 5436219409) (lf 837756396002263070) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 112158508449868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622493337) (lf 8560136005003482988558) (lf 123709622493337) (lf 123709622493337)) (lf 3195149)) (node (node (lf 6107160603) (lf 1026916379263418414) (lf 6107160603) (lf 6107160603)) (node (lf 21475344444) (lf 1008923972597448790) (lf 21475344444) (lf 21475344444)) (node (lf 57731139018789) (lf 936849887898239002) (lf 57731139018789) (lf 57731139018789)) (lf 3342673)) (node (node (lf 15369281699) (lf 918833286070501428) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 140754333827084) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 114361558089808) (lf 1941613) (lf 1941613)) (lf 3506559))) (node (node (node (lf 1646725) (lf 116557159039060) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 8412670162993851039802) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 828743704692031500) (lf 119311307530389) (lf 119311307530389)) (lf 7986798647)) (node (node (lf 12013707411) (lf 918821191442595870) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 1008919572671840334) (lf 103916399583387) (lf 103916399583387)) (node (lf 745549) (lf 1153006176934510612) (lf 745549) (lf 745549)) (lf 3408159)) (node (node (lf 4093812749) (lf 918829989012013102) (lf 4093812749) (lf 4093812749)) (node (lf 125907840311491) (lf 1144037459110920282) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288199) (lf 140747823890458) (lf 135805324288199) (lf 135805324288199)) (lf 3277151)) (node (node (lf 1035923583082487942) (lf 1008905280899776564) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062963875027697860) (lf 1022435872601735188) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927727) (lf 140750105591868) (lf 7449927727) (lf 7449927727)) (lf 963865986829303854))) (node (node (node (lf 11476787339) (lf 9060712538) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 8412724206189379584058) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 882806691430170636) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544902529118)) (node (node (lf 810731505810817156) (lf 9371900839435329765406) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107765) (lf 8265105231896812109908) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701911) (lf 7969876226739257507860) (lf 69825498701911) (lf 69825498701911)) (lf 3359031)) (node (node (lf 10551960982613777399822) (lf 9371900848231422787630) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127008023044291) (lf 1026943867859796064) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 891803991993270310) (lf 66528037642281) (lf 66528037642281)) (lf 3285391)) (node (node (lf 12416589993) (lf 112157702848566) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967751) (lf 1022424877887946778) (lf 131405666967751) (lf 131405666967751)) (node (lf 974965) (lf 8560226107782356140102) (lf 974965) (lf 974965)) (lf 98964972994612))))))
set_option maxRecDepth 524288 in
private def p25304 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5629c8354820700c408141018062040207fc03101fd02be01f80ae816700fc05945698a6e15a2719c0311c65045e02081168233010408c411d8082047208dc041023502c601f80b0815700fc05540ad807e02b208ac04102293cf601881048a9714d42a5454f8a6a153a2b3c5370acd159629b85648ac714dc2b141cb8066072a1b4c03506d10d9e01a836686db00d41b6436b806a0daa170c67905c10b8e33c82e285cb19e417242e78cf20b9a2a6c5350a99154629a85509e5319bc7944f278cde3c9a352c6a500193cee055807f010216f279cc5711b953cde1c3853906a618c279ac63101da3cba799c5b7043a086c3188f318892112c0124f2f8b6e16d40438e888bb7176c2ac4f2d87f63cae1a883849e5319cc33a8a7a9e4f19cc3388b7a9e4b011424d4f238a6214cc5c64f21998609046be4ef3803e0f147794f1f878a02940434f1d826e069a277c4ef153a136c5554f1b877a102a78cc0170032052a277c4ef09be2c3278bc5330bbe197c78b4f15840e0c8478a4f17839e156278ac5e30d0319bc3404f138c7a171c33dc66f0cf516162c2833e9e23081c7374e69839e3c2270fc2071c3d1a0633d8e690d011cce3c487329e1f141c33f471d8e3a1eca786c275051d3c2e3b98f0984e60ae2783c6f30e193c166b3853f1b693c0e71887148ed71e243b54f018bb6155a35bc7970d6e013a77fc7690f3e1eba774c7490d9f1e943674b41826a3ba23c6c7ad0f1a1842365c7a70d952bc606b810c95a32b4427a84f709f22b72568cad115e214145a04ad18a0e142c5684efd95be14445974efb967613f45754ef989fe140456743378cee0cda77bc4cd12253bd609681149de70e1c2074ef184ea09dc4d847038f3e1c0a777c6430f1f1e7c3c786108df31eb437c46c18f4a1b0276fceef1dbe2ce2777c5070a222ba2776c30d062627d2775c7070e191ce639c86bf8f4e1afa774c0cf00d93b9e068806c9dcb0bec17889b8910b220c442806c9dc7013c0dc86e50d691ae602786b90e993b8601f82608dcf1e5c37348939122224c036414f818e01b20a6c14f0036053276fc50b15b53b7616a8711099d11d60f581b688db11b430c84749db70d4c1a6846a9db303440d28ed780d210d276ac28505063a4274ac6770bde3a52388c7110e3e1d6a348c6770cc6179c3484ed38cea0c7426242bf8cc20afa3a1c79f0e851cd63b287349ad737ec29f8d6a9da31c7c38847b5875e126a3b9c7050e0f1e243b946818f6a1c1c33886810c160b42767ce310f513b360e68ecb8bf63b2613182589cdf19d41838e6e9d8f0c2c70a4e738a6639ca762c6570bb619fa15fc109057d3b0e1b885569d8315b42fd4ebf877a0f7a75ec3ad00d93aee35c804e9d7307f42c54eb7887a122a754c4b31d513ad633c832d0d291df62ea867e8b471df42d147ab8cca1a3a0c0c109012e0602355c6ab0f553ace20985fc9d63085c2de4eaf8cf2085c19685ef0d2e188c1744ead8152102a755c36507bd3aa6221849c9d4f186c317846e9d4b19e410b832d0bde0b8431186968ea31edc3a846858ce21a12751c7ab0f5a1c5a262c65b0d051306260806909893a8622284470049128633c832f0d2d126e250862109353a7e2f186710cb60c9c3404e9d878a0f0c0124e9b8ce2195c2ed86808ab714cc2ad4e998a6e17a41c086670ad13a5e1de8e549d2b0cb4348477983ee07c42a547598b461ea43db87788d5b1ab43ac4e938f5a1d4a748c3c1077e0092747c0230295093e127826e9d1b15b42ac4e8b8ee21eea744c5390a760092743c6590a2219fa742c41108153a0e3d587ad0f053a060d187809cab173c72a4e7f8baa39f633886809cf713844ec4e798152085c195825c9cef14d42e68e549ceb39a43da46f18de21dc63cf8770858b0b142d14e7386e2156a738c5b30b4a098c1194e6f84ee0b42736c20704ee0b6233fc6710cfd39ae20885f89cd31edc3d446f38f121bca733c1d90bd60772732c04303b217ac71d4e63805e038407f46b98efe1ae2730c34d07090ac601981f1035a072a153c2a70c360ac2070c0e101be18c272fc27d05c139761d183ff0861396e311862f093139660228351077a0e0a72bc3a107460f7a72ac679042216f2725c20d1c95394e02181f500d9394606e80fe9c9f037409880fe9c9b04d40ce4e4b8bd6096a724c045074e01b219bc679066d391e29b86770cc618c214ec29d0581391606e82a101fd390e0488e418b9e08ca71fc0c9033938f61d8858a8dcb1e9c3724e3b83e2010c0d681dc990303240688c809c73010c0f981de8e4f1e94393442b885601b2384c7090f5a1b7a0bfc31f012e05fa71bc6710cb60ca43434e35876201b2358c7a90d621c1c3c582d10b3a18422c8c5910b2a1844168878f0f3e1c2a719c0db0205130e03084c29c631edc38344338ce209dc32d82d91c461a02217c42f00ca10ca717c37d0049152629a85489c5b1b4c3cb86c29c571f0438ec3410d5f1abc38e417d821205f2714c1c91c4f14d41b285509c4b19c434186850bfe163c33d4e1d85a6181470e4e238f7238863d687089c3f09d41684e1d85aa165433d4e1b875a162a3bdc6c10f4a1cda162c7ad0ef50b0e16280670585386631a85c90cf5385e31d866c9c2b19cc0a182d48b0b1c540d1c7b70f6906860d080610345160e2c1806b0b09) (q (ReplayFast.packedGroup 6 0x69a82ecd9f20b714846cd505981923c7282bc51d094a3b64068818d086a0e8c24d505581a610d4829c06b04dd41467e58ea3209f170c32082fb0cf5413608490031a61412e3b4871aa09316a42dd8232a08f0f4c1ed85bca08b018c2c540e981d218c20d7c1af0395410e0f881d8a0831194080503f81ba040281ec5610b1540ee362875e933b2674285898aa07301dc048503780c21322056c075018202b2303c6070c1a40d673e90339c460b42818c079019a0242717cf31202612640898e2ea05f3a747fe502d84e60a3a75ec0351d7940ae3b1866aa05310f421c8b0ca04f192c7508470a04b163c73e50238caa194c51350218d761e6277fceff0a81182e30582d0a03f04c414f82caa03b01c404d501b80d201ac164500f80c6403a80cc06300c20b2a80bc6510c6a19ac3d0879b0e0e1aac2ab858f0cf5405609582c8a0273cc424e50118c4618bc24e500f80c20b22806c20704911e9e1d087a6a0171d8c3dd5009835606da384c31f040e05fc38482d4a00f04cc79e500584220b92801c1290235400606180b09fff1b2c3684ffd8bd216f27fdc07702953fe603e814a9fef19141398ff581ea0a427f9c1ed1d753fc613a82ed05a53fbe030826e9fdb178c4cc4feb8c9e1a0a39cc73901153fa613982ba9fcf16cc174479585e21e527f2c64b0c613f8e0da85429fc317a433383810ac53f7e1d9858c9fbb0ca42624fdb84e61e3a7ecc5a105b13f5e17a87909fab19443c74fd3841a09727e8c20d0b793f3e2f7832d0d2d3f360e482ae9f970bec19f4fc983f209ba7e3c3bb0bca0fe27a1c6491e853cce79982e69f531a4c34a86231f513f162118f7f877a17a47bf4fc38b9619242a44fc18cce15a2245c1090952122a7dfc12702293ef60e4854a9f77197c0e78f170ee71dcc15c4fb98a66197c3c742e384fa0b8a7dbc56b0ac938a63238e289f6b1d8c3364fb38b7608da7d8c27705a53ebe096811a937726ec4f282f3151126ee17f82f713753eb637e86109f5707d40ef4fa98b660b827d3c06503493e9632383689f4713845174fa18b42133a7cfc44308dd3e7609a82c89f370d742354f9980c210da7cbc13d05a53e5613e82aa9f2704a408a4f9183923e3e2e685509f1b172c1b54f8b8be216f27c4c7630e153e1e10882e09f0b09f431840b380fe02ca7c1c2111cbd3dee3278f7a9ed73dac5174f81837a08ca7bfc38108093df633185e70d1d3dee18c86829ef31c7c39d4f778ad60dbc2b14f75894a19a27b9ce750cf53dc61a683829edf19ec76782d29edb179c33185690ac607dc2c64f6b89c229027b4c44308d53d9e0fb81d89a1711646854f658c6e15027b1c7930cd23d863a087989ebf085c130478b8d5a1e2a7aec07d01553d6e355879a9eb3108c2974f5781c63d5609581149c3b387401183849ea7080c2c34f518c6e15bc3354f4f84ba097c10a81dc9e9b04c407f4f4b842e0b827a4c07d01653d1e29a836508e23d1607080fe9e8707241544f4186ca11aa79fc6470a913cee1b284430966191c2354f0188463aae1de85cb1d553bce03e80ac9dbb108c1de84049d8717bc3d54e6d8bde1a52731c5cb0c8e0d942a44e458bda1eaa721c0e30229387e2718a369c3b126c24c844b02292d0626c8a2e95e3081c16c47b78402162a3d6c5ed0d1d1cc639887430911101e2d884068f4f0d341c34181862206023d2c6751db91e7e01f8f3a8f3b005c7794797825e398a2c9c02f1c8516462c985908f2b19bc70e47938cba3b0a219c31d0865176e29985da8f2319d470f478980722bc23c3c5331e011dfe0ff8b4088eb00ac23a476d863639b2262c6710989041601781048ecf04c4722429d83f60a7216ac67505a9150629885408aaf14cc2ab41b9805606e20dbc02b036d0d6e016835a8117009c045410d80720432085c039021503de01480f6813300dc04c409b806e026a04ec0370139074e01d81d283a300ec0e84375807a0dd21b9c03d06e50dde01e83768d0719c434145598a6615623b2c7ad0ecd1aee3db86ba8e831edc3b6473d8f6e1d0237fc7b70dfd1b763db86dc8e4b1dfc39246c58efe1b12396c77f0e791cae3bf872c8e471e5c39146d38f2e1b4a366c7970d991c7e3cb872a8dfb1c7c37e46e18e3e1b823a3c7650e8d168e3c485a28ed31e243c347638f3e1e7237dc79f0df51d863cf87688e271c4c3b1474f8e261d3a39fc7130e7d1cbe389872e8deb1d8437a46ef8ec21bba374c7610dd11a9e3d386a68e431e9c39046db8f4e1b6a352c7a50d491bae3d286ea8c231e54308478b8f26184235ec7910c211aee3c58610809f1af402746b58d76013a359c6b5009d1aa6359804e801b1aa400646a78d4e0032746c5d30a663a323a9c7b90f5a1d4c26742d18cea0b4216cc67505b10b4e33a82d285af19d416b4e198cde3862343c6710d0d133e33984ce8a8714c42a14f2b808a3caa796c0451e593bd60208ef49d6b17bc75a47ab8cee1eaa732c1f11cc9399e0218e668ef314d43bc4e61808a398273cc5f11cf13a1e2f08e869cbf19e472f4e4f8062393a728c0311ca1076602181d883b7010c0ed41dd808607720f0c04303c10e1e0228386870b01141c24383808a0e0a1c4c04507111a4e33b86928d2b19dc34a468f8cee1a3a34bc6770d2d077e02181de85d319e41744091805e02420d9c53b0365) (ReplayFast.packedGroup 6 0x3e9c8384e3580c2019426340d381a638d2894c02d072e3aea893c07101314496119823901960242877d11921dd446e01f805104c209ba58ac5711629042e09080d702152aee2b68aba989f446c61f8395189d40261469008a247030403a80aaa24300cc0178238a0d301a482f4b4f8a6a14dc5a790691689447e09380db0201447609780c9034d446e1ce83991871446600b80510121445e0ff82c8a22b01d40575113a14e17ea888c6d50219443e29a853716862d2c2bc8b48a21b0fb423f8ac4a21704a4884c18d03392fc62d685b5082210145f88bed07da11fc56784cd17c5441e0978f3ca20b2c642b68b1ea207048c2409101821a3ba42574f7988fe3de2873c0dd02052e0605b8eba96ff049c8734b7d96fe2e045be4b7f8ade15c45bf50ff9c621bda5c0c579170143f600d8090a1f7024400d80fea1f3187c315849ca1ef14d429b85829e17197c1878f17039e3c2a87ac3a906d143c601890f09dfb19f45688efca1e7311c629848317e143c606e90ef80ee3a222c3c5350a6e01a40338586a1db018c0d350eb8baa193c73e4fbd8c923ef235cc6b9095d3de61cd852307da0dcc7bc841c850f16942d5825c836306c414350e98b9a1522873c0db01fd1d361a6836a8e4b1c943a650e5874a131a871c1f503b9438606d81270231437e141821b05c13d9e2b48f670ac543762a881fd0a91436e2e78238a10f18dc84350d98196034c1f150d781920f9286ac0c31eb9434e020803f032d43460678f1ca19f10f42674fb5862613147da87baa19b04d416550cb8cb639f27f2c5370cce110c7f250c98f3219b2863cf730cfd1e4e2998792a18b17b425050c38d463912860c3811fc242e425185691dea07dc01081d88dd707b43754f638bae14cc2b88f62a17f04ac08d50bd8e821ea285dc7b10ed217e285cc3810cce1262787c6591e1d42de2e68236a16b15e43344d0b9bf6342c70750b38286345a858ced10f8239f2713c6471c4d42be8428668a15b19a47b08556a15739f42cd82d088a31bec3b1878f0522114433650a98cd6429e3b18784859f1674167878ca14b0b0c6c750a384ea1e34850c79b0cd53eb681682731f59427e13986ba9e073c0c19e509d8ad6398a84dc4231d7d38a62e78e28a1330ca40be50978c460aa2840d0810f7942562e184e105fa19ec31a8992a127188c17350918392173411947658eca1e0a847d02b0f7542362bc854321174214335508988861322843c5790a8142163b2879a9fc71dac7f150838ad642063b485faa0ff190417a867aa0fb0d942394fbd8b9a3ef283dc18d1de910be2178437018e103a832c529033d043e010801b021e404a82ec0e11c053ff61c383831cb23ff282ac11901cf039c07286309fdf01d40608091015a02ac78dc3bd0be21faa397c72f0d8d3b8e2f582589db3030c0c3819c87d3035c07b43e187d216a41f04e118506086c1734e03825e04020e9c55503a515162e6854a87af15141eb83688deb16ac2dd83e4881b1cbc36c4407880e103235ac5e70d2d09a635a86f504d1256e18b8309061e27da375c03b005606ac77181d30dd61b8c354857b03711ed60338fee884304d40d3429d8a3a3c6c14e87b508423df44ad806500c6033c2c58e031c2217dc7ce8dc092b70a743da84211efa14744ad81a700ce04d42c5826f1c22380c4b0c5f71b81256e28e8ed8853b0a7428e90768f6b108414e851d0f6a04dc838806500d60ecc0d2905d1fa209bc6cf47b58f6a108414e90551c16383c20d851d20c2380c13289610956256a82ac51d1e373f440d047b588420a7428e87b5047a099483b90651c051ed6210829d0a3a3c6c26081a11fa241543da8e0b1c1e105c4b384a712c93c6e28e81a120aa3f4483085cf1efa1ed46cf8e0b20ba105c2c1896712de191c1b28551095607147078f1b1e3941562f683bd20a93c6e7be851d00ca030c838858b1c0641743da85ed1e3541e6309862108dd41de09b907120bf01940d350558816063c34a4fd18bde0cc434a4e119c1a148c7084f398b4a16c41f24e039b3e36742918d9a88430a747be851d20aa17b43d686950c261884210833103411fae2e78fd08843034483b826508421fac1d8858b00ce34c23f5c0d10a3a1fac8388d31026a3712698c51d034d1fae068806900d60e8c1d781a50592380c707818d1e72121c698442181a214742108ed9086d1086068851d08420ef43f5858b0b06019c0fe85cb034a15440c787a7081d1fae21080d10a3a417c25280d11f3a3ce425584a70fd61fa44bd806d025e11ba79cc9831e72261a83bc0d10a3a418483ac1a720e704d46c75071826e1322834c56d16954156068851d086a3b6603481a68f6b1ed427a84fd12d11ed64c084f712cd0a7628e8e450cca1a4c14e8ed901a2063421a83a30f690a7682a826504c61eac2d985a50cca1a4c7618e451efa14748398e0b20d214740d0832f20e213dc4a682ef1bb2370409a829ca0e7415413286650d263b0c722851d082e41c618281a1065e252449a82ef12d241be0a0906d9f6241ae7188715067d41a611a80c903423c740d3818d0936127403483530709417670585f71c253b8e01585730ada3b8a82bc1390591415633286931d86391428e905d20aa415c6ce83af20cf034421a505d9d864174832c51d20c1418e0718ef4a0c3033c137905f80ce))) (q (q (ReplayFast.packedGroup 6 0x2e3e2b88b8e810b021403b83e48a9340ec2a483a723fd483e14191cd05d147fe86e858b0a91386e70d869b1d4a47fa906c4db1225482e32885d30ae215647b0866a9c370c0434d83050d6a386c8fc91fb240a15c426d920993b626547858a32a40f19cc21d878ca40b269c1878a42a3ff47fc901c4db1465386e10885cd0d6a17bc7e786130446096471d87790a96386c2a842238b9a088c2a5855124030eb43db51ff861e47f626d8994a3f726941878a40a3f3268c1878a3ea3ef0b2415651f580ce07d408082ac9ec718e47b151f38e0e156a756c5f11d5947c618990caa3df085c19582e89f1318dc8e78f891f613f8e2bc86370b82420487582630f7a3f8c11951ed874e16328f5c2b9048e47a63798704a12f184c84b4f81841e3e02191c31d0646230a72fc2171cbd479e1329080813f027c203411781b6045a853c63d23ca429c8e751e58af22b728f1c65b034638c473e859b1cdd150e2e3863d0a85409632786350e2e1c5435581a3204a19ea56ec5d915b910b6019805d0062016c16482a6837b06f40d9442b885a10aa8f0c5c10af21dac3b49087079617e28efc64f23b147761088232a3b7473470851d98af2475e84790eaa10317542e090eb0af242028eac2f1040e3c4c7678e6ea3a70bc433d87a91c620c3432d8e6f0b363dca8dcc7a90b3646e27eec3a707053b061328ec09ceb19ec73a8fdca3a3190c8e7c5792349473600e80210295472e2f182651c561a12854d0a90bf5472619391a5201643aa7b9cf731cf9471e47c850f16113f5e83f8ecf1fad47162b68f16962b15e458a51a58caa19aa858c2ef216141360b3904ca05f14dc8174f338cf23cca7a3c6471e8d1c961cb8724a237015488d4fb58c9e3ed2245c66109153cde0228f368303144c0c051358736469256ec5c315b9146e038851aa18f193c8634fbf80e244d271bc5151c6d043e02d810e8b3f036c7df42cf8b3e0b3a303c5970c0d432e2ea90ca9dcf01047735177817645da89bc0bb226d44ae091912aa013079480450ef805e43ba0e9c1e903a53d463288f5087af0ec41eb5199874e46628a2c1372289462e1e0918a803303ec00c473982661ce2843c5c1210d1e4e2ee8792a0f7039483d45db8cae176a3c4c1210f111e1e32b87868edb19d43b64105825e04123b3c0310ecd3bce0608ef2a38704bc81f474d87421d3288ac0c122291ad633186b49f2319247c84f7187423dc2796c3a31e5939960d68e649cc30e8473051c18be202a413051bb85da09948dd51bf85f6099438e904ea32f0a048cb4f0d8c763c328dec7eb07aa08d28ddc3091e061e428dcce3105a146de8c48b02a1630c340a090b105a946d61068258a367163c2ca9034a3630ecc26551af94822a2418d89a4a35b1e3438082b8a1ff191c2a74f5d875e131a234c2ed21fd118623084690c613bce03a80ad0be202aa0c8c1911de617c47ae4ef383223bca0dcc03902461ada0d5c1e90a7e06ac0dc51ab87e205dc04e51a98b52102a8d3c1ff0f6a0b228d2c52307e210728d1c77b083946862d985bb081d467e06881a69edb3db42c1519d8b4a16cc119519b81a23c72069c20101a5020e04280830b7946662ae83ff070945c60669170a32f09fc0125043835a410a87fc2750f2243fc1484ee782523b9a392c72506b53e1633c8f8495d70bec7898f5b1ea12b7613285fa921314e429b862b0c3e12641d1838491e32b7448488f10a0a245256ecaeb15ba143459d4aeb8a2614245755099825e067281bc46d08d6192c728425f80ca40da12bc25f0b66095a124c5d9049138de84c86e10f8238da8cac5cf07bd3e367c683e4a32714e429a836aa323030c779518989aa46228c7cb03231b13c45ae4f638cba12a47b150c78c6a431a8c5c08d0426021a219c2070865462627084db1625461e1ca834907da453289dc36720760d3c20240eb870644ec1c340e981d603a28c2c5831c4f172c71350ed80ce43b28c1c5cb0a95456e1a4915aa3030fb48ad517f8a42133428c517d80ce018c0ce41d1835607428bdd047012145e61d2806ca2ef01c489b5175874610041c15173879210728b8c3d9012145be0b3819ca2db059c0cf423b826e132a118c2310b5608ea813c21f0b79006600d801900220084813516b851203da8b4c137083d459e0c38fee8e4b1c942575165875a0daa8b1d0e9039545860648090a2bf008c1a3811708ee0dca81dc34d07420d9a28dc0bb07e21484266809b2076146a8aec665225d456e1c78372a2b3080c0365157826e030c0d251558b52103a8a9c06f016e026a8a8c0e30231453e03a80c1012145362438372a29707f47245149883a1cec39b87230d820d6c003809aa28f17b434a5145875e14a4264459380ee164a8a1c011003201b200bc00f002e01b28a0c0e1020144fe1c783ed083944f61a78368a27717a42b24f4d853e3d32727c29f1c9d01e603c807b0b7944e61228098a26f0fbc04d513582d2090404c504182d240720cac1951eb91ce606e9040883f00bc064806c88070e5405d83cd00de1ce420f43fd87fa100c2de5133871a0d241b9913186b61c84394512f8bda1a5a3c8c2ed06121e42896c6350cf52a6632d83131c5639f2277c4ef09e213842798a98a257120c0864ed780c23b5a81ec06700d240f27f9c02b024600e41cf8ff2898701942614fa7826e) (ReplayFast.packedGroup 6 0x198c6f1856b234a1e8c3578ecb85f20cf26f1c9f512aa0c3c1398565039a3c248f587010b3a481c53d4db38b8215e488991d08edb492c3b6906c97231bcc3b482470bf607347db476d8cea19dc22686390eda17bc10683310d6a1a5c32686651bc63c8c6d98b9114822e6c5a8856f04ee10e481091a49b6718e46d98307147e3b2c51d4de39f223ef490091bc9b6718e42c18de3171a36cc90581cd2381378e31c85791bc6483476584391699378e51384a90a56378a765c5d30af217047a8920b0f4207343b48eca8edb1db41778f03028228ca781d0e704ee3c0c4d2820720d60b42781c27721ce368c0a089949b47081c1328d899e060b423b6d0e70c720bbc6d189a514821db413b8d889b47439c31c8da3245e25141038f0305a9484e2b58fbc837b09fc0de4da38caa3ec47c4870b1c621d8c38a866b067a15ac7de8da2a1cf0c1c18489449b13195438587030ec60ae433581cd039e15ac5cd8cf18bce198c2b246eb8bda47f226bc2b309ae1bac54589e704ea249c1858cf113cd1bae6c488db124a22ec13a82ed11960c1c167870b05a203cc21d8912859f0c1c1768451067a099c8dd82750c721baa079c30705da114419e826721ce19548dd82750cea18e42ce82cf0c223eb4380879b0dfa03ca873d1bb05da09d431c830708a23ec419e870b04ce1bae37d87030ec63c34079c29101e61baa6c4d0e71b120c2c13a8cf09b13362409f8a7a9b13439c17c83031b11439e18189bd05de04f46c4c44d058634ec6c490e719c9114632a82ed04ea19d438c871708a238842ce8e6e88a318e422846eb8caa46943758f08a40b0eac1b347a582861e92841cae916723d8c5b744d789ae098c159924b2106249c18582ef027a0d0438b8e211f62290a841c2b309ae492c1318639242e249446582ef060e484c902833d0b2a166c48e871b21063ef290bc2b32496480c908c13d242d36ce5c6921115e536966d98da4a427232c7818e6e837b083c0de42398b5216ec11c51fd877a489226bc677056611348fe85ef09ae236c492892711960c1c17791bd123a3e240a08912a37b08348de921289af135c836c4db16ed135e159924b0616135c7b582ef027a41b226bc2b323fa492c2f7867709b60c2c1068a33027a135c1778f8916ce46f62e7820d0a6a3e440e491bc89af113426b92138a6a17347c89213247d42161dd87a489af42145b984d7157d485e177830b20d9085610a81d70365421690b8aab16ce421451952178c7210ec26b9216a10b18e41ac91cf210a421a90bcab714024836298867504ee485a8fec2b3241a47f2920c13d248548367e6920d1512249410382ef027a4902906cfcd249648341328207027a0bbc921d243078d492e26d8a7aa49307342b2524788160ed42d152458ec64692921c7171c420b52920d06b05a948fe7c88fbd075a0d9a91ec5c50b822ada91cca8904ca2552919c4231fb70ef41f24fcd9f9a236c18488b49f9b0c2c18a89549b5719247e64da3972209944d04d738caa3f6a676d0191c9933ae04b850d19750f1e18a834085670acc34d8d731b560cb419783c7247248d422691c304220c041319091246a09f433c844d0556185c295852d1b46058c6778ced19d6059426d845518be33a47f7874d193a101c1f88ae8878f48bc919827319e10d3e1a783c69b67115c22d8db299e3191407a82f919e148be5208265128936ae2269231245e3abc87382c31b5548ee4928265116948be91882c31ae648cc108844d245e439c07a8ce6a4672794132892ea45f11341748285020636aa6b9cd73065a48c4161844d245e439c6d54da599d211546764d898a56115c6d24d739ae60cbc919921b065e362491cd00f1c9948de098903e9b13113429591c31b1148ce6b9832f246a486c9195235842209f418082e6a467113416191070a563622916c5711e1535ce918844d245e439c91682c319ce1ad471c8d7301ea24bc4d881cf13c548c61808f82a45f084422682e905ca09f4142922d0586040c1138d3d98fa339c0a98d3ca45b0b0c6c1522b8776133a759c5d71d6548a60e7920aa44f15c42fd52258846102a80ac0632029488e3118696a4432e8c90fcb910ade2e6a90ec579173d0f761ea83dd0b79486e3da8db8a11b17048464d899b12115c6704da39d1e368a90cc0790121485e32a9021239d4496892807704711d962e08579210e1d942fd5215877a3ab2909c34f0b7948262d285b107bd368e2268ce508b6115c6d18da507560daa902d1cf067a1abc3d14dab99ce115c2958daaa3f717642fd4e8f803e3a3a72fc32b1cbd47e6027873f08393b362a5854f07420d342e583669c370194034819c9b8715ac0da854a99e30a4419f86f90e2d278626d89dc85670c1470d89e11b863e0c75282b286ff01141bf802493c3386c34d830104220c1422686b50b060acc2f78fcf1d5e193487382c313c22e6c5d18b9113ca03d42b78cf093c30b0c4f08b95173e279c07a856d19e12786791863913c217042bc866b0f421e6c383876923f2174c7668e8ca3f328fc5b789e304e6481a4f0cb8d13c203d42b88cf085670c1435a8f2323f248148fd86510ae2174c31c866b0f421e6c38387690ab2482490382b3147625142e08ec0a4232e547b18b469b87136c5bd478188220f823a0c7410f0136e6067819c9a47370c69184871b71)) (q (ReplayFast.packedGroup 6 0x10ec177906f09ae18d45bd44d785de41bc94e843b16f62da495c8fbd0f36135a94ec43b16f64a745ba506f860e41ba000d10100021ae2966c2ef060e18d4965d2b90e2e0cfa964c56b25614ae617892b8a58f11f415d52c58772168a961c4ab0cd94b0621e8590a57f18d4336879b257338843558e6f0b2a19ea94ec2f1239e3d6c78952758a6a49d2907c21b241d479e18b91e6a26b02ec89a51ab817646aa28dc1710a353efe05c8fbe821f014c08752918cca1a4a91ec5c324794a3e724806d007e101a93dc0630b192e4e2b78b92a4a726244d1837112e13bae7888eeb24f53dde13b8f771e2116763aa875b0f1e3b442ce82d6a053136c59c4f6380d23d8a681c4551a053d8e0308430895b3d8c2564fc1840e0b427b1c4db087603cc8148fc109e22dcc57486391efa2dbc9148f63132a3b0c59c4eb38b8a3aca814c43b2043136c2788b7a9f8312b426d84f1087603cc31c844d16f639147be8b3916de40a42548533204112b68c682ef095a18e49294ed38cce4a422cbcac709f22b2221dd29d251e18e418e8655257239f42f085d10b2e3a6c76990eb15ee0c7413b867516e62e6c21d8507235a3f045a8528fa53a4ae418e90eb257e2c949478b72a57f4a7495c831d1da643ac5b984f917092c4e58984f916194af658291cf16114a76178929c9f630bbc7d852bb841e076295cc7c10d5e0c74177833ea56f0d341b44fd99c423a4c7ec50e98c8e43a295ac639095a19b27bac6471cc60d942b58f7508d544060919100883310641fa40fd8c9611ac237836301f94a962378473097a0da27eccfd9099d4a3e18e86551da63a6c952928ea56716c41f352b18c764692957c13d121d42d631b90b4a55b0eac2394fc1839a3f0207ec0fd00d94aae1ab8472a55312cc29752978be24a5a953c5f11fa54a962838b51088612cc85c8b9aa5473b443e0870f0d5a10f428386870b32133a950c49d253f199c730529d8caa18d4930529b8ae21e4a94ac44325294a6622184b325113ec60a08fb0a52f02a412d5295896642e2949c4ad23194a461c084a2a51f43ac73e85e115ed3f061c08fc0a51b17842858686a4c309dc18e9260a5170bcc497437b8cce0dec24c44338bc610ca937cf311d2249bc012435f8b963a441af8024a16f084485b52898cce12721afc35f07bd4a1e8d98f72a50b04f47b746118c721842924c5e70cc64922941c37d06a94a0601a802f07cd3dde0e7870b0e060ae21dbc3b70bf23ddc1fa51f381ce04723a2d1f30e8949fe08891b0a193427c864527d9c760962848c20d212142be2bc90af210d49ee0e78558a4f315c42ab477d8c9e1df293bc5d51e1d49d629b858318b1458603b9160a06b0c842f18207206909860498260a4e70734905522587764892938c5b3046d49be1bf926d86be0d52935c6a30d21497e0df82349ecf19943184297852e18c2093c6a30d25045e09381168dc70e0433385e91ecd1a9618b925e84f7488c17442798152095a0dbc27b04f21a9437181b6a4d307fc7ce526785fa0bbc541526585fa0be44ef52638ec641b2303c6710c0d49868d991d2a4bf178c73e50ab8baa170c7b946118af2421c22a86688c0f181c308878f1da21eec85546078b3a181a051c0a3010d497624e849b08920e12829c06520a5463626d918ca4b73a8c19f52599bbe33040bb8d2aa4af084417452558cca128216ac30b05a9494e183866d0f461abc19f500fa01e069a8fdc331225d1db6041876c8dff1bfc38a509f8caa427a810c67504ee1954810866ca0d709948fd479186120bb48358790a4a3199491f524f84ca17642fe524d806a00cc2a852438cca1262920c311067d48fe2f783310d2d19b632a866c9fab14cc2ee83bb0b451ac62998fd48b230bc4337830704ee19842c886b10cf548e6718860c9e0704f4781460d8b3a1834168522f8b960f8a90ac42324290b9610b832b05c9489e13e91eea44b17942d15217808601142b4520d8b7608d2903c265068148062e99226a3db136453b51eb862246f22adc36f0ab546f617e833e8ab3174c2b886510ab10f1e13283c6a22717342a6508385fa44b2079c4f101e541b62b886510cd53ee62e5854c9f6f05041778fb68ddf0384081400d8dde00327dbcf03148d3c8e0a08f0d8612081c16a4f03860e3ec2778c20706124902764c5a105a9378e1768f0c983701dc0a84915831206723b6c0e902a11bc603480670b1919160a0891481e703cc34d44d78ad64692234c56523da15a2159c3310d6903ce26b82b30eda378c0798ba313ce0bb413a86450cea0b0c52191bb060e269c2f7820d06621ad434b8c1b173e19343328b5308723ee48d6871908a30734764833c81e70acc26b876d1bc603cc4f282ed04ea18e433a82c314820c1c32a8451067a098c23489a50bde083419882590d2e306c0e68665235a10e45a844698c7203d423442cf848e1bc42ac40f38566135c3b68de31de23c0c2f7820d06621ad434b864d0cca3c8c4f18a3f169a0bb416784390e1603cc7374f238c7214cc2b8920b0cd607343cd91c1240e420a781c2b309ae1db46f190e71e0624bc4a282ed059e1c2c73780f308762652781cef105de368a6f1ca8b151226f46f186390bde083419886b50d2e2a1c332920b14de07347b191c114b1378e4fa86550c722a244aa92390bb20c3c9168a870bce) (ReplayFast.packedGroup 6 0x487c57b89250a1a402a96cd2bf162639c432582a325de18cc96f8f7d16de2dcc9148a32a57f13c432552858c9613c497790231ce24b743198b5123cf17042bc8fce9ce34a14738864b16264bbc30991e7130a288c74a84ad14d5479e5898ec3134a479c4c852bd895a2532942c64b054603cc93fc64b248b13948c6508d948212b45444e719ce24bbc96e85790c962c4c15186490c264b7c8468e451d86402c4a2899512e2143425688b5220a2552846c989144e3a542568a6e9ce318cc97792dd0af22c4c32591e705464b7c922927f0bae170430992851d862b2449d8655095a253484690a9060206d473852859302287474a84ad14d149fe30987ad12d23b0c5675245a5c2192a8f3c4d90c9547662f38ac8a38f0bc495f4f7b86160cfa578c6a30539192e7bd864b238e29748e392ef15e24b742e3864b05e244b458492ef25ba1ebc3b18633239e4bf48e3c4e115e1060e0c184cea0173df49794af18c9628643258af112fa4bbc96e86490c66195459292db0b823f3e13285d921512bc6325861316263dec91f8a1914ca484447e417f82860eec0bf86df1d263884267860f15e1184632983710bba184237bc2fd0ded3dee7e78f7b0c96138458441838eb61b840c14fcf8c962c947bdd2ef25ba192c31985c10af23dec7e7906b25b21e127e7cf7b25de4b7432584e1214e283a7bdcf7b1626192c309897d065a3a5495e92ec9ef72c4c325861309c23f3c4bb4b139ef6192c1518b2d16264bbc96e863305fa3c4c3d78763201546462c18de0a15b0bdc942500ba34a286a7dad2450f5d3dee1519020964f16ec1ef4b13a5de4b742bc82a30c962c9c58984d916e914fe6cb853f1ac90446088849c9cd72a3c2568a4696270a8c97792dd0af22e92588c18723212c0e7ad912c95ff03cc3d64ac981e61a3a508c6af248123de7358eac8c2315bc85642a385461844977864f25ba18cc519831323b22dca151c4db0545184627882a28b2f193c2ea85790a063c4c3b2833b23bd140e3278323a0561eba151c3230546192c58985031ef64b72281c7af0ec60c8c97782a325ba192c31986190a0613e4285850f0a0e23dc5648aff24fe28443088b108a070c8c97782a325ba192c31986191606140c28084ff11ea165c57e927f141e18445834323a5ee4bbc15192dd0c960c8c586850b0a1e2b3447e921512fa479c592432386460a8c325900b1f6a17548e3500b8c960c6418988c28647192c191900b1f6a0c5c27089769f6b4b742e392ef0c9e18cc7da43238c960a8c90a832306264c0c982c4e1158d4c0e96e85c725de193c31985e11f6b0bf47b94323941e142c50142a386464bdc9818fb525ba0a8c977864b260a171c17e90c6a60b17542f0900b242a2b2a981c2a31f6a192c8c484eb16053ed627882a2964715e45914d0b8a5214ac70542a3a5de18cc98293031f6a129433e86490c961864309930709321d3434d8dc90546342a983d2ef25ba18cc982831326063ed4254864f23b22d42982d20326074bbc324864b0c664b6c5918b24a60329ec97fc43b14654bf63258a0ea3c3193c17891e0a5f72a2421d8a40a5f310ec50046118ade4692191c32309b64b7497783230c224be45b946118c221df297cc4f10645478678987a903460c3434149538876232a191c64b25ba4bbc32791e112a60bdc1914953a3c2254c32588d105fa4b742e3864b0c6639d44f543239e261ea40d183230d05478632592ef12a629947f1c43b1431254e325895325ba4bbc108830124620c14592877d0baa3f8c3de85cf23c22a7297bc64b09dd402e2ea85e312f1254e325895309c223d24a9d2dd12a61ee43558f7b85fa3c4a4a9cf7b25dd250e327877d201642d2262c31309891a164a1831d12a5182e34286830b36182a97ac26304b94bc61039224a5df4bc432584f125dd1d163a2848c924315b449052f1a5e22dda979c5831c254bc632584db09c22ca2977c4e116154bb63518e94a5d715b43c952e984ca0bc4184871d1e25498632d9260a5bf03cc35152dd8c96192496f8b0509c24b72973c3a703fa163293fcfe1217249fc76950c18bd24302234d043038611a2972c37d09454b8e2d98696a5c3138c8c651bd9d4646f2812d025067d4b7e27892dd8c92192c58d84db16cd44161978692a11f0994778c2ef1de118463de87bb0ed61d8c30847658b8215e43b24b238c9e423c3be47658bf61d943c284550ec642d258bcb17164615bc58e4b15962a441296dcb25165215e458d52d78f621da456e52bd8cfa192c07992bd25ae2c9296cc763234a286296bc64b1652192458d85790b82184c8978acd0bae18cc35a8697164217bc328897d04ca42a295ec64b0c9218cc2708b091616170c17e867b0f5e1d8c95e8a0e972b15c42b68b948c23193c30844c18982383a96ac5ed08094b4e1d283869d67099475952d186ae11aa967c64706ca0f8486e842aa2b30ec48ac52b58c7619aa94ec387081d472e18b91ca94eb136c53a4a87950e138453a4ff5a0163c3a6e1c73307f1309e037809893c318ec37d8763205a370c95847a3825e394237ec28505d1028e10b80a28def496c789444f93c218e416182731fea09cc31c86550dee1bf43d1866d256a46340798c271846113c35d4ff585f23fd27c5c2171f1541be077847289af0b3426b82c305de0c0c34d8da889af)))) (q (q (ReplayFast.packedGroup 6 0x2b4443246bf80162f641bb80890d7e16d42d383e7179230f42d68c3908164b7429083f115251afe068800b17b21afc09981a68d7f002c5ec862b0c2e11ac8e146b3825e467a1bbc03f1cd5094e25792930961002e0058c1c832b14ec29c802f170d002e983800a812b14b4620408b84a60652005c00b0b6a169c1ef815702c22ffc81c8bb48017438c608800b0dca025435f80c901862ed45e4806f25ba022a0e9c0c9026a245209cc1351b71025661c80bf017a30545da8227044a30a48048c0e8017438c3688029182200ec6188beb024243dc62786b30016074c61c400b801630446188beb024243dc014803b0da2313c35980b501ae04e411e80b50da21ca41d783a3076230ec61b8c3f2256120c2aa8167012a0ddc9418bc8801730446188beb024243dc014803b0da2313c35980b503a6002c61c41d3817e49a460a400b8da230c46278beb18221bb43948139075e0e8c1d88c3b186e30fc24181d30aaa002c1ba413998622fac36880d70c3e18b431285370c2e04e461d90f91e6e30dc89581671c9904e66188beb0da204e497e8c3c827304e43c4816720c9313e5f585370a720e2c627927f187e0e4c61b8385070e100423b8c3d179205dc3c44c4f8a6a14dc6274c31a02a4c0c618812b2211313e7a98c4ea60704ac6089303047e445c60a5303860a187c2d685b72606305412c930718724c2434b8b8f06262502984c5350a6e17dc2c18c3ea60f31042968420a60704ac88b50f783d243dc61f52fd88ee14dc29c8481090e30ec9698c36a5ef14ac62052f3860606740c782e892630c4c49852ef8ade15b45b84b8f8d362e3a741c5fb1d063f72976c311060e2372770c4e114692e3e29a85370b062e3a595cb2b008616b42db832b1dc22cae3168b2aa5cf030c84c4e6b806214ec29c807d01ba00925cec2db0605191609e8644972739ac5964b8f98b22e3c29a853716e22e4c5ce52e188de464a871c5370a76438a595d2e123dd299e5338a1b9436135c59552e1828e0524744442181a2108293fc20324fd40ce1009032a5bb2ed41e78c38a5b31aac78945898a6a14dc10183ad0b112c0e581866a95d7194457547278e4e0dca968c3d906d14afe2328b968ec304a40ce45418f0a1d8431586170c7a4b442a04ba184ea0bd41474b8f8a6e2e3a5cbc3ab23252e3e5c785790ada2e825c7c5350a6e2e3c5cb52a38c3e18ac2958498a50f030c0ce52858b6a18ac29a85a70a72185c1d483ab07ca11bc1b6528387d602c2940c3af086949fe1d89032829f0ebc0a744e589d646242728b0ca35316948d4513b875a44ea8aac5a522a949162118406a47333341f98e00a46f382c70283ef199d48ae64b8d5702a6341a90fc56d150d140e2f38663242d0cee31a85c30baa193c281921f067642a290fc63523af193c8eb45038b8618d4281912c868309941a0924ea29700cc8a551f78cb60c4c78451f58082011425151e988460f8284dc5cf2135397623f84831a650fee1d18e5d08620fec2de5179808a45e28ecc277060e19840e787738ee639ca8e9c5bb0b564a028dcc3bd06ba4a0a125c2bf23d2092a130c1cd04c1060e09f818282ff0c2c286817e848f177c12345ff8bc617fa5d1c2c31b5d2dc65b88ba285b3141c21e92a31fb20b643dc859b0d0d2dc62708b709eef10f49154e738cba39ca2b4c65f1eed06c629b8667070217a476986310ad2039c0d84ec9861a141c32c843d05de050426792a31d91414633a867b0f621ea491c92f08eb314c42e387591e2540ce29b85350b111a0631e91d28bff1a042ff8605206517fe73e85ff0d013f762e1867a8f7f1ab43df875b1da20c3430545658ad215941a88fdc848f0c6c78881cf1e0e091a825c28304360ba2805c2a3055e0aac0fd8f9c86c30d842394e738bba39ca7c0c31120a13d0e18791be9b570c0491a827d1b563d0c7149236970f01dc0124b5b970e13845ad46098c1e182430182f11df70c3474ad1b3250e46e433d4e7185de0bf45474b13854600cc01882ac8ecb2b4477d464b85460174019803100b647da324c56925ce1592308c1f123e90d06825834089173b3c7e042a38c96122c26c92ef0c962c4c15192dd0c9218442bc921f25be3df2308d2ef0c961d9425486530c222c4c15192dd0c66184c33487a10ed24b7c7c089250b8241ac45a8e951ce13e06151864b25be1d942458b130c9214248054aff81e63df2245d27f0916192c58982a30c264afc57f8ae88917192c278848a9ce3236c53ac4ad1195122e96e92ef0c961d9425484390ca618445b990b50f321cf44898513091628ca308c64b09e2184c97782a31626192c738918d14ea1d9496e86490c6603cc8828f7d211a18442bc84ad201628cc2828a0c94eb4b7c3d64611895229d43088a589ce313943254b418d463df23b2c64b248a2c4c738864b05464bbc96e86131f02476494292d9159217445a0876525d2194454352d9a3b23e04738864b25de4b74319908d25da479a942cf811ce2192c977928504ca4232942cf811ce2192c977826516832d0425691eca3b32c4c32582a30c264762720c211060239027c0d285162639c432582a325de4b743248613257e4b64079823d0d1e3df47228693220a16942e8858325c215e480584cd1ac24bb416d8f490eca334413182411f0207846c052ed8ca2195451f52e19efa) (q (ReplayFast.packedGroup 6 0x4a8c88641958c56185c034813725c1013e29b92bf179e013c3d38bcb0b0e11fc5e8404f894204bc95f85370b12398402781950a5a43e455783628b13187c31584988b0f2f4c250812f0b5a16d429a85370f4e2f2c0d3852d179a10245e88b4f221e0fb42b78ad28a772a842708a9e8a7313c481444a18a6a14e403286a886ef0364880436d801600141b6858917890db6076800b075a14d429c8369006a16d42d380c306da0ddc25081370a560f9448481a48943002c1b684a106ef030c01f83ad206614d429c836922ca00d42da85b70c5a169c29d812f06ee3af41f281fd00ea08cc01280fb25e50db606180ed0a5a161c0d340ed800a002c1b680ed0a5e03f429a85390dda0eb41b48b87034d1aa65c3836886db002c1d491930c5603b430b846f032a2f541bb8bbd02b6302a076c0350c3e16b42db92bf03d62e1c39f81950a522aac1b6803f0316061c076868f0d523c7c7444b878b6a169c06890d6921314ec29c803f00ea2422555cbc102c22ea2549c4011cc11cfe95f81eb172e00d42d685b50b4e14dc29d853907ca1cfc25987a7080a2f5401f8075015a242607680248e7f032409b853b0a722f5401f8075004a067c076c62b0c5a062c0c380ec8ddb316455586ed16b51b960c68f548a8303440ce436d81fa067a0f5c62b0a6a14e430b836d0a820da2078c0c92131021606481370339013e2d685b50a6e07aa002c0850016001402740d580a6069a027c093006a16d429a85a70a6e14e43728e6101fa03c402b838b07520eac9428f2f07ca035406d836d089a417c28e89090e7e30046018c0707de013a39fc15b17562ee40b4910081e316d429a85a70a720da41f280d101e21b9e2948f1c8d532eec5c340f18b4e16d429a853906d20f940689193089a03f429b86e51cc218ac01b8093006a185c23780f100aa078c79780d501b61b9c6028bad18022f8c1c88027016e048c24186a90d721b3c28e916d22551b9e068815b17562edc5dc816909060e44698910081e318ac8c9861708de169c2da85350a720da41f280d101e21b9c0ae815b17660a7c5d846e7975a05945fc829f17ed03f601a862b0a6a14e4034806700a6018409b919301fa0da2372c5b50b5a024c1b1840e88eb135437243638b6e16d404380350c3e18ac31686250a6a169c29b853b0a72185c02283a10f4e3cbc1b483e5084610941b1819f022638bc95f8f3486c704dc08740058126002c2d685b50a6e065400281eb88163982002c085000903f607e80f18c56185c1b1846f025e450c07f40058b6a002c0ca85ad012610245498bd9000a4afc02780f107920252078c62b0c3e12642da85ad012610240788c43188a2fb43bd913481e303c4625847f099a2b3a078c171017645dc363873f0a4244fa027c62b0c3e12642da85ad012610246028c0108fe2faa002c00b17b2065454980c9006e14d429c8bdf075604dc1b483c917b630046018bd7017614841c78163083a2fe439d87370e7e1b9c360800522de44da002c029000a089c1158bf517e607ac23a80f1009d2f6e0b8815717ba2f6c05d8521071e468c8bb4bdf8c2e187c315849908de2f845ef815718092f862da85ad012610245f08c0118062f5c22b910c97c316d42d680930812055c2668bdb08fe2b3a5eccc0717b2055c5f04bd9980e05746158c47032a31341c780bb0c3e18ac54992bf0932314c2928bed0d8e1cfc20e83c917b12fb605d901d2082059c08b8bf097b30324048801b1e9a3082549c1950a6e0fac7308a92971f18ac30b846e832b14d429c83a925a10216049800b0b5a16d429b808517b201dc8b8840b1cc22a4c30f8bd9032a18ac29b800b0b5a16d4049807722e2102c73084a301922fb4484813717fe2fbc5c789150d2d2ffe30f81950c56128c0648be1188e058c6158227122a305c04985ad0b6e14dc619825d0486494c270896897df196429b800b1cc22424252861f0c56128c29a8edf0a0e2b8431e8ae7215e2b925f6c5ad0b6a024c2058beb959e138456d4bd9801616d431585350b4e14e430b928523260da423783e5179314a48cd4bbb971e187c31585371cc2128c5688bb59df23bf25c3cbe102c22eea549ca93189a0fbc6234aab98a2315c2918c54921343cc484847f09022fb2484cc45090e2fba420c12922a1065602080e3032920f6064819e8a830eac23744a18c5614d429c861708de4592042c00b094220f406e808521de1502042c12f1ca203742d3808502a2052c0c49230907b14d429c83a906d20f642a0cbbb02ca30ac7278c2089430374005861f0b5a16d4315854121e201dc0228f1923ea45c40a884051526128441e88410a0e2e3a2a0c00b257e14d42d385370a722aac1d4919306d21acc9198e611212104430f85ad0a6a14dc296868f171e3b7c2708b8715ca2b8c57085c10ba615b42a085f8970f0fcc6244aaf830a067a555c5b50016024c2d685a70a6e102c1f28e61012a2a4e1f883f31885025604a8a9109e62ba204ac4df09c22a5a005c09525ee002a04ac00b012a185c315846b0b4e16d41ef84ee8fab0adc3ea46ed8a6a14dc5be46bf89c2135426f8aae89d313a42758aaa80171afc5ff800b02b62ed2372cb2f09d62ce2005c00b223a2f6235fc5b50c5630f40058bd90c3e16b406e83770d7e2ed487880770082011478c91f502a22fac20784a125fa) (ReplayFast.packedGroup 6 0x165e27685d510d63c3c43c44ed851613b4278803310b620c43fd8e270b9e222c2e385ff0b2e193c5b845ff80221f9c193880c8b2f190400887e70bc63f5c7b9881d05d608448904527840e17fa276c01100b20174418826f09e2216c0198e27111618f4151882300221f9c01782311c820bac78a881c88a718d432087fc86b30044009884910d21b8c44a42c784e6215215acd97079a31e2145c4dd10e503d642b880b095a206a008c2b5002219f402d803500ba1a6c22980f50b9e1734418888b06b20b246da40f588a6004433e80f50d36083415a82c70c6a193c338802f006608d4890826305d60a2c4458f130f661abc400880c8517016c0188033006a01742a68f910ad60b2c3fd8cf30cd6308c6da8d67051621ba229c20d002203d416386350c9e00bc01980350baa170c22982352242098c1758fdd1ee61ec43b485fb0ad615e42a683131015114e15a801101ea0b1c31a85cf0b9a165c15a80f509da20ba15ac2c701ea0ad40088033006a216c19d856b0af2444c42b40f5802200bc10680f5106a173c01982351132175413190db05d62a6440942c7856a1f1442e40f5856a217c44f86390022193c338805b006200bc01a805d10262a842ed87ff058e03d463f8c5f175e114c22c90c881eb0ad442f889f1542176c02e805b058e1ffc018803507a203d467444d1806200d422184b308e10ad626882b5002219f402e805f0d3a1aec34d858d0e7a1374293473d805e00d46fe83d119351aee01980350d751a7601980350d3a1aee3238f8e8d3b1344008881510e60cec43e4527911e15e444c44d1856a137c43c42b589a20044018802f006600d402e805f056a20cc713852711190ad62688011006600d415a853d105e43fc41a856b106218d42ea86838c9e00c401a846d0dda129441486691fea20aa29ec67d00b60164018802f006600d402e805f1c4e11b41f086ed0822108c43388511a150ad62688011006200bc019803500ba017c29e82b50a4f11b41f086ed0a4e108c2c685311ad6384a298c67d0e7e20ea15ac6370a6200443278881094a12cc15a8799216a20c215ac829002219c40d1873d1056218c21e8eb70d061aec15a880489a321c4268869d0022216431b87f7164620c2268c87110b214f4268881510b214f434e80110cfa016402e805f0b1a10dc3508787805e00d464d8dfd079a38322edc27d0c95134642c88710022134444084a50bb620fc4a188888bb7016c02f885910e2134444084c9094a18dc008864f0a7a017444186690f421e6438381a30bb6221c2c68fe08bb700447628e9b0f0e176c287830506de073425487ca910715ac2b78fe1110d2206018803508d921c634e8b5b1066139c44f485990b221c4441485990b221c6323890890b31a7441784e7111d2006189833c8d3b004433e869d0066389c02d803500ba200442c888f05923c1242cc801100e00cc7138859110615e44444859900220de40380331c4e134c40ac8730af221c2403cb5b113e134c43c48018066017402f8e270b1a2424151805b00ba0b1c6e543238c6a0a345814011806200cc02e805f0022201c451889b1126216441b8e271122163431b8815114a2aac151880111021a646868d6d051a0c8c7894881806200bc01a88809557226c45180331c4e017402f858d112600c4017803512122206376846d07c2149c21188810e7e384a484c05b006200d402f8908902b004440388a30caa205242cc011100e2164452489380b60164019803500ba017c2b5857921fe224a484c46d211211ca42cc4dd110121562988eee82fb0c440be4853888611ca411c5bf0b8e170c926888a903300c401a8472900f17bc403868f0d46201c2f7868f006200d4295846c902f00c401a82a3162620263178472900f00c401a87c78c261884239401190b2004441144a9815246848e0401190b212a4008800f02a112a642c89090952205c403805b00223b0c7e8811910a61f1c08490b310a912a625487c5913e136443c44a980b6017c76184c71fa212a425688088953016c0088119006200bc40188190f8a12a40848cd718d6054c6894809806200bc40484a91ab634240a98c989213216496f89089543204c25688209213205c42e89090662201c3e3885f05e218d495c87171ef5242640b880700b600c4017805d060e0b2469e485990c2242442e832d10be18d417e885b1fba1ebc3b1906d0d6a2162484c861065a4b7c736486f8f32114c35d486190c22054451886f089d208e40a8861114612b4411486f9146205432584d704fa208a436c8670a0e21c2431c8290a0e20aa41fc86310de140441f47f7905a13e441547f590021fdc27c87f490c713e4285884290a3224c28888449077218c288883e8e7f1cfc283850510a11cfe436850b10751bb60188035096611b2354cebd1f2116261d092b68b0f051c14291ee89cb009c01b8b808943399c7e981d888bf401c151914086db19e4181436388be119c31841eb882214ba0cac1951be20fbc6f5419587e60fc46f4410b800a0d5c30b862b08d603f62729189231d03b61708150818b0d241b9408b87263aea027ce2d0215002e062808a800b002c076800501fa030c30f85ad033a063c34b869a800b002c00280ed06da013c2508195034e07ac5e085ad0c5614d430b852d0a562f345e7846f17a247f422b874d1796))) (q (q (ReplayFast.packedGroup 6 0x6142cf443782ee048406b848705724442017c523005d0b463558e2104ea41fc2ca82d0885b0bdc78142938b9a191c1b28e27036a06fc149906f07cf003c1b284471d423a4404683e68837196477d441788463b742038ef31e710ab615182ac876f003c8ac436382660d8c22f438380262ddc1acc4df1581004e2798012858321ec27088a085731b14395809b000e0dca15ac1230a3e1ae2114c091045201e2157c67904fa3f92146c06520890a2e05485f106563d7a129c6350c7e2c2a11cc8f509e2244a10cc5110a2e24020d2c395073a37b20cac5d70ed21ccc20983b681eb1d8c381865525620ae42b59248814f034484c405f801e18a476a8eb080bb007c011815080b70a8c14082ae806b048c08640338432029c0434031870603ac1c3855d081500be092848102ee094c77487888027138455440119e223b3c70c400f802200c4009800f0fc5004e017801100621f5c3e982770066004c17885c70c7a165c7b7400f801e00d47c84033805e004401887d7060e1f4a018c02f006600c4019802f006a003c7c8881b0dee004a019c02f0026003c02d803500ba0bc41848f910066192c16482711f823b443d98f13102e03d2019c035001e3e44446801323aa203a018c30f100500be2ed800e8027003c2168301113e0a8c3258aa10c5e206442f400f8022004c02e8359001e00c42b5802f113220d4276888f0ada19c444b402f806215ac008800f06b206942298437006600d401787d91062209482785c30f621da49278417105a017c41790ff0a9e153441386130b4a2b2202fc00f005e20c40188579106500c60078031005e20c2018c031001e114c02c802f1069016696b904e8063004400787d9005f14c41818238802b379c1228d80801f00540d28011001e1f6c42485d9109a17242298437006600d482782650f621da42fe85fb083615ac42180f3109620e48f290ff108900560088059005e00d402e8015006209bc15a4031834a003c424801500b2017c1e4843106b201742fb87871efa162a00ac1a5001e212400887db04ca0164008805d04de069402c805f079210c46cd400f80220a2c3f3841300b2017c0d283c90862016c01a805d001e0b046d8400f86b2003c008828b0fce104c2eb87ef0b92016402f81a5079210c4229801300ba00543d887690bf215ac33840158b92190433d83d10061003e008828b0fce104c02c805f034a0f24218800f015e00bc00a8035070a06542df828d07e60f4464a428d80220a2c3f3841300b20a322dfc02f07a2324a146c05f034a0f24218800f015e16fa145c28d05162262146c05900be06941e484310826004402c805d051a09bc1328d86851b016c02e82ca806300c4017803318c60a3463a45bf805e00d466383d118b906960d28359886e226c45280110fe2114c82787b10ed22b742b58033006a0d6444890ff10c10d6621b80110fe2229482787b10ed22b742bc88a2834b00440d285bf0fd106960d2826506b116fe229863b06b20694008801300ba09943f7904f0f5e1d8c83687e503b21f4c9648cf086b30694131845311322dc41ac82fb0b7e20742988831237a38622dfc453113200443f3802f00663f5c2df85c9046a474c418435980221f9c187880c834b114c008805b00b2017413783590fde22640d282c110260c3c6c1832f237620820d2c359113200443f7805900ba09bc2f6845300b600c4017800f006600d405587cd062a06948fe82cb106a17146b18ce11b0a31dc14683cd0681069602c805b03490d6622982fb0c8219bc008805900ba09bc1f5805b00260b2c3418b710fce304c0ec880d10e635bc18781cf067a0d6438c843d1ae51a0e229904f0f661abc17d834488a7004401980350ffe1f443fd85c30bb209943f987fd08a6195485390a90ff215ac8894569860e15a2338c1d919e1091e10382468bff073c7394195832a331c66483ed1989149e2e083170bc63b047408e9a886f10dc44c852704ca10dc44f84371132149c338888f0bfe4202338c4371132149c01980350b9a15442a686330ad6472440945ff864e204a2cbc1410fc1149e00884370fdd13b601980351f7108e62e7802f006600d411c83e6886f10dc00884ed09e21f72276c52709da170c2cb880305ee13422cbc59709d9149e29885268b2f099429384ed0b86175401780351d3e1ef43b487810bf914c60088059005e00cc02e85cf042209bc11a452789e210dc279882689a30c84293443789a213b433e805b00b2017402f8531079210dc34c89090c8e16343c384e70bfe2d6a298c4d10a6213b448488330c66191c41787f7164514c626884ed0baa19f402d8059005e00cc01a805d00be389c1f084110a621a64484858d0c660a8c3fa8597100e20dc2ffc5791109165e2e18031006617e46868d6d0f060a3429ec6ab1fb914c602f84d1006a00cc713803108da129433e805d0d32163470980331c4e1344276805b00b2017402f8807106e250c44244d1806200bc01a84f30a7a134423685310b2e0f842088d0a8b2f00c401a846d094a13cc29e84d10a6213b42ea8033106618d434189430ad643fc417453d8c8e18cc27984ed006200bc019803508da1bb425285971fba0bac298853d1066474c86d453d8c8e250c29e882e8a6300bc01a886323d214c22cbc4ed0f5e1ea43b181a30b2e193c85a886d0ef9) (ReplayFast.packedGroup 6 0x341c0ab8d56970f0adc6d74b819bb2223c706496d92da13cc5a7c96d09be244a06fc0ff01be2a8a595cc79193617dc64b4b2799c634342fb8d069647338c22d8d968a7f14fc6d04b13a39a3c64443c14b0f8a221a581c3e1003e0f047c6496d91ca138446f45a7a09607821efc5a70b6a0f7a425c7a110960d523b6c67701d225b43b64affa092102a42cc03910b12b460358ad084ff09fc156403b83ce00ec35b4ad38766162c568c067098d2b2682987b5098d1dee0d6877a95630bbc17e88da955f0bcc17f89f4852f16942d985ad052e08d2274c5cd23fd053e274814e8e630bbc17e873095570a9411a4aa39ca2495c1814aa1924e138448845b78b4e16dc11b496d865e052a4a1c07701ba0542490d1950121246e17e871d1fb924662d48fb29213169493843618f320d8246ec88d070613cc45fc5790ae22ac2452c677025a4152451c3a5071122861d58368913f04cc7a2489b8d6a17bc93e48998a561a8a1f2c5cf07c9225e37688bf061a23321b0c64706c2009244ac6470a8908b61169026912716a49064355804a1e641aa4891825a4542447c88d1dca0bc490f488d972a48745c6488b8c823f72398ca8714de29643988a7a8ae70ecc75c41a58ae606946ff838d1be5216601e88589113101c1d28884910f01f4205457b910e246c2b88918834b0e3c0d245738af615f42b98b8a8f0f185c3c348878af22482404c61b101116ae014802d19f903062d58b26815b030403a80ad015e0cc48da4037807200da442c5ed1107102c440c40707860e1a01dc039007521f61f98db690f71ad42f78f4e90f316241a68ffc807700f401d8d18806f00ec01b8c9e90ef010c0f9806c838f21740e3858883eb07d41644873808601b2438c63d25810e4e4388e0d07263802438c39d071e381a153c1f903fe0a9a437c487226521b60fc81ff055921ae2e186351d0521a6671886782ae34e2431cf130c7a3bfa430c2a3101a391c2c5485f9a4e35140b48cbc90bb01141d0806c90b703640b69102877310f41dc4859806e3292045c03d01151cbe06181a6818b0fbc8bb872f0189064e0c9859e85370a8c14d863083cf21640f781e71aed21666b781e91b191e966c58dbf0bee371a1dcc3b90f4910de1f9843690af063c8004855871e0fb421b483987e620e2428c851079e0f2c64848519bea0f4464b484da46e0fc41f68cca90970d74012424b839e144c1b8824a9093160c1d38e6123fd1d460a187511c623e8470a48458f423952421d0c50bda187c74b483f8a5e0ede09a80d1076d20ee10687058a6a17342de405f8c5a017a14bc2a3052d168622184b508e10afe06e8ffa8497025c2f282bf04961c142d08dc2801f00fc0074839816e10da41bc38f229912c606c839b06ee4a4c25840cd87b203341d4812f22e24464036801f038a43d220dc27505da190420d42d982820b6241ac14111ad20ce32288dc906301a407f880a905f196c32b865914411f8604f87e0905b20b4632815718e120b60ad816119b920ae02181f700d920a62ec85d70ba625b2413c429084e01b2412c62305c1208e69c8d570bee3582143c0a9050d1d965688764802f005c8a181508ecb2ed43b28b5e90430be454c481d847a154c0e78fab200232ba40dc67b10333d6c83648179fb21c0240ac57100b11e3673092428d6318c42358357000919a618882730ce610f4084878d0e023fa223dc6530ee21d8c358855708f619a2409c6372055203e0348f98901b07f410182ac90174ab4237480783fe07ec11846bf87b20d9a10fc0cd043e01e48bd414f8d7e2a8c1e484f3029d12c609184b11dd200d2262c3130b0a1312168c2f505a120161978fa890070bbc78842d38c1e0b4a0e8c30903a1200610382f10bb209942e18b910e1a1ec47e087ff8c0a3f720e8c2f120a1003601d800d03a11ff633992c48ff70ea43fcc0cd08611fde1d484308feb0c246d147f3913a138443b47f18332066c03647ef8f263a2c74347e98b9a08441809235039236ac89247318cba0dc42ee8505077610f439883f4829f1afc2748b5c801f003c0a747e7801e2caa3f2c00f22f11f8e00792ce8fc3003c94747dd801e49ba1afc00f06bd0dfe007837e8857003c21547db801e3b9a3ecc00f232d034e00780d28faf003c81747d3801e3cca3e8c00f20251f360078f308eff003c3bf47cb801e3b523e2c00f1d391e860078e908f33003c7504685801e394a193c00f1c910096007802480db003c03643218d0a0c9c19089f28f0f18ac95580048b2f4ac42cb87988f0719dc7b347818c561884313861923e51dee2f785e703b506de1f8852102ee10743bd9152805700ac0db402f873600ba22fc13308bd1d66337875885b3196416c47658a3a1d9239fc67d15910aee32a82ba8e7b19cc978461185461842314c5c10c511cae33c8f8a8d03171c34046f78c822e82274c4d509d11bb618992ec8acb16c42b246e38cfa2bfa051c149014503161c680c480670f1401941d183ca074235dc44923711a7605b8c268d330a8c7ca468385463e12154c2a305510aae15182aa8ce3061c86a431f863e481a0dbc275036d192e1838f888c53174c76045fb88ee41322fcc667218110662eb84188bb718dc85745bf8ce648922cbc63b213d15b631b91de8a9f18dc8e7454d8626478a298c043223513b61838fb088a7)) (q (ReplayFast.packedGroup 6 0xefe1df926c83e307c43bd42b580720ad20e4c1c908d10006091800088cf080435443939b2a34e40b98d9e86c316bc2dc840e864b031c94043218b6a16b4205431b8636140427c89688637265c27b897285830ef48ca42978b7606cc3e2425b858213c498241ff8c8e41f20eec32103ba2a3418d8a4483bb0c844d4405d917e01720e2c5890b021e9a0d2c1c51129041627584d51329032e136826b00d903066c88ddd0bee3752056c1571741017655d8ab4802b017400a8899228e04cc7be9145064a4a1c444405d815a226402e80c1002a04cc23940c19fa22b22056c0ad002a03c444c801508ca02b48a290590a3a01742268f7d0a96228c09984a502ce218411290e9222e089c40280c1079248243478695212e06240d28437172e0e4c05d841d0e761cdc39186c101364074003835b1aa1030606580ad802a017406788991efa152c099819d002a22647e88465228a3df44518133018239440c481870d2a169479f9231015903067be90e907c223746b088dd02b6326a056c3e110a210dc4fc895914922a548ea8a9680bb226400a813300ba3d747be8ad306c240fc41182970792131c1d58ad1114619f40828e03241203047e1923500421a540ee8305015a096c88f843703fe13c41604361852e0054099805d06c10a5e277805d80ba0a5c0788014852f0054233846511323df414b83b309d2160a14bd14500ba005444c90e11fa24454232844d1efa228c33e80cb0792398c9048695060a0cbc0c4882303ff10dc0ff82971c0234bc705886f1be90a5e14b8e130a36334214bc5f702ba364a0ffc2eb06060a7c1528dcb111a07fc2e184e1068225a20ffc88d0bee138429f8ae08197451444c8fd1222a3df4451829680bb451444c8f7d002a04cc02e8fa7097a119c23284e9033a3df41468b2b0186045c0b2815b104639440a6923105b6378492c857a80bb226406585a50d2a062444c80cb228a3df402e85cd0b05032e065801503fe11945c888991efa228c8a28187052f10dc04a41ff91321a540c480cb91323df400a846508ce032c8a2805c81970ecc8ff858280bb2cac0ad8822802b0a5c0ff805d1132032c8a380148197032c0969108802b22647be88a3228a07fc42085db175a0f2414b812d0082017434986951cda118c3118faf1c72482488a816707561dfc26484c7083e1474731886d044e005214bc1ff1f5e07fc0968899052e3d7402e85db07b21f1c3498787114a0a8c1d784c9084610447be84a5065e0b0c18187311b510a5e2ed88991efa2eb40ff8891052d176e0ff805d019204b487e81188a970ecc3db42398472136c27088fc83ff0174064813703fe067221bc84d247248da137c1bf0aa107fe44c805d019204dc41c8fd11efa07fc5688ad3228a131c13783ab24121a540c4829687271cc46ec42c1959a136c57441ff9132017443080c9026e20e41e48fd102ce3df435b81890d26451c30986230c421f1c8a28bad1146202c1b290710a3a0b04113826f10ee07fc4368805002b2e045cb8393109a02ec20e87370d82027400a888f1b510b0644c86b703121a4c3098621101641c428e88390f8e0d941ab8f7d228e228c5d691450c9a017443083c9164e00a442c8393086e0b040f185db0242152c69a42c1a0ae0b0221bc393199a38046978e0b1b3602e421b45db909a47e405fc0bb017e32c2160c4a522d23704160884d0bb6211a35bc8991072017443083c91fa23df40cb832f228a2eb41928e631146032482c851d052e09bc8d3822703c60a9c1c98b971716213405d8cf300521ada5cbccd1111e330235bc85919e6107439d8ba90d6d20e602e8899107221867e8818f228e445241cc8991efa451444488a300ba032481c8bbd17150a5e59381571045017641c81371b72017444c8f7d175a0a5a41cd14511323f447be805d175a3ce41f086f50d1e1a541d58623065e41c40cd8baf04de21b40fc830321b5202627984df1465152e2fb8d1a88e738d40ce446397721a4a02ed145026e017444c8f7d033a36e41468bae80bb017444c8fd115923df45698297a28a2eba02ec89908c60a5c4028fd11efa45140c486930d2a184c31087c7101641c40cd805d06d211cc3db8573233911ce2d28baf1f92152a231c29711323df48a2846311323df4451882d012a48ac5cb83ed1a090a5e44c82971efa118e8a38325a28a063c444429791320a5c3e386930312226414b87c70d1e16c42d98693031a3f4442b8809228a3df44518463054611cc04384470649118e3e3869308bb0cbc1814297a28a04dc44c8f7d11463f441d5845d08c641c40cd8bc1052e063c0578693003e188c95288611f790a5e7be867710721edc4308623052e1a3a41ccfbd06d2008c08c88389783451409b88991efa228c18191051776188c8a882df028e05245888325864a20e641c8bbd909a02525d7cbaf16552eee197910517731a543118fe690730e4c6978c971a0e38047058839199920de1f68836976f2bd41dd8b6e976b14a479c4bb39e0e40325d8cf0b14010d862638f5d06c110262c4913d08110d861d583e0864b0ecc2c58f6d15a615cc02a81f703660d82125c32504952ebe0b08b26975b0ecc569858b03fa46125d5c5cf044216f25d4c1211a4d2e860b0816318dd2e5e5cb8d4b02ca31ca5cbc15302aa32325cac5cf046d2e462d292b29717) (ReplayFast.packedGroup 6 0x44b418782650e390d062e18a570c6a206a105c3e304a60bdc2ba8fd11efa0d045b8820b0ca618d47d1841504ee167420c43419fa2059c30f8f7d0b86005417b87f30a020c1c270852f132610441a045758aea2dc4329863509c228bc95c91c70b2209dc1838701258d15d617b80150bea18d47ee87b10f5e1c1c381861f06621ad433f929b10b215d233fc2f70c6a3f743d7876309c22b8c55d8a068c3f0bdc31a8fdd0f5238c43d887690b86187c39e867f1e464b0449a473d85ee18d47ee87b30d5e1ec438384e12536263c343c309240d19fe4b48ae30ae241aa30fc2f70c6a3f743d48e310f5e1c0c329866f0bce198c35a83050c1a187c13b867f0f1d187e270843f127517d633e81670bea0cc491f86b50c2618843f985010d0e13845b6861f25be2d945858f41070517d60b385f50fe61a1c2708b6d13264764280468789c22b9a2fac5e70cc6138421f89928aeb138451645019462282c04c8a3c891313844c9444184ee11048e34419a3b2264220ac4e116d5082e2708ae4837318d440c8fdc81330dc42ee865d0a6610f428283bb15da1d5c3aa87330e0e1d0c1fc83f508321e4c244848d0bea10542ba81b90e7a1404361820b0131187e31e92eb25721dba129c2530c3e2cec2708b548c3f1efc59c8edf15b617845378a27063a196c30f8686964f138459a47bf8f7e29a62708a688f7f138459b843b1439094e12987bf15f62a3c5bd8aed0eb63b447db4a5589c229f23dfc4e10efb20e45bc425384a61efc52c8a89151614443be87b91d2629ec21e83bb099e057426289f48f7f0bbc76f87bf1d924bfc5bb41958ed217142098195249e17ac4aa425384a6297c2e185d514aa1ee435582fd09c244b453c4a559e1e3a1c52a4a5f89c229da129ca5f061a0bdc32c84e104a642ac5934a5f94be0c3417b865909c22cac5b88ae50a2247845b184f31c522a9a595c5c30baa3dcc31e863516ca38a41c14a5f85ee196452f84e1061a16e44d786411d292c9e2788b0895df055c67a47118e222bb62828aec95bf38a45424aa38ad615e47318b6894bf198421d827705ee153418e84e123661ea483f89d88b3b10f40a085050b3920062e783e68df31d8c31d85790cd516762ce8aec88fb18fc31e8a5e8883164495c847d0e020aea21fc30910010b5e1398772851f3eec104c605245100362b886510a6619d431d8275256a2a8c905879b087e110471086f905ae0a3c105820900192a8e31d90a2952b14148424a398f0a41aa4efc2770fe903d613980f490b30c1c2c882770cff471c23e82ba87c72aac33f83e3065e2a8c42c8b8324622d6c2b8853316ba19cc59f843d13be165c51c485995462d6c33f83e3065e2b0442c923115292aee2b891a490b321648274aa38cfe0f8c197926a8ee719840e7830f0ee50f8e33f83e3150628e49338abb13360cc45608b5d02822a8c3ad8ed109d92aee5ad8b851dd62d045c143e38cfe0f8c198926715562b045ad926b0b8618d433d88598f621c1c55d43e3a4ce21645558b5b0c6a170c33d87a91c620f8a55dc4e115bd2a8e55d8aa2857b073415e43e389c2262c7888a28845b173c11683e295772aec59f486189c2262a33fc67f10c12ad617c863b20592a8e59f8b5d1eee2bba222c4451f35274e21e85968cff1cfc33f888fa462062491a47659bb634ac2408dde8cff2aac34f873f0cf2274c3f3832b111e49942ea814f1e361d9433f8de50f720c4c3558aa31471274e55a89d309c22e1451c89df1042266a4e9cab513a62d620cac5c50329204e2bc88128b3b19d42ce4adf965e2d5c94d8ade95db05047bb4a1f943e464230fce2309d9185e30f861688f711ec3d74ad384ca2b462b8886a959302a49534ac18d46451a55dcb5d0a0a2bba555caab1709274e4c589d3145220861328820951b02a45464ab58baa3fb2555c4e116b12a8e4458a9589c2274a0eac1d51dc52a362f880cb1fa529c62828aec9493121c6e94a458b7609ea50fcb7d16b5245e5558aa28b6f0e9c81e882a810f0874043429b8b6e0a6c11846178c2e18b431586b0834b16240d2885c90df21bc17882fb11710b2e403823105420b2a1d6c3ad1055242e48b84e1121527e63cc8f9b004925ce06b91008e7f1cfc5ad486190c22e2239fc73f10c21384538843b145109be2e6826e92d7116c68449598c4211aa4a9c5f1107522fe032927a914b2e4c5d34899a5f22b02219ca8b134e10cc5214891a5162552423c847124d223e32c865b143d21be46d82ed1175218e10780248ea71d4c94646ad8d5a133a430c4e116bd21662708a70909b17247b7473f8e7e2a0a3c3c7871fe1211e4a988da907b135427587b6907328d426b8a7c90470234425480b89d613545b9473f8e7e2e222c2c3170b0a1a923dbcb7726022dea3c3c70b0df6378a3bdcba7151e135c523473f887628e2398c03f008a101a35fc32f25211ade53b89911e2228ba354c31313d91a561848fc08bb73a7c4c845b984ee09d44d745b586fa00922d6c63513b115ee18d896a847f3c8411f8243195d05be0bc817b194d05ae2bd85ad02d605bc65345ad995a05d468b457b998634b40b48d4e8a970d241c683748a7f059c0d0424784ca091a127c1f3049d14063398fd489f3171c43142198a160862274c2f91fed12f6332873e87d304841f44473825e20f2234c3a90d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x13c4139829315f910ce17e873d0f721aac28887190866275a38cc2fd0e7a1ee43558f130a9a1eec37d864109e2222c38c8b091c4e06d48168a2e8e7b1784743873d1cf91d0e3a18a1d06262e8a3a1c71105fa14443a189af062637923a1ce870f721aac288888b098a28ba388c2fd138a2b3c57286590c821c4239ec65b1439178e1898a1c88772b3c4b48ae10bc6171c31e843a8e6b131451343f79d0e1eec38187bd0e6619642f08a991e12098c0e68ee304ae2dbc04987ef06e217dc1fb4719931a19642c24711a1560c4c503459d89e62ab22accf5b256915362a684f3153d153632c852789e616144ae45038a9a413c27989be887719647b944338baa170c82790c713b10f9e38c83448583389c7ba81bf07cd0a5e56584ad1411093e21d8a2e83933d8483641958c9e196c512401387c6065400981c9049e0b0414b424f802607240ca83e3049e485414bca5309be29ea127c01303922a3c4aa81c907c60654009824f24962992127ca6f14f6093c54384df14a63c0454285271511093e53d85070a6e17a418b84df14a60ef421191fd07ca063c0c38c351a9a2eac0ae8dcc8393004c0ca83e3086619f40e48fd1242a093c0798b0d09be2a72127cfd10a5a48fc310861306621ad4054840711121e9c23541c987c610cc00981c905de15642ce871124050726009819508660f8c2f682c121ce07241778735002a066c12784270a5a451c3d6818f0312184c31090790f3a11ac04887a722aa103c8d0913d052e0de6646832182b6352a14bc303054a088c11a424f8332066c16085ed0e62093c0c78187229e44bc30986230c4241e423587a7080a0a5c644815b1a8d0a5e2dd85a906060a9448b80fb1c720a5a127c7310bda19dc20591a9080e221419085bb24321e9c035905303be08dc1818019037a1f120e4c5ed058219dc29b8f7d0cc6140c35a819b0a5a063c20591a9080e48641bc87f1049e246418181c91125093e127820119e11cd65b9871b89be2afa388c4ad134e2dc41238b9e8b3b2ca44be8a1916423bac59245598dc625f450c89df164910ce1f18195002610ca268cf3907c21e9c76e447d911a4882219c433242a1dec23e84df113110ce3bd847d0416081c0a085e30866408c858447d96ee4bfc5bd401387c6065423e82c109a2004c2ce4557a4522a1a009c4d100260cc491f86b50c9a2a1c17e85570cfe12a485e85588aaf294426f8a788027134417e8013091a155c33fc4f3149d155e31a8fdd0f5e1ecc3b186af0a9e4694836856b150e1ad4678830520860cf41328895129d134616084d10c3e48fc32683310d6a0bdc009844109e618d44fe89ff0aae3f72160c5ed08461bac76e82c10f4e063c35a44d189a2187e279853a89a3004c279844109a224ca220c3070881134618484e1088227ea246c4e113d911f623e8a5508fa06541f1848d09e2286a246c48d242a13cc2708aac891b12342708996891b1134246447d832a0f8c23e8a5f09a248542fac4e10a9b13cc55344d1964e196417b84d10c0a40d4270899089a30bdc9308fa288fb06541f1854d09a211f42788a5a88fb19642fa85011cfe1ef43dc87690d5611f417e8fdc88fb18fc320847d136a252c9098adc8a030c5c49844d18a9a134428085f5a42a13ba2cec4f309e2292a2a6c54d14d216743dc86ab05fa15622cec6590baa39fc78786a88a9b0bdc268865909c20c348558b2b083616b2268c2f709a21ea42a684e1143913462e182f709a2425427084f3242a2a7a2bac63f0c6a298a2adc4e109e229722accf1309c213cc5398f011499155e3d887070953174c2b885590aae07341b784a88a030bdc2e184d1212a1ea40d185d50cb20c3473e44ed81522a3410684272382101c0e6855a891b13845878b7525d213cc5b48f011559110631a844088a344b44ec44199ce609147e343f59c4e3dd40df880084a73f8c594420b928a10ec4d34209895a251a0dcc70d0d2906561f182530372082c5378a59151229ec2eb8015087a14141dd819512aa0cc491f86b50c9a2a1c54581eb86e24a6c3b787751d261cd43a384cf07f2123409d8093020e065a0cac3bb0a0a2a242eb81951efa2a1c4fa8371039e39cc3ba873503d60fd20cac505151219f454592df14ca27d40ca8a8704121dca0cac30f04ca0d0c331830f0e361c640ca876301ea294c2a78adf1379082e1058af716a22dcc576875b1da213b4520441585de3c8a105cf2904160cc42f786b5082a2d4c59c8b4d144e0c1c27682ef0e1a38c43838715041a11442ac441582ce106420a82ef0a024a6c3b787771d261abc5768a33060e0cfa280cb6f068228fa20ccaf915d22bd4506843d028214cc2b884ad05de137c2cb864b159a2a5c4e38e2915e5105644e8b7701322e7a105c20b13120bbc4ef8a268417059c20a820b132a25c43f680991345082e184820a882b1ad4182820b128a26544b883418e2213b2105c2ef040e277c5198a0d087a050454a41b984a6082c5348b270b860bdc1a083310d6a106489687a91c6206e459984ed14410d0617b84150682106428081b9130514062e1912d0f621da431a830904ca41449008b328833138459b44158bce198c21f84e113010d064148ad912ce2b4c56a420b84a6082c52f82fd082a0cc435a8a8706820dc42708a790ae2405a20ac5c305fa138453c894d13da) (q (ReplayFast.packedGroup 6 0x1754051843a84c3017c5aa89e905f22e9c32982c3148e3c9c5bd843d174a2e9c2278b2d13d218ec34d8c231f5a165c0da856b0af222545cc41eb84ca0c3c0e7833d0dfe3c2202fc69b057a0f8c009805909c2017a051c313065636ba02fc2fd00be028c4eb41958cb20652051c5c304c21ee4355845080bf0bf4320805f032a178c8558b3480bf0bf432c80a316e20b1c02f87bb0ec6385c252852f0846149a051c6590c820bf42e185d5209e42ac3d883050ed207ac10b85871cf20a2c2f882630a6217f42088ead0f8a075c05142bd8d36016400984e116ea277482787af0586308c6e48b3b0e0619043378a350cc209cc16b878f0516121415e42d78ec61c0c33082730f1e11e42428e171fd20c3c4d442c7851648540e68503145e1ebc38191f684c347c44d742598a6609cc0e7830f235907ae18b83131275028e41785d50b86485405485030f621c1c3b485fd0822220403484ed153228b202fc6590bb61a944a040598026017c197923100b2017c009832f0d6a07ac91f85ef042e3a9475786130c9a04ec05182d704c22b6c5a68b5113a2289c2eb863b2416073412c8263044636cc5a342618ce6085c2f786b5087a0b1c57b89e5173629041dd85050bba18ec299827304c21af2163c43d0ce63abc09d82c3042e17bc35a83f70a66174c2b883f90776141416343f9938e165c50643f7887a19cc57a8bb713c628fc282863b04e6133c60f878a85af2d4c5b88af9173e10f41dd85050bae0b1e1308757099d07ae02c805f00260cbc35a81eb07ce0fe416b82c713110b5e1fc82c307ee2bdc4f289a517360b5c52043f79b9214141fb43f996a6279c57c89a7173e0b5c52143e796ee2dbc4ca89db16e648b451941eb80b2017c1f18013065e1ad405181eb13122d4c163cb4d16a227449168a2683d70cbc35a843d058e07ac57b89e5134a2e6c1dd850507ce133c09d925704e21dcc52043e786e2179428283bb0eae1d6c39987070d5e0fe420c8e7304823b2a0f5c653087a0cbc35a867d105203cc1fb83bb0a0a07ac4d189e31642099417c83e70ec61be495a8b8d0ad6398c23dc4df15790fde4e3897115ea48b450642c7887a1ad44f38af9134e2e7c17c83bb0a0a0b1c267813b24ae09c43b98a42858f14143ab875b0e661c1c3578419067d028e5bb8b6f15d22ce44ed8b730ca615c494d8f612569016602f8013065e48c400983e300be01647528fd1247e19343098217065e138405142c18b9a2782051c6b501462cdc59989cd166a287431a85711f6a413a051c2eb0d6a19f405189d715ca2dac5b88aeb01e60dc45b18b09202e088c2b5889b1129028e05182c10c6a3f743d887af0e0e1bec3b1929b13aa28b40798ab5256a474458381b50ad622545b042c193b22db451880f3209e190458587b10f5e1c1c37d879325d640b42b58b65036a2252051c66f138a2b9c5718a070c82413c2e9857104e611ea02cc3e30026017c270832f0d6a01644c08b37166618d450e9229166901661979231065e1ad40518059100a0bac16383f70c6a3f743d88707253628b4160898e87ef264c1608a30858f264451782c1861e2e8a02cc32f0d6a19f417e82c100b2275c5b58b7101e62bac1b88b0916c6427480b40598b8601643d8867b209e16b202cc7070ed20b1c94d898f13aa03cc02c91e5160e15ac7318b60858f27644c98b6d01e601643148b0b0ad6398c5b242c1865e1ad428187b10e0e1da41608a2f132217fc5b542c185820b1c94d8eb3131d0b1e759899285832aa494d8aa481471ad44e2896915ce2b8c40a8ae480bf004c1fb85110ab20cac160923116aa27a426f8ac305f210f44538673148e1984139805f0eaa1bec16384e917322cb45d3863b0525017e2e78b5515f614141dd843d114e0cac2c384cf204204ec59691ef2096186c31787cb00be20c42f583891046028c42542c1802615642a685111dbe0b042ce89d0858314441fb80130ab21a6c21e8edf0fce19e416083bb1d0e1ee474984cf0276056c0ab91ef0c36188c16185e199e61e5c64345598a220fdc00985590bc22d5457d850507762e9421e87e9246a2e6409d8a47099e19845d388130ea9178676f85e116a2262418b87e9168e15b45a945e1887a19642f083bb246248d4182813b0ea517864b88af7062e1fa4579856d15f1156628883f70ab226ac5d2826513d20be45aa902109be2cb45618ba70ca618ec1f387630df219ac84e8b988ab314442ac89d11dbe167617c87348ab30fdc288843d1dbe0b041dd8e870f723a4c267815d0ab213145204559a39613144a242c18cb2271c427825b012a2bdc2e78af924ee18ec3dd87630df20b04579451189c20fda219c30f1cd110661b8841887ef004c21983f70a9a0fdc5bd8995062e2dcc3f48b670ada2dda1fbcb7b1dbe2ce457485110656085c4ed82f914662dec18983f716e514464ed8b7b15d2178421dc99514662dec4108b728867004c219843b0a22153619592308a23265c3f48b691dc22de48538b7484c30dc4399870707f20984739443b80261a6c219843b05fa48c418087e9060a377c39e85110f724b64598443b85fa48c43f48305065610ea219c43313ba2cec2ce8a350cc213c45878b7916ea413c551855888671a6c00987110e860c1419582fd0e7a1ee43558f130a9a1eec37d8433139a219450e8b310c82) (ReplayFast.packedGroup 6 0x37c1b6ccf302c2321a06fc3030d7e0db40cc91070af6040c06f84b30c26188c333832b0a5e126c23583d51e5a0ffc2118e770b110226088830300be0db40448399030a063492b861b0c4618b42f081571a890e6602c805f013a066423b816704860e642598bc919e6349c6e48dc108ba055c3c48d450daa06240c386c51b5e32f418791aa8733016428e805f08ee059c297847b09360b5c6e28cf31a4e36946da80d7072e44020ddc43704b5044602f811116fe061418d4111813a017c1ac80ed02221e8c0a3c39902ca058c633411180b2017c18d91070966084408840ed80b2066c0cc805f0486084427684b317920c6c0c481870292051c8b090df05c203b4280861b0c4647d40dd84a286370c6c0ae816319bd13b61088111031220942764399991a058467b437980be1e8c1bc435985fe167218dcd4b02ae33da16bc3d92075090e883857b020603fc2598613003614bc8b8846a82b3188c27f411189360114298409d80be016404e86bf0606165a04ed06900be016423b8167022206140c487a3030e37246c78d271b5e33cc65e87890172090c36a86c5013a46ac1f590671b8104460ac830320d243b406a805f00b237246a28d8f05ae0d6492b83170c4618bc08842d7984a41a423b8167031a063c65e80b90636370416b8bc920ce0e6474b431b87e24074363871322fd056687680d500be01642ce82ff02b206140c481870292051c86f8f870942188c12b8503063505662ce82ff0422016433c80fd200a0b9c221818d0c36188c316849d05e641640ac459d80be36a22cbc2ff1b51044682c8111083d161e76b80fe8b0b202c55540c5818a366a1ffc3ff0be515ee30c86270c4218ac22186ee8637372418d8561847e36546b88245196103166cc8cb11b2e031469c4531a12614c20acc56102b2057c66c456198be0554636455999ce058463e43d588861ac4235929f09350d3e1ea834e899f133c672431b8af60c6c4ce437586920e34898837488f712147cf420b841626aa0ddc08d037611ea298c49d090a18bc3e9443b907a1cfa0eec43b03ba256c4a384d712ad127e221849e8a4f126c24e866707091446110822f0b79140e01287cd25c9140639885b5080d043e291810e89ff126c02287d089db06240c280ed0939133e0b08c7a898b05740b18cd8890b184c30c849c88f71e848ca447988f2056c0ab8c5e88f331b40b08cd8800300e400041bb808a40ec1d0834d10ba39841b5835f0b0206ea22ec45d141e138450c445d89e2480a1ccc3ff093506ee0dd9182857b2514270893a81db18bc22580ec80bf017c34d40c7818e0af20efc1df08ba38241cc8dee851b16dc2b0828c88c710740efc39b08c502be0f081df003a018c0574475a33a2bfa081cea902050af620082bc88c70e541ce8df688bb0e5c1cf8df288a300a40168d0082a73354688815318d110ee1868500886b15742f942ff85f20bfa219d1fd09dd10668468b2487ef25444bc84ad12810b1e2b88579133d03b603b80ec821f0e6c35c41039e7a040c803810e80bf0b1c02c805f22ba06341fb42c780b2017c8ae8189031a199486282c6857b0e8c21a405f857a063402f805907ef199433e812707ed0af602c86b500be19f415e83f7a5be272c27089c8857b19940938b7f0d4614ac15e405f80be0cbc0c4818d058f0b0c02c866506060be4093910707cd049e75486a280bf0b1c02c86650d2e16cc35a81270a5a14ac02f818516fe0ba415e8e5b1cc24824277405f8cca049c29586970b62169435a805e858f0b0c02c86650d2e16c42d286b524a2049c16383030a56017c0c28b7f07cf34ec0ab8ce4857b110c3c6846c80bf126c92e8ea91cae13ba02cc059057a0f9c3d1805f00b214740c49077024e184c31083f687f32eec00943e780be0f9c16183f908ba118c18143f985f236a21fbc46f01f90f9e02c851d0d450d665bf812f0e5e065a18bccf31a8a054c64342f3825e3d12147cb8f07ba11b202fc2f3051e017a179c05f05e60af217fc2ef05fa26f2179c05f05e613fc16042f380be0be426284eb09aa28ca06ac05101a90b5e407919e84a7094c53242c785fe26ec1798891155e2a2c9168a868583147423a424f849e29da15ec4eb09aa276a105c20b12a90a3e27584d516f50a2e6778161190509666a1815b1905088e0098195065e48c402c41eb89be258a0e6c571061e0a3a02cc19500b2004c19786b5057a0b040f590c50c46184c19786b510863e1c38d847b06b214cc2b882591cf20a2c11181cd09be2adc905864313810966339892f1312274c4a241eb865e1ad41608673218a1934311832f0d6a210c7c382eb08f607ac16389e514822d4431d843d04b10b1e2b884df176227020f5c9e7148607ac5b842c196e62ddc4ed83e716de18ec939828a857b065402c8013065e431432686230c261ad44218f87057a138417e85030f621ebc3838763058e0b5c31a8f5120da28bc4eb82c116c50b5e5b889931cf20a2c11181cd1d1a2d92163cb6d131e2dac5168e790a9e088c5b042bd89c20bf428187af0e061d8c15e82c70c6a41b4517843313ad0b1e5188b7103d6276215ecb6b145a3d0c4ea42618a66177c3fe419580be223c00940a38046380a02fc05f0026098416181950d36028c4e88a2705f20c4c6d7832b0b0a2622051c2c31b92141c5b989db1466))) (q (q (ReplayFast.packedGroup 6 0x338c60c8007013717840a840078012366c16b8145072a147465880bf083a1cec39b87230d820d6c003809b02ee367a16bc3eb162232c41f88d9e8553367c8e1844d0012366c0a283950a3a1cbc65880bf02ee0fc48a4414587920f340d940098a3a03442948d9f1b3a048c24081451b2e11541cb86b910b6338c69c872b2202002439283c907a206ce8b08c78828b051467181571a720e440a8c16118f105161bb834d0a5236746cf80d1020e1474097885d028a1cbc54991751a720b5c333885b1d520e7c3a685811b4105160688d9f0e5604bc1bb834d0a52367424081070a3a306465881511a7203642668071006a1b4436c819d02ba056c02c86db0e26364c63c82a3028a146414c8469059a0fac1ea801282a30ddc068812f10ba078c1a680450a5236746cf8c19238603743d1844d072231e401380b7056a0e7c6d0883f07ae452c1d69199010600943ec81b305520b7c0a8439187b245821bbcd9f0a523674240812301a214746cc83910d72338c395837723861cbc2268cb1220212bc1f980090e4e1d221bbc0d11b3e14742948d9d1b320e4435c8ce30e56041c24d84811a7214e41bb472f81ba061c7fc472b82ce426235cc4811832055c35c8d3902ee058465885e118f10b5e2268d9d08aa365c88f852f0936470c16b8d390e37056c63c46b988ae25ca29fc4570d7111ee29f812901de346c2528d9f0a3e12048db847b07c6240a38cc07724620542193c203064d100e6e08c871b6a100c65e47118e2232ec6df83ef1b751c463888cb707da32e2388c3f110f90ffe1ff8d228e0717a474c85250ef24aea17dc8f513920bec50746ff88ae12ba1fcc3f90329013e0ba82b7009e44e2167c5df039e0b3a255cb8509562dc237cc3f716e11bbe0738ef4863f0bc47ee87b30d5e0c7a18bc3170f111af60208f248d77039c08e45bf85de3e5a169c30917661a520e8ce3102860c2c169875083730bc410381d10c0218142df81b88cb7050c40b83ca8b1f18d432790aa85f70ca432d864105f61aec33d858f1cfa28443e046bb86521ecc3578fca8d63388435587ff0d291aa617882071cde38c438a8309067d1a9619792308d0710f428487508bfb108c2fe92a90a3a088c21192a90a5e12fc94385ae8ce704bc33945fd8bfa108c39884b30d76110c1de83e5011e0234341805905461f642ed869a8d0703c40ce8673825211ea2fec5fd0d3519a628e82228bfb1bac211851d077a0f9411191228b5f3c0421183bd082e102c8d48e570b5e16cc2fe92088c2b1854313846e8c8b13844aa42138426218a15cc0bb07de0ae21ffc483090236ea1f3c64507ce29f210cc8f107fe23c410c85070a1e23a2256ca3316ee12b453d45058cd2239c28288f2861b0c34354466f9516255433089f48023285454d801114c119b649b844112f519ae49d92bd132514062eb85d90a0119a6284850d158919860e68a868cbb38ac8754659827e20d2113c13f044d08264bf820912ad004617880108c87354c68a84831ab118c646d892714ea23f2316c99504ca2dca315caf704ca25c2312c44324850ffe10c83fe8a2304fc0a088da800b001428842f3800a0bca30bc0051e8908b6002822c8c1f00145d545ff800a48622fec00510f117ce002876c8bcb001444f45e3800a211210fc005043d0f7600283dc8453001411445e1800a459a2eec0050e55176e002878286c700141b1445f800a117a1fdc00507f516f60028e968107001404145b7800a3c6a230c00508c116d6002868280f3001403c43fd800a0ff2074c00501d116b6002914081cf0014073459d800a3fba2cbc00520b915ee0028ffc8aef00143f54537800a411a29ac0050f3d038600280e08a6300143cb4525800a16f2281c0050c610f1e58483c712ed14064a4896f126a12b44b2424f849e2dc2276c4d71199131620c8b70894704fc09e8a7a8217183c08544598ca215dc33542bb85760ddc33643ff959e145447543e9a39a221a127c24f16e90f2e18882ba8393072432883ca87cf04fc41943dfa5be2c921e5c5d324f10de696f8a1686b34b7c59441a5834a40ea05ec3cf017903b604780ec869f01ec1a742b589020ad20dbc6610cd1042e32e8744817b02f40db405d8b961f8a002c10b17920174002835707be053a085c10b00bb0174002835707be14b4294835880bb00141e5852b0a520de493a85370a6a017455992ef15710e6625984ee86b3189430b800506b20e621e5c6250c2e13ba1ccd2750a6a14dc58a85350a6e2c5a1bcc3cb18a10d6622a8c548657116407b427fa08609fc0ec43179ffe0fa202fc05f1a4d0b963cc846e8487242411889191cee072a113c14111b107a66be8b871a5905666ed85251bb102b60568c6102b6336a088c06300ce43ea06fc0df11b103b62e784251fb5037e0a089108117242c26a84eb122502260f4808a80b30b0c02c405f856e35e202cc05f00b22dfc044818501be089c18b40df81be01640c681852009037e02f8059030a0c0c5bf831a80b3022402c805f044e037c1b6405981be022402c835901da4184868832b05ca437c7a5814902b1037e04480cf00be016409781a701be033c09781a70f46016402f811105fe090c1bc411184220b9417387b5050a03fa076c05f01da051a04ec4c507cd0226044809d16fe061423c409d8112044402c805f013a) (ReplayFast.packedGroup 6 0xdbc2c4846b0c660a8c4f381c913c50a361ac8b1b143225f496d86550c6e3f3a05ac4bb097212cc05a835914320a064be81cd1641098615187d90a05083e2e7820f0a4909162f687ab0d46091492885ed0f56064433e84bd04c2049c4be81cd06b1049e8ae85ed0f5619940c6812684c30bbc13f42458bda1eac33e82610d464b7c1224261832249444a282070bda1eac51986a3097a2864780841514021c342e2826084ff09144ef89a3252a25f2122ca3f252a28620f6c5cf0a49063e2f6818f23f906460c881e58a3a2bc20eac5cf0af5074632f82651e2e0b3c3b88595147106ce8e287410c5106460c8812503a206cc0ea84e114f107560ea84e11299075654381cd0919074609281b31efa1a8c11192950ab506ce0928a83032219bc3718a65252a088a0c8d251044503d682780f50f5d061627a8a76828b12a43b8878501520514900820525e905462e591fe828b14cc2e9857109521dbc3b882c50f0a0ed447b41258bda0cbc8a392550cd21a8a08cd07909dd045670d8386821f39ec4f340c587760bc40a181d106161ea43ca8fdd0e1e180c35640bf8936121422192a11ed101e618c89f6806701e401940b59d323f8445f882a80df0c4418388d6809f1bbc24a8fae809b122c33d4043825206342cf811505020aaa01ec61312b100be1f18472800f001c02640278532140a003cd9f007a346c09280271b3a04dc0178d39000e32c401f80c3001e1f940368d9b1b320eac2438d97230e1c7c3ae8144800f009c6ce8137007a346c0928007008611dc2438d990fca034482d83e28087024c01780271b3a059c02183af07560e940624043805e34e40138d9d024a010c8b4871a8087001c0289074805f009c6ce8137007a346c0928007030e32c40178d9b07e2010c67191c30e7211340d985211b2e0f8c1ca8477096a02f48998c791b32011420f4043830e32c40178d9b07e202fc0138d9d026e00f468d812502ce001c09080d710aa366402283a50fca45a463c91530d861b34369810d08ee363c2619019089a45aa017c1891b2a061c65880271b3a04dc01e8d1b024a03441d7887300da35c412b82450fa9009e01e8d1b02ce001c24081511a72061c0c48cb1004e04bc09a8ce30f1200bc36a8d9b0d8a010c63c847b07222c8a021cce31b2a346c092816700de02dc34e804f047a35c413f8058804f001c83480d502a234e401e8d1b0902048c01c81250232010c0d3841f23861acc05a8c79089a366c013810e82a300f468d8167000e05446cd80070d660b7a0a8c4810a4612c2021cd8f0232129401e80070ece35940f681e51b4235c402183b71b36148c1f1828d093504660c48d95030e32c401e8d1b09021294092800719c6035c0178d9b01a2046403688730d7a35c412b82450fbd05160b3917f1b320fb46cf4125800e43b208ccce307160ebc1d483a31b3a365c6cc812506920fcc23f83730e521b2c19580db85120162026c007034100f66c78129201e001e0038d1b007a047c0268d9d024a338c06d8119000e346c01e804d1b3a363c0928ce301b61b9402680071a3600f46ce8d8f03aa34e46cf84cd024a338c6ca929116fe0a7c071c2e3061a1df2026c1d51a7200f402480071a3614742948d9b1b3e01340b3818b1962146c1f8901d0cfa1b1c389917f08ee0652026c1d51a72367c26685291b3600f4026811f000e346c28e80e30726051423b84b3092636641f6851911d61d7420b871f22b6457c9028d96828b00f408f80070236346a071c0071a3641ec07190bf1b1d038e0038d1b1832125424785030546429201ec2a91b3a001c68d82d7096600f40c2911f10d100f61548d9d0a52366c6cf80071a360b5c2498d9907da0e3c01e84b9008214740a284cd1a72114c0718ce3162200a405f81b323f2078c8b48150828b0aa46ce80071a3605148318d3881c7038c0208407018606441f44145855236742948d9b1b3e001c68d82d7092636641f6838f097212cc23b812d064e45fc475875d082e1c7c8ad8144864f04ec0038d1b0552367416b848f092a12cc60c839320f6140c1518e3305bd0b5e0038d1b108234e416b82df82ae338a16bc00721c2346a154c0071a360aa467190e1094a14bc0038d1b0552338c2298d391b3e13340ae815b0b3e2dfc88f8d9318f2063415184431b2a4a4423583d906020e0c186883885730ec441542a982ae34e40eac0070012346a0d9c3c9079e06ca0a2d15f06ce365a004c0e3030a3e4a003c009000e14ba04dc01f06a22482003c09b19c604bc0038d390012366c28e8d9f02b631e406481451b320e943f281d5055211dc16b82b9229d0b5e69c8cb10a3619f40ca819c85730e9472c80751242119487241d59b3630641f583f11962453c2ce9115031e08340ea8e611e564652154c16d01b245fc3ae875f0da61cb4362810d009a0124820841d19620f248a7414582da03641c783ed090e45fc3ae875f0da61cb415c810d196201248b9914e8137219c003c0091b36001c6cb809b196202fc0a282a919c60b5c6cf852f10aa36647b884b304b50aa60038d9700120aa20a2c009000e365c0a28ce305531ce4297414587d600246cd809b017e001c6cb80390a3a00a4090816118f203248b090730792491442e81e323f20e746d083271b1d026e0c380c32132338c60c809a800f0d5c1548b230552)) (q (ReplayFast.packedGroup 6 0x494433280531332074417285b51336110c4c584d9236d07465ad9251127a0c1c0b3918d051a266a029c1d100a62a0451b86a91709074602c824b0d460742029c0590cca014c2da41d19efa1afc9488a8713de0c140e881b30ad63ef453f424b85de092c71887150d0d092e78884151451032e065820d0b9e2e54119808f03860152085c24b0212144c1b8810a861314bc7b1854080e7174c854404d8bda16f2015cf130f5238c478687af0ec61ec43b5863d0612171c02682070bbe15bc22c875909f2150c039834b00550d7e8ed81ca86ab0d5435d435d8b5e08621aacfaf0b3e41e21a8c447050a140a19fc3bd0bb90cae2848642864f03d43d79263150d0c360648e4c85f71d6c370817c823b137c2798a7a8237045c7d7811d02361e04237846d004601a47d241b7951627d453788db137a0b0c31d8c1f036d0b96322894c85c707742c7410396fe040a16bca9d058b138407ec0fd161a0b1458485c30a3a068c52e82f1161644b450787a9051a38c416b42c583460b1452e42df85e21ac216bc1a314ba0c2c13b85be85a7153402c42cfa4622e8a0d1c4ef161a068c58782cf24621fa4197832d160a23d417e8f131d460f1a167cb0d141e272402c88f51f022c220d1cb0d0346016417d41a38cfa2c3433c8a0f0fd22c140d1863d0b8e23d416789770b6e2b1c28b82fd1ce90b3e918867d034608f419c41a38fd22c145878b0d05fa3c4c3d481a305a629741808e5f059d0b4e3408a0e859f283c74f8976858b0c1c50742bb8ba60bc4568400f8702003a159c265000d005e00b83f48427005c10942ab802e0eda154c01705c90a7600b87f08527005c4fc4287802e208a065c017019509fe00b835484c3005c425425d802e178a12ac0171001092600b8292848b005c8b44223802e119a02ec01700b9083e00b87dc83ef005c1af41b1802e10aa0c2c017083d034e00b80d2825b005c3eb40d5802e1dfa05ac0170f9501b600b87a080af005c3cc4025802e009202ac01700d9014e22180fc80a3232c022c4e1118d00fe3528058802f005c0d88051007e06540c2403f8362061400b805100b2004c0a29230802f035435e852b016a011400b803f080e06ea028c4eb0259005e00b81f6808342ec89640178082014c028805500ae01648699231002d07de0d88184808301040298051122901060298051008a010406a851d0a5214b424d83f9033906160c287ce8363014c028916e83230d8c155418589c21f220a2c32f002505061f1808a825b135443f41259c1e397470240e79d26433a05ac4b30d79027e83c8f9f08da12643238588801f02d47f083b31d3207dc33385e9242e0494769812d00da003c203809f014217e2007c1251da604b47f091b10cce17a490b83b31d3207dc0368425001e3f7c21783610c8e0f0c1e2850301ce09840128283036104967f084432362110c22586191fc23a6433385e9242e04942028f7f227616a43e281ad0aa21bc2092c6270c323f8474c85e90de2203c1de85cb081e149412a8702816b3f841d98e9903ee199c2f49217252a3b7425d8fdf104e1f840368405080e44ec2d480a10bf2410c30c855081530bf41778a8a814b108c2684011816a04942f680a90f56494405280930cfa050437c8b7125be00420a0c0b5015217b43d59251014a024c092867d0d464b7c7e2812714c102d609285ed01521eac05280930cfa10641ac40a98cd22d043348ac10662024c09280a9134a2a245208b9b05de15a2054c66915820cc40528093024a02a409380b509c62cf2093c2f1142a2c742b48978816b18fc21c85911c3d02a65358a611502061425386a3098102960548093014a29044d281251512200c718871505de46bc19f40a5824a024c05a8a77014a0494049867e814b049404980b5103e17b433b83bd09a62a048fe80a5041e426c3cc835d00b2088c3328260816b024c05a86a91f4502d61788093128209dc18384eb133217f45b8899112be18d40a0884c81270794093809281533f441988248812717b40c880b5012602a40b3867d048a3f4419892510d46051496f851d060e0a3458c8b0110e22c2a122c5ed032202d412e809384ca024a0f6c3bd03d902a60c880b5048a099413f82630152097612e830502ce19f4143829d1c8a088a143c6a325be147449b828d12f5097633e915d228e4b7c3368974815317b47e8833123f602a414386b50d46097430986eb0a92468213fc24504c6191c13f833101520a1c43d877904f109fe226824504ca02d40c8816704fe2b043518305053a24f45ad828d84ee0bc42e1863508824ae47b787010f3646942be82ba84ff1474093c127044509161228305228e0926351915d0cd1051633e914725be44bc32680b50b86064433a85ed06f209240a28936848b064405a82f10e3a0912124c9370566284a122c5c305e219ec302912d0bda19dc6c482050e0a0ef41c1409385e2170c33a85d9040e0c24122867b0c021814169869501261c343b485a3249e0ed47424245840e176433a87b10f521bcc3b48e310492493c30680930822491a0e4c2f10fea0cf4302818f8a7a1c5a05ac1e5044606442f6867d0f5649448ae8245218612f405a818f055248f413a82ed051a09fc22187f52486269c1b7863b03910aa633e85ed0f56494412290c3097a02d48ae818f247a0a3494a84432486) (ReplayFast.packedGroup 6 0x90a0aac9090d1e04ec10886a3065e08c485b8b9502820b9c7478ea5208614ac29686711c3645f42c683691f3a33c40ef815508fa23742fa415582aa37746eb8d29191602f465f415582ca32120a0c32f04fa45f40d7413ba4463e1a098c253114904860908ae509ea2b5a090c4fd09ee2cd2086c10d08da04c40428121026233b41b6412188da04c43e3813b029a14a4259808507c20484416413b88da04c409b819d01920c040a341318f8e01641518853021a14740ca9105002504362368bc9021a053a090c8510a7625b409085090a262ab43d68a908247074468f41218a76145428388de8223115c6814107852a118207bc43d0a12196a062c50d0189038e13281c88107041c1ff404b8c32012a019c0830065037e008805081b704dc339405380a60f8a06cc67906a1003e00790b8801b0bb400640d782ce2072069c615051d033609882ca8197183c2ff405f80be07a2063cd4f02aa33e205fcc8f02be33e205dc0df044e04f453c40b78b9e19dc37592330022167204dc34d0135022625980be80eb19649578a7680e31874313849c8097188422185ac8093030c0c58760808f01d4581403987fa445201ad019033900be01c80490096011c6ed80e31a5600bc67b80d70242377c3b29259006a1b643a7851f0dfd01260178cf7185e01242f081571a9501260178146807300e40238ddb0a3e377a01cc04701c61d940238ddb01c634ac0178cf701ae04840388da90072078c02484af0e961b2c07b8289219900e603880471bb6038c695802f19ee048401480390a7d01c60238ddb07360e7c6ec8de1055636a2024c0471bb600bc22b8cf6808f038c695802f185e377c023925902da352c2f08146808f038c695802f19ee012436486cf0f1211dc023851d00e20222024c0e31a5600bc67b80d70242022402480470112066c6ef85291bb204dc0178cf708b637441d5805509e20c6c0a38059030e45841538cc10196070c003847507e218aa044c137005e38fc0a3404781c634ac6ef80891a9605b40458059026e038c6958ddf0112352c0b68047005e33dc144831708ee121c6e983a5099102266ef8047179237640178cf701c634ac0448167026e061c66080bb10aa374c1d2805905120c5c23b84c88113455c07192590115012606d80f6808f00bc67b80490756011a024c44d0475011e22d8dd0805f00bc6ec812f233e0006023802f1bb20004071851d0a521d940248071802620140ca4049920e13844804047808e352c071872f24b1011e0718d2b008e05b46ef404781c634ac06c802f1bb2034402386e701c634ac6ed87650069011e0238ddb005e2f246ec40478da2011c66080491ba20e5c22a807101c634ac28e885b1bbd01c6390802f1bb2056c646914f018e0f241ad8dd2809300bc6ec83610695011e0718d2b01b200bc6ec80d1025e01c40248047016e02e46468d9301a602246e883a907b245c402a8111003e3ef41b44089805e376409780d31bc21b5c37486d101a2038c69580891af603346e983a300aa07e40d58d68819b15541254089805e3764068812f01c634ac01c8c2f10ee07cc1d18dd30692092c35385530352076c128824d0a6e08a2024c07101c634ac09186d50d8a1b4406c802f1bb203440978039224e08f40248d9301a637847f98d6903f201541d483a31ba2374c01683490496022435385531af606a40ed404981c634ac09186c5005e3764068812f00723efc6bd82b91bc20e7c0f78ff3225213946b48dd1019a3232017c159198201246a580e31a5605a401780011bbe1334290851b0cfa05041fc813b06ba25b20accddf0a4201246a58001185e056c1fc859d191904ee000812f01c634ac6178e0308be03f4011813b149214e2017c0491a960d2c2088159000214bc01740498822000409780e31bbe148402481c70eca14bc481819f018649620e3c049057e32346ef91c301c634ac2328dd1072a02f43978cc08093377c29080dd23861e8c208800101c634ac1f18189030e14bc66084651ba20e5405e8719191900060008049038e1e8c1bb91c2838f00046e880491bb60e5c0718d2b1a96377c0e3845510b5071e0248ddb1bbe147429182c8809301242598001038e0b263598dd8838f12cc0a78411021b41641f04049825e012403582c91b510126617845f2386352c0008dd108ee04bc0718d2b0922132c6ef8dd30a5205b41a48dd9106e0fb438f875d22fd000623b80e31a56000423287391a9603640e3851d0a5237646ef816d064212446e983ed22fe1d743af871f0da61cb48c0810d068e012490283c9227d0c860008c2f08ca117a0e3c00108ca0eac09784ca80030004071849b1bbe376c28f911d191a056c6a591c3017e0e040a78365143d0006071849b07420d346178001191a032429783d920620da42e683fa8003000422691c306410006190812f01c6126c29780d110ba078c28e8ddb08ee34ac3d191c30e5e02fc7548cc124b2108c05b8001038e0e7c84b82ab1bc10d2e0ad8c8c82770e941a592d281c70dc41b98ddf0276133418d859f16fe06346e7929101c50dde1518f6886e72104870831a86e300246a5436f80da48ba1adc349071a0d6a1b3c5cb0c8e0d9486e8e631c7a3afa1b1c6651d510d861ec914e813f110c04f434b8cce131a125d12b081a120c2a541d19b5a05dc65a405380b2)))) (q (q (ReplayFast.packedGroup 6 0x25f44b889950bfa07aa03fc005029a04f428987091a9214b470d917d243626944be899509be0c0c6aa8d3712c638a42fb858d1ab9010613282ba805b170c02040058276052c002802d1f26400c00480e50cca4b8c174402d8586052c00286b50a5614b433b808300fe029405885b30d120ba430d862f093a386c179838908de00b2058c21104f502962f68a45081501fe75780c3016202ac2f6807f04f5020e35a86770f46020c58885e122ba44bc052811881071ad47478e1b02b20e1424d80830e222b6c50288e913863e0456b41598d6a45744424155a46201620a5c13b00b1020e0418d231a4a11fc690413b800a48c208dc6370caa479a04ec0f30589020624489a6808f138449240218b3e046a002c32f0d1a19dc295917d1f3a00840238081027600d4097846d08f202741a7800482770cb404dc32f2436026a040c32d065e486c040809b85b600da040c047220e0cb4197921b0042215c8be8f9d1c3614ac296868b0cee020401a80610252127412d84ef08f21c44108809b03a902060239107065e45f47ce84790c5e1864196802110ae0cbc8be8f9d1c3614b434686770cfa08441738005045608bc1a7855104b608e42c680f301fa143467587a512f1011e197827d246a0b6c805812f1b7204ea010c32f0a5a1a2c34680210546011c06c8b132469011e19782a322fa3e7433b859706021a62010c32f0d1a0084023819d018610ca023c0210d1a10cc196806100420cbc70d852d0156011c2774021865a0cbc0108e1b0a5614b4346867708da055403087b50296448c055853501024b541f285cd0b11052e23691fd2352102c20485ff02950556196832f004214ac236917d1c3614b4346819d1b72061406191fd2352102c204814b8b760f14323925f055100868be8e1b0a5a1a2c3468677020604bc883861701fe06743238021018622fc0ec8cf11105046e04f811a82770c0401b40278546009a019c5f10065047e51d84e11455038e198832f060a047c49f80e313e1047e198832f060a059c31a8655023e04ec17282c72572428209dc63501c6155a08fc67d0c6a1ad4182832f06623df435192df0a3a0a341728265123503ae2dd821d043609fa069d08b1ec9029e22185da811b167c7cf4035806a023405340c18182056c0ab8c668183337c0b08c72806b023402c8e1b22fa061401a87a31a8a056c64340b982e205b4653408d8d3600c602c81a1017203ac295819d01a2030c70d917d030a00d46dc87a3011a2e7402c8e8f22fa068470d91cd0182128483c80090d2e0d8c018408d811a133a018c5b10bda3ce401880d281d701640d080b90a5619f40ce8e1b22fa061401a847916fe096406880c3023e36f40758d40823f0344061811f1902056c69f411f873603ac6548c6d017a343a075c15b0a36316a060c0591d1e0534277845d04721bd41f0831106d615642e582db046d02e602c819d01a2030c70d917d030a068401a8f7d017203040538b7f1e7a0d8c23288a307c2034e3888094818301640ce80d10a5e068205ccf7d1c8a2212053c0591c3645f40c2803506d9023603382fe8077158402f88a8806b016401a4003806e000c91a8058806f084400182e70c46019c064819d026e45f433c861b246a14c47088ea7006e072c8ee85cf09dd00de108800305ce186c0338679246a188c29880c9033a04dc753862f050a386c8be81a11c2217341198037043e13bc046842307b200948ff9163077e17ac2f38434806f13bc04681f68007000c34d814a805b1c4412d400382760624033814b1d1e068429680c9033a04dc08f81d3057e1a6470d91610b9e0f2488582110b2619e42f080770cfa3a94026868d0d16410c1ee80d30be600dc0538547090a03ac0168cbb0006362a016cda502b1000e05c803b005200b400184510b5633fc7bc8cfa807702e40ef81e70a3a00ec39d81550482057c13480f302b203020aacd7508c60fbc1f88d7e8297019c064813b0312067409b81a103a60afc34c82110b2619e42f0916102aa052c0f88ea5005e001c65e8d7902bf090417c82fd125d056628280fc829719e4108806722c204ec0c481a10192067409b81550b2639940a541558a6e14ba0a5c0670192458409d81d30312442c2e78339067e19e42f08e4b033a04dc70d8e8f070a126c0a4c2191b9104ee033900524623e1c03b828500b2052a074cb3509c22d42053d17d06bd019e10880e90c460b9c170818902aa04ec34c80671232242485b859f0d36001c6938dc92132029c06188bf0816370465e8dcb07e205dc2fb88ec827704ec10880e90c461e8c17340e982aa019c1188909216e03a40a482b10c92160c34d8dca829308c4074813b02aa019c1088b95121242dc34d81490c92160c6e5414984fa19e40a4869b0322057c0a741499cbe410a074c13b02aa019c48490b7046219e42b581590c92158c15881ad054648d413e85b501d20d4c012814903221a6c0d0815f814e14ba0acd0b700ce11f434d814185fa00ba09dc15500ce1a6c0178c8702be33ca033c211172a246448490b702760cbc03386130c461884332868b0cc60b9c0a08155900e3e720a0cea50ce2068470d81411d1e4a7418441419c36068409b8529002a222426383891d1e4a9423287110805019e484813b042208c485b814105ce0cbc0aa81931eae390c34c806723b6) (q (ReplayFast.packedGroup 6 0x16478e851d0602004a00dc0c1029e021427780c10192024400f831b0456453c086801b075622841228895038a451421b84070129006e0a780c101920c6c1178615021a024400d801d003e0884115851d0a5e0fe41d490f5112a1fe40968020810b01ac27784b3013d01ae042806b09dd021628e83f901e101ae8a784b30a5e034481880db0122007c00d80ff054648d47b483a921ea01547de8201057201ac722917d252e0cd42b082e5070601be26b82bc80c3085c0594041951209dc520402b808200ac0028f7d1c8a199470d806f24ba018470e8f9280df386c885925c808300ac0028f7d1c8a19940c6849b24ba0e8c297402b800a1eac0158085176a0e62015c4b3097200143d586650cee0a7419780c500b200ac153809c805700142598ec3008201bc01586f880df29848f68a88805700147618e4500822dc429488571efa0bac0378ae516d62dcc43a84370f2200ac73089d71f222d8a037c0051d863914259804116e2215c14b820716e2001425984b90a5212943d585d10b4a3df47228ec305d60eec037829d0606106415181c3086e1d648e388491d9a047a037c17f010a01bc5da81b90b922382020c00509663df4761851d05d60c14072833302ce010408c84db0959010607782e50082136c33540e585d60c14072848901df481c38b86ab05be15d47ee40e5934e2a2c5cf82471485038e5508005000e038c47c80e51d86099445640e581c623e447e8005000e23cc13288ad1186110475a88d081c7001400384f124763ad431840df92d213844b840c5a20e380c15180e0816f30340ad8bbe8163176413280e505fa21aa052ceed0ef502760e1919c80f31bb444b830b00f101ce3288072811b1a8401740839b8a115c679407f822225ac6fc406b80d6018c21840738ae201ca03dc3130ad901be5b98a89124a26940bf8af680af1a6c00286a2808b238c26f891080870c040a0402d87b21fea010ce1b22fa162a00bd2fb174900360de84fe800b001404e8017001a2dc4010851d014900867b5806f01c64844492400d802e027433e80f3000a14740108043001a02c4016921112262ac428884df0c962394714891c805b147433e80f3002e008400680b1000a027402182c305de0c0c6d3814d1a7604f477b400d800a027400b8021008600b4006807a805b001404e80170086020c33b82a3011a0d540a6802d1196289c519813d00fe0cac1068edb1c36137c0ea8a00805b00840728005013a005c02180830546023431a82f10b8644b43d887a90e0e1da47188add01be00b40228057016e138427989fa80af0c2c1788057140a1a0c50340578616170c33b80c5082624ec50e89fb215a17bc3c9857704e228b41e086630aca391c0eb805681bf166c2eb80ef01be2302077c13d05a903962b585791f7a047a03dc9b1116e18d42e1830b215a13842dc400d81060bb431d8275001a170c89687b10f5e1dac37d86f7052206d4077846d06ae421c08f864704921514046856b0646194c50e84dd0a75003613a863b23760bb40418677119620444a2830b146617bc1068143001a3fc43c38a3f0e1a1c2c71881b50ed61bec38a8291067a03bc131846d1d4e0d5c10a9087023e191c2e6883b055201ec11a4021813a020c0028021000a027400b80e509c228c4908891081cb290c0219211124d02c617886351fba1ecc3578f7b024d005e04e80050a3a005c052c01309660082021c0830043004433b851d00b2004c151866508860d8c3128f9f1ed23984083802700861ad200bc09d000a19dc00b8b71151623644f980831f02043c151808d06aa29b453c80bb0212029200bc005002e12344fa4017800a005c52f8a88802f02740028083002e0a8c01080b101a7138446940b1813a020c00b82a3004218d417e818f23d5008604e8677011a0d5400288db14de042453d84a30149005e00280170c6a18ec4de4017813a020c002801701620c44010836301ca034c4db84dd1365039653d81b70a1229ba069c327209d02c608e88ce802f027400280b7002e236c43788b91fba09cc3d786fb0ec609242a788d4802f020c32a801714f6296428681b706c63cec2cf8a8508da17042bc835701a5005e18880170f361aac82784e1136d005e32a854f20da005c4dc80f5150d027633e80f3000a02741628a64813b0274058867d01e619dc0728f6b118628642e1863505e219ec18f87a9126e38c42f780fd05e203147638a0309ba08140f682d681cb02740588005259a484431840e38c6a0bc4965409d8cfa02741ac40b18cfa03cc002851d01c603945b88a1714c602c458f8247027625ea072c0050a3a039409dd2510025049e183828c81cb038c0b3867d01e6001428e80e50082049c1ef40418276284c50c8041126d04ee183828d0501039653089eb0cc20b92071c0110cfa03cc00286b50bce198c1828331027603945328a610aea27ac17282650b8614048df8655023642a44da921301c5039633e800501e6179c33186b5066204ec18281670a3a0394177811881cb039414686a907ed052e28e801282772dc45318359087e25ea08cc4c5143229944ef897c81cb285421f89368163298c1788358814b14240a68d14811b02341b140838966005203fc07f1312423c5a8407f800a3f34177867d01e601fc04182071de218b431582650a1202dc1dc8abe8107) (ReplayFast.packedGroup 6 0x8407e84430cca16d402c404194ee010417b80108083093c0158b59006e1ea47188a7700220bdc1278a2f0d6e10b4928890e802f008407e80111e2619ec5b185c9002d00de01080fd00223c4c2738b63002f005c553402189e2004200bc0171c4e06fc12a81fe802f005c7318e2703fa0084076805502660202010c0171cc60ec475540179cc6005c1d98080802f389c0df8e6303fa0d94323801704aa11ac099809500b9005e7318e2703fa162c0df80171c520d94323802100ce010403680370aba03fc12e8ed713760dbc116822b1859019e7318e2703fa162c2a9836507921134331855f21c21a7c01b8e051bf603e41ba84c90249010606e80e101b2016403a8c08806f389c0df8365050e161c1b7401985fa004200bce271cc607f41b285cb0c8e005c01b827d03820abc1b3858b0ae621242d083b1003203ac13082a506de01dc1734037802e110c7138e6303fa0d94323803708e22dfc02086670b160e9c24d404186ca110c323803708e22dfc33c8e631e8e0364281849f00d20a0c0a8855d04b900de33c8f3b0886389c73181fd06ca172c32384b5096e15cc02a866701b2140c14180b5041e097486c808f0bd23ce485b832505ba021a00bce291e7626ec00b83030119005e7318e270c8e0d947148f690ae6199c33b844306ca191c0ff85e51ed100462c28041174a2904033892506522dc400b8011006e3faa033cb710082025c00b40378f821abc492924106860bac1318036808300ac020401196e601040088af70a1613dc5d2802b170900465b98011174a143c4928b71012e4bea008cb73008200447228925000a13ec5c24041948201040338925012f223c02c4041812e2e945a88a89063a010416c8b72812f019c492801115ee2a245a8834116e5019e0b3809700ce2e92050c0a1085246a204bcb7316a2145409f817d1c6e1b7c2cc80e680cf019c5a884ab124a3dac3518fa70bf5019e4928f6b16a2042401d830500ce02c4544804116e203dc5b9406795ee2d447b5892516e6144c01d8305021210f41dd8067065a269404b818280cf10f40848a890082050c7ec870107962dc202dc05b025e058c67c405b80ce02cc17580351f06089405e80c700b6306a05ec2eb016600d47c1894302ba353a059c165191d019e1758daf026a019c01a80bf054208c2033cdaf026a03240d38ba305d636bc00382fd00760c347c18e7105de379453d850b14b22a241328ac905c9002e00580668163001404d40af9bca333c0ba8d32802b00544954031825607d200ac08b1196001400a88b5124a3df40184015969e17bc492808b000a1eac00a8f590116001402185ef0f56241c055891311b60d0446540ab91de1384475409d8626027201fc03f09c213c40d1409f89e20b1201fc03f058a13c401fc25309b600fa015c02b0075027617e90248137007c3d64099a3160dfa04ac08f00a90206323836504de0954235406585a21ee417a860b1d9e3892027c2650101011e151804e80870cb401dc0051cda00ea01fc4ad01f900ee002929100761a4c01f814a8077011c01d80050d224a4405980431ed5011e01d80050d224a440598047012a01942708af680cb01942708b9a812b13844d2406581d201947b540478076011a039c4e113f501361018f9c8087010c487403b800a4a4428e803b0d2600fc009403b800a02cc948900100e61a4490d804d241e48c480181e1058600ea026c0732436001400380b325221a44132804c80e70014059816720021a4c002929102ce025401f814c809b0b9445788b311621f0c04c88aa80872cd44c88ae500ca2daa018c923039a249a00fc03f065a026c00f803f065e1994801832d00e60014026917d24363e7400380e32476010c0188d271b9212fc2408dc4803f00fc197866520060cb41828073000a0134331809f002a027408480af0a12357c0928169199e030c055801f022902be519893b246a46fc4d7409f9ed6042404ecd171a6605c465380c31c9a349a01fc073000a3ad401f406189c222c201fc061007e486a030c03f0cca01cc002809d2006188c05980610cc602bc2b0809e815f483c0f0409f80be0af204ed23105850256801816a81233d6c9614073807e0682026c095009a19941f181a0809b001475a804d0cca198c002809f060a0cbc0398091013a289c51191bf016226b204ec09d120a2b5c5a48097039e02ba04ec1cd02362d345a191bf0fd2273a039c6650cc626244c18987130a18d42e1807320da098c3cd80030d560bac896404d8cca013429d809d0cca198c05e809196a628945b880911e86043a05ec6650cc602f45138b4d039a2d4205ec665009a187a057c0d71af202bc65e409f8cca055404f8005059d02ce0029146813f027c18a83111271027e457830f118901860308f4905d102762798988812b199416040919696261c5b887e903662d12032c1cf0bbe042a031c303005d007602b8d2680030004295825f0039000600e8065025e13240cd80910186032406880630002407c08b84651b8237246da8d27190e32f41ca80bc80030074032812f0992066c04880c901a211941f080c3019e21440008095002a242448c80cd0816052204ac2fd157d024600e8065025e131a042cd5f1a6605a4667402182422d645388b3c803b04bc00e819d034e14741f18195002614ac402401da132))) (q (q (ReplayFast.packedGroup 6 0x13c00f820b05c60822006c00f009614747be81950032199c294819b0332016401180270c4e18bc224844b006e402c00d80c103620f4c1ed80cb042620342f580390ace462c24b800c804f01642da802080473a64333852905463aa4221846b08de03ec02484990fee06f404c4019801e012c28e8f7d032a199c294819b0332016415182b91fc2000c01180090042110c235846f06f600b443b80b70031008e29492992512404424d844b0746184414e400f80b2003c004818d0046009c91385a6804f012c0cc819b00460ae471d800f0a3a00241fc81130a52063401d804900b20a8c010844308d611bc1d48877004e10c40d2806b2342455411a4027888a173c1ec82130469008e007804b0a3a00241fc81130a52063401d804900b20a8c0018021004606f401e918b0525008e007804b0a52063428e800907f2008c01d804900b20a8c010844308d60ea414e8027000e09ac0ee8dae804f012c01d8263047e095c17284d7009d008e025818d007601240cc91170062001c12b8561009e007c03782e4801f012c294819b033214740078f9d009a406c88b868503f6001c013803b032a126c0118423080209e42b0804f003e0b9426b803c8047012c28e803b032a126c02c82a301120e147308ecd0046040403f8b151bce34d46c082b708b9009e02580590a3a06240138029005648d40448020801f012c29480590a3a014c0c48027005601c4808849b246a0cd41d18f2d053a070c156800f0112028c1c2400f8096108c1be895321ea003c2774053809614a40cd819900b2147401d81952022126c1d18053084610040cb80551c7620ac15691c3006e069481b405580be00f2029c04b0a52147401d819509360e8c14e901100b202241c280230c22017c22e404b80a6005c0f2804a80a7000c21d4051950a15b4547404b8876014c021404785b60116057816f198605dc6964043829a007201ec80900e6280201ac4b30043027c3db84db0261007602b917d1c36001401e80430042068401a80b90fb600742974043808604a42cf8e1b22fa061441640438086001402b8084808700842ce92e7105900f602b917d1f3a351201ac05725ce00842ce80c080430cdc33c8677000a008461a8c0906320f9a010c005004205cc0b8816d17d201245e34021800a2ff40bc817b17ca01245e1401d808e002e0108003812e002c0018035007a010c161800502f2007201ec211006a000c161800b0092001401e80090dfa3e4a01ec12302f605e4650400b8016025c9738097000a000c0058b7f05861e8c02b885e8017000c02c8005058600d4005804b02ee00f4022400b8006016416186790b3a002c23c404b993a055c0b18ca9173a32ca022ccd302ae058c6878b9d1a3900d60018059000a19e41618035025e04a46778d25009632ec02281631b4d012e2ce828a808b05a40ba8d43173a36b2005c2db0cf2167400540038602223c00181391b7204bc34c40038602000a021c057059d0106270877a805304d42a0813501a200440498189058648d419a820d0842109c06a8685252d008602c814d05fe0c0c0108d49006a04bc577402185fe01640028029004200f6094803480530bfc02c802917f632ac2ce803d025e02b201ec2ff005232ac0618059033900a617f8059000a05b401a8129025e328c5f3859d02a500860b881771a21005609b8034801f12cc7b4803d08da0a8c081400580220054002800f002e008445e864105fa413c3d786fb119a40b40da87631252113c8e891a511fe247c2b588948043175400a85c3000a0bf4550858f0676193c8638313116e00542e18aa121061ecc35787af0ec615f42bf82fd00ae001470b84a5068a099c6768035025e04a46798d27010600a415a400f80ae00540258005802a001406980210029001600a82fd001e011416680050115003e007801500860bf49308040801f011402182cd002a0bf445b827500a201e446686090836019430388c50cae00fc4648443001e02ac28588c680a3022c00a82fd008a0b34002c00500c5011611c80451c5225b2022c04300a2005413b8307059a0bf402285c71ede4b3405d4045808a0052021c0150c7e18d447d80150c7a010c022c4e11219010e02180150c6a38a4022404380860052020c4ed154100560088041123a232c00a807b124d010602088cb0fd2173445d82f900aa1bec27488fd0c8e27844934055802a0c4c3dd90cb0021012e1818140808718d4320810e803f0164180801f00b2010c00889450fd2268403d89a68087005c4d5805900430c0400fc0570281005e02b8eb5008619f400b805500ae3ad4021805d057a007c01080df007600ac025405d820a21844cd405580c20052025c011009626540a08f8105b648d4496404b89c204fc1dd850d13120bec867404380ae004411e82b3002e486a020c847002900de313804a804f05140ca4021800a1eb200cc0270535005e00f91048023005c2708010802f008459a8b71002e2d640088635145e00640488036802f005c53b8a2f00422cd45b884410021005e0108b3500222dc431a8a2f00ae0bf400b87a90dba02745ba801f0086026c882899115ca0604487402196e228bc010890f0622004417e863524b6005a010c02116ea0104517801105fa01544c88e9f0f721aac00b8f130c822d8c3f489d680ab0b4c02040218082) (ReplayFast.packedGroup 3 0x16c028833521223ef41368222801b00bc004804b0a3a002c1518299001a19dc00b80430026029c3328596801b002c01783010019003e003804b0a3a4aa40ca400d801200bc005829f0096001c28e804300260104954800d000e00fc0528a8b0cba18e44b091d6801b299c01f81308013001c025852f0a3a00340048049003a0fe400d84b3092649140dd400d8096001c2978015001a0014447800500961474009802b0069003609b8167008600748be8e1b1db209140238146800f001c0018042800f012c29480590a3a003c7be8195003200340c48009030e4a64808849b23860e8c805829d05d621b400382570ac2)) (q (ReplayFast.packedGroup 2 0x1c00180050086007433c80171d1e473406e802500fa01148e183392132386c0068015000214ba00ac4b30886149a006c0a10065000e00180090096016433481990056003c81f80fd246a13c453d400b8012001c025911f25524382001c04b0a3a003400180430026012c0cc802b01520bf400582eb014a) (ReplayFast.packedGroup 0 0x880570096000416680430a3a004c015800f0041000600580090096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25304 : (runProg 6 (evenMask 217) (s25304,get4 s25304 0) p25304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25304 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4310,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),(R (R Z5452 u91 91) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2010,Z6266,Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R Z7822 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4646 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R Z5568 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6833 u28 28),Z2196,Z2196⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z488 u78 78),(R Z5021 u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u86 Z1531 86),(R Z5758 u124 124),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2409,(R Z7149 u111 111),Z2409,Z2409⟩,Z3574⟩,⟨⟨(R Z730 u16 16),(R Z5277 u109 109),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1808,(R Z5843 u120 120),Z1808,Z1808⟩,⟨Z2696,(R Z7632 u64 64),Z2696,Z2696⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4414 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1110 86),(R Z5476 u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2057,(R (R Z6522 u28 28) u111 111),Z2057,Z2057⟩,(R u121 Z2937 121)⟩,⟨⟨Z317,(R (R Z4724 u124 124) u126 126),Z317,Z317⟩,⟨Z1328,(R Z5678 u126 126),Z1328,Z1328⟩,⟨(R Z2240 u111 111),(R Z6906 u28 28),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u4 Z548 4),(R Z5048 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z5781 u126 126),Z1568,Z1568⟩,⟨(R u46 Z2456 46),(R Z7241 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3633⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R Z5301 u126 126),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨(R u68 Z1848 68),(R Z5867 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z7687 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4524 u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1135,Z1135⟩,⟨(R u57 Z2102 57),(R Z6626 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z361 68),(R Z4955 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5705 u124 124) u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2289 u124 124),(R Z7000 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3382⟩,⟨⟨(R u14 Z609 14),(R (R Z5218 u91 91) u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5801,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2581,(R Z7348 u28 28),Z2581,Z2581⟩,Z3716⟩,⟨⟨Z899,(R Z5361 u126 126),Z899,Z899⟩,⟨(R u117 Z1907 117),Z6030,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),(R (R Z7722 u28 28) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4586,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,(R Z5547 u120 120),Z1181,Z1181⟩,⟨Z2171,Z6738,Z2171,Z2171⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z422 65),(R Z4998 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1495,(R Z5726 u109 109),Z1495,Z1495⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z7107 u28 28),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,Z3467⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z5255 u124 124),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1746,(R Z5823 u109 109),Z1746,Z1746⟩,⟨Z2649,(R Z7397 u64 64),Z2649,Z2649⟩,Z3756⟩,⟨⟨(R Z969 u91 91),(R Z5406 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1972 u110 110),(R Z6158 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2820 53),(R Z7768 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4222 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4334 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1041 53),(R (R Z5460 u91 91) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2026,(R Z6284 u111 111),Z2026,Z2026⟩,⟨(R u57 Z2921 57),Z7835,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,(R Z4658 u120 120),Z228,Z228⟩,⟨Z1288,(R (R Z5582 u120 120) u126 126),Z1288,Z1288⟩,⟨Z2210,Z6839,Z2210,Z2210⟩,Z3242⟩,⟨⟨Z512,Z5028,Z512,Z512⟩,⟨(R u32 Z1555 32),(R (R Z5764 u109 109) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2414,(R Z7166 u64 64),Z2414,Z2414⟩,Z3591⟩,⟨⟨(R u80 Z734 80),(R Z5283 u126 126),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1816,(R Z5852 u126 126),Z1816,Z1816⟩,⟨(R Z2716 u124 124),(R Z7638 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4478,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1118 86),(R (R Z5481 u91 91) u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2065,Z6538,Z2065,Z2065⟩,(R u121 Z2941 121)⟩,⟨⟨Z327,(R Z4922 u91 91),Z327,Z327⟩,⟨Z1336,(R (R Z5684 u109 109) u124 124),Z1336,Z1336⟩,⟨Z2245,(R Z6921 u28 28),Z2245,Z2245⟩,Z3325⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z5055 u124 124),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1572,(R (R Z5786 u124 124) u126 126),Z1572,Z1572⟩,⟨(R u80 Z2498 80),Z7255,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3644⟩,⟨⟨Z811,(R Z5311 u124 124),Z811,Z811⟩,⟨(R u68 Z1857 68),Z5954,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7696 u28 28) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4538 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1153,Z5521,Z1153,Z1153⟩,⟨(R u121 Z2123 121),(R Z6650 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z4961 u91 91),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5710,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2293 u124 124),(R Z7013 u111 111),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3412⟩,⟨⟨Z639,Z5224,Z639,Z639⟩,⟨(R u1 Z1663 1),(R Z5807 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,(R Z7359 u111 111),Z2607,Z2607⟩,Z3725⟩,⟨⟨(R u86 Z908 86),(R Z5374 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨(R u53 Z2761 53),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4606 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1205 u22 22),(R Z5551 u109 109),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2182,Z6754,Z2182,Z2182⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z430 65),Z5003,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R (R Z5730 u109 109) u126 126),Z1499,Z1499⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z7120 u28 28),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3495⟩,⟨⟨Z716,(R Z5260 u109 109),Z716,Z716⟩,⟨Z1761,(R Z5827 u109 109),Z1761,Z1761⟩,⟨Z2665,(R Z7530 u64 64),Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u4 Z980 4),(R Z5417 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1976 u110 110),Z6200,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2844 117),Z7797,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4361 u91 91) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5466 u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z7848 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4690,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1311 u28 28),(R Z5655 u109 109),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2223,(R Z6862 u64 64),Z2223,Z2223⟩,Z3259⟩,⟨⟨Z526,(R (R Z5033 u109 109) u124 124),Z526,Z526⟩,⟨(R u32 Z1559 32),Z5769,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2418,Z7178,Z2418,Z2418⟩,Z3596⟩,⟨⟨Z742,(R (R Z5288 u109 109) u120 120),Z742,Z742⟩,⟨(R u4 Z1827 4),(R (R Z5858 u120 120) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z7649 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4498 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1123 86),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2079 u120 120),Z6570,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2945 121)⟩,⟨⟨Z332,(R Z4929 u109 109),Z332,Z332⟩,⟨Z1340,Z5693,Z1340,Z1340⟩,⟨Z2267,(R Z6981 u64 64),Z2267,Z2267⟩,Z3341⟩,⟨⟨(R u68 Z586 68),(R Z5208 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1599,(R Z5790 u109 109),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3683⟩,⟨⟨(R u65 Z851 65),(R (R Z5325 u91 91) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),(R Z5986 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),(R Z7706 u28 28),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4550,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1162,(R Z5529 u124 124),Z1162,Z1162⟩,⟨Z2140,(R Z6670 u64 64),Z2140,Z2140⟩,(R u57 Z3001 57)⟩,⟨⟨(R u80 (R u68 Z378 68) 80),Z4969,(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1469,Z5718,Z1469,Z1469⟩,⟨(R u46 Z2350 46),(R Z7036 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3424⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5231 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z5812 u120 120) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z7376 u64 64),Z2611,Z2611⟩,Z3733⟩,⟨⟨Z938,(R Z5388 u126 126),Z938,Z938⟩,⟨(R u46 Z1942 46),(R Z6090 u111 111),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2806,(R Z7747 u64 64),Z2806,Z2806⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4626 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R Z5559 u109 109),Z1235,Z1235⟩,⟨Z2186,(R Z6776 u111 111),Z2186,Z2186⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u14 Z452 14),Z5011,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u32 Z1504 32),Z5737,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z7126 u28 28),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,Z3539⟩,⟨⟨Z720,(R Z5266 u126 126),Z720,Z720⟩,⟨Z1782,(R (R (R Z5832 u109 109) u120 120) u124 124),Z1782,Z1782⟩,⟨Z2671,(R Z7577 u64 64),Z2671,Z2671⟩,Z3787⟩,⟨⟨(R u68 Z999 68),(R Z5425 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,(R Z6222 u111 111),Z1986,Z1986⟩,⟨(R u117 Z2848 117),(R Z7805 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R (R Z5471 u91 91) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2040,(R Z6492 u64 64),Z2040,Z2040⟩,(R u121 Z2933 121)⟩,⟨⟨Z302,(R (R Z4714 u120 120) u126 126),Z302,Z302⟩,⟨Z1320,(R Z5664 u109 109),Z1320,Z1320⟩,⟨(R Z2236 u111 111),(R Z6877 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨(R Z543 u91 91),Z5042,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1563 32),(R Z5776 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2423,Z7220,Z2423,Z2423⟩,Z3616⟩,⟨⟨(R u80 Z791 80),(R Z5294 u120 120),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u4 Z1834 4),(R Z5862 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z7672 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4514,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1127 86),(R (R Z5492 u91 91) u126 126),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u57 Z2086 57),Z6606,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z340 4),Z4938,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1363 u28 28),(R Z5698 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2273,(R Z6986 u28 28),Z2273,Z2273⟩,Z3355⟩,⟨⟨(R u68 Z592 68),(R Z5213 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5794 u109 109) u126 126),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3690⟩,⟨⟨(R Z887 u22 22),Z5334,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u53 Z1879 53),Z6010,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z7713 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4570,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,(R Z5540 u126 126),Z1177,Z1177⟩,⟨Z2151,(R Z6710 u64 64),Z2151,Z2151⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),(R Z4976 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,(R Z5722 u124 124),Z1473,Z1473⟩,⟨(R u46 Z2354 46),(R Z7057 u28 28),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3430⟩,⟨⟨(R u14 Z660 14),Z5247,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1729,(R (R Z5819 u109 109) u120 120),Z1729,Z1729⟩,⟨Z2635,(R Z7389 u111 111),Z2635,Z2635⟩,Z3739⟩,⟨⟨(R Z964 u91 91),(R (R Z5394 u109 109) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1963,Z6138,Z1963,Z1963⟩,⟨(R u53 Z2810 53),(R Z7758 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4638 u109 109) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1253 57),(R (R Z5563 u109 109) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2190,(R Z6828 u64 64),Z2190,Z2190⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z470,(R Z5017 u120 120),Z470,Z470⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5750 u124 124) u126 126),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2404,(R Z7144 u64 64),Z2404,Z2404⟩,Z3564⟩,⟨⟨Z724,(R Z5273 u120 120),Z724,Z724⟩,⟨Z1797,(R (R Z5836 u109 109) u124 124),Z1797,Z1797⟩,⟨Z2677,(R (R Z7587 u28 28) u64 64),Z2677,Z2677⟩,Z3801⟩,⟨⟨(R u68 Z1008 68),(R Z5443 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2003,Z6254,Z2003,Z2003⟩,⟨(R Z2880 u64 64),(R Z7811 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4314 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),(R Z5454 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,Z6270,Z2013,Z2013⟩,⟨(R u57 Z2917 57),(R Z7826 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4650,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5570 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,(R (R Z6836 u28 28) u111 111),Z2198,Z2198⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z491 u78 78),Z5022,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5761 u109 109),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2411,(R Z7151 u64 64),Z2411,Z2411⟩,Z3575⟩,⟨⟨Z731,Z5280,Z731,Z731⟩,⟨Z1813,(R Z5845 u126 126),Z1813,Z1813⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7634 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4418,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1113 86),(R (R Z5477 u91 91) u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2058,(R (R Z6529 u28 28) u64 64),Z2058,Z2058⟩,(R u121 Z2938 121)⟩,⟨⟨Z321,(R Z4726 u124 124),Z321,Z321⟩,⟨Z1330,(R Z5680 u109 109),Z1330,Z1330⟩,⟨(R Z2241 u111 111),Z6907,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩,⟨⟨(R u4 Z555 4),(R Z5049 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1569,(R (R Z5783 u120 120) u124 124),Z1569,Z1569⟩,⟨Z2459,(R Z7243 u28 28),Z2459,Z2459⟩,Z3635⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R Z5305 u126 126),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨(R u68 Z1851 68),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z7689 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4526,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R (R (R Z5506 u91 91) u124 124) u126 126),Z1137,Z1137⟩,⟨(R u121 Z2112 121),Z6630,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4956 u91 91),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5707 u126 126),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2290,(R Z7008 u64 64),Z2290,Z2290⟩,Z3385⟩,⟨⟨Z615,(R (R Z5219 u91 91) u124 124),Z615,Z615⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z5802,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,⟨Z2582,(R (R Z7350 u28 28) u111 111),Z2582,Z2582⟩,Z3719⟩,⟨⟨(R u86 Z901 86),Z5364,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1909 117),Z6040,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),(R (R Z7724 u28 28) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4053⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4590 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R Z5548 u124 124),Z1182,Z1182⟩,⟨Z2176,Z6742,Z2176,Z2176⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z424 65),(R Z4999 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1496,(R Z5727 u109 109),Z1496,Z1496⟩,⟨(R u46 Z2360 46),(R Z7117 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3488⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5256 u126 126),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1749,(R (R Z5824 u109 109) u120 120),Z1749,Z1749⟩,⟨Z2660,(R Z7501 u28 28),Z2660,Z2660⟩,Z3757⟩,⟨⟨Z970,(R Z5410 u126 126),Z970,Z970⟩,⟨Z1973,Z6170,Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z7789,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4346 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1043 53),(R (R Z5461 u91 91) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2027 u111 111),(R Z6290 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2922 57),(R (R Z7841 u64 64) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4678 u120 120),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1296,(R (R Z5584 u124 124) u126 126),Z1296,Z1296⟩,⟨Z2212,Z6846,Z2212,Z2212⟩,Z3244⟩,⟨⟨Z514,(R Z5029 u109 109),Z514,Z514⟩,⟨(R u32 Z1556 32),(R (R Z5765 u109 109) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2415,(R (R Z7171 u64 64) u111 111),Z2415,Z2415⟩,Z3593⟩,⟨⟨(R u80 Z736 80),(R Z5285 u109 109),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1818,(R Z5854 u124 124),Z1818,Z1818⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7640 u28 28) u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4482 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z5482 u91 91) u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2067,(R Z6558 u111 111),Z2067,Z2067⟩,(R u121 Z2942 121)⟩,⟨⟨Z328,Z4926,Z328,Z328⟩,⟨Z1337,(R (R Z5685 u109 109) u126 126),Z1337,Z1337⟩,⟨Z2248,Z6922,Z2248,Z2248⟩,Z3331⟩,⟨⟨(R u68 Z580 68),(R Z5056 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1593,(R Z5787 u124 124),Z1593,Z1593⟩,⟨(R u80 Z2499 80),(R Z7256 u64 64),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R Z5312 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R Z7700 u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4542 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,Z5522,Z1155,Z1155⟩,⟨(R u121 Z2125 121),Z6654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4964 u91 91) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5713 u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2294 u124 124),(R Z7021 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3413⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5225,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1666 1),(R Z5808 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,(R Z7361 u64 64),Z2608,Z2608⟩,Z3726⟩,⟨⟨Z914,(R Z5380 u126 126),Z914,Z914⟩,⟨(R u46 Z1935 46),Z6074,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2785 117),(R (R Z7732 u28 28) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4094⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4610 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1209 86),(R Z5555 u120 120),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2183 u110 110),Z6759,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z5004 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R Z5731 u109 109),Z1500,Z1500⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z7122 u28 28),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,Z3498⟩,⟨⟨Z717,Z5261,Z717,Z717⟩,⟨Z1762,(R (R Z5828 u109 109) u120 120),Z1762,Z1762⟩,⟨Z2666,(R (R Z7565 u64 64) u111 111),Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u4 Z982 4),(R Z5421 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨(R u117 Z2845 117),(R Z7800 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4362 u91 91) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5468 u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2033,(R Z6449 u28 28),Z2033,Z2033⟩,⟨(R u121 Z2930 121),(R (R Z7852 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z281,Z4692,Z281,Z281⟩,⟨Z1313,Z5656,Z1313,Z1313⟩,⟨Z2224,Z6863,Z2224,Z2224⟩,(R Z3260 u111 111)⟩,⟨⟨Z532,(R (R Z5034 u109 109) u126 126),Z532,Z532⟩,⟨(R u32 Z1560 32),(R Z5772 u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2419,Z7183,Z2419,Z2419⟩,Z3613⟩,⟨⟨Z743,(R (R Z5289 u109 109) u124 124),Z743,Z743⟩,⟨(R u4 Z1828 4),(R Z5859 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),(R Z7651 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4502 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1124 86),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2080 u120 120),(R Z6590 u111 111),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z2946⟩,⟨⟨Z333,Z4932,Z333,Z333⟩,⟨Z1352,(R Z5694 u120 120),Z1352,Z1352⟩,⟨Z2269,(R Z6982 u28 28),Z2269,Z2269⟩,Z3351⟩,⟨⟨(R u68 Z587 68),(R Z5210 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5791 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7291 u64 64) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3684⟩,⟨⟨Z859,Z5328,Z859,Z859⟩,⟨(R u68 Z1864 68),Z5990,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z7707 u28 28),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4554,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R Z5530 u126 126),Z1163,Z1163⟩,⟨Z2145,(R Z6678 u111 111),Z2145,Z2145⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z379 68),(R Z4971 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1470,Z5719,Z1470,Z1470⟩,⟨(R u46 Z2351 46),(R Z7042 u28 28),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3425⟩,⟨⟨(R u14 Z657 14),(R Z5232 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),(R (R Z5814 u124 124) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7380 u111 111),Z2613,Z2613⟩,Z3735⟩,⟨⟨Z940,(R Z5390 u109 109),Z940,Z940⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R Z7753 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4634 u109 109) u120 120),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1239 57),(R Z5560 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u110 110),(R Z6778 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z456,Z5012,Z456,Z456⟩,⟨(R u14 Z1506 14),(R Z5741 u126 126),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R (R Z7127 u28 28) u64 64),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3540⟩,⟨⟨Z721,Z5267,Z721,Z721⟩,⟨Z1787,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1787,Z1787⟩,⟨Z2672,(R Z7579 u28 28),Z2672,Z2672⟩,Z3789⟩,⟨⟨(R u68 Z1002 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z6238,Z1995,Z1995⟩,⟨(R Z2857 u120 120),Z7806,(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4398,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z5472 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,(R Z6497 u28 28),Z2044,Z2044⟩,(R u121 Z2934 121)⟩,⟨⟨Z303,(R Z4718 u120 120),Z303,Z303⟩,⟨Z1322,(R Z5668 u120 120),Z1322,Z1322⟩,⟨(R Z2237 u111 111),(R Z6883 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩,⟨⟨(R Z544 u91 91),(R Z5044 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1564,(R Z5777 u126 126),Z1564,Z1564⟩,⟨Z2425,(R Z7237 u64 64),Z2425,Z2425⟩,Z3617⟩,⟨⟨(R u80 Z793 80),(R Z5296 u126 126),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u4 Z1836 4),(R (R Z5864 u120 120) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z7677 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4518,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1128 86),(R (R Z5497 u91 91) u126 126),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 Z2089 57),Z6610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z341 4),(R Z4950 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1364 u28 28),(R Z5699 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2275,(R (R Z6989 u28 28) u111 111),Z2275,Z2275⟩,Z3357⟩,⟨⟨Z599,(R (R Z5214 u91 91) u109 109),Z599,Z599⟩,⟨(R u32 Z1608 32),(R Z5795 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7343 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩,⟨⟨Z894,(R Z5336 u120 120),Z894,Z894⟩,⟨(R u53 Z1885 53),(R Z6018 u111 111),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R (R Z7715 u28 28) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4574 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,Z5542,Z1178,Z1178⟩,⟨(R u46 Z2154 46),(R Z6720 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z415 65),(R Z4977 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1476,(R Z5723 u126 126),Z1476,Z1476⟩,⟨(R u46 (R u14 Z2355 14) 46),Z7058,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,Z3443⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5249,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1734,(R (R Z5820 u109 109) u124 124),Z1734,Z1734⟩,⟨Z2639,(R Z7391 u64 64),Z2639,Z2639⟩,Z3741⟩,⟨⟨Z966,(R (R Z5395 u109 109) u126 126),Z966,Z966⟩,⟨Z1966,Z6142,Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R Z7762 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4640 u109 109) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1254 57),(R (R Z5564 u109 109) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2191,(R Z6829 u28 28),Z2191,Z2191⟩,(R Z3180 u64 64)⟩,⟨⟨Z476,(R Z5018 u124 124),Z476,Z476⟩,⟨(R u32 Z1513 32),(R Z5752 u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2405,Z7145,Z2405,Z2405⟩,Z3566⟩,⟨⟨Z725,(R Z5274 u124 124),Z725,Z725⟩,⟨Z1799,(R (R Z5837 u109 109) u126 126),Z1799,Z1799⟩,⟨Z2678,(R Z7596 u64 64),Z2678,Z2678⟩,Z3803⟩,⟨⟨(R u68 Z1010 68),(R (R Z5446 u91 91) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2004,Z6256,Z2004,Z2004⟩,⟨(R Z2881 u64 64),(R (R Z7816 u64 64) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4298 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4322 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5455 u91 91),Z1023,Z1023⟩,⟨(R Z2024 u111 111),Z6274,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2918 57),(R (R Z7831 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4652,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R Z5575 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R Z6837 u28 28),Z2202,Z2202⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z492 u78 78),(R Z5025 u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1553,(R Z5762 u109 109),Z1553,Z1553⟩,⟨Z2412,(R Z7157 u64 64),Z2412,Z2412⟩,Z3577⟩,⟨⟨(R u80 Z732 80),(R Z5281 u120 120),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1814,(R (R Z5848 u120 120) u126 126),Z1814,Z1814⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7635 u28 28),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1114 86),(R (R Z5478 u91 91) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2060,(R (R Z6530 u28 28) u64 64),Z2060,Z2060⟩,(R u121 Z2939 121)⟩,⟨⟨Z322,(R Z4730 u126 126),Z322,Z322⟩,⟨Z1331,(R Z5682 u109 109),Z1331,Z1331⟩,⟨Z2242,Z6910,Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u4 Z561 4),(R (R Z5052 u120 120) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1570,(R (R Z5784 u120 120) u126 126),Z1570,Z1570⟩,⟨(R u46 Z2465 46),(R (R Z7245 u28 28) u111 111),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3637⟩,⟨⟨(R (R u80 Z809 80) u96 96),(R (R Z5308 u120 120) u126 126),(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R u68 Z1853 68),(R (R Z5871 u120 120) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z7692 u28 28),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4530,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R (R Z5507 u91 91) u124 124),Z1146,Z1146⟩,⟨(R u121 Z2117 121),Z6634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z366 68),(R Z4957 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5708,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2291 u124 124),Z7009,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3386⟩,⟨⟨Z625,(R (R Z5220 u91 91) u126 126),Z625,Z625⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z5804 u124 124),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨Z2598,(R (R Z7352 u28 28) u64 64),Z2598,Z2598⟩,Z3721⟩,⟨⟨(R u86 Z903 86),(R Z5365 u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1913 117),(R Z6058 u28 28),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R (R Z7726 u28 28) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4066⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4592 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1191 32),(R Z5549 u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2177,(R Z6745 u111 111),Z2177,Z2177⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z427 65),(R Z5000 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1497,(R (R Z5728 u109 109) u120 120),Z1497,Z1497⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z7118 u28 28),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,Z3489⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z5258,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1755,(R (R Z5825 u109 109) u124 124),Z1755,Z1755⟩,⟨Z2661,(R Z7511 u64 64),Z2661,Z2661⟩,Z3763⟩,⟨⟨(R u4 Z973 4),(R (R Z5413 u120 120) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1974 u110 110),Z6172,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2822 53),(R (R Z7795 u64 64) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4354 u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5462 u91 91) u126 126),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2028 u111 111),(R Z6292 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2927 57),(R Z7842 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4682 u124 124),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1305,(R Z5585 u124 124),Z1305,Z1305⟩,⟨Z2215,(R Z6847 u64 64),Z2215,Z2215⟩,Z3246⟩,⟨⟨Z515,(R Z5030 u109 109),Z515,Z515⟩,⟨(R u32 Z1557 32),(R (R Z5766 u109 109) u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2416,(R Z7172 u64 64),Z2416,Z2416⟩,Z3594⟩,⟨⟨(R u80 Z737 80),(R Z5286 u109 109),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R u4 Z1822 4),(R Z5855 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7641 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4486,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1121 86),(R (R Z5483 u91 91) u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2071,(R Z6560 u111 111),Z2071,Z2071⟩,(R u121 Z2943 121)⟩,⟨⟨Z329,Z4927,Z329,Z329⟩,⟨Z1338,(R Z5686 u109 109),Z1338,Z1338⟩,⟨Z2254,(R Z6931 u64 64),Z2254,Z2254⟩,Z3337⟩,⟨⟨(R u68 Z581 68),(R Z5200 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R Z5788 u126 126),Z1594,Z1594⟩,⟨(R u80 Z2500 80),(R Z7264 u64 64),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R Z5318 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z5966,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R (R Z7702 u28 28) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4546 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1156,(R Z5524 u109 109),Z1156,Z1156⟩,⟨Z2136,(R Z6662 u111 111),Z2136,Z2136⟩,Z2999⟩,⟨⟨(R u68 Z373 68),(R Z4965 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,(R Z5715 u126 126),Z1447,Z1447⟩,⟨(R u46 Z2299 46),(R Z7026 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3415⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5227 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5809 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z7367 u111 111),Z2609,Z2609⟩,Z3729⟩,⟨⟨Z917,(R Z5382 u109 109),Z917,Z917⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7738 u111 111),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4618,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1211 86),(R Z5556 u124 124),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2184 u110 110),(R Z6768 u28 28),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z436,(R Z5008 u120 120),Z436,Z436⟩,⟨(R u32 Z1501 32),(R Z5734 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2365 46),(R Z7123 u28 28),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3500⟩,⟨⟨Z718,Z5263,Z718,Z718⟩,⟨Z1763,(R (R Z5829 u109 109) u124 124),Z1763,Z1763⟩,⟨Z2667,(R Z7566 u64 64),Z2667,Z2667⟩,Z3784⟩,⟨⟨(R u4 Z986 4),(R (R Z5423 u91 91) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,Z6206,Z1982,Z1982⟩,⟨(R u117 Z2846 117),Z7801,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4245 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4366 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R (R Z5469 u91 91) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2036,Z6462,Z2036,Z2036⟩,(R u121 Z2931 121)⟩,⟨⟨Z289,(R Z4694 u120 120),Z289,Z289⟩,⟨Z1317,Z5657,Z1317,Z1317⟩,⟨Z2225,(R Z6871 u111 111),Z2225,Z2225⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z540 u91 91),(R Z5035 u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1561 32),Z5774,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2420,(R Z7185 u111 111),Z2420,Z2420⟩,Z3614⟩,⟨⟨Z745,(R (R Z5290 u109 109) u126 126),Z745,Z745⟩,⟨(R u4 Z1831 4),(R (R Z5860 u124 124) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z7659 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4506 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1125 86),(R (R Z5487 u91 91) u109 109),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2081 u120 120),(R Z6592 u111 111),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z2947 57)⟩,⟨⟨Z334,(R Z4935 u126 126),Z334,Z334⟩,⟨Z1353,(R Z5695 u124 124),Z1353,Z1353⟩,⟨Z2270,(R Z6983 u28 28),Z2270,Z2270⟩,Z3352⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z5211 u91 91),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5792 u109 109) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3686⟩,⟨⟨Z864,Z5330,Z864,Z864⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R (R Z7711 u28 28) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4558 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1167,(R Z5534 u109 109),Z1167,Z1167⟩,⟨(R u46 Z2147 46),(R Z6686 u64 64),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3003 57)⟩,⟨⟨Z387,Z4973,Z387,Z387⟩,⟨Z1471,Z5720,Z1471,Z1471⟩,⟨(R u46 (R u14 Z2352 14) 46),Z7043,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,Z3427⟩,⟨⟨(R u14 Z658 14),(R Z5233 u126 126),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1706,(R Z5816 u126 126),Z1706,Z1706⟩,⟨Z2623,(R Z7385 u111 111),Z2623,Z2623⟩,Z3737⟩,⟨⟨Z950,(R Z5392 u109 109),Z950,Z950⟩,⟨Z1957,(R Z6098 u64 64),Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R Z7756 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4635 u109 109) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5561 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u110 110),Z6800,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u14 Z459 14),(R Z5013 u109 109),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1507,(R Z5745 u126 126),Z1507,Z1507⟩,⟨Z2402,(R Z7134 u111 111),Z2402,Z2402⟩,Z3550⟩,⟨⟨Z722,Z5268,Z722,Z722⟩,⟨Z1789,(R (R Z5834 u109 109) u120 120),Z1789,Z1789⟩,⟨Z2673,(R Z7582 u28 28),Z2673,Z2673⟩,Z3791⟩,⟨⟨(R u68 Z1004 68),(R (R Z5429 u91 91) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1998,Z6246,Z1998,Z1998⟩,⟨Z2871,(R Z7807 u64 64),Z2871,Z2871⟩,(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4406 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z5473 u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2052,(R Z6502 u28 28),Z2052,Z2052⟩,(R u121 Z2935 121)⟩,⟨⟨Z306,(R (R Z4721 u124 124) u126 126),Z306,Z306⟩,⟨Z1325,(R Z5670 u126 126),Z1325,Z1325⟩,⟨(R Z2238 u111 111),(R Z6890 u28 28),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨⟨(R Z545 u91 91),(R Z5045 u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1566,(R Z5779 u120 120),Z1566,Z1566⟩,⟨Z2454,(R Z7238 u28 28),Z2454,Z2454⟩,Z3619⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),Z5297,(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R u4 Z1837 4),(R Z5865 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R Z7681 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4520,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z5500 u91 91) u124 124),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6618 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z347 4),Z4951,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1365 u28 28),(R Z5700 u126 126),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,(R (R Z6991 u28 28) u64 64),Z2279,Z2279⟩,Z3359⟩,⟨⟨(R u14 Z602 14),(R Z5215 u91 91),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5798 u120 120),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2560,(R Z7344 u28 28),Z2560,Z2560⟩,Z3692⟩,⟨⟨(R u86 Z895 86),(R Z5338 u126 126),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1900 117),(R Z6026 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),(R Z7718 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4578 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,(R Z5543 u109 109),Z1179,Z1179⟩,⟨Z2164,Z6725,Z2164,Z2164⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z418 65),Z4978,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1479,Z5724,Z1479,Z1479⟩,⟨(R u46 Z2356 46),(R Z7065 u111 111),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3460⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z5250 u109 109),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1743,(R (R Z5821 u109 109) u126 126),Z1743,Z1743⟩,⟨Z2645,(R Z7395 u111 111),Z2645,Z2645⟩,Z3753⟩,⟨⟨(R Z967 u91 91),(R Z5396 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,Z6146,Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R Z7766 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4642 u109 109) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R Z5565 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2193,(R Z6830 u28 28),Z2193,Z2193⟩,Z3211⟩,⟨⟨Z482,(R Z5019 u126 126),Z482,Z482⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5753 u109 109),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2406,Z7146,Z2406,Z2406⟩,Z3570⟩,⟨⟨(R Z728 u16 16),(R Z5275 u126 126),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1802,Z5838,Z1802,Z1802⟩,⟨Z2683,(R Z7604 u64 64),Z2683,Z2683⟩,Z3806⟩,⟨⟨(R u68 Z1012 68),(R Z5449 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2007,Z6260,Z2007,Z2007⟩,⟨(R Z2883 u64 64),(R Z7817 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4302 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4330 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R (R Z5456 u91 91) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2025 u111 111),(R Z6282 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2920 57),(R Z7832 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,Z4654,Z225,Z225⟩,⟨(R Z1282 u91 91),(R Z5579 u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2207,(R (R Z6838 u28 28) u64 64),Z2207,Z2207⟩,Z3237⟩,⟨⟨Z493,(R Z5027 u126 126),Z493,Z493⟩,⟨(R u32 Z1554 32),(R Z5763 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2413,(R Z7162 u64 64),Z2413,Z2413⟩,Z3589⟩,⟨⟨(R u80 Z733 80),(R Z5282 u124 124),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1815,(R (R Z5850 u124 124) u126 126),Z1815,Z1815⟩,⟨(R Z2715 u120 120),(R Z7637 u28 28),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4474,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1116 86),(R (R Z5479 u91 91) u126 126),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2061,(R (R Z6531 u28 28) u64 64),Z2061,Z2061⟩,(R u121 Z2940 121)⟩,⟨⟨Z323,(R Z4732 u126 126),Z323,Z323⟩,⟨Z1335,(R (R Z5683 u109 109) u120 120),Z1335,Z1335⟩,⟨Z2243,(R Z6916 u64 64),Z2243,Z2243⟩,Z3319⟩,⟨⟨(R u68 Z574 68),(R (R Z5054 u124 124) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1571,(R Z5785 u120 120),Z1571,Z1571⟩,⟨Z2497,(R (R Z7247 u28 28) u64 64),Z2497,Z2497⟩,Z3642⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R Z5310 u124 124) u126 126),(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨(R u68 Z1854 68),(R (R Z5872 u124 124) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R (R Z7694 u28 28) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4532,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1151,(R (R Z5508 u91 91) u126 126),Z1151,Z1151⟩,⟨(R u121 Z2119 121),(R Z6642 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4958 u91 91) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5709 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2292 u124 124),Z7010,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3390⟩,⟨⟨Z637,(R Z5221 u91 91),Z637,Z637⟩,⟨Z1659,(R Z5805 u126 126),Z1659,Z1659⟩,⟨Z2601,Z7353,Z2601,Z2601⟩,Z3722⟩,⟨⟨Z905,(R Z5371 u126 126),Z905,Z905⟩,⟨(R Z1919 u109 109),Z6068,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),(R (R Z7730 u28 28) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4082⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4598,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),Z5550,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2178,(R Z6747 u64 64),Z2178,Z2178⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z428 65),Z5002,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,(R (R Z5729 u109 109) u124 124),Z1498,Z1498⟩,⟨(R u46 Z2362 46),(R Z7119 u28 28),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3491⟩,⟨⟨Z705,Z5259,Z705,Z705⟩,⟨Z1760,(R (R Z5826 u109 109) u126 126),Z1760,Z1760⟩,⟨Z2663,(R (R Z7521 u28 28) u64 64),Z2663,Z2663⟩,Z3776⟩,⟨⟨(R u4 Z976 4),(R (R Z5415 u124 124) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1975 u110 110),Z6196,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7796 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4358 u91 91) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5465 u91 91) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2029 u111 111),Z6370,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2928 57),(R (R Z7847 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4686 u126 126),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R Z1310 u28 28),(R Z5586 u126 126),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2219,(R Z6855 u64 64),Z2219,Z2219⟩,(R Z3258 u111 111)⟩,⟨⟨Z523,(R (R Z5032 u109 109) u120 120),Z523,Z523⟩,⟨(R u32 Z1558 32),(R Z5767 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2417,(R Z7177 u28 28),Z2417,Z2417⟩,Z3595⟩,⟨⟨(R u80 Z739 80),(R Z5287 u109 109),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R u4 Z1825 4),Z5856,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R (R Z7642 u28 28) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4490,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1122 86),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2077 u120 120),(R Z6568 u64 64),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2944 121)⟩,⟨⟨Z330,Z4928,Z330,Z330⟩,⟨Z1339,(R Z5691 u126 126),Z1339,Z1339⟩,⟨Z2264,(R Z6970 u64 64),Z2264,Z2264⟩,Z3339⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z5206 u126 126),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1595,(R Z5789 u109 109),Z1595,Z1595⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7282 u64 64),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R (R Z5319 u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R Z5985 u28 28),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),(R (R Z7704 u28 28) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4548 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,(R Z5528 u120 120),Z1160,Z1160⟩,⟨(R u46 Z2137 46),Z6666,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z4967,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1464,(R Z5717 u109 109),Z1464,Z1464⟩,⟨Z2321,(R (R Z7035 u64 64) u111 111),Z2321,Z2321⟩,Z3422⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5229,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5811 u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R Z7369 u64 64),Z2610,Z2610⟩,Z3732⟩,⟨⟨Z935,Z5385,Z935,Z935⟩,⟨(R u46 Z1939 46),Z6082,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7740 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4622 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5557 u126 126),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2185 u110 110),Z6769,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z440,(R Z5010 u126 126),Z440,Z440⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5736 u126 126),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R Z7125 u28 28) u111 111),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3505⟩,⟨⟨Z719,(R Z5265 u124 124),Z719,Z719⟩,⟨Z1765,(R (R Z5830 u109 109) u126 126),Z1765,Z1765⟩,⟨Z2668,(R Z7567 u28 28),Z2668,Z2668⟩,Z3786⟩,⟨⟨(R u4 Z989 4),(R Z5424 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z6214,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z7803,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4382,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R (R Z5470 u91 91) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2038,(R Z6482 u111 111),Z2038,Z2038⟩,(R u121 Z2932 121)⟩,⟨⟨Z301,(R Z4702 u126 126),Z301,Z301⟩,⟨Z1319,(R Z5661 u126 126),Z1319,Z1319⟩,⟨Z2230,(R Z6873 u64 64),Z2230,Z2230⟩,(R Z3263 u111 111)⟩,⟨⟨Z541,(R Z5040 u126 126),Z541,Z541⟩,⟨(R u32 Z1562 32),(R Z5775 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2421,(R Z7187 u64 64),Z2421,Z2421⟩,Z3615⟩,⟨⟨(R Z757 u111 111),(R Z5291 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1833 4),(R Z5861 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z7666 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4510,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1126 86),(R (R Z5490 u91 91) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2082 u120 120),Z6602,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z335 4),(R Z4937 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,(R Z5696 u126 126),Z1358,Z1358⟩,⟨Z2272,(R Z6985 u28 28),Z2272,Z2272⟩,Z3353⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z5212 u91 91),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5793 u109 109) u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7340 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩,⟨⟨(R Z885 u22 22),(R Z5332 u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1874 53),Z6002,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R Z7712 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4566,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,(R Z5539 u124 124),Z1176,Z1176⟩,⟨(R u46 Z2149 46),(R (R Z6706 u64 64) u111 111),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z389 1),(R Z4975 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1472,(R Z5721 u120 120),Z1472,Z1472⟩,⟨(R u46 Z2353 46),Z7048,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3428⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5234,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1712,(R Z5818 u109 109),Z1712,Z1712⟩,⟨Z2634,(R Z7387 u64 64),Z2634,Z2634⟩,Z3738⟩,⟨⟨Z956,(R (R Z5393 u109 109) u120 120),Z956,Z956⟩,⟨Z1962,Z6106,Z1962,Z1962⟩,⟨(R u53 Z2809 53),Z7757,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4637 u109 109) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R (R Z5562 u109 109) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z6818 u28 28),Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z464,Z5014,Z464,Z464⟩,⟨(R u14 Z1510 14),(R (R Z5748 u120 120) u126 126),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2403,(R Z7136 u64 64),Z2403,Z2403⟩,Z3563⟩,⟨⟨Z723,(R Z5269 u109 109),Z723,Z723⟩,⟨Z1790,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1790,Z1790⟩,⟨Z2675,(R Z7586 u28 28),Z2675,Z2675⟩,Z3792⟩,⟨⟨(R u68 Z1006 68),(R Z5430 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2002,(R Z6250 u28 28),Z2002,Z2002⟩,⟨Z2878,Z7810,Z2878,Z2878⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4408 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1108 86),(R Z5474 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2053,(R (R Z6521 u28 28) u111 111),Z2053,Z2053⟩,(R u121 Z2936 121)⟩,⟨⟨Z316,(R (R Z4722 u124 124) u126 126),Z316,Z316⟩,⟨Z1326,(R Z5672 u109 109),Z1326,Z1326⟩,⟨Z2239,Z6904,Z2239,Z2239⟩,(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨⟨Z546,Z5046,Z546,Z546⟩,⟨Z1567,(R Z5780 u124 124),Z1567,Z1567⟩,⟨(R u46 Z2455 46),(R Z7239 u28 28),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3620⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z5298,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u4 Z1838 4),(R (R Z5866 u124 124) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2734 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4522 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R (R Z5501 u91 91) u126 126),Z1134,Z1134⟩,⟨(R u57 Z2100 57),Z6622,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z353 4),(R Z4952 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1367,(R (R Z5703 u120 120) u126 126),Z1367,Z1367⟩,⟨Z2281,Z6999,Z2281,Z2281⟩,Z3373⟩,⟨⟨(R u14 Z603 14),(R Z5216 u91 91),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z5800 u126 126),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨Z2576,(R Z7347 u28 28),Z2576,Z2576⟩,Z3696⟩,⟨⟨(R u86 Z897 86),(R Z5355 u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1903 117),(R Z6028 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R (R Z7720 u28 28) u111 111),Z2753,Z2753⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4582 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z5545,Z1180,Z1180⟩,⟨Z2166,(R Z6737 u28 28),Z2166,Z2166⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z421 65),(R Z4994 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1481,(R Z5725 u109 109),Z1481,Z1481⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z7067 u64 64),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,Z3462⟩,⟨⟨(R u14 Z669 14),(R Z5254 u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1744,(R Z5822 u109 109),Z1744,Z1744⟩,⟨Z2647,(R (R Z7396 u64 64) u111 111),Z2647,Z2647⟩,Z3754⟩,⟨⟨(R Z968 u91 91),(R Z5401 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1971 u110 110),Z6150,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2819 53),(R (R Z7767 u64 64) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4644 u109 109) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),Z5566,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z6831 u28 28),Z2194,Z2194⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z487 u78 78),Z5020,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u14 Z1519 14),Z5754,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2407,Z7147,Z2407,Z2407⟩,Z3572⟩,⟨⟨(R Z729 u16 16),Z5276,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1805,(R Z5839 u120 120),Z1805,Z1805⟩,⟨Z2684,(R Z7615 u111 111),Z2684,Z2684⟩,Z3823⟩,⟨⟨(R u68 Z1013 68),(R (R Z5450 u91 91) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2009,Z6262,Z2009,Z2009⟩,⟨(R u57 Z2914 57),Z7821,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4306 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25304 ok25304)
