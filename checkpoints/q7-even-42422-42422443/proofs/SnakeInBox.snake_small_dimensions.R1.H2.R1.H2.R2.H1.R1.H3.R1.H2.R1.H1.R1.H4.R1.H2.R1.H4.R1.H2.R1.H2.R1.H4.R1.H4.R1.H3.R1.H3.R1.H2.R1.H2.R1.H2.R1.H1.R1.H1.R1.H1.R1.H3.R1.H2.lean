import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33394 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227993) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 837768491972378676) (lf 3825541157) (lf 3825541157)) (node (lf 981896882577490058) (lf 1022435872601735188) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958115) (lf 855774099086278676) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 3473791) (lf 1646745) (lf 1646745)) (node (lf 12282405043) (lf 963872580610719802) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 1022424878693253158) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 122055857766422) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 13690830853) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 15301640270) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245001371) (lf 1044959921408114758) (lf 122610245001371) (lf 122610245001371)) (node (lf 210015244730478) (lf 972865486616985632) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10805747853) (lf 1135032459483644004) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 9372026978707803340900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 999881590177972238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 846777891189915704) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 385067) (lf 1144013269855010868) (lf 385067) (lf 385067)) (node (lf 114912724082829) (lf 124809469149206) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 882809990501924884) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 139646903238702) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 139650460008506) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788998) (lf 1022431476434206768) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1728691) (lf 999900282681229338) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 1089614) (lf 100615582834835) (lf 100615582834835)) (node (lf 105016045559979) (lf 14630469716) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718556749) (lf 6493893502061884063756) (lf 68725718556749) (lf 68725718556749)) (node (lf 16913400032) (lf 999902482375606308) (lf 16913400032) (lf 16913400032))) (node (node (lf 157232310435854) (lf 16912539772) (lf 157232310435854) (lf 157232310435854)) (node (lf 1026932878649892996) (lf 1022407284762116108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 6493992582353198022670) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 999917876880801848) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3342697) (lf 1613957) (lf 1613957)) (node (lf 11068532859376584917004) (lf 139650057355316) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 53331750412365) (lf 1044959918455324698) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 7674566193072293806102) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 1144013270459334708) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 8265123241897275113548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1044959920468590648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 999890387479085088) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 139647037456468) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860085) (lf 123159664394326) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 7674593209172499939340) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 999907980068044838) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1080976068271767598) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1022401787338113038) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 855787292823355406) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342661) (lf 122058407903292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335897) (lf 3539315) (lf 335897) (lf 335897)) (node (lf 925745) (lf 138550679928886) (lf 925745) (lf 925745)) (node (lf 123709085556881) (lf 1022408385884373028) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 999902481436082198) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 1080966174210916410) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 139651667968076) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 124807724646468) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 999902482107170848) (lf 2056411) (lf 2056411))) (node (node (lf 6107127827) (lf 1035951068658057312) (lf 6107127827) (lf 6107127827)) (node (lf 17047216310) (lf 131956025983066) (lf 17047216310) (lf 17047216310)) (node (lf 1013431976446263456) (lf 999906878811570188) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326231) (lf 882809992380973104) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 14630469678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 124804099964942) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 999913476015652878) (lf 909421) (lf 909421)) (node (lf 3178833) (lf 122058944774212) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 9371783757939645825076) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 1022405086409916438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 855780696156143636) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 98965106622510) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 1144016568389894202) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 124805710577702) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 7305631313796454940698) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 1135019265209892940) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717040857256) (lf 1135033558256894030) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126021967331803290) (lf 124809469624400) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114718431) (lf 1044957170078908448) (lf 17114718431) (lf 17114718431))) (node (node (lf 846764701211852940) (lf 15436128358) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042086981) (lf 139653412798566) (lf 55531042086981) (lf 55531042086981)) (node (lf 134705812644005) (lf 7674539167076483022862) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 936853188446388280) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 9371927873127721943092) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697860) (lf 1022407285701640218) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980517101) (lf 999907978860085268) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758472331) (lf 98965106835508) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447589) (lf 1135019264605536332) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 124806381666352) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 104463940157466) (lf 8389566549) (lf 8389566549))) (node (node (lf 819738705199775878) (lf 139647037456462) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 1135030259721961556) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 999880490532110348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293443) (lf 6789194543922755797030) (lf 3293443) (lf 3293443))) (node (node (lf 794657) (lf 98961281417262) (lf 794657) (lf 794657)) (node (lf 47834057990211) (lf 846753702403866636) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143297191) (lf 7674593210272011567118) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 936853188714823740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3506539) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 963870381587415094) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 1022418281220735008) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 999890386807996438) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695318) (lf 123158993305676) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002144061472918) (lf 1022424880169648188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7674638256163890004000) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 14362001413) (lf 10268893333) (lf 10268893333)) (node (lf 1024061) (lf 9298194958719975735382) (lf 1024061) (lf 1024061)) (node (lf 1585320401323032608) (lf 7674638245168773726220) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260685) (lf 855785096081768496) (lf 3260685) (lf 3260685))) (node (node (lf 99517145063587) (lf 125351037091886) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028807) (lf 792711606386950158) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 972881982646845454) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260743) (lf 108864402587718) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 131953274978448) (lf 8043699252721969889338) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080987069898653896) (lf 1022420480512458788) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057660081) (lf 122058542596118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 688206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 127558584090728) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050675347548) (lf 104464342810656) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698111123) (lf 15033491552) (lf 14698111123) (lf 14698111123)) (node (lf 3825606689) (lf 139652607492186) (lf 3825606689) (lf 3825606689)) (node (lf 811075) (lf 5903624714399380570126) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 104465416552496) (lf 3178789) (lf 3178789))) (node (node (lf 127005875314855) (lf 15033172014) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638143177) (lf 1022399588717477908) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 1044913185855602702) (lf 909411) (lf 909411)) (node (lf 3342673) (lf 122059078991942) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 981883680853704756) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 846759199962005526) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 7231952420594004721684) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 9060384814) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 119859250413626) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 1022420481317765168) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 6936768489915630878746) (lf 2007219) (lf 2007219))) (node (node (lf 12147925139) (lf 119855827861582) (lf 12147925139) (lf 12147925139)) (node (lf 101716906541208) (lf 17046683726) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555817037) (lf 138003205554264) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114833137) (lf 855780697229885476) (lf 17114833137) (lf 17114833137))) (node (node (lf 103364428988556) (lf 1144040758250029158) (lf 103364428988556) (lf 103364428988556)) (node (lf 97926681115943860034904068) (lf 139654889193596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 6493974567954688507918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 1044939579503476792) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266058326154) (lf 8486529193584326639668) (lf 102266058326154) (lf 102266058326154)) (node (lf 1062962225558880396) (lf 846761398985261082) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 6493947550754970746902) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154255887) (lf 1035926879402246196) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 1026932871938080844) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 846777891659677752) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 972862188082102298) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870385950048390) (lf 125353386082388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 1135033558256894036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144037465621479638) (lf 6493974566855176880140) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3514795) (lf 6936804525309719674918) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 12080021550) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1022425976460066828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 855780695753490446) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506497) (lf 7969876248729490063420) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 11142328842871013425166) (lf 12214501430) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 101553310987325458780586000) (lf 1022424878290599968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 7674638250666331865110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436088337) (lf 1144014369970962486) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 125358016593996) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 972880880249536572) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 6936804522011184791584) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780629) (lf 1035947770123173978) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 9372081014206750490710) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179297) (lf 855785093665849356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227925) (lf 855787295105056816) (lf 3227925) (lf 3227925))) (node (node (lf 1026913085091496068) (lf 117653516222510) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 1022420479036063758) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 7674728318260832927758) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391821) (lf 114361960726608) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187973) (lf 3441021) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 9298077849736501100602) (lf 1466419) (lf 1466419)) (node (lf 1080987069898621072) (lf 1022435873675477028) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16174948529) (lf 999906879482658838) (lf 16174948529) (lf 16174948529))) (node (node (lf 3422773267) (lf 112159246417996) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 14362001486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 124807723843652) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 7969876233336327274528) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120409073868947) (lf 1080989263820882020) (lf 120409073868947) (lf 120409073868947)) (node (lf 175925618933792) (lf 9298194964217533874272) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859779) (lf 999880490666328078) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 999907980739133488) (lf 3309861) (lf 3309861))) (node (node (lf 8486322021408760414342) (lf 16107044910) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 1022408384810631188) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 999881590580625428) (lf 811051) (lf 811051)) (node (lf 3473749) (lf 999917878491414608) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 1144013269854961716) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 1022425977131155478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 925805) (lf 7231970434992514236436) (lf 925805) (lf 925805))) (node (node (lf 11476787339) (lf 1089582) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 126456320278586) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 124807321878576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 999895884634652698) (lf 2056419) (lf 2056419))) (node (node (lf 5838675991) (lf 126452897726542) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281242) (lf 1135024762163740756) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718605901) (lf 127558583386204) (lf 68725718605901) (lf 68725718605901)) (node (lf 139654890127584) (lf 855785095276462116) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 2214780943) (lf 1135039056553410672) (lf 2214780943) (lf 2214780943)) (node (lf 918844288368394372) (lf 1022398488668962828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 7674566188674247294990) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 999907981276004408) (lf 3277113) (lf 3277113)))) (node (node (node (lf 565253) (lf 3211625) (lf 565253) (lf 565253)) (node (lf 4094042125) (lf 9371981916323250487348) (lf 4094042125) (lf 4094042125)) (node (lf 12322920481182758551566) (lf 1022431474957811738) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211023) (lf 693636812161368086) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174434898054) (lf 12080685108) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424759972) (lf 1144026463994544204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 1022431476971077688) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554908639412) (lf 855774099891585056) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3825410071) (lf 1089620) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 17046683732) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 999887087601975308) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 8560118003799113007142) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 100060793061422) (lf 12013838499) (lf 12013838499)) (node (lf 963880284776317062) (lf 124809469067276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243941) (lf 6936804512115580141582) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 936852082760745020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204805) (lf 3539313) (lf 204805) (lf 204805)) (node (lf 7583703087) (lf 8486529194683838267446) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461164236816) (lf 124805307924512) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 855785094336938006) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 102263641767994) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669479) (lf 9298194953222417596492) (lf 135802102669479) (lf 135802102669479)) (node (lf 103971162662587912732344344) (lf 122058407960636) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 855787294031314976) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 14630838362) (lf 14563942553) (lf 14563942553)) (node (lf 12819316918) (lf 125358956118106) (lf 12819316918) (lf 12819316918)) (node (lf 15101272273) (lf 999900281741705228) (lf 15101272273) (lf 15101272273)) (node (lf 3162391) (lf 7969840213335401267248) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 139646433132590) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 936826794463068174) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 891790797719519246) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408207) (lf 127556100358236) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253521) (lf 3359103) (lf 1253521) (lf 1253521)) (node (lf 3557187603) (lf 1026922976333381690) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 1022418281623388198) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7969930271034297679894) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 1026932871938015239) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 1135026961187029070) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191309338) (lf 1022435875957178438) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089087) (lf 999907979665391648) (lf 2089087) (lf 2089087))) (node (node (lf 12684894363) (lf 15301910628) (lf 12684894363) (lf 12684894363)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 7305586271203111387150) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 972874282710007856) (lf 3326247) (lf 3326247))) (node (node (lf 3288670247) (lf 17046683694) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 1022420479438716948) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 7674566191972782178324) (lf 1941731) (lf 1941731)) (node (lf 3490135) (lf 122060286951512) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 837768492375031860) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 124804502618132) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 738671708923527188) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 3506559) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 1080966172667183162) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 1022425978204897318) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 1044957169407819798) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 13691297868) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974313) (lf 1135032458745249870) (lf 101717107974313) (lf 101717107974313)) (node (lf 120410684874907) (lf 1022435876628267088) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884832141422) (lf 999917875270189088) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894357) (lf 1144039658604183652) (lf 12684894357) (lf 12684894357)) (node (lf 1613893) (lf 138553766936676) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 6493947546356924235790) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 999902483717783608) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 483371) (lf 117659824472116) (lf 483371) (lf 483371)) (node (lf 130306155323589) (lf 138003608682518) (lf 130306155323589) (lf 130306155323589)) (node (lf 1024109) (lf 972881983049498644) (lf 1024109) (lf 1024109))) (node (node (lf 1155085) (lf 139647037456430) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 1035940071326990412) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419557713788950) (lf 936845487771353136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9224480056518695862450) (lf 846761398515499034) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 1105998) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559963) (lf 1135026961187029076) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861196) (lf 7674485122781442850828) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3162371) (lf 104464611246116) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1022408384273760268) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 7674584203072756809742) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473723) (lf 122058139467832) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (node (lf 11068532865974057385996) (lf 9372080995515052818484) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 62127843434573) (lf 1022407286104293408) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 720658409925640214) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 918834388602028086) (lf 2214731791) (lf 2214731791)) (node (lf 1499191) (lf 8412697194487219961932) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 104466221916220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 6936768493214165762080) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 981902375571374166) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 9371954913417183887446) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401323098192) (lf 6936768482219049484300) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178765) (lf 7969930279830390702118) (lf 3178765) (lf 3178765))) (node (node (lf 6778298403) (lf 13690830894) (lf 6778298403) (lf 6778298403)) (node (lf 4899528773) (lf 1022405085873045518) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 846754801445732366) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162439) (lf 972885284402954308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598041) (lf 3252619) (lf 598041) (lf 598041)) (node (lf 7583703081) (lf 139650191573046) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579089) (lf 1022413883442593828) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 936853186164686870) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879587985) (lf 12482723845) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322663) (lf 117653516222542) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 124808529952848) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056379) (lf 891817190561988640) (lf 2056379) (lf 2056379))) (node (node (lf 6107127819) (lf 15033171973) (lf 6107127819) (lf 6107127819)) (node (lf 4094107697) (lf 9298239996915272777818) (lf 4094107697) (lf 4094107697)) (node (lf 1859683) (lf 999907978323214348) (lf 1859683) (lf 1859683)) (node (lf 3408159) (lf 891817191635730480) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120685952419553286) (lf 1135026961187029038) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 137998239498254) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 972855591012335630) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 936857580318883910) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 8043699249423435006004) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 1022407285433204758) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056363) (lf 7674638249566820237332) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 112159246352430) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 117660227125306) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1044959919260631078) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 7674566195271317061658) (lf 2023669) (lf 2023669))) (node (node (lf 10182981044251920580612) (lf 1135019265344110668) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717040857240) (lf 16107044942) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126020317460381850) (lf 1044959922079203408) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114718399) (lf 6789149506826970382372) (lf 17114718399) (lf 17114718399))) (node (node (lf 87971266199692) (lf 15435874311) (lf 87971266199692) (lf 87971266199692)) (node (lf 97926090784102505085681668) (lf 9372081023002843512934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 693632414114856974) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506479) (lf 972881985465417784) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 3154468875) (lf 123157382692916) (lf 3154468875) (lf 3154468875)) (node (lf 936861435992506508) (lf 792718203456716826) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177933) (lf 999913476418306068) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 98965106884660) (lf 13758505101) (lf 13758505101)) (node (lf 103916265447573) (lf 963882476215369804) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 122057602654256) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 122058542628890) (lf 8389566517) (lf 8389566517))) (node (node (lf 963853893275631750) (lf 117656804573268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816351084699) (lf 15301640276) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612375) (lf 6493929530858903093260) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 6936768496512700645414) (lf 3416479) (lf 3416479))) (node (node (lf 15100813465) (lf 98961684070446) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 1022420478901846028) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 747675609643401230) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 972881985733853244) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3539307) (lf 581639) (lf 581639)) (node (lf 11142049619144025096206) (lf 12214452278) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 53331750412305) (lf 846764697520144416) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114734831) (lf 6936768487716607623190) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 1080963975053443126) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968597014) (lf 9298167931624653324364) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9076798001593970114710) (lf 891816086956720188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7969786161343779700768) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 14362402902) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 131955757547606) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401054597152) (lf 792710506405560332) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326221) (lf 828759094633889840) (lf 3326221) (lf 3326221))) (node (node (lf 125905424130211) (lf 126450682937390) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436416069) (lf 1022413881966198798) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 104463134851086) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293511) (lf 122059079794758) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1253511) (lf 3375485) (lf 1253511) (lf 1253511)) (node (lf 16107577488) (lf 8265060181606887161914) (lf 16107577488) (lf 16107577488)) (node (lf 1008921229187940496) (lf 1022424878559035428) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175145169) (lf 1044939577221775382) (lf 16175145169) (lf 16175145169))) (node (node (lf 1543675923) (lf 1135009369739460666) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 138546787287118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 1022425980218163268) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 122058542678048) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550627467) (lf 1135030260460388448) (lf 12550627467) (lf 12550627467)) (node (lf 175925887434800) (lf 125359358771296) (lf 175925887434800) (lf 175925887434800)) (node (lf 811043) (lf 855765302590472206) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 122058542809136) (lf 3195173) (lf 3195173))) (node (node (lf 127005875298467) (lf 15301640238) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1022401787740766228) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1044957168870948878) (lf 909387) (lf 909387)) (node (lf 3375445) (lf 1044943972181180486) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1035926877187457076) (lf 11879653541) (lf 11879653541)) (node (lf 59929625468997) (lf 1022420479572934678) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194661) (lf 7969822183543728963604) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 119855827861550) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 8855446063959214129210) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 846773495223779376) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 855780696558796826) (lf 2023651) (lf 2023651))) (node (node (lf 12147957909) (lf 123154228576334) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 981902372551442516) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 124809469689944) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114833121) (lf 7674638258362913259556) (lf 17114833121) (lf 17114833121))) (node (node (lf 103364831641740) (lf 16107217008) (lf 103364831641740) (lf 103364831641740)) (node (lf 112713432342723) (lf 124805308178464) (lf 112713432342723) (lf 112713432342723)) (node (lf 8707908163813707907236) (lf 6936696425724523053070) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 7674728341350577111096) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3457383) (lf 106501) (lf 106501)) (node (lf 2885984269) (lf 125356405981236) (lf 2885984269) (lf 2885984269)) (node (lf 1062963875027648652) (lf 1022420479841370138) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1957999) (lf 855768601662275606) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 1080962875541815348) (lf 5301739535) (lf 5301739535)) (node (lf 103915996881045) (lf 1035940071327039564) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 1022420481854636088) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 999917874867535898) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 126452897726548) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 16107044948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139653010940122) (lf 855771899526119436) (lf 139653010940122) (lf 139653010940122)) (node (lf 3547567) (lf 855785095410679846) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 1135006070465789998) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1022431474018287628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 7674638246268285353998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522881) (lf 882808887232200764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 11142328842320922066958) (lf 117659958689846) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 101553901283135817486237712) (lf 1022425977802244128) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 792716003963699222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 918836587491065914) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 9371972922318135263308) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 1022435875286089788) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 855785095008026656) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1080983766396960858) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 8486511200076538052698) (lf 16980091061) (lf 16980091061)) (node (lf 15101321425) (lf 7231952416195958210572) (lf 15101321425) (lf 15101321425)) (node (lf 3277077) (lf 7231970450385677025328) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 131948912214062) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 124807321600014) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 882783598464761870) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457357) (lf 118760007237720) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253509) (lf 3473789) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 102260219166778) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609772716176) (lf 124805576359972) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 7969885235038023893014) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10134659219) (lf 963882479503720524) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1135024762163740750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 124809469526084) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980549821) (lf 882793494069411872) (lf 16980549821) (lf 16980549821))) (node (node (lf 981886983751221386) (lf 1080989262411497479) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 131956428636256) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 5903633721598635327502) (lf 1859747) (lf 1859747)) (node (lf 3162407) (lf 7969930285327948841008) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 1135039055815114798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107521091) (lf 1022413882368851988) (lf 6107521091) (lf 6107521091)) (node (lf 614443) (lf 6493974571253223391252) (lf 614443) (lf 614443)) (node (lf 3490133) (lf 122059750080592) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 1026919677798547508) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 1022431474689376278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 7969840197942238478356) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 1105966) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 131953878499386) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726246480931749908) (lf 1022424879364341808) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 6936804518712649908250) (lf 2056403) (lf 2056403))) (node (node (lf 5838659603) (lf 131950321729614) (lf 5838659603) (lf 5838659603)) (node (lf 11585104750433446215706) (lf 1144031961552699476) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555767885) (lf 138004279394396) (lf 53332555767885) (lf 53332555767885)) (node (lf 17047716080) (lf 828752497564123172) (lf 17047716080) (lf 17047716080))) (node (node (lf 1812127759) (lf 16912449541) (lf 1812127759) (lf 1812127759)) (node (lf 8412634141899923931268) (lf 1022399588180606988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 7969714093854136991758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 936849883737489464) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1155205) (lf 3228009) (lf 1155205) (lf 1155205)) (node (lf 4093943821) (lf 131953475846196) (lf 4093943821) (lf 4093943821)) (node (lf 12322920481182758518798) (lf 1022435873004388378) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584210991) (lf 999883789738131478) (lf 7584210991) (lf 7584210991))) (node (node (lf 9664848006) (lf 12080021511) (lf 9664848006) (lf 9664848006)) (node (lf 9002857885867424759956) (lf 8486466156383682871372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1022435875017654328) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 738678305993293856) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 1106004) (lf 5972893719) (lf 5972893719)) (node (lf 499771) (lf 1144052852273938516) (lf 499771) (lf 499771)) (node (lf 53332555800657) (lf 855774098549407756) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 8560136018197622521894) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 12214255662) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1044959917515800588) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498665) (lf 855785093800067086) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227973) (lf 999913479102660668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 3288719401) (lf 125356540198966) (lf 3288719401) (lf 3288719401)) (node (lf 123709085556937) (lf 137999447457824) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312604388730732592) (lf 999900282412793878) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940559) (lf 963872583899070522) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 131955086458956) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691760790363645214744) (lf 124809469460540) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007675) (lf 7674692299359418548256) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 1135026961925505114) (lf 14564139161) (lf 14564139161)) (node (lf 139650796044470) (lf 9371972930014716657754) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709622460577) (lf 855787292689137676) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 846773493143404592) (lf 3211543) (lf 3211543))) (node (node (lf 56628540203047) (lf 14362001454) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 1022431474152505358) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 999907978457432078) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457359) (lf 999907982081310788) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384593) (lf 3383707) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 1080966172667134010) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 846767996055027750) (lf 5704933443) (lf 5704933443)) (node (lf 958515) (lf 936831192039817238) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 1035940073541779532) (lf 10403111059) (lf 10403111059)) (node (lf 3825655833) (lf 1144034160575987790) (lf 3825655833) (lf 3825655833)) (node (lf 104576584816600607743361050) (lf 108858295681094) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1720444884832141422) (lf 7969930276531855818784) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403094669) (lf 15301640199) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 9298194966416557129828) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 7674521152677973508110) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 999917876343930928) (lf 3375405) (lf 3375405))) (node (node (lf 3825541159) (lf 1144052852273938478) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 1022424877485293588) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 720657310414012436) (lf 2056429) (lf 2056429)) (node (lf 3539287) (lf 1044953867785830488) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 548871) (lf 3293529) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 102266661453876) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921869) (lf 1044959918052671508) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958059) (lf 6789194534027151147028) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 3539327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 12482936890) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 6493974574551758274586) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 13690830855) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 1144039658134208590) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331868874) (lf 114355853819984) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783967) (lf 122056528855072) (lf 17114783967) (lf 17114783967))) (node (node (lf 12684894349) (lf 1144039658738401380) (lf 12684894349) (lf 12684894349)) (node (lf 55530505183301) (lf 139653278580836) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 855768601125404686) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359023) (lf 882809992917844024) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 352267) (lf 8412697181293080428596) (lf 352267) (lf 352267)) (node (lf 114912724033677) (lf 1044959918186889238) (lf 114912724033677) (lf 114912724033677)) (node (lf 893005) (lf 104463537504276) (lf 893005) (lf 893005))) (node (node (lf 5167489035) (lf 918833288956182580) (lf 5167489035) (lf 5167489035)) (node (lf 101716973740181) (lf 1080976068271784012) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 1022435874480783408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007157) (lf 936853186433122330) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 138547391594574) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916399583387) (lf 1035951066443415636) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195735) (lf 639588119074684940) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195139) (lf 999913477492047908) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 17046741118) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 1022413881831981068) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288167) (lf 738668410388643854) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 882809993186279484) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3391851) (lf 122887) (lf 122887)) (node (lf 11068532865973654683660) (lf 102266795671606) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 44535523155985) (lf 1022408385615937568) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735087) (lf 999887088273063958) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 100064618512438) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 119860458373196) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 124807321976892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 855780696961450016) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 1026938371845161046) (lf 5972959257) (lf 5972959257)) (node (lf 499765) (lf 8486529212276024311894) (lf 499765) (lf 499765)) (node (lf 12986944727638820388896) (lf 855780695619272716) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195149) (lf 999913477626265638) (lf 3195149) (lf 3195149))) (node (node (lf 6778429477) (lf 5637783598) (lf 6778429477) (lf 6778429477)) (node (lf 5436416071) (lf 1022407284896333838) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960348811304) (lf 999902480899211278) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3211591) (lf 107764890959940) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598057) (lf 3449251) (lf 598057) (lf 598057)) (node (lf 11879645328) (lf 918836583800078394) (lf 11879645328) (lf 11879645328)) (node (lf 132506252353737) (lf 1022418281489170468) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177937) (lf 972881983183716374) (lf 16175177937) (lf 16175177937))) (node (node (lf 14027071633) (lf 12483338298) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 119852807913550) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866687688) (lf 124809066823768) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 936853186835775520) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 15033475168) (lf 6107389979) (lf 6107389979)) (node (lf 4094107681) (lf 9372026973210245202010) (lf 4094107681) (lf 4094107681)) (node (lf 827491) (lf 999913475881435148) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 936853187909517360) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952352403462) (lf 1144034160575987758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335817) (lf 124809469083662) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 999917874062229518) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 999913479773749318) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 112162266251316) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 1022413882503069718) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 792714904452071444) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 8926117934) (lf 1812062219) (lf 1812062219)) (node (lf 12282388627) (lf 9298122885732774887482) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 1022418282294476848) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 720660608948895770) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 8926167118) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 833265998702641304) (lf 1135039055815114830) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956382669815962) (lf 118753900331096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114587327) (lf 6789194542823244169252) (lf 17114587327) (lf 17114587327))) (node (node (lf 103364831690900) (lf 15436144742) (lf 103364831690900) (lf 103364831690900)) (node (lf 97926681079912863791333380) (lf 138554572243056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705543946405) (lf 999883789201260558) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522863) (lf 104465953423416) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 9298167918430513791028) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1022413882771505178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 999917874464882708) (lf 16980484325) (lf 16980484325))) (node (node (lf 918813498284261508) (lf 981883683873701940) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 981896874993287244) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 124809469362224) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 999907979262738458) (lf 7852564565) (lf 7852564565))) (node (node (lf 7896026202252887867526) (lf 119855827861588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 1144039658134208596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465621479638) (lf 999881590043754508) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3449251) (lf 999895885439959078) (lf 3449251) (lf 3449251))) (node (node (lf 15100813457) (lf 981883680853491758) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 124807321583628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 999890386271125518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408193) (lf 104466221858876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013457958) (lf 1026920777310175286) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62128917192781) (lf 1022420480244023328) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 855780696290361366) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 12214902838) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 8486529206778466173004) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1022425979681292348) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 792721501521838112) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 1135024762902249558) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 138552827412566) (lf 12685107381) (lf 12685107381)) (node (lf 123710025179345) (lf 999895883695128588) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 999900284157624368) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 131948912164910) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 1022418280012775438) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 122058542530574) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 1044943977952641094) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 3391869) (lf 1384583) (lf 1384583)) (node (lf 131953274978448) (lf 8855355991966666555450) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080978823225868432) (lf 1022425978070679588) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175145137) (lf 7674728322658879438870) (lf 16175145137) (lf 16175145137))) (node (node (lf 1812111379) (lf 1144016568860000314) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 139646433132622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 1022431477776384068) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675216444) (lf 1044939577892864032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698111115) (lf 1144037459715145824) (lf 14698111115) (lf 14698111115)) (node (lf 175925887434784) (lf 9371972933313251541088) (lf 175925887434784) (lf 175925887434784)) (node (lf 1876195) (lf 7674512145478718750734) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 7674728336952530599984) (lf 3227941) (lf 3227941))) (node (node (lf 819747502366670982) (lf 1144039658134208558) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 1022405086275698708) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 855766402504769556) (lf 909355) (lf 909355)) (node (lf 3391829) (lf 1044957172629045318) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3195229) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 12080234548) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 104463671779350) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 828743701471100948) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 123154362794030) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 123157785346106) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995510293) (lf 1130506872374657072) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 7674638252865355120666) (lf 2023635) (lf 2023635))) (node (node (lf 810731505810817156) (lf 123154362794062) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064487963) (lf 1026938369496236116) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398294605) (lf 1044959922616074328) (lf 51133398294605) (lf 51133398294605)) (node (lf 17114734817) (lf 792723700545093668) (lf 17114734817) (lf 17114734817))) (node (node (lf 2214813719) (lf 16107233392) (lf 2214813719) (lf 2214813719)) (node (lf 125907840311491) (lf 138001326563388) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 855771899660337166) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 7969876246530466807864) (lf 3473719) (lf 3473719)))) (node (node (node (lf 172037) (lf 3539303) (lf 172037) (lf 172037)) (node (lf 4094042149) (lf 9371972909123995729972) (lf 4094042149) (lf 4094042149)) (node (lf 44535523106831) (lf 124807321698330) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 7305604289999667413014) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 1080962875676033076) (lf 5301985295) (lf 5301985295)) (node (lf 134702322458773) (lf 13690896460) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 124807321944120) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 122056126201882) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 131950455947348) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1144046255204073556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010940118) (lf 7674566187574735667212) (lf 139653010940118) (lf 139653010940118)) (node (lf 3383707) (lf 7231952430489609371686) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 1144013269854748718) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1022435872064864268) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 792711605917188110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 999907981544439868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3482023) (lf 204807) (lf 204807)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 1022431475360464928) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488510992464) (lf 999895884366217238) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 918836587625283642) (lf 9731956877) (lf 9731956877)) (node (lf 135802505339063) (lf 8855473095452583051340) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 103360737542204) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 828750298540867616) (lf 1024123) (lf 1024123))) (node (node (lf 14563877013) (lf 14630469637) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 123159932829786) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025113761) (lf 7674674273965792755724) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293461) (lf 7305757426680649449520) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682161262724) (lf 688174) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159881) (lf 1022424877082640398) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461640) (lf 999906878945787918) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490125) (lf 122060287754328) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384581) (lf 3506557) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 981886979388588090) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1044959919126413348) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 891795195766030358) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 981896878013235276) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1026940568519524430) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 1044959921273897028) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980484285) (lf 7969885240535582031904) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805797013) (lf 1080989263955099748) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 138553498501216) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 6493929531958414721038) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 936845485690978352) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 1144046255204073518) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 1022418280415428628) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 855771900062990356) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408215) (lf 1044949469739319376) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 12080283700) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1022435872735952918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 846758099980615700) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 138547391594542) (lf 11476885643) (lf 11476885643)) (node (lf 64324987297813) (lf 9298239979323086733370) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1022425978875985968) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 855785094605373466) (lf 1859795) (lf 1859795))) (node (node (lf 5838921751) (lf 131950455947342) (lf 5838921751) (lf 5838921751)) (node (lf 94905178115550791936065562) (lf 1008926169741606996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057749) (lf 127558584352872) (lf 68725987057749) (lf 68725987057749)) (node (lf 17047716064) (lf 855787294299750436) (lf 17047716064) (lf 17047716064))) (node (node (lf 157232310468630) (lf 16912523388) (lf 157232310468630) (lf 157232310468630)) (node (lf 1026930679425286276) (lf 1022401787203895308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 720654011879129102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 999913478834225208) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3260777) (lf 1220741) (lf 1220741)) (node (lf 11068316686594471133196) (lf 9372026952319524274228) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 12322920480632667160590) (lf 124804905271322) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735143) (lf 855771900197208086) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597698182) (lf 12080701492) (lf 9597698182) (lf 9597698182)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 124806918537272) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 7674593220167616217120) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 138547525812308) (lf 2214797333) (lf 2214797333)) (node (lf 8389107771) (lf 119861129461846) (lf 8389107771) (lf 8389107771)) (node (lf 53332555800609) (lf 7674584201973245181964) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260681) (lf 104464745463846) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 12482723886) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1022398488803180558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 828740402936217614) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260741) (lf 972880879779774524) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 3288719377) (lf 126456051843126) (lf 3288719377) (lf 3288719377)) (node (lf 132505178579145) (lf 124809469231136) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 855787293360226326) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805715085) (lf 1008908580172857402) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 9372026965513663807564) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792317210438467608) (lf 1044938474623098940) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 7969840204539308245024) (lf 2072827) (lf 2072827))) (node (node (lf 7969822190145161576596) (lf 1144034161180262490) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139650796044470) (lf 126458467762266) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101272225) (lf 999902480764993548) (lf 15101272225) (lf 15101272225)) (node (lf 3277079) (lf 999902483180912688) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 1026940568519524398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1022435872199081998) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110232232) (lf 7969930266636251168782) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490127) (lf 999913479639531588) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646737) (lf 3408255) (lf 1646737) (lf 1646737)) (node (lf 3691405347) (lf 12482887738) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 1022420480646676518) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 999913476552523798) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1080976068271767559) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 15033172046) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388194831515674) (lf 124807858061382) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 936836689597956128) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684845205) (lf 15301927012) (lf 12684845205) (lf 12684845205)) (node (lf 14161600707) (lf 9371981942711529554020) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 7969669057857863204878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 122057602596912) (lf 3391789) (lf 3391789))) (node (node (lf 7046766631) (lf 819754093865517108) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1022425976996937748) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 999887088138846228) (lf 1941707) (lf 1941707)) (lf 3178841))))) (node (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 9297996781644673400884) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 1022401787874983958) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859787) (lf 6936768486617095995412) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 98964972404782) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 1135009369000935482) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1022435873809694758) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 855771900465643546) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 13691314252) (lf 1220629) (lf 1220629)) (node (lf 833265998702641304) (lf 15435874382) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331868826) (lf 124808529150032) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114783935) (lf 1044923081460252704) (lf 17114783935) (lf 17114783935))) (node (node (lf 12684796045) (lf 15435874309) (lf 12684796045) (lf 12684796045)) (node (lf 55531042054213) (lf 138553901154406) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705812644037) (lf 7305604285601620901902) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408175) (lf 891817192172601400) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 3154468899) (lf 119858847760436) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323533) (lf 1022405086678351898) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 122058542579732) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797105876965343236) (lf 98964972617780) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99517816152213) (lf 13690847308) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 96763667775536) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 972881983452151834) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782145171) (lf 138547525812302) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 15033172052) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862875) (lf 7674512144379207122956) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 122056797290532) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 17046757502) (lf 270353) (lf 270353)) (node (lf 56630687899719) (lf 1022418279878557708) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 7305658328797149446158) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 891817192441036860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 11068532865974057336844) (lf 112162400469046) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 53331750412361) (lf 1022413883174158368) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 999889287296352278) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 981884783385329718) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695334) (lf 9298140910026889052236) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076770979996205891734) (lf 882808887701962812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7231916398394055458848) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 1035945571099918422) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 125358687682646) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098144) (lf 7231916387398939181068) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244301) (lf 6936804530807277813808) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 117653516173358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1022408384407977998) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960214593576) (lf 936853185627815950) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3227975) (lf 122058945577028) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16107577512) (lf 918836584202731578) (lf 16107577512) (lf 16107577512)) (node (lf 132506252353681) (lf 846766896543399972) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177905) (lf 104463671722006) (lf 16175177905) (lf 16175177905))) (node (node (lf 14027202705) (lf 12482723847) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 126450682986574) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 15235268700) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 68727329366109) (lf 972881983854805024) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 15033171975) (lf 12550627475) (lf 12550627475)) (node (lf 4094042145) (lf 138553095848026) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 122055186677772) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 972881984928546864) (lf 3522847) (lf 3522847))) (node (node (lf 127004935774371) (lf 1080987063388209198) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638077641) (lf 1044959917650018318) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 122055320895502) (lf 892971) (lf 892971)) (node (lf 3293521) (lf 999917877820325958) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 9371864822732938641460) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1022418280549646358) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 855785094202720276) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 9060335662) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 8412697184591615311930) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076869) (lf 846773493613166640) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007251) (lf 999887088541499418) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284720644) (lf 9060384846) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717040758936) (lf 16912449614) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555817045) (lf 124809066020952) (lf 53332555817045) (lf 53332555817045)) (node (lf 9408965512754617893054) (lf 6936768495413189017636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103364831690892) (lf 1144040758115811430) (lf 103364831690892) (lf 103364831690892)) (node (lf 97926681115941660810297348) (lf 139654083887216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229124) (lf 8559982882616152113166) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 122058542874680) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 9371954894725486215220) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 1022418280818081818) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 122055723548692) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 1008905281637974068) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1008918473160163404) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1044959919931719728) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 999913476820959258) (lf 7852564533) (lf 7852564533))) (node (node (lf 963870386017198214) (lf 123154362794068) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029082) (lf 15435874388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160269373654) (lf 6493947545257412608012) (lf 123160269373654) (lf 123160269373654)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023))) (node (node (lf 123156108083344) (lf 1026919677798285358) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217785703672605851654) (lf 1022424876948422668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 6936768483318561112078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 122058542907452) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 11142328842871013457934) (lf 1035927976699134006) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 101553901350691461298487368) (lf 124807321747488) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1974385) (lf 7305703369191469744150) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 8855464088253328293964) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 936852083230507068) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 999895885037305888) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 1008926172358901850) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021045) (lf 139652339056726) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321433) (lf 6936804511016068513804) (lf 15101321433) (lf 15101321433)) (node (lf 3195157) (lf 8560118009296671146032) (lf 3195157) (lf 3195157))) (node (node (lf 810740302977712260) (lf 639022) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028805) (lf 846754801915494414) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 1044939576684904462) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375437) (lf 972891881472720976) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646727) (lf 3416479) (lf 1646727) (lf 1646727)) (node (lf 131953274978448) (lf 112162668904506) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080987069898653840) (lf 1022431475628900388) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132506789224625) (lf 882787996511272982) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 112159246368844) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1035945568885194830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 1022435875822960708) (lf 123159866572952) (lf 123159866572952)) (node (lf 14020088513050138345532) (lf 7674728328156437577760) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698373275) (lf 1035953267681312868) (lf 14698373275) (lf 14698373275)) (node (lf 175925887369248) (lf 126458870415456) (lf 175925887369248) (lf 175925887369248)) (node (lf 1892579) (lf 666610816350584846) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 882802290162434096) (lf 3260709) (lf 3260709))) (node (node (lf 1035920284480454790) (lf 1135033558256893998) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 7674521155976508391444) (lf 811083) (lf 811083)) (node (lf 3424597) (lf 972891874896052304) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 1135006070466002996) (lf 15637749925) (lf 15637749925)) (node (lf 59929625468941) (lf 1022424877619511318) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194637) (lf 855787293226008596) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 131950321729582) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 125356808634426) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632900) (lf 104465416609840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 792718202986954778) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 125353386082382) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446281258) (lf 14362001492) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725718605909) (lf 15235530844) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980517089) (lf 999895885305741348) (lf 16980517089) (lf 16980517089))) (node (node (lf 2214813711) (lf 1135039056419192944) (lf 2214813711) (lf 2214813711)) (node (lf 125907840344261) (lf 1022395190134030348) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 7305631307199385174030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 882806688208945208) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3178857) (lf 303109) (lf 303109)) (node (lf 3288637453) (lf 126455917625396) (lf 3288637453) (lf 3288637453)) (node (lf 12322920481182758551622) (lf 1022424877887946778) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523751535) (lf 7674539171474529533974) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174434898054) (lf 12080021509) (lf 79174434898054) (lf 79174434898054)) (node (lf 6936804533563976614036) (lf 1135019264605585484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631447) (lf 1022424879901212728) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 1044919782925369370) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214797335) (lf 688133) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 16912449620) (lf 1548349) (lf 1548349)) (node (lf 139652943790294) (lf 7969714092754625363980) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 999900283486535718) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 918834384642424878) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 124803965747212) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 999895883829346318) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7969930291925018607676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598023) (lf 3506545) (lf 598023) (lf 598023)) (node (lf 401455) (lf 123157516910646) (lf 401455) (lf 401455)) (node (lf 101553901350691461298454544) (lf 1022435873407041568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 6936804516513626652694) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 102263641718842) (lf 10805715087) (lf 10805715087)) (node (lf 101717107859607) (lf 126457528238156) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 124807186972732) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 999900283083882528) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 14630469639) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866551) (lf 9298167939321234718810) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321377) (lf 828739303424589836) (lf 15101321377) (lf 15101321377)) (node (lf 3326229) (lf 7674692308155511570480) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682362613892) (lf 138546787287086) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490512069) (lf 1022425976594284558) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461608) (lf 7674737325460087685134) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359055) (lf 14899724380) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646725) (lf 3539325) (lf 1646725) (lf 1646725)) (node (lf 3557187619) (lf 1008908577555464250) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 1022413883576811558) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 999907978994302998) (lf 958563) (lf 958563))) (node (node (lf 12013707411) (lf 1008918475777507404) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 14630469710) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191374874) (lf 1022431477910601798) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1139548161054703804) (lf 891800693324169248) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805797005) (lf 15301640197) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 139653010145376) (lf 13624713411) (lf 13624713411)) (node (lf 64328477483077) (lf 855766402102116366) (lf 64328477483077) (lf 64328477483077)) (node (lf 3309863) (lf 999913478297354288) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 16912449582) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 846758100450377748) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 7305631310497920057364) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 1044957173300133968) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1135006070466052148) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 124804636835862) (lf 114912724082885) (lf 114912724082885)) (node (lf 893029) (lf 999902481301864468) (lf 893029) (lf 893029))) (node (node (lf 13624369291) (lf 138547525812270) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337380) (lf 138550948364346) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 936845486160740400) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 828747000005984282) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 638981) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104749883086422042) (lf 1035947767908483156) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 68725987057741) (lf 5903597691702104670220) (lf 68725987057741) (lf 68725987057741)) (node (lf 17047617760) (lf 846766896073637924) (lf 17047617760) (lf 17047617760))) (node (node (lf 157232310468622) (lf 16912449543) (lf 157232310468622) (lf 157232310468622)) (node (lf 1026932878448541828) (lf 1022405085738827788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 999887087736193038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 972878680756518968) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 11068532865974057386020) (lf 138550545711156) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1712209) (lf 124809469181978) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 7305631311597431685142) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 1144013270325116980) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 9371909871923351961676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 138001058070584) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 7969741125347505913888) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 139646433132551) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 9371927891819419615318) (lf 4094124085) (lf 4094124085)) (node (lf 53332555735073) (lf 999889286625263628) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293449) (lf 122058542727206) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1144016568389681198) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 1022399588314824718) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454227497) (lf 999900281875922958) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293509) (lf 999917877149237308) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 7583703087) (lf 131953610063926) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353741) (lf 1044959918857977888) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194289) (lf 846759199492243478) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 1080966174076698682) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 138552156323916) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210304249880) (lf 1044959920737026108) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 846764697050382368) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 17047216314) (lf 9298194960918998990938) (lf 17047216314) (lf 17047216314)) (node (lf 15101206689) (lf 936853185493598220) (lf 15101206689) (lf 15101206689)) (node (lf 3293463) (lf 8560136023695180660784) (lf 3293463) (lf 3293463))) (node (node (lf 88859811084653856798556166) (lf 1080983764853276718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 78071970103310) (lf 14027399365) (lf 14027399365)) (node (lf 1080992018976014504) (lf 936826793993306126) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3539279) (lf 8560262135479863541828) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1384601) (lf 3441023) (lf 1384601) (lf 1384601)) (node (lf 3691405331) (lf 1135009369000886330) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 124807321796646) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 999917874599100438) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1080976069815566412) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 1080989262411497550) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066907) (lf 124809469542470) (lf 122610245066907) (lf 122610245066907)) (node (lf 210015244730486) (lf 999913477223612448) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12684845197) (lf 1135032459349426276) (lf 12684845197) (lf 12684845197)) (node (lf 14161633475) (lf 131956697071716) (lf 14161633475) (lf 14161633475)) (node (lf 107598382910851810972958756) (lf 675618015605342222) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440941) (lf 855787295641927736) (lf 3440941) (lf 3440941))) (node (node (lf 3288670245) (lf 100067638165556) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 1022431474555158548) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 6493992585651732906004) (lf 1941675) (lf 1941675)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p33394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32b465585f510861cd43bd884f10d608fc32b90d10dd607042db878ca1ff431c38a90e3947626c412f82671ef9435686390ff21aa290438a8a3b224a449a86ad0e30df24352871d0c721c628ec38b9128a1c71be487f864f21c61b9438d50f7a1ee1fda87fc6d9218e287487f8517147e1c4c38b8a41224628ea87fd10121aa3f041b28fd721fe3e8a880d0c72202440c3899129a1c228fa893c2671ed60c8c74c512584be26c2881d0c71482440c51f871714761b64891c63722431c0443e872b1016441e36c8a1d08f2441427e5103a1c244068818a3f220e1cac3b191011361446643d8808a21318ec4d850d5a20628fc41086d914824354404873510d61c042f0900aa1ab1b6427c84f70bd64352883c6d9101621b488451038db2431c3898717148228ec31b870110fa1cac4059106a1ff0d5c18450fd8dae1c02863d1030dc60d448638a2702de141c284868f0bfa1bda863c6d921fa28341f790c72232440c515880910161cd4395881910fa43fc51d844d223f06a42a450ff8e22290488e8a14a1fb440c1a891190dc622f445c86310dee3f0434886b321fa0ccc116822f03aa26c4793823504763df46b380df016e43fc6f350fda23222f40b58a1521fa26c288ec6430e0144668818a2b06a244640b7910ea237143c50e5119a20628ac371911906661a4435086f70a0e18c45138511141944663068509221f28742878a26a07f1b8c81f51038dc628ac51f9103221e445e0d489b1222b1b54311834904ae1bbc889c36f222321b443787aca21f144c87d8509144d440e51f8a2b2216440a886c6c10dfd208636a887910fa1cd4395886b10164422398c7311041442e28984c8a21313e427b85e50cf21ba2881c15f147e28ac4d881a92206132436a910789f244161f88a14a207202c39587632203067c87fc0b5142943f605e80b51bcd43ee289851f144e0fe450650f981f604c2274c4cf09451396272808109d109ae84b878484cf09ac03d8266899305bc51344c389921a5426150f790ca21fa87ad0b521e71b5c35e863d0df916862b385a0a1e31aa450e50efa16a1bba876c21104161642875c56f0ae607ba874c735108617d2873c5f5049a21144378786a1cb17d4435887b108520463988810a1c70d4451f50e18a2e287286fc86f101543761ff90db87fa00c286cc3fb07ee00c2237c46f1015435e1308656906320c443f50d58cfe1bea869c5710ae600c2868ca1d0c6228fc35486eaa19f1afc37d50cd90aa1f4a865c7cf08394326436886f10a143061f786d72181431e50e90c588f2145427a50c386a21bda860c87d0e56202c43c873510d61464374867909e942fe31b86faa17b098432c50bb8c5e183a85cc56d0d6618b42c850b784b2196285ad09710f11e3635286a70b2228ca399c7330f1920c64328830a137088484d430b861617d2859c3ab0b4142c62fa880f10aa211a857c27b062d42b62f98438a157053c09444a188ee128237dc6d70df542a628e8a1ca14f405450e50a5943a146c50650a38a2a28723e7c80910f61f3a850c15b0621427e7628e4d032a3a4a84ec2292137097c12650999012425e43d886a8f1321543c450958f1221544405093817a02ec012807902554246079811483db01440f6508f80ce1e64846c84d0e79422e14686a301fe0bb2844c3750775421e01f820b036a074a160c2d3060d0ade15b869105814216028820d03d9420e16a830ea103120c28340f781f203dc351507f85060cb283ec1290da604aa83dc3d908d941e60a181471b3541de01e8153010916a62b785a90c1d41d60da81d1039e1adc15d5073836a0742838c2bb056e1adc10b85daa0df0d0c812506d87ae0f64214506b80a2083c042506987f2183a833c05307ba0212832c70d1bf9418e3868ecea0c315bc36f86c90d45417e0ba8179057d41760c08185057d416e1f3866b0bb91dae434876aa0af082c82b505982ae06ba82bc051036a07c23e1c8670f85415636a879d0f4a1cd4398886b102213dc27c86790bca1bc2829c0b5033d414634384faa09f1b5c36087028f430f9c04245e38bc61bc443587350f3a216c18b85f10d11178e2f185e70d120c5c42f88650f4121263ea85f50e622122826c87b0f39412e36b827b0d820c7c81486fca09321ec40c446f8e5621f2234c46900fa11ba800d0010a19411e2208548a0431594357861f2041411617b836ca0870a0c15f5041899e150a2c7c56d0b1d40fe19783310d2217fc37b503d8da61a8a81dc255048540e637083f90a1540de36e863107f21bdc347850aa06b088c18d50338e661eca818c165063d40be8078818a05b04740ce502b8d56188c1a586eaa04b1b5c812873510d6407c3cf872b10fa1bfc38086750bc21baa80fc3190cf6407a814c87d204f21bc3cf50258dae1e7443c83190d021bfa811c275062d40860e28580a03f0c6c2f386eaa03b1b5c404880b0e6a1cac435887d0dd2178437d501b86660a241b050198bea21f4185c86f10890c26185807f0611405e24e811d1b0204bc03c807f029605341368d9f1b7e0da46db50158db211e428b84f4a0271b640b2831aa0231eac807c87b10f14036311900b86921bba804c7311105401e28586a10665401628d8496a007142c800c489091600c27ffc6cd0e1d3ff61f683ab086d175e03c807f04dd17562ea80830bad) (ReplayFast.packedGroup 6 0x21e43ce81c38dae1e7c37e40a58e5a29042648a0504460d0c203900b10e221943f7887310aa1f4c4158611117622dc50e86a90bf617ac2f486370c7a190c51d862b0c4e28345198389083215ec2c0841d019a0f4c10181c3014a171441d883f10c6205c3f2873f0e52115c03384d7092e11ec23e80128bf721ac43d879d0e5a29042648a050dae17ec3cfc681062d17ee43c872d0df62902203c72d1482132450286d70c22101c2418a23143a1afc2fd8a3f0a4228343158a3b068618dc868886b0e3321ec43c86fa8bf71cb452084c9140a1b5c308862d0c5218c45198a3b141a159431b82230676098437e8879110221ec42a877b108e090c20585f4880f1cb452084c9140a1b5c2fe85fb0a0a142c0af84070a4a288c50a86bf0c861bec43e886f0f3e0cec81a44079456101c51d862b0c52283428f8a3e880f28ac2fd85fd0a16057c3968a410992281436b86110c9e18dc38c862d0c6228cc5068565089a088c3808879110221f443d885510de209442788470f3e19642fa831b063e101c11a867b0b011cb63968a3f0e2618c451b90a514551cb63eb8a27216e149c51590a90fae289c85b852714562854885872d140a1cac80550b78e5a28143eb8a27067a1b6c30889b1045242dc3ce887b21c542de36d85fd0bf60c6c0af8508a15f413443547d78e5a28143eb8a37147e402c435887b0f3a202419e901aa0a31b6c857501b8db6059480983190be64142805c6db0c220d0c3774ffd88fe13d251bc72d140a1c4c38886310dea28ac51d8a0d067611341308fb91eb6210e0738473010609ba3ebc7d71456144c2888a3f0c6228323ebc72d140a1b6c3088713147e0cf428c8a0d21a221ac3c6c2230e6b21ec3ce90128e5b18442ff85fd0e6a1cb451f8a270daa1e3428c8a0d0c5e18ac5198a3b142a0d242b2863907e243444398855108e17d411089b08f1b17f42ff8735147e1b543968a270f1a184450a83f10fae28ac2948a2308fe402c84c84f48faf17fc3968a27142a0fc42fe8735147e1b543c6870d0c22442c42187d709f1210e2fe85ff0e6a28fc36a86110bf6057c19883370e561bba3ebc80910f6210a39ac4c914821cd43898a2a8e6b1cb451386d9099229043c686e306a21f5c3188629141a28ec1f7844d0a221c34198815f09f220240d48735103215223ebc351099229043c686e30e1a1c24307869f06591cb63968a3f0f1a22f445c87d70a020d4489347d78e5a406c51f47d18fa21cbe437881a8e5b1324520878d0a4e28ac89890fb216e42a42648a410f1a149c5158a15221618442fb86d50e5a28ec3978a0d0c5e28cc35386e90e5721b4395881b223d1cbe2648a410f1a14ac5118a1507da44a439a87d7086e3ff41d18a370d921cba894c6d5108721ac805472f8b5a16dc32a884f0e6a1f5c21c80b513611cb62648a410f1a149c5158a15221618442fb86d50a56288c3158627141a28cc1f685650d4e1ba4435887110e61cd4396872f0fae210c41487d3086e3ff42fa841b074628dc11986c90afa16dc2d6510b8892110451d862b141943ee2648a410f1a14ac5118a150a4e28ac37188bd0ade15c434f8a37077e0eac3868335221633f285bd131099229043c6852b144628542938a2b0dc626c405a90fb0c1e192c3268a3b146e185422483ab08761f5c39a884f216d43ee36a878d0992290450a8527145622f445c83eb21f614041fc9127141a0cdc31084410dde44a421c5131942a191c4d8512990d6448643d87d6a167159c85951078c0e1a7428550e390d6438a882c3ab0b39132626489b0a1c3036405c503f8b72195a80dc3510dc605bc80348458bae13ce10c831089931b5c322901b09920cdc36b886d06a228fc31190e2899313cc42284c8a0371cac43e8700908b13cc0af86450dae4482279c6450dae1b8c8948a27220a438451f901b0dee1a44359833314661c0410f856510fa1cac30f880b108a13cc883501ba1c228fc81f86f90dc617fc80d50e1a20a44a4870512f869244b612b836ea2570f8c04251058c8a1b5c380887d0e56202c8948a27143a11e488284f4a25322f445c91278dc6400c1999007051e0a4486e5125a11a019a801c6e30c1a08b41179002a1c343845135123908a21bc3ec479b902e1e6a881c47f094544062d385daa1ff1cd43bd50ef908e17d2871d0f10dd5436e36a86bf0dfd405e37186a1051e0a4486d850c8f1b1e345139017218d429e37190a70a0d431e371816f0a12141c30690a78d420cd280bc78d144e05bc3c68a27218e1b8c45e90a714821c541ab89b113fe142484083ff1446285405e80b5202d429e36b878d144e429c51f86e30a12141c30683f90d4228545068333143a44743108521066e43ba861c72b10d9429e37185090a0e17f434790c2995b110c32c44f389e617d23c6c78d14821b648638cad141a0fbc31290e3147e146486a83370dde21ac39a8809214d438e1f786d90e2e28ec31b8a1d0e0211bc86250d586923f02656c78d195a18c4315871a995b1e3452086d9195a43548718a3f0c460d248778700a1c7431c38b90e2a1ab1e345208cad218e43540af86d90dc613cc894871706a228ec37b87010c321a44359887d066628cc395821f0aca21142fa4cad8c8628523c6d0d50db2431c38a8713147628fc88486151362097c87f851909e6283413383490442)) (q (ReplayFast.packedGroup 6 0x7820eec04903b9079602481e4821f00d4087439180720e420f1c04903c5042e01a810a875f012c1d743b180960ec21d6c04b07590ece02583b28dff1b5c37f477d90de1df23f6c86f0fd9208e43788268e7f21ec39f4013909a004a3dec84d0f791dbe426876e8e9321343a447c9909a20f23e3c84d0f911eee43187ba8ea3218c3a847b590c61f1a3c8c7b50f211e0e3da87828ecf1ed43b347f990461fe23f9c8230fe51f5641187d48ecb208c3b2483f90aa43ba3f7c85510a51e3e432878e8f8321943f747a98f521f0240bc7a91081201e3d488068fd31ea43f447cd8f521f3240ac817107d1dde40b87768ee3205c3b8472590d21c923dcc86910291dce43487b88e47219c391474190ce1dca344c8610d111cfe42d86888beb212c2fa40678e82019a39cc73f00cd1cde39c80668e4f1cdc03340138e4e004a394c72900251c9639280128f4f1e9c3da88850df545560b283190d0e1b5c18d85f30d0217b437d880b90fa21bc40584fca23b1b5c88e43178db60c5a18fc6db063d0c6636d8318863b1b6c18e46e98daa1ba2378c6d50de11bbe36a86ee89f31b6427c44fd8db213f227ac6d909e913de36c84f689f71b6427d457d8aca15f22bfc5650afd16062b2858086f7014c1bd50ab809e42aa870c04d21c144a62b79128908f014c423507d809e41f28a9c20b03d943b62b690eca12300f4848508980a6422287cc04f21f1454632190cea1031b84840507f8dc641fa839c20b20e5416e10e905a83df01440f741f180a207c20f9c05103e50ef602983bc877f014c1df43bb80a60eea1dcc05307711c3e36f870e9fff1b7c7ff41d1807e0742284c6e10a11141e3708506866b1b8c19a450d8dc21432282c6e10a09142e370850a837f15cc0df43818ae20e0205ec04d017916d62b785b48257013c095412d809e04b2098c04f026104be027812e8177013405d40b9809a02e2056c03b0159045601e81148253013c09445918ada16422cac56d0b2916ce2b785b28b6315bc2d845af8ade16ba2d6c56f0b59073e01f81ce83af00fc0eb41d3807e074a0eac03f03a90e6e020839a873301041cc439f80820e7a1cec04107390e8602083a0865b1b8c196432f8dc60cba198c6e306610cce3718332a0571b5481545938ada164a2cbc56d0b2d1bde36e86f6a28701348a1513d807e44f2883c6e1220d43ae02890eaa247448c2fa47238e46004a8a7c55109cd02de05b80990136183a8a6c06702121d3c39c514b93ee097c5c65149877a15c41be86a2a28f1824117822d0d464516242848700612ca60a08039165140267958f47058a392a3eec193031a0244056459f8c7a167a381c6d70c8610e438190090fb9450e06d914286f70dec1dd5143813602e28a0c3f90a1a0ca4307513f8c3e071411f4df980a6130a6fbc3ed088210e26b4cdf91ad210d46fb513d80da00840e9513b9c5635c421a8e289dc73b8c6ca84351dc93a36027805105e5390e7468e430336367289ac7a70f6a44d287fc5670c821b1489d486d845243fa397c72f10d944ee0ed859ea1ff191423dc6d508f51e7687f879ca2731a9c30d86eb8daa1baa3c0c8550f013c2e1f89014906b15440d74797807a00fc5fc8c69053232ca163c27305ee159432086c503b63c2c16385b70f2e167c3da88349e67076c799509784524142376c6d50dd9408e114902288f71bac84b847a8fb721543ed513783520db287ac6d521ea1baa594c4931651129e25386a28eff07143bf5135910a43ca2fdc5fb226920a6111833b20a11dfe35785650c3e095c11083450afa08fc41488650efd443612b910ca26b09cc17b82c68f671ecc2fa87b5109544ce3c487a2963b0f4458e478590f61e12898c1f719152c7658e80669e6b01c403a82649e1700fc0208f0b1e7215e479a51298c9216ba88fd04d0f554436110824c9013202443d88190a85442e14482ea90572154415459d8c7a167239dc8630e76019a81ad03500cd43ee414886510e1438e0a680848eb3219c3ac50d1845242c2852c15721492176437885d0d111cf639e806696532ca40858b578ffe1d3e434874e96530f3426f4b1d8e8a1ce2557c513155d2b0658e852115812abe28c8517155d2b2e5ab90d11596145459450d18a1e144455b4b5796ae2b1c28d8b22a183119c042479390ca1e4a42fc86510be1a22400c863100142de3f1874590d21d12854c159214b038c042508d81ca021239ec73d021621343a9504980ce423440150358e76218c3f2476d90c61db2805d01106d528de0ad80849177088c1a1831a916f405435485e50dd121e618d87f709f9211e241837d077120ee07281af010211c2419c291051e43623fbc7a70f6a204a3ebc6db22191f4e2a4879fa09220223cac0e3035d1cd643287f68e5b208c3ee470181ce021237ec7b50f4d17ee3ca84c990aa20ca23ec647016a101e12b824e814b1cb452084c9140a02945138407147618ac3148a0d147e0d0c111851920161cd443544078e5a290431b86d70e021cb452084c9140a1b5c308887910f621ac2038a0d0c6243441a18a3e880f220442a88470e5a290431b80a5144e132450286d70c220fbc8608a3f0c5a28cc2b282230be902963968a41099228140528629147618b431886f5080e0cec5198a0d143a0e2445c8fb307420f7c7dc8443142902960528a3e88f7) (ReplayFast.packedGroup 6 0x77e3a081de964b035459252cf82021a8a966c0db01714b2e075810a837306e40e942b5842e00ac07b82b5259316240e952c78b16177a962c4b302554b0e24e84e6a5830b6c16786a2a49f493c08552bf8b160e7295ec0ed02154aee25d83b8a5731d3c0854007800e029a95bc1e10e821da295ac7710ea94ace16281b103c14ac692780a680130a6408487530e921dbc0538009038d4abe1ba8398a55b161c1ce52ab811e035405c41c3a01e41340e152a98f5a1eac813900f03854a9e34f869305dd4a9636d92a1254720fc3d1888103854a8633e8685253f1bec94ed029062d4a6e10981d2a5330aec15f9297842a074214fc27305ee0a7a94ac6a90a3a1bb2949c1b1038e07842ba85990bb544ae020912a96a70d2437186dd140f0d1419d8a06964b023c0564b1f96a62c942898b1e96a7147428b8b52a523120c262528f8d5a1abc50e4b2388fe11dc591528d8d020c5a945c0c501863b22944c15305560c42943c0d1018e364222ac1f903c5113e227805f08a94a161e88d0a8fcf20543f35283983606645ed528182a60afa93fc56d0ae210b41eb839ca4fb33e4643859b1a2949ee248810aa4f30b4c09752778e7220542e3527580f601e41885273829a0c3a938c6230d521baa937c34906762a7a936cecd1ef215047ba526b94821ac459c5269a28a13122cec6bd21e620c42ce52678d2e1a8426252658452093a931c08f01714986040830ea4bf0e74214502f835243f48178548a3f3430c8fc525d8dc60a2481e525b829604ba92cc0d70175495e0cd8d94a4ab0a24176525385120d5c1975251899e151a90fc61d243d493e3a48752a49b09d419c8318a4971594356885ea4930df4246524787de1072922d12524890b2608e86c70591491640184daa487133c5995241a28e0cb291fc36723dd29ee0b28a7aa47b1884377523b8bd6405291cc0fb025548de33f85eb09e90b2617b8273059148d611091eea4671be429951e3910621d487e86ff0bc219d43744a7b867a478a536ca7b088229b2918c6050669219e19e8866a45f08a4809522d85121a8a914c81310221bf44419228a4570714357857ca45343f437f85ed0d020c7a913c34110b5489632290fca4471aa437648618452218218ec1650639488623c84f6a43f0e242c0521d86c2486290dc34d20fd48661a691f6a42f0a0c8a3907ea08b0d1c822518d834246341f88647087917d639985f4a42b1ba4909d0b50dfd48468a38332a41f1b3c351520d8d6e163a905c5ef09e9482635591f98c4647e2903c08f0061481631186e8a407190c8275201823a0eac25251ff829204a28fec1db049947ee36785aea3f30d2c37851f785060cba08dc647023547d62db85aea3e71aac37651f184460d0c82851ef816a191c12751ed8d522cca8f5c08300fe13ba8f4c0b50c8e37da274c47709d1440e08e86c7099e440a8f3c11d0d8e440a8f2c3f1016a191c21c51e3a0aa0c628f0c14f025d1e463c88688a3bf16dc2c851dd82b213bc8edc07d035d476612b836aa3af055c18751d5893e3fa28e9c07908e5474614182baa39f39fc0cc8de4a39b4704435904d10a5472e0a58128a3931d3c39b51c780f213ba8e2c34f0ded470e0b79126a3831aa48cf51bf82de40e28dec33b2377088c18d51b98d7e133c8dbc6ff205e151a8dac2830d4546ce35484cf23631bb43978546a06b40d422951af8c361a9c374479f8f3e459a8d6c099017946968d28826a03b11e480e51ab87f214128d4c3790731467e311919ea34b204444186fea03b1aa428b887b203a13d443e91a4a1ef43dc25151a7a01e13d48d2c5eb0df5468e40884f6a34305bc19951998b5a16cc2fb90ed233207b28cfc3490dd5467685a86eaa33706e40e75199836a16428cbc3750771465637590af0631464e30e84cf0d5a11dc28d8389092e106486687f0a323193436483db07d216b28c7c64d0d9216d42d682110bbd46361d18117098d462e09480250179462610881eca30f03ec83e51858716460e3d48066a3030d441ae517f90ba21f284dc389213545f607d917b829a04a28bcc15b09dd45de10e85dca2eb0d341995173812e02f2806c61d2019426e28a909b104d45c684c86f090f7437c861887aa00b0e2426784770d5a40128b7c11f0eb21c9a8b6c09721c145ae04b80b8a2d305e478151678a220fbc42651658a2245023cfc79f0a8d458e31086e8a2c34264376515f8c4214648ab915da1321ba28adc0db017545660cb8548a0831474820515788fe14648a0c3ef09e944160d48546a1df086c2ec50c588f242961f884f4a137125c3e0880ca12703ec094507587de13e2818c4c30982121c09450238a4a407e2418504a01b0e242bd500784520c7a800c0d90175046e110883e8233046408d8ffd8e461c9a413c3ef104d22ee371914090f31b6c43c48b7842a0c322f1c6d50bc502de02680b690f71b5445b486f8dc24002434c03f20e9219e36a901e90cb1b0c88248638dc6401a430c6db2061167e2b3859e90b71b6c811459d8ace167242ac2192149214e36d88ba909b1b647fe484b8daa4032160c14d0581210631d909a907b013c84948278db2431218dc6db063515ee2b2857a821300d408441c7806e071a1c6c03907190e2e01c838a871f00e41c740a78066029a08fc047023d043601a810c83bf01240ef41e18092))) (q (q (ReplayFast.packedGroup 6 0x4bf435b85db07ba0f9c1f483e31eaa3d5c7ac8f53092604343a987bd25da50c62068f5aa85f5094a16c0b91b5d50ae07980fd03ea1a2c15d814d05b60c3aa14c0ff00564bf415192c8a8470504016942301d2042c3ab880700ca137c29c85411eae11ac06d94279b5e50960cc81971c9603ec7485423892650861cc8f52a83f0dd41eb8398a83b02240468d4302ee3a42a0dc0cd081e029aa0cc557035d505e20880a6a82b022c0535413843a0212183c20f060d504697e812aa81f0b7417286a2a81b10341c542d581e604aa166c2d5059a1a8aa05c21720cd50163a287732809502610e8310a80f0f942ad84eca80b10541c5800b014d500e0fd81f71e8e0ab478752d780964b5aa00c017003e0212157c015003a0212151c2af05461a8a9ffc415014d4ff603c807d09dd4b0e02381350e4e1d64961811ea6c70f949b153fb87ca4fe625583b8800f1f943f187510e8a001c08453f780960dcc8c253f5843a176a152c115054a0ac43514095827a4af2049c093012a183a95fc3e3257d4d561059354a7e701ec04180ad00520e6239ec0350e794fc601a814107a21cf29f7c3730b360eba9f6c14f24714fae01d80dd01094fa61f2855908e54f9e19c885aa7cb088c0e14acb8d820bdc80586fa95830de41cf4aaf955e2b2c560851d0a3e2ab2557caaf15954f8e07693e1892a4b72123c0ed0532042211ec23d0bce091a963c3e3258d421e2c49086a7bf01241e4859b0e724f763bb81e0a7b703b40a0849116af042c5ab84d8a7b312dc07f812aa7af03ec85553d583ee06c40e353d3843a08542c853d18c5610c28cbc3d7232d1e8607387a0a79f00e41e6912497e32fc42cd8bfca79b127c6124c8d991a32441b48cb2991b0d941b38c8ca797025c86953a9a7523194659829b17e94f260618bdaa78f194c62a53c597da050462b53c382b64f061f284eea77f1fbc40753bd8ade4e541c48adb277716e456b53a7820a434a9d1d3a319ea0f2c6855131a74e44c463a53b98cda17529dbc145027a30029dac2d703e14ece3a9810aa53715b42b9929aa763055427753af81a603145ed53ad8536286a9d5c2c513f94ea69d48bf9052a2fba9d4c297053231a2940c30925020c3a9d3c20303fa31829d2c039006e31aa9d1c3d3079e33b29d0c0c901a22eca9cfc0d904d94e76156936ea737342c2a08d1498ef31dc65781f9191531de10381fd18ed43fe1ed90fea7332ff424f8be8a72f02040418310a72b15b42b78b3327272cac2dc8b2ea72315b42b7821d0bb60204188536f8ada15cc9b7538f985e30a414c8beaa71b15e4628538b8f7a1d729c4c6930d3a15bc2b883bb098d4e1e24a8a1aa70b1c3438f5379a70631649bc8c56a7074e0c2a0853f1a1d4e0e683853d1a054e062b6857107394dfe40a8738a1ff15bc2b884ab07791b1617a836a8bf71b1487f81db0bf54df61ef839aa6f70b1460453798a7631529b5c03d26d54dde63a8c05053233029bac0670f520e4218cc87d204e0c629b9cc650af232da9b8cc59197a0da4654536f842a074a610ccff1a26127c610536d841a07ba9b5c0f50122434a9b4c6b30ded4d9e0b6816900614d9688f836ea2030f748805049a09213629b1c0e508d544061089100a6c30dd41ce4057800a015402b84d9071e4d7e3de8802a6bb053c9adc4b307b613aa25fc5ab03e112e625c84bf0d454d663a78108a6af083c0f85091829242429aac1b5039d26be35586a7135d4d4e147822d06594d462da91890b594d3e2cb82170b1d35766ae8f21046e3d729a6c0df01ce10b29a5c62b08c60374217534981ae45aa9a3c3f90a11405e3509016a68b1834116822f10dd4d0e23f84fca6830d5c7ff533f842a075a99ec4fd1022220c8a8533ba33a1bea432c56710c94ce60a5812aa66f1a8427f900306694cd63749099214948b68cf90c921ad4566366922c89f311241f886390c2a144c374887310d621d43ed91190e6210e48ac84f8a66714ac3875331829a04ba80bc50d07fe405a997c48309814cb627f9126a45b1b8c916532b8a4a4202994c5b90c6a435a993c21304c94c9629291aaa6471bec2f68316a643098411f531f85120cb286bc61921ad1e462058242853f0a7c1398790a63b46a41cc837509814c6e415880e8fab1f544165319842e075a98bc3e307414c5631b92a4886f0eac8a888810fb610da989c1652499196e21f865aa623447c1b5530f8dbe1b34986c2810d454c2e130836aa613088c18b482390462142983c159260b03940d75303850e044415d53018d560d0437552178dc6485a97fc51d0d521ba297ec0ff01fa1a8a3dac0c7014e1d1c3da843507594b160a792c48867124c075810c885710cc2fe842aa5f70a3c1168332a5bb0f0c1b9810b25ba0e2a97cc7cd0ef14bde2d184b107794bd60648033008e03ac39e52f38bfe183421752f1855a0452977c6b70b2d1d863e68760a5db124c1b9838aa5d7041c14c8493057a286a974c04b008e39da3b4c64d0e1d077e0ef8768a5cf0e2c3d4874aa4c3020c93052e5a5ba042a971c159035d476e0ac91db25b54b862fb8603085d4b7e04081aea5bb1ea43ab52db82b213b296cc08300f611c296bc3c90e754b5630a86ab068e1baa213c7ef0f5d108635a86f685e31084213860e85d30bc434b82e8a5a70504075849f023d4b4614682870619) (ReplayFast.packedGroup 6 0x3a4012801f002e00ac95d94491eae0f9c042814f02423d64249944f24e61cf2a27c04b00923d542d58f2aa8934aec3b081e31c96381ca278f59029e0fa4a24544f81a204f415880e9004a5136249873d008a50b295dce0703c6392c09e8761056203a4016807d00f202fca248f5909261cf40258f5525763d72a24c1e31c964fee27584af1eb91d860f18e4b005a0f043b08f5505f23d4c1e682b59eb212cc1dc41e3805a0ad47aa82f91ea6078c1e683cb1eb23d5c9fd8f5ca88f0564072940083c70ad47aa81e327f30f749c5c02d27f23d720f1c02b1eb2078c0e75071818250b2219c07927d603946a1840f1ead078e0f185890aea381c15a8f5505f23d4c2498135008e00d41588025002e0a4c143843305761d4c3de9125072202fc2019067015a055c6a180c91d85078e15a8f5505f23d4c1ee8e07026a011c08b8035056200ac0e98293050e10cc3a687530e82449405f938b20e20aec2cc85a70d1e3cac804810503c602c4a24538b8056074c1ee802d192232542ed85a30546121c1dc42b59c0e00b43b082b51eb24e2ca225433819a3d5a9c5c49f026a011c01a82b1004a00ac1b98493284610cc14981d30aea0e3c3db87730f864e2c39b5423893e011c15880250e9a1d4c3e1912527170eb405f80b328590ad63b082b51c0e0fa417c8f5328460b0c08b801f002e00ac05f938b0109508e1b982c3026a011c08b8035056200ac39387c3284650cc0f8830f201150ce1f485990762127427554238586045c9c5c15b03da40223b0c3c305f23d4a15ace07026a011c01a82b1056a3d641f482f91ea60dcc9c580670f521d842ba838f280712547ad538b804a007c00b80bf010a05647619273818650b23b0c02b03a1136e08f876107610be601692be85c71b442ed42b5805600b4a2292d30eb61d3c09a938b086615d414981d2856300ac0fa806524e6392c1588f47040208247878f5f05c60f741f483e31eaa3d647a982b51c0e508c14982f903a615d49c542b585623d1c1048f5f04023c3c0fd8f2b03ea00ac6488c9505690b8e1588f4704123d7c1008f0f03f63cac0fa802b1922325426d82b5856a16940f882e31ea14e2e249837325a64e2c1c744db89b60ac47a382011e1e00ac0fa81cea57305649f544db805a0ac47a382011e1e08247af92bf1ea6381c0fd8f2b24e6392c032806101d20a4c14390710b32169c7aa837328463d6426d849d28660ec226dc4e51eb6125496e8f5d081a15347ab44bf89b64ae43ff42d98b16176a158c2d924e6392c0fa802d097e3d54a268293050e511c1588e07289e0afc95f8f532806508e1b9806500c2508c21984930aea1d4c3de838ea89f0ac47039447289a0a4c25f8f5505b249cc72581f5005a1adca048f532846500ea208f588563511ca26828705b207d40158c91192a03e415894030d463cac2d281f0a847127c03280610866124c3a687530eae1f0c3de880728461362a23c02b05b2511a9afd35f09b1513616c8308a88f07d47af81fd03da3caaa21c19b1b5d16ae2d381f0897f0b649398e4b03ea00ac6488c9528863d64a2384bf1c0e475c184830f1d860a4c14382bf010251347af81fd1e5607c42d586a302060654748544da4e6392c0328061005a4afc7a9849308661d5c403944d03521362a26c02d289712741dc44bf85b207d40158c91192a054c07b830d280612fc795544785b2511c1845449a2d636baa23c68f0d16324464a82a30d6e3c3c0fb82031e5644047af544385b207d4a20c15b061d508e03281f506e60eb41d8838b0b3211042ed83e71ead0b6616c8f0f03ee5102a04c3e307390b6616192731c960184074802d28461b4416c86d31e5607f47af943f1eb2510c7aa849f023e1d6c3a7877328120a4c1568e070866511695f8f52a81301940fa802b03a615d42c58f5306e60e3c2498e0702a65022a21c3dd0779508ea118f5f03fa510679582d11ea150ee06b80b8a84750eca11543f82b650f2a1dcc91192a0ad470382c3005a0a4c1518305090e4afc7a9943b1eb250f61f484eaa87749cc7258061005a10cc3a6875925a63d54a1bc3dd0771508e6488c95051a49cc72581f50056074c2c486a302063a44a11815728570654761542383ea0c42939c1f51922325493994231e8e0b5c16d8f2b03fa07dc7af94291e1d508e939942b192232540fd820104123cac7878f5f05ce50da939c1f528463d1c0a69272a86b007c00b83df2119508e0798e0700c207d4074802b005a07ec10082091e563c3c7af81f10b4e3d5495f8f53286a02040a7814b1eb23b0c24992dd0806508aa1ac2091ebe07d401581fb1e5607c42d38f55005a08047878c91192a169497e9087257e3d4c1b982930b3203cc703806500c203a4a1a8f59092604343a694398f860ec424e812ea86b00b41008f0f04123d7c95f8f5307d250d42755437a10e4bf2a1ac1f5093a50d47a39273a4e60c32a1ac0f31c0e019403081f501d200ac6488c9503f608041048f2b1e1e3d7c0f885a70b4a16647aa92fd06e6421c1d8829328674d643e2542ba4e63d1c0fd8f2b05c23d42939d2731ebe50ac0fa8c91192a50cc16b86d11e5650a40fb8f0ea86705340fa830ea4e707d40fe82091e563d1c16b9272a85707d4015942b1ebe07f41048f2b276a3d1aa15c29301e6381c032806103ea03a46488c952856)) (q (ReplayFast.packedGroup 6 0xe41e591248013002407a80f31d22392c1c8942a96530f6c04247bd87820f4c1e28f5f1eaa324464a83cb07a23d4c5948f58872300240a883910f7a5002594d2ad25ee1a8a3dec0f51d2203cc72580d728850e4600480f31c9601f407a8e9103c700940cd942c80130ac4074801f002e381c0048f5f03c60e447ac83d524e641c4594814b0f7a3d5c0729435010a3d4c1ec849325763d523dece0707223d6495892731652052c83880091ebe0e447ac83d503c6381c15880e9003e005c39e810b0096011400287531eaa36bc3de80d7010a0f5c7a9943107152ca6838927300123d7c1c88f5903c6381c0748ec320ce3d5c2a092d116523d4a968c3d5056203a4958873d00963d547ae84bb232d419e93980fb0312381c83880091ebe0e447ac83d503c60ac4074802501c2419ca268f52a0e302fc939801f002e41c4042814b1d864ae606180c9257141c605f808120e23d5c0688ec328323d72838c081004a41c46a180bf1eba4aac6d780c31d864a4e2aa81aea0e302fc838527380123d7c1c88f5907aa078c70382b101d200b4725804724e63d4c249873d2526127424f8f5507720f647ab92c3819a031c95ccd43255636ba949c3d5097d49ce72583911eb249cc016849d093e3d541eb83b8a4e700247af83911eb2078c70383d501d2453e95884be8f9b1f340335067805a1ed61ef8741884a0e622d1c403014d12ae7aa843387b64e2a1d7c0fb03110e461c88ec3075e392c0ca8e911eba3d440b3870d06bd0ebe1c880fb03190e460f180091ebe381c158801f002e05642198f5707a60e4472583af1eaa3d742a884ab010a035c6d7819b1d223d4405f8159006a03a40b392c305860d62255c0e907c23d4ca18940325b90ebe7ae83db02b212ac8a7439182b2007c00b83911eaa0f6c2598085035a139a1c8c0fb1d2200247af84331eae05640f18e07006a0ac400f8017005a0e447a983e127d602146a180bf01164b5c3a380a708060e621c8c0fb1d2250c49f18f5a83c7381c0998063027a04d40a0813f1d86392c7ac8f4701f63a440f18d4301160ebc7a9935b1eaa0dcc1c88f5708670f94a2343af805a324464a83e125724bf41ce84eb0d6e049c1864391881e506c3a387bb0721078e70381351c9604fc7a381411eb204f47618063026600247af8025003e00ac06e93eb07b60f841f28f551ea63d5c1b982f92862078c3e287730723500c1c541e386e64fbc1d78f2b0b324ed2004ce07003e00240f1813d02823b0c9398f5883c700240f18f0f1c0e007c00b83911eb20fa49398ec30866021406a942688670fa415880e90056053c0ad8e4b1e8e0a64084874d0ea61d043b784330b460b0c0f645a381d204243a68759023e12747ae84ad8a9e1392219cf2b20124a4a1c8c009095a381c15880e9002e4ac4085874d0ea61d043de85a325a2100c2198f53079a4f3c976839107163d542ba801107ba419c88085db1e5616640f087b50296055c80452d18012381c25692b10b46009405647b59d86030c9318dae8b470ac407480bf01c24fc47ab443381d24ac40858757100e12b4158801f084a3d6c7ab93f107a214ec05f80d109b244ac761849d0296392c24f91971ea9002670384ad1a8600242d184331eb205049ae80e9056200b43da92f525a21cf41e393f987723d529aec2b101d20f041f394330e794bd624e8d43001203a470385a308663d640a0810b0e9a1d64348868f0d161ed4a0081231c96041408f84c7058600ac8b585ab1b5e4024a1281571d851ed6074814102161d4c25682b1005a02fc9f893cf1eae3d4c2c385df08c60e6a219c4ad056203a400f8017005a0fa49568f530866392c09a87b5010a13ac05f873d07863d542558f5c8f6b04d4158815927f23b0c7aa83c325e910ce1f484ad056203a400f8017029e021405f84330e7a0f0c9ae8f54886703ec748808b002e0fa400f814f010a018c09e813f1d863d1ca23843301ae50fc7ab8daf093a12cc7aa83730f69168e7038c91192a168c09a8141027e392c7ac8f4728924bf22d1cd430b4602fc968c0c11b5e1d8601280b88b47350c00480e91c0e12b4158802d0e7a0f042d184030ec20f34a1047619c0e350c00485a3080612b407482b10e7a0f040168f5928420f0c9fc8f54870b100c1e08575070a0e6c7a945a3895a03a4158873d0782042c3a98749004a00b46488c95014e002c04580891d2236bc07d81030202392c35185a31eb24bdc7aa83c5259a3d5a2d1c0e905621cf41e0810b006a00b43b08f550b460eea004ce0700123d64958c4911eb512b602394451c950026703802d07d23d6c24a8f53255a0e741cc857508060fa40f18f0f1c0e0ac40748c91192a50a47258135095a05640ad8ec31e8e032400444ad9c0e325464883e92852392c09a840303c63c3c012801f002e00aca0084eb017e451425686a302024b447488f4701164ac412344ad895a3d72a14c14f28474bf495cc4b509d549ce1f492b88ec30f1ca1142f9886a50b20f1ce0703c600b495f94031ea5078e70381e31c9650a4a2292731d86052c3b082b101d2007c00b82f90e7a3d4c05f808520ce0f9c7aa8f5728624b72a14cc91192a050409f8f591e8e50a4a24c4b5287d5116015802d00960124a278f551e56049c1ee85a707794aee025873ca4e700b4a228e0703c6392c09e87610562) (q (ReplayFast.packedGroup 6 0x1412a2ac03f00ea00f4039830f056d4d4694082b886fb00bc1be9350a8a7068c2b05447a88e1baaa28c3f10bea47baa27c21d0bbd513619c8613288a1e749844acb8c6e0d141308acaa8970d1412b8221227d512619e82292272511e8579050a88b07141119320a8870cf4375886b209a1b0482885ed267550ce0b290fd0dfe17b42f5867f10f140fe12f903ea16b40ac85a92249eab191405a8f550df54c962419324a6030a2419950c188ca4302913d301215e489a984c275067e4c2208cc047023148463719210a4831b8c92052ed879a4bb225fc141097d4fde1e193f6a7bf07f49ef42a582a60a928d9c51d2365451e3719146a293014c8a447a78d821e9a864c61521914b2e30a92caa7cb0cec9f254058192501221bc643086d4a862f492a0a4ff18c493f509b8d5a426a434c20b10d14d463269350a6d304fc9b4508d809e4232123c13f048d042e09e810a90f7145c43d543187c213aaa01c0df28054fe60a793f885b3085c16c53b5842e4ed2210c35308414ab61a792aca593085c964540782b2501a16ac14905a94b1e10b92c68b5708442d553638ab64d8a978c15325e1219631f8864a85f084c0e8528b818e4a2a943c0d3250d49e60a692788b3f1af42cf536187ae4d82a16c3e127011da63648768a2a706d48a9508987ae4222839c03f20e51e9e3d39050a6a31b249a8542b833236faa14c357263d4bde14392f6a84f43644198167066550963d2881109f52d5e0a08b56a8471bf443b86eca53f507c2d645e18bc2179c94f54218da216d2a0ec0b50c8e1bec44087890fb6094c2f9843ca82f0fa42774a37843228daa01c21304dd4fee10981cea7f312d409652f58a764bd29f8c3990eba0e729f7c6310ded0b661f182d8a7d7011c09d873aa41b073c90681d0a7c7014401881eb02514f3e06d916aa76b162c0e9527b81da050493d538b80721eec39d800507154da614c810e8f43086c3d0535f813e0274307535d81ce086c3378268a6b71094a0f52f7850a00c20b8c171006142360a5908ca5eb0f2c247840d25db4d7c1c551b58dc646d296bc16b02ce434a968c0d9016d4b3e1f68418a19309848cf90c90cb14b2e12f8656a58715c42b7869d0d26130495dc3d907754ae631d824e8c6b159c31a90e8a56318b49b452ada0fe1ad4939c5ff0ded41c644290fc9fcf142428584830a693d4e0a58f530256122c2824f5f90e620ac2c04f55992a067a7a9c14b1e574f6491c850a9d23120c2958504992b1d944414c919bca3fc421a8fe6962b19242d647bd838a3c3a3a4c13525951d0683e93d90d450ad625d812a85630534169812883c74494008c80309b90026004808300fe004424e927303c6392c0798e07056a4ac415842b5878e0ad47aa42b1a0e2078c72580f31c0e002403f807b056203a43a08f5500961cf495c8ec3035e078c72587411eaa3d74838804b01e6381c07482b10e7a4ae42ab8ec28e8300b400480832896004217cc7452829004617c8f5903c6392c0798e0725620be47ac80111eaa0ad483881e31c9603cc70380e9097d12ae313859088670a6450e43b3805a0ee21c2c57916290be600884aa856b078c7258009010600b417c8f5f07aa0ad217cc02d03c6392c07f80fd0f7a3d5c02f907101e6381c07d8e91001201ec07480250422085c10e8f2b1e1e3d1c14c84331eb24ac408687530e921dbc9ea8385282a0f346a192bb1ea500460f18e4b001201fc041802d1922325400883c707860f247ac8f531ebe4ab4a1140119eba078c72580f31c0e00d4158804b20e200240088f2b04163c3c1078f4701f63a441238753224a01ec01292b91d861d0417c83b31ead1d060f18e4b01e6381c01a82b1009641c43a991250e9a1f0c004807b004a0eb41b98f53258650b2008c00900f60094a16800900f6009400882f91eae3d741d994251d850ece004807f00f64a4a008c1e31c96012c83880f31c0e00d4004807f00f60ac407483b300220eb43e287c30e9e1c9c06180c71d863d5c08592b11eb2156c0d743b3809641c40f18e4b01e6381c01a80fb1d220024158874107660eb42cd83731ebe3d4c10b821d1e1e3d1c96191250ea6091a961c00900f6009406380c11eae350c95dc42501591d060f18e4b01f63a44046804b20e203cc70380350012020c15880e9005a1f143e187250e4e0dcc06380c11ea63d5c3a08d42a0e3078c72580f31c0e002403f808302824fec7ac41e383c60024041849d00fe41c4939c4eb1eb1453e08192cea0e3078c24e8009010600b424f93f8a0cf10441c8c08920e1078e0f18f470722419c761800900f6157c82c41e383c649cc7ac813b01d24ac4085874d0eb20bd49398f590276045c00480e9023e40241088f5f07aa453a939d0671d860e442ad8009229b01fc03d81aea0e303040534391a0ce3b0c7ab839102763d64004808300fe1574277475d8c5e16421c8c39103c7381c07a8e91001201ec0f14391a58600d40238009056203a41c89071041e082c1088f471e1e3d7c14c83d322990e461c8875ca0e300d4023811700120ac4074811f24e640243a3821d0e760f4c7af4391806a0ac41c8912520e23d4a939d0671d86002403d8025017236bc0cd941d1d2205dc6a194171eb541c60048083005a0f4c1e28f5f1eaa0eec2e59408a0cf002403d8025285d07760d881dc8723) (ReplayFast.packedGroup 6 0x2e42809c1651ec127d6111901286e30dc42fa8aa1297a2e3ca598b9113ea088c30c8a41067218c4984944d0f462e143c087ef0d6608fc0e085910b6e531c32b54bd8bea2e3ca5994af172152ce1b885f5154252f457094b3298a27e2a63c6391621531652086170c764f9c3d187ef0cb2110c58854c38eee1ca2a60c443259d52f6a5983710bea2a84a6083530676099ca5e465187121ab42b283ef0a2a185c41590cd107e40343288418a98317d438d54bf84520c6a923c383014610aa3eac7d5248d52f61af8f5090d321a415b54bb89061a8aa5cc63f21d1491e28a9246a96f0494271815c851b0a3401854b5832e0dba2d9c6d10b6552ce2fa89f58c9e27d2a58c39d085552be31884209aa735542068d52a9571e0412151f5964a062a420c63b0f121fbc42091f521ad51ae3c487ef049a195c8fac1d923e94c46114825f26220c5aa12c64d0d9216ba858c70d1eb93e7e07a811489f7145427d45f58e2a099c2fa4e5982ca21e26f9ce591be63e7a74cc51507de42c2655c165153930ae955818e96c709841b74b0d8f4a204454ecf61161d1ece19d82230f6527cea3581728beb0dc4a5587130e2a452c4f98a9f13ee2a742938509295a0fac2fa8ade953b1c4c54f8c2b16cd27ce38a871322962a744f9822919562d8c0b2942b161932ae4f985270a120ffc58680bd295d30ae38a871322963a623d9c47902ca14541f79425202517d619d863b04521b6c30b8c2b0bea32ac3d9836ea95f02d46db4c2b8c2e18ec11486db18560c6c3d187810fde20fca378405880a196274cc1651d261c3474c54ad8a4e4d1aa53d2ef294e1642a55c37102be1c4c38a8a9f13ee452c11491bd0f461e248f78b0ea953409c8de445b88b60e72a53c3e3073152960168172a9470cec5384f9b86ce3ba26abcf9b081e355a834c62b20d1324e28a8c9286e30dc438b8715172152863679128a93f0d9c7a554999d9a36d40cc8e52a91701fc03c8264a573159495c548381be02b2858d0b109f550ae8f78f6121be1e1a95cc61f28bd3e56312883e947b0864132437186e228f27b2c3671b893d8e07d82b09cb33e7c24884951f29384e6dd81991cb138461b28dc59cc206646e24aa995523b5a6f9ce11091e384a554d42b1cb50dc6389914b06e127be0ca8e5886e327bc0b7816715520c8c19383570e1a099c1b894a31ec64f5c094814b02923b3476584911be53d8e1338713293a0bd4386906302ea0adc4348a611caa0b1479643718e261c34133815f1e9a2f248b5948306e21ebc3d6878921be2c3c7b08b6313c6088405a92b89ec311e41f884fc995b18e46564aa984ce27bca4582891ed61c4c2a785530a523da47b38f6522e612442478db11c123d840be817b232e0cb46a28f6325e6104421a8aa8a917099c7b5948b0a5245cc87c94519b62066472649ef8e2652643868357294252044f74bc980f601e418749ef8e265264386835729421c2c13386e3293e0a0c199821f0bfe18244f794a320c606b405b8b67171a27dc58786190c7202d436c8bc928a1528e1b28f5c93df1c4c386949f0e161c1c1338f4d29460dc43d787ab0f12418c8eb820f043a16bc58791ef13e6278c4f786d907e2186431a54a3834606340888113061e01ec05b9482a93f0c24a4e949ea943099c1a68309293a3d32a4fc2671e99527651f82f714c152661338e931ed6155c2948ec5032e06546d8883d1c99520e7a68db70562066472a54818a0e1424350860d0665449e1a28f469c47125471150cb8fde1962649c6ad0712324c27dc47907de13ea841cf7f1e920d9c7694a3d947a1c6a649d31b0b012e06158812902260aea5b2c5f70c0610a251ed48104ce28f256ec219061d28f651e815f06a205bc64992ad0d6a4fbc37b85f90c22420c8938b8116ca2b7423c83890a2a0fbc7d98f6f09f608e4865512784c2449c5b48ae1071214547b7508385060e7c56083a1005e46d4040808303a2420c15c512784c22d6c56986d913da18ec110948299272e3c30c8c93068a28d45148565293d324e13086191926323c5b48b1128be27e251ec35129320d44a4e8345147a28d445f88c10c3215948938a29293f1b644da945f143152761a892fb03aa527451e8b81038a27d4787549d84c23c3ca4dca41038a2e12a4cc2830d6a49ce9398332a92f18ec32b5481a9024ac438d54958326037c3ee4e5f9b863b7c0cc8e5ea90711e428a83ef194e520aa49c1cd006117d60cb824f195617d21bbc377073152461b0832ea9173b140ba948aa91f019c3f48450a91b16442ca83d706ea18bc1cc548b9ed2382476284910aba3d9aa44ca4105ee298aa43c15502291ef61a287bca90b083c0f75483a16213eaa40c3510e3551fe30985b92652208c915547d829e04aa4fac26104ae27d27cfcf9f1c2a124c7cb547b81ce09ba1bfc37f0919429e853860d0a1151e61a892b0a8ef4d542d28590a8eb17742c8534fa69e020c1f19474a1db43b40f75475839e1642a39d31f0c0a3ffaa38c527218d51be30c8242a8db10ac217804121b151ae014848ca8d31b6423c885ca8cf4d1480b8334a69f165c9a781cea8cb43a44275463829a04aaa30c5b70cad517e3238257044251422bec61b0d4e15f286ec6a1050e437428652cb8c764b2aa2ed45726ce141c284848b28b70ffc018545983d606faa2bc48907fa))))) (q (q (q (ReplayFast.packedGroup 6 0x120c92e480d90be203427a555190fa409c984554f8c8e0fb4874458f8c4e163aaa6c6a1051a0ff4286554b872a0e02a2dd45728b61412aa4c87d218640aaaa3c16d07fe14322d0c63d0b4155169a981eeaa870d0c938485b8682216aa3ac18d032602440b9534f839e4d3ca3a55418a42458a146c28b05194c5e1c48ef287434c5c1d083df0ce554fe3598590aa7b1b2c351553ba7ca1deaa9cc6432a31549e3129526aa6f02d46e4523ba7d248eaa91d5230e1d54d62959080a3fb088412b91fcaa67120c295850caa63403c3bd552f82de0ccca96c60d0a1554ae37c9520aa5300fc01e82beaa4f190c1f692a4aa4b099c7a851d9a2224762999c6cb2665548e3258720a8a35144762529f8c924a7aa90c6b52a3d439e2b3864103b6439a94fc5c9253e163aa8fc71f245318a437b44f782ca48a427b551d9022209a4f3c26104ae279aa8dc5331f05510e32186faa417217c86f920a8d131b5c34445e18bc2510a85ec6192179508e32286faa6471b4489452a187f23f9a344c5f10d12217c37e887f264517c62f892a090b7508c42d4a2d86920d1451655198c460d2499d551787c64e02a8ac3e109dd544e26284c3090a0eeaa88c20d04c952e62b383f1297140de1a8816f206d543e1a891c2aa1b05bc90c550b87f23a42a84c5050d2a1c3a8aec51722ba3c2aa83c42f086211741ce487982ca0fc4114833b10f15416888836caa0717243395501816a46b46e454ff82de0d5c90c47f78fee48828ecc34923b150ae6e58e6703323ba272ccf611cb250ac40983670ece414a72cc3f11cb153f6083815f03193dce29f8f72a9f70cec18b54f9868a3d6aa7bc353256153d628790c4a9e70a040898305057553c632685aca92f097ca4b484990924b3aa62d0271051529e3f7881ea927095c31d8658a7d3010401f8596a38f15b48e3523ba926529a8e3d1b50506121490894a702d607348a251798d96130284dd3e907ca471a682c0d7016d33ee23c909a994f4e5c8bc4bdf95521c344f2ce131da5226e9eb8aa886e30dc4354889b0e2a27945ef845f0c560fe421780a3069248ec4fc4bdf91361c541b88ae117be2a8419e86a90c421484374886b209a21cc36a89f9045246eca628b1097bf0dc444d871513ca0d243548ae10c4214843748873134a269c37086d502de470c883834d14822b8458883ed0f0227e412b82210236512c11f8ca7170a0704333865f0cda19c496885931a0a2f7ca0f843519f553be245903888fb08a423e54c58c8e5312a76c45f29af18aca55c3f9085d48ee311919f04ae0884a55887295f705bc1a6818e93cb0dc4354923b11361c548cf88730f122794110825723de2beaa6ac6d3228d48ee1b8889b0e2a0d2435485170dda21ac88c88730f1211e4a6b89f904ae445491d94d4a9af21ac88c94d6a9d71d443f254e9829a13caa56d41f0b1d116e217845b0861437686e86070d45437614290dca8a74bdc35151bb8be21a1418b5175a8a60dba80dc28322e9226e1b886e511361c6a52fc43f2191226e1b88a5f11360cf4354901b0a4e46ec5b0501b867a1aa4a7486ed10e621ac826901b16c227c419e86d5045252fc18b815f0d0a52b456d86210a120fac41f8647161553a635485210a2e2b6c5b0934702be214ca73d0af233d538e73281951d4d53161f6883ea96b066c6f35471867a1aa48ddc51729c61bb244dc37114be226c29391bb28e227828ddc6a9067a18543758877206621ac82694b510e5423e8478300913751c4354833d0c2a1bac43b903310d6413443994b51132226c4f0945d004e539c4e185212376273c05e84431bce065ca6254e7a68e53960af91baa96b1e24a5a54e390d6406e8269119067a406aa6dc05100a616d2a5ac25f0c7652fca5a9264a8e31aa419e861526171bac435904d2232406e28b901a94bf0dc4354930b1536297c8cf886b22320d5ca384a5f8d52467c43b903310d6446452f9471a9b651c45b054db8a2e43145854a5f8692297c38689f104ce095c1b582f729b628eaa70c08303dd537e8b090c4a9bb095c91a54d982be13daa6bc5172441277e12b89de8beb145c35486210be9106e1f7841aa6170dc498586a9137a097c8cf822110e61e248f78a7ca98f29bc2218a7ca617535c29390c729ae149c985861506ae531c439878929b226ec130822123de292aa6cc6150a4e531c43982f729b2226444d94cf136153663f7861504be18ec32c816f0a4e5364a408443069a2852a6cc52702de52b4a40834d1419535e98594d7238221ac88c94d913c2145c86289cea9b34704439878904be099c7b48517246a2bdaa6bc6a90e1a0d5c13394d914aa26ec130919f0a2e11e431d94d6a9b30bdca6c89b106920984a6dc34d1eb9536617b825f29b2289c1a683491eb9536631d825f0c2a1aa428b84790dd2535e439886b10ee1e2488c903309ee53541a4836ea9ab065c27a85f3049d42de85b8450a98f1aa43758337298d534e0da82eea9a306d40f748418c9a2102a67c34d23855336365932ea99705bc9a35453a8a61962985c6a92616467aa64c16f2655531e0b79480a98b3fcc2af8f04a97b0da477454b3806a00e424d47bb8fca1eec1c654738c5e164aa29c43f28a548c6144835724624d02985c87720664c2aa26c35728e54c2e1a4930a8beb1ba44359119104d0dc62fa83710e2e) (ReplayFast.packedGroup 6 0x1b5c95c85e0863f1ad418f8a9f133a2684a6748618a36125a18fc6b513ee407434790d1063e2d3435f86ff110221f43c4902710c22d9caac831b161e48fc7aa48618d6a0c7c5a686bf0dfe21f486f8cab166d0c7e35a89f7166e0c7c5b38165153a1bfc3408b0d10c12a7635a8b3710fa437c54e431f8d6a407486889f70d1e55649928b0f16ea0c7c0d48f54863f1a0418f86fd110a4892868c6b515be1ad42f089f721a22c3a24bc477092d43461f6957d20832204912449b88f20e2428a849a892f133c24b503f8dae190c1f692a290931104424501d8d6a08844fb47d587121f5490f4841899e2d323efd22513c109ae35a826b0df21c6a395d225139d13e635f901c84d71784347868b29fe1f7caeb861b04d613e45748b0b15fa566457b8517235e21cc3f789cf0c7640fc4208b0689f309acaeb81a915d2147488a89ce84d71784aeb861b0d4a13e4599826b22ba2d82135c26b09f22a6c32a87de89f309ac2f095d70c361f7ca7f86a50d1e13e4542872b2b322a54820843b88762a2a395c61b22ba2a4232ac68f237d13e62f095d70fbe1a94347865509f246fc3958b208cab53fc3ef95d70caa178430d86d50aca1a3cadf8b272b32517c59046558bc2186c352868f13aa1954395c61b0a3a1caa21dc52b235509ae2f095d70c361b543ef94ff0aca1a3c21d826b16662dccacc8b6113e23c2c1f8864721a109aeaeb85e10c7248d405a824f84520cf412f913904d6093a91ac43b0bc2575c30d87df29fe1a9434789d50cab45744f4959913c110eeaeb94ff2bb22ccc4ea84490c72178435b868b016a08a432a85b708764e4a32ac61b0caa213c3c29234abb31784aeb861b0a3a5764395c4490e564bfaaecc9f12b8e575a820c44925fe1cbc82055d78d6a5756ae98b36aba31b64a2f47df8d6a57444fb86b52ba22c3c5c6863b15be110c1f680b508721f7c3999234aba356fc5998ab50d4a2ba431c95cf88864322adfc6b52ba553fe35a871aa45f148480690fb0de146ee23c850f2669178635b89eb2b7e1adc1a495cf10d6413488c8b2b0bc22d6491795d7152d178635b82212b7e0d24ae7886b209a57445c285e114b61a3ca7f8a97297e46ec0af86d520722b44310954f1601574635b95bf0d4a5744ad4d5a910f9574688e8b008bc356fc1a486b72b7e2cac2f095d52ba221ac88c95d792f225f45808f0b299e2d62aeac6b72b7e1a945c295d510d6467aaeac6c10d6e403c37d864316011786adf86b70d4a2a5c19e95d5170a1b042f055d58d6e56fc54b833d2ba221ac826909713d5574e1b88720aba31adc59595bf0d4a1a3caa092950dda2b445b585172b322d628ecd1d9233d573e352919f2b7d57361ee82170bbd46c60d4833d23611436295850cab97430c90245a1809601242d055c98c0a1c3a286c6910d1e0d340b783330c1a1432ae3c51d2b8b06a488a55c3895e1392ae0cee71ece5686a458794903f568440f5365a37a0cec12b9364ab7f1adc35a8b82ab7b0ceca1952cb90e61fbc96555bb8df20dc29bfc5b9170508ce119841c8b8b4dfc2e251b7835246da98dc8272636487a882d4f5223220642879104a08f06a482355b981c609baa09c3e7282532b61308cacab6f09cc358885cab6b097c1b755b3a1fa56c643d887c837706ec17755af8c6e43f2ad6c3f92a6556ae0dd81eca7bf0f84020804d01b228da0d8c1b127bd04360a080ed021956a6861919eab4f0dc438e457d8afa43ec8d7503b814640eaad2c0eb0e79539ea738828ab4742e49aa85ae83bf07dc0ef439387ee0e4aa97c3512a5d52e636c94b8a0d31b84834527f8c0e49faa81c6272a05563e370920ea43f1ab490f45a18d7a1682aa0c6a92a814036356900ca8b30a2ca2c522b8c3e48aa431c35102de0ccc348958f10c54bae17a92eaab431f6c8f4559f8c3a4b3aacec6950a094a7e367929ea9e31b24a78559b887e10ba8f8c62323e1566629391aaab1b0204ac6548da2a65232acbc37b1d21565631693e8a59f0e2496755938b92164aac8c07908d521261f68848a59f1104967558f8bfa1bdaac6c07908d91cb685790968cab18e42248654887719342d794f103b20e8c129843b0e5a1e2aac5cee703323722394c8150e51562681394c584520c5a656c6171959152e0d4854a8faf1f5ca62887caad3149424195690ded561e1ba839aab0b10fc339558388921962ac0c44d0c2e1962abfc6431f29540e3249502aafb159430e957b8db61914114883ea95b1924a565433a2aa40a4a1951c988862baa086d1c90219077e0d881df038d5556aaa87a2aaf3034c39b45e184f61782abbc2ad032555d607a94868b9b19242d843b58b9a1b3c32483b50b5948d612c9234aae702a41fd842e872b18bc86c8395006155c636784c4aadf05240964395872a10a2ab6c6272ad71adc91d520f8ade483aab4c68b0989559e32486cf0b9216b28f8c34323e242bc3785565822a01fc0e954ef826243e4a775563843241da1c9c45d072610a2a3bc68b28ed52b631385c92959483e241920eaac30fe49f7955f8d1e14123d3c2230f4d52b6a5685b0aabb0f64235529f8c521acc94f555ba5fa04c2aacc15f2071555e114954ea99b14aca66554384460d0caa190af062d555636d82231f2b0fb47ca50cf88de433aaa9c6b5069e485a905c6d90df621fc905887c90bf)) (q (ReplayFast.packedGroup 6 0x1c2274d9393d2095c6c98e1122da42c2708cdaf0252522c8584daf9c2246ec5e48a3d1c9606646d74e118e1a38428ddcdb90332395a6c9c9e904ae3b0c8b68d92a34f0d243888b749b27364c05a8afca333088412b90e6870f0e1c5ba91a1069246628d0c6a9164d46665ba8623233146765ba8623066e0d3451586ab233346748b84387870e1dec1a892b116d64664515944b13d146661a8952aa3234ac45b581c52a4228aa859c63f2165463637a91df0cad45c688e8afca22b024401851058dc252ea881c22329f51cfe13d86d50e7e21ac375510196ee133c5a750d181e200fc01e82bca15f03c49818111252e410a829c1cd20a541961ff83f92ad5414e83985b52b9a16ba80ec42706dd3ec62e49199291a16ba70dce1b092a3ec277acd9b086a3bd20b1c56502c5401e31c922c90a70d0c42990af22713d5634384fc8ec705941f890530ec6437c81384fd0d0e401a785c329268939660d48cfba33e44448974cab87ba0eea374c5650dd12c3636d955694eb06dc11848bb8c56117c1fc842890db18ac21448618c1a10a2426c15f23990c6e19e831a9093145c8d7481d903a152406780c90485207606980cd04851fee19e8a748fdb44648d3475fa9ea1cae23794428de3472455b46e98c3e046a35ac1d90d691ade0b7952d20351ad61d1941c8cab0cf454c45e1a23a29f22a2c61b25fd08ce2f9823284d7088418540f181e21a94ad4844704d5143628b90151022478a223d11d0e55106680787de870f27a4807922484d70e1c13589a5134e2a8420c94cf16d110661358b390bc203c430d86a50a2e1ba413580f1167221ac88c8f0b16210e1e13585e101e2186c352833d070e106459c930b16d110ee87e86ff0bda4a3220cc0f1067a10ec078833d0bc244e420c886b201e145c3ef443ba8662c8220cc0f10bc20cf489c886b209a403c30d86a5067a10642f690fc883311ec18b86430d0e13dc57b438781e20cf413585e1227221ac807838713f244744e7438781e2178419e913910d64134135861b0daa1594352868f045221b4a5f815f20722b84aa78b1084d717840788387087609ac19e913910d627a4826843b070e09ac2f080f10a8a2d5419e861b0daa15943478229297e057c81c8ac92a9e2bf2135c54508322c8407885e108760cf489c88750e6221ac826826b0c961a3c346844720d2087caac831a888f2ad428f904715d1106607885e10876151420c895512ae0a4c3528af7067a44e443b903303520db41b782050a3a21d4398886b209a15248d884470896135c89287990602088c8284419887603c419e85e1227221ac826826b05261a9428694e5067a44e443b903303520db41b7820504aa147443a873110e64334325861b2b5a54cc20c8901120a2a9c2a491b1088e112c26b91250f32088ca23830088330fac2fe861b071248bc20c85b72b09143621d80f1067a178489c81a910ea1cc428e925110e64334435861b0d1e14340af9039157a4b3c578450da09a52fc4ed443b887619541c380f115d214742864655870e2bf221dc545070e1784078861b0daa159435286910d6a10ec5aa8a950caa2b2429083ed0d6e1d7c3788873023627a23afc33723411ade36a821f13d2553c1a4886b0de110ee35a85450bc203c430d851d235e21cc43a90cd0e624b3c35b8a9114de1a3c0d4925108751ade2f080f10c3614748d78873219a4b3cae389c304d618ac07885e10a3a46bc43a87310a8a192c0d4925113c21a3c34689db0a5622ec99946b58a8a0e1c078868f16422c9c54286b52b8a275235ac51f237e2ad22a2c3870bc203c430d86d50aca13a42a283f10d6a46bc08d88728d6b15141c385e101e2186c35289d5237627a22a2c38701e213a4286cafd2b8a273a274c5130a2e2c9a1c3c71504d50c7e785851722e103c613586b5063e2e4438a86b5070e2a7c4fb831f17222cdc1358b75035203c45a68b0d06ae2984363811d09d21fec3b381a1016a2c3a078c6b5070e2a7c078831f0a1a2e421c3c6b5063e2e44135831301e227dc3258b370bc21adc3478387169a14ac99983590a8a53349b0954723562c3c05e8adf016a0e246ea4545858609ac35a831f1722192c0788b4d266614ac38a8b7503521adc14986910d1e1a2c8ee85450266056c0a7815505de3b5c2658e4520ca4404075811f1e121d7c104879b060115168ee826b0d6a0c7c5c8864b01e24ccc2958b7503521a3c34584ef282e46441ed8f09170e3be4265859b05c23b021c3c6b5063e2e44135871516ea06a40788b370bc21a94347849d099e13941c391ab15be0e2428d886124a21fb440d438793ee1c34587953724b23b9a0b1c3890c3a146c42440f18d6a2d9c0788a9f02ca27dc1148b3708f2396458740f18d6a2d9c135831f17222cdc078871516ea058c8828b0e82c71ad45b3826b063e2e4438a8b7513ee2cdc2668b0f29ea058c40785410fb647920b1c68f0d1602d4a7a880f10261f6c3b3918c81e31ad44fb826b063e2e4459b899f1336193c2f086a5169a2c341ab8a6101e21c545ba40f1823a1b1c23c86d90aca143c26781a9220633ec3fa87fb0e6a437c3f6885d0ece20748629221109a125c078827d034215140b183f3070e1c8c05887e108a52c365a689f7166e1c545ba84e504ae133c0d495c0953b01f496f431f8d6a2c3c18f8b6713ee) (q (ReplayFast.packedGroup 6 0x20a45b9424f95fa27a4127815f06361e8c3c483968637001c54a822906350e5e003847d1529093e1cb8a2b01e2093a1cbc007152a2e045aa839707f22b24310922713d10e5e5c08b550a162c9c347824f1456001c54a827b84ea550a127d1a1049e068c67d89e8849f001c54a83430446188c23d863f04f60e5c5c08b5507f22dac2448623000e2a541a1822315fa27a405a864704ae093c2038b730f0e18ac3be82430146541a1cbcb27000e2a541a1839688f72e045aa8007152a25a44b28483210240e42858afd0a562b241fe83ff16ee4bdcac7903f0ace2dba13dd1a1000e2a541a18b2704f60e5e5648521244621ac3118007152a0d0c2f1896315f909ee0038a95068618fc5c08b5512d236bc13d802709121a54350862f015255cc0c7818b086210fc15982d505560e5c9f88afd29ce295c17789e921da191c2e490c916e509ee5c08b550912122c23a8b410c46001c54a834312d2259401881cd0c6a18bc23d8597232e09ec52b8131023a1b1c39f8359182909ee57e827b0ff227a405e80b51b822dbc36183ab094a361c0ca8d969b83193464bc1eb284118d64b4896517022d5424584890062073459386a10c46001c54a834304461b6c564923b2ada14842ff8b7323e2488c0df8a5710d607ac64b863516dd36be244848b0bfa419231fcb8116aa441c0038a95044625a44b290390a0e142c56483fd07fe2bf429a92f7261e418452b8b6f20a2159c31f95549b274c24814915097032bf413d8811000e2a548098b26961b02a421849678aca186c87291388bc71a0c33b867d0d0a178a4b1cb0d13d1215e2b7856d0bb5106e310851908351a0634087a30dfa1fbc442917116ee1c445b994af159220a66568afc8d031a0452b80f1000e2a543d8833b237a057c883930f295e0d4c210848915924ac42fe8b27073e2dac28483890e1a3e923d8c0f10e330d4ca8f4681800e20a454a447b8c46001c54a833d16ee1a045bb8007152a1c6418a438784460d0c18ac47b062a19ec94e43158df619d423d427b84f61e940039103152909ee3d28007152a09ec18a91bc84f70e1c5b98b810c320e1c5b98007152a215c3d8878b12ce258c4f4827b04ea18ec12f949729260dbc1b59265049a0f4c0fe80c70286423a6a1c6150dd5325e1f68afc9703001c54a8719845227a21c3c38713d11a063218afc870f001c54a833b11061e9443a94c50cf61a048cf942316ea1c445bb430d9022220c40986fd08750bee84b81db22660932139c21d0619090610b81d080130a3c1168334800f090452b83870e32001c17b8a2b1b26090417d83870e32001c17a8a5705ee28ac07882b922a607048e889e904ae088400482670e222dd4311823f0ef61e1464b4009801247fc8044007870e001c38c8333045e182430285ff065e0bec4f4825704e609043718d4314562e045e48a3d0172364c0048e111d85364e00383330bfe0d242108b749703001c1c382fb13d2095c38c832f1702469c133870d1e992e063718007048209cc1c382fb13d2095c38c83330bfe18143048d43145603c41978f471da24c0c9688b811b5d350e149834506123a6c7a38ed125a2065c6dc4719800e0e1c4f4825704e6090452b8291050628ac184834505ee3a6c7a38ed1291606540948e56870f27a41a68a2b06a22dd4355824114ae0bdc8ec42fb85f62ddc8ce835105f7090452b800712d22594a48828314560c241a282f70e3a543ca8d42738482295c003896912ca068c1c38b77243a1b045158309068a09cc17b82fb06a2543c6588b550dfe2c9c43e86b128d10bee17d8b74870f090452b838716ea0d4438c8a2b06120d1417b871104ce279c7a3471992ca25a41a8824114ae001c0788283243227a4388870d0e0e095c13392111682496c08e8e54870f068c4f491a119f50bee82291112055090600389e90482068c17d835724a648641a8871885f70e1c4f4424185f6001c4f48257044225a44b28d4306a2543c9298b5516ee19149128b27110221f423c87810f12437c203819709fa46440c785e5014609026a1c00716ea350c515834d24a61c726a1c9e904ae088481588730f12325e8f78afc85f7001c4f482fb070e0d5c38892190e332dd451586ab19f50e1e5bb864504ae25a44b2838716ea543c5aa90fd164e21f444290df2066209c1b78ac9068a52bc51543878c8a44bc67d87ab0cea1c6217dc9e904ae099c76283570e3d001e003816f16a9001e003835116ea0d3451586ab066e188c57e831f164d001e003838716ee057c17d871116ea188c8d38cc30db227a4a2f8afc90d3370476c81991cb90bee5b9826105f628ac1a2952485f72dcc13086190db2486c4f48267043e18ec7a88c9706922dd4a578ac91d322c9a003c16b02ce0e1c5bb86d912d225941948323064e0d5c52b89e90442095c0038b7304ce186417d8d93068a0d245158b7501e252bc56483ef21ce2dbc32686c920c20df40189053037e0ae4107928085f705d417d83451456113e07882bf057608548eb42fb94ae113c03c8bc902520bea227d059035e3d1c0a582f7201221a45154007870e2ddc4f4825706ae295c193832302ce193c8d3871116ea364c0bb8175000e41640d7814b29160bee8048f4710d20bdc51540078c46095c36c80bf1792038c0728c8f1e8e3d6c6a18e071eae517c17b82fb0a32) (ReplayFast.packedGroup 6 0x1604349869f0d1a08641068d9305d516067688e110e2e26140038ad30ade2e24768861f134e2694303856d0bf215cc34686f70842357c1a88a4103aa2da455086af038a088c639851115c210c45888383297220942c04ad38bf23b443468e11130a1bdc38b856d0ae606141a98a4103aa07146318c7318860da429e8c65194e31c24c2cb9315a615b47688e110bf21c5c5b6868d0dee06144c28d5518b126162b689851306357c5ad850f16592e4e2b68ed11c221c5c20b857303a2075403f8215035e0d4c67d4ad38ada3b4470885b70bf2180438b8b6d0ce6181c56984310ada18042fc85b71c2219cc768871716da2b4c22e938095a715b42b88ad326fa2e4c5d08c6b082a31ca5c9c56d130a260c5c98bb70a22392a5c9c2371936105465444179da23844300856d0bf215bc2b9807d00f607442ed8bbb082e19cc070846708c603945c98b6d035241925c9c56d0ae201f41cd857300f6074472b8fb306ce0da49b9927517260d4c6344b938af23c7a20bc07d0ada01ec2b981d10c0e17e406f80e7082e4e049a68ae11702158c2bc840d18dd158e5d7841119d9105e2b7856d00f6039c87580df01c609542b98ed103a2158c5be89ed044219048648b9318862e7c622823b0b36314c1b7927f0f5e316420b8ad2a19315b47688e110e2e35525ddc07d0ade15b403d85db1c2218042fc8bbb00fa15bc2b6807b0bb63b4470880e301ce317c38b800700fa15bc2b6807b0bb64ff49cd4bbb8ce62eec65750b9988e08d46264bbb8ada15cc03d80e103a22eea859d0c3227142c62a98d1c96ff2dfc9c05099820e064a84bc25713f141965cf8c47046e310a829cc2d185e0da4613504587d2215a81fc20d21d540f603e807b10ad40766548c73046e2eda809cbc3179a0d945e850098c0217e42af86729fd3156c9834fb398c615e464d4fa58ade15c425983bc98c331842bc8c809e3f08dc5d74efd87be4e02768d5a716713a6e96b83329d3315bc2b9936d254d395e9c68c42977731d411b8bba9c97357c5ad4b0d8c0e17e45864d5f8ae615c46af4e118e3e0dc459c4dc197e6124c64d4daf8bf21a340c286f69b271bdc1a8835e995715bc2b88caa9abf4d9c8834d5583522db26a0c56d170933ee6468c4d18920d8c6234c158ada15cca174b8f98be4f1c6234b3586e22cd25c0cc730af233c25bfc6070ada17e42b883df16ef10bc1cf4b7581f64f2a5b9ccb519320da46274b6f852e0a6478f4b6b87ce215a5b0c0f12a52485a5aac3e5218213ba5a5d09925292d0601781eb07752cce12b8261112d0a36146903c96533fcc6f384351fd12c9e36584831455139e037806b09cd237646e851d11b12c2e32686c929b52bf6035806f09d52b6e0cc8ef7159310d477e4a9b886a35fa54ac25f203a524a135c62304d5295e01f940a947735046af8d5505a2083c0f6467d8442188c32286d70a320fbc425887310d620fc807867d2845101e11084069457013c02984ca93e3247448d803093d31b4c14586a2932b014c24186e10d46483c2b890d300ee0eea4c9c3f309f9105e20b840b107d25a616281e092c703cc8ff45ed80a62ca2128c993132a094429c85ed16c2258c54d950f0e41258e4b182510a721c7a4b2c51b2b3d258e4b489651696094429c872112c6057c2f68b610dc20fe431884e52486441c284870d0e122c2c307950113e125a64b28b4b04a214e456d89690e1a2c2c23481a908823b948ed92431f9d25a656d89651696094429c84e524862c2c29c844108d23fc24b2c96302be17b4a9a8b6092c709444f881a926c920a60bc879d83523c0a39fc14d247118fe7d98e1d09263ef22f6c9f104a22ccc28785ed0e7e2a6c1a8863f15b652bc51d826704ae53e231fcb3304a2143c4139119103218fa32dd3e70f3a512a31fc251208e2c2a2f8c1a9208917b61288b8d0a2657144f8425190522e342f68a3b0c7e001c2f88b610cb6094454d8339286509464148b8d0bda28ec440878104a24ac44f8944b16fd20a631f8b33000e17c45b095b10cb517b60788b33000e17c45b0882915360d3c9f78adb0bda209a414cb33000e17c45b094af0f662b6a2f6c8110c7e220c32d42518c7e0d445c695490cb5092e12885ed049518fe31f80068e7f27c4585887908f22cca17dc64105f50c561a182230c8a0c52344d1190d0642922f8c829171a1a245c7873f1616190c2928b4b0d7e26544c9950f15361bec44085f11b2628ea2f8c6d7295e2b6c111833b0be255fa414c689171e1cfc58586430a4a2d2c35f91ed2a311fe6a2c85890b5d1cfe39f815f0d122e3c0b78a9b0cb652a443e473f8d122e3c284932b0a0e4d1c2fe860d16961a3c5998adb16161afca21887d218655045c686f706a6218c51d8d9315351a2637c863e8d03065c6e6465ba23a2c2a31fc371166518d687988310b3d178e2e4953e88fb0f641de424f8d8642ca003c007049e2dd223dc0f10dc2181c1ff9452863703c437084830a561b2c86e9532800f2e045aa80070d0228aa003c47b06362b240038a9526120cfc3d186fd0f021fbc442917116ee1c445b9847d288a2daa23ec007152a088c5c08b5507f218c413093210486070405190b9085e16dc32d447b800e2a54984861916e61bf4388888522e22dda1cbc4770d7e1a2218dc007152a4c243d186fd0fde22148b88b770e22)))) (q (q (ReplayFast.packedGroup 6 0x1d6c64d8bd318a20d9c51e8cc9175e181c2fc842902fe2c9461b8c7f832e2f525e9c75b19360e9c3a786070bf228f45d78177186e36bc6788429220e49ec5e98aae947b15b42b98237252e31aa3adcc7f175e28f46288c150eb631aa51eca3d17aa338464c8197182e3d8c61b4c7f947a2f5463f817f186e06140cb8c5098ff15cc2b6942f18d60e9c3a78cc9053632cc0488c3701da042409e8c7e9967181c2fc8429290526fe07689be95bb158c6784a3d81b228f2504c14d15b926d62b6857303a11d6e3ad8985847633223adcbaf074e11543a28179186e33c42b1941488ab282467643a7874e083c87543a788aa2ebc01d8c81074e305c09a875b006a01244c28737020e1a7434f8c991936033c0628c5117aa01340478177274d26162b78571078232cc4c28cf507920eec675469987821a4c34f86990ade1a344da8cee88ab32041d38c17026a1d6c02480350d261a7c34c856f0d1a32d422a808102b6055c6778c5101921cdc4dac3c7271226d265ac07d017e1cdc65980db01ca3e92659c56d0ade370222acc81074e305c09a875b009200d422a8c9b196633ca22ac3a71932305a1d3c3a7196a326a1d3c3a7017e032c0628b72874f32040fc8ce1074e320402480350ada15bc84b87370782115284bc609028233bc9eb835920360c226e0d3f5274532d60a68add074f0e9c63ec2d319c12e2e25d83be8eb707e40fe8c9b171633d222acc7927ea33d21d3c2c3190201243ba875b006a1a4c34f86990ade1a3460b813501d6047c24e8c99193607e46798dc1196601f405f8c7d22921cdc5ea8ceb04920e9c22a4cb3996a32cc7d2cbd5033231426e0c13501d6047c24e86930d3e1a642b7868d0102056c8a48cef25a633aa63ec6930d3e1a642b7868d00fa02fc06d914918fa1cda65accb318a206548b58c36996706bc2a8855519de33b41e89578993332648008bd49933066463fcc5119e6055c071941896fb01240238c8105ae305a4ffc0e313fe0b0c1628c1719c2052c0d783610e2a099a4ffcc1513fe076460a8c7f196633d49d280e303f60bd402486930d3e0bbc0d78c790abe33b45be83010f32282489249ff98d60bd434f856d0d1a296c64c81c513fe060c15c4c9998d60bd434f868d17f60af464c4cb398d60bd434f868d02a2052c5fd82bd254e326614c89fe98ff038c10d866d04d931f667683c519d531e61e08d55079231d67d28cea96fb0a4c94d8c6b05322df25e9c55d19dd2e2e2b6856f27712df614a8bfb030633225b9cbd524c62eba51cc185199128260668baf1412031c5ea4a098c0e17e42148b24937f04f408449b5a29233aa4c7c0c3019e2f2a468c5b904a1093612688c1832a065c5df41db97ea0da45f9410d821a076c53148a38ade15cc10681f08f2f2344624424d9812066c5e14097807a15cc2b8809701ea00c20edc1db049a1e5c1a6856d13da31d42b981d5131e26d23cbc1db0f2e27ec2b689ed0d4e539c4df4797849a0d4c63a8797196a093408691808f2f0434a44435b8ade15cc10881f0849b0d6c6628c751966228c460824d0f2e105a126c10d18ea093465988a3117e105a126c69f196615bc346824c918304341ae48a3809e014463e435b98ea15b41ad88a3003e01ac89e88c1022a4ea2451c35b068a22fc19d841714110d6e0ed88a30d3e076c304835b066628e419e89be94731a342fc86f703b627ea1adc68d0bf20d6c37b89fa91a34dec622435b98ea1a7c868833d25ae26fa126c2b90576415c4b18c7c83b704342b7857303e609341ad8c7f212e076c19d8cc483b715bc2b9810d03e609341ad8c7f03b631d465a82f7147223441a98b8a91a315bc086857303e609341ad8c7f0ada076c5be9449212d09365b988d1182a09340ed856f0ada2df434f8609066631d41a68a39131f0bdc0e28c64849b1a7c30488d106660cdc5b982550ade15cc08681f318ea15b463c82f706a20d3451c8a3514860884320824d21661e1a468c56f0ae604340f98dc1021a15bc46881db131e4b5a5b9cc75021a432486e836116e632649a4824917a5437608686090d3e0d8419a50c98ade15cc08681f31b8131f660982c518f9425e54c81db137d2fc65f88c049f6715b42b894af073d3a6e74d8cf69c97392c6294f5f9ebe0f541e98d029ebf4a1468a4e9b9a16166c6424e4b988a166c62f4e1188060e7a6e0c36118fd364e30d86a71ebe46ba6aac3cf07aa33ba6a0c56f0ae64d5a63acc751da132be2b78571077531d608685f908420c225ddcceb0af231b25c9cc7109262fba5b6cbaf176a124c5cc4b5b8e3a17e434686f69323156427748d191a226440ed88a295a7395c62f4ab99b82329220bc6090d3e3a6a086ce111da22db438b841717260434120c3e9282e01fc42b410d882e2db45c98e110cd63b442b68573048215c4a0493a51c222db438b80070c0e17e434686f7084210a49c1939115a605e40c18daf157231cc6548d0719e232f461e8d0f180607fc06983cb16b60a6449f810c95732eec5d98ced1a0610542478ab8977714ec5da8cef08222d6c55c4ad3a6e22b4c62a4b93a12e32ba5b6c4171da2384460a866d18ea15b4a4d85f9084116061f4858096b735041c48ae095a71a4c34f853b18ae31741f4885700fe084427684af05dd261610e8b6a8b03086c42b44178b02105c13285f91da2) (ReplayFast.packedGroup 6 0x215465c8c1518de0af414c8a1290ab15bc48c8bff008221541f08d0315ca2b9a56ec6010bf219cc56e4ae58922341a56ecd0b0ada15bc58388d116012b1e09a95a494e3052c0d745db8ada15bc2ed466f9dfa31522edc66f21dd148e2918c590a46176c0844a3d9a1e127c60f45db887e176c3a54a01953a4e022edc6090d3e15b42b9868d02ee36bc0c281810666335c60192990ada15cc0ea8a0118e5148e1d1843f078a031c02281090bf2148c2ed874b02ee06045f58a392ae61fec9c04a01853626165008343142d1fee020856d0ae615c4037808307c60f8401881d1188230ec0748c2902821244101873c8e97181c2b685f90ae22dda2edcc270bb6031c21f86070ada17e42b8842f173e0e6c0448411014e0f843a58c570fd214ec22845db808217e42b985710d1a11540bf86f70bb6249c9b38c5d189e1a4c34e870d0a6614dc2a784c68bb71154604817b17da031c2b985710bb64d9c3fd85170a32144c3a494eb08a1176e2b6856f00de01b402889190bb6392a3fdc17f189a244496b87fa8a47181c34e815f0a16148c4c285130a3a2b924c2c5230a761a74303815f0a1615b42b9898515ea2be47d98a1103aa0714a168c70930b148c29d85390c0e10fc2fc850f147210bc575869d0c0e057c28580af1b5e261251cc56d0ae20e7a4c2c24d18ae31743dcc4af0a5d148e2b685711c22057c1e280c70c121a7c2fc868d08a21f8c3dc8985066e0ccc37b83490a46059453f4985818e023422887e30e8a029c0cd87e50ea2057c21f86090d3e50b44c28333189a336c5d58c13198a334c1af80dd029606bc93d852905aa2fe24c2c6070ada17e42b88b77030a315c93d818717d9200630d86a721e91d662b693608ac7342421a8cfe89bf052c91c4455809e03ec5be41098212137c2a78cf28213042426f855319e50426677875918a233c426f853902122fec2b7857119da15841e880d1100230dc04b817b17aa2ebc2b183910e961fa4228843508aa33ac5c58c1690031d646288bd309be1d646288ced01a233bc1e8814519e214e40848bfb175e158c04580a708aa1d1c60b880105aa127426e475989be155c6794699958e059453844df82122fec26f80f302921a644c289ff007a33c46af875893ff1a4c34e804f00a6131a4c2c69919e612bc26fcc1709be33c40848bfb0c0e1a740ba850b06b7181c2fc868d06b51d6601e85f921a604545868421155d1d3658f8b711662143c5af469982122fec16a8c170d32441c0ba84de8d3304245fd8cf10c0e17e4346869918a20d6e0c0818306b51a660848bfb05aa115460b44df88aa31421adc43106b511f6026920688ab04245fd8195033230dc04b8bd4877b03cc86943a78cd617521adc6f7155d025e0268096823f15bc2b8847c821304241d38cb7040a080464d8c1518d5042626f83a7196e04fc34c8c1701d60d6c0848455023d0d6e1d38cb70ada15cc1498a3c823f03ac0238ced074e32dc09f80350ade15c43a687530eb244941e093a3078a33ac1de849d023e0b0c162835b19011a6626f8ced074e32dc09f8035009e1a644c2875313fe28e45ea80450e6e1d145b98c6b0532091c0848c3701d22b745bec5730ae200ec88a4b7389be33b44ff80350d320e9c65b813f14722f5402287370e8a26143a9804f0ae615c401f8c790526042407480ed006230dc0488add975e2b741c84a39930a1d4c02783a7196e04fc2b68573147231ac01f8b75186e03b4084829303a928e64c287531472326c02783a7196e091c61b8b7500763c7a51cc3a7196e3054635824722da30da4ffc0bf018e03345b9498589be115426f8ced0d320e9c65b813f006a44940248c81130a020c8754985806a137c6768699074e32dc09f9125009632bc675469987820f441e28c7519dd137e1d38cb7027e041c01a869f0d1a137c4c28c3701da27fc14982bd021230543a98c9b14722f5402280c5224a0da462880e50abe06bc0ac814b0d3128e61d381070d3e1a344ff82bd182a326c65b856d0ae6036c1b48c510abe06bc03f81d093ff0e9c65b89ff147231424ffc3a7196e04fc0728b7d13fe32044518e99029631f62af81ae96fb31e46358c9b1e3e326c1d38cb7030a2df263cc56d0ae607525bec363199128f614c81d518d526165be8baf18f231ac51e898498f315b42b981d5074e1a7c083868d057628f651e8c7e96fb28f40bb8c50947b0e9c65b8a3986d2326c3adc67104cd137e2b6856f03ea08241028cf5193619bc1f385d8874f31f451e8c9b14723144067813d16fa1d6c01a856f20b633d410383a7182e31e48928803193233bc67884910a7a137a64cc75b074e305c0a693c0874f1d6c1d3874f0e9233c424893c319dd31f629c8a3d193628e462880cf027a2df43ad80350ade416c2ac8cf519de33c41038d5509225694824873d182e1274074814d18fa04b251cca3d193628e40bc8177199208e45d74c7f82f2314251ecc7f0eb528e651c8baf0eb628f464d8c7f8432039c338826e947330dc51c8c7e96fb01245be8d41190128e664c8c9b196628e407683a70e9e0424149829b26de31aa659c75b0076050409a8cef182e0f94846821518d6061411a8cc899331d6c01d80ed074e1d3c10c8c990212050409a8cef182e0f948464c998ae615b4a178c6b053628e263fcc51186e2f4e9558c7e8eb7)) (q (ReplayFast.packedGroup 6 0x343c93e841515752dc6084838316db181c2fc843096bf14e4065843300b6017c084856d0ade157c6238c530bb640fc1b9849f1c960ec455d8b450f860e243fe84d8885b2b9441a80cd02120e0c30385f9085a306c67b8d03093e340c0848d07163f10542478aaa95cb15bc2b883be906b2e6c41a8bb908662e7c05f85551766031c5cb916b15ca2e72581c11f132b0f649c44835906a2ec42b78571077e20d45d88b9b08662e7c08483830d26181c34f85f90d1a2b945ce817908622edc37b8aaf02d205b44ca4ae5817e066c05d8b96906b20d40848373173610cc5cf805b07062ee45728bb301a62e9481f8ba3163e2c0c29c8551176e2db45da840d093e4bb258fcb99173604241c1869f0d1a055c0ac8c15174e3a645b68ba1057a0a649d54b03886628e45cf4ae5977210cc5cf883500b6017c05f855515ca100c9718b9b173203ac084838316da4b72572cb9b173203ac084838326c62db45da849f097d20d65cd8433173e20d424f8bb9176a15442198b9f02a228e605f81ae906b04241b98a3917662ee42198b9f02a2016c05f8109176e4bd441a8bb4947310cc5cf80bf02a24a4c5dc4433886603240618b9722b64e82219c43315ca02fc93144338ae610cc2b7936d018628e44c78bd7021210cc2ed8be70ae615b4a178bc50af22f1c2cd856d0ade2de2573c05f00ba20542e14a3780a2228c51b8e9894f304241c18bbb0b36318251cc08f21c210ca4c7c56f0ae24aea2edc3e70bb50eb61b983ac8867263c9558432918307d4103820311810e9e2b6856f074d074e2b6857303ea07fc0e98c72936b19ac238498597ae43fc5f242ab878a4492084c109285a0aaa48cc56d0ae631dca179130918315b42b981d118c51cde68a820318e10be617c87368f3303b439e4759843a44aa1dec04f07790aae084856d0ae250240848efd055510ce06780c917490b0624f904885570aac08493831ebe1e644da88c115ca2c7c1608bdd178a1d640a280370406019c3f48bdb0f3215b42b8938100fa0f5c1cf840308b21144327826f16050b061558109008215b42fc85730ae20b040a293b7026e3074079804f006255cc1cf42c1963e0aac0d18ae70ac204243cc89b511822b942198f5f00821a4c34e8985058244c4101820700a235046318d5f27020b5c03e83d704de131c48c42c182121e644da8a39008a0aac0d185610e6e1d140cc8a79186a301c38682c105a648741ae4a7994f211547b18bad19c6419c6734a7982121e644da869f0d1a306c60f9067173605fc0bd82bf272e4e0251cc03714f228e40bd8c28963f0aac460843317ce26146208199184a3d8c6744b038ca62f2c21a8c9c95cf0aac9c1800695bb012c0248c82947b28f467e48c18212181c2b685f90ae20e7c955842e8ac756ec38d443382121e644da856308651e660419380886710cc1558ae515ce3d7c9c181a302121e645f38bdd179a2f1410480370eb22304809817d17811d66025875917ad23060f1849d05aa23023ccc43305562b945738f5f0212181c2b685f90ae226143cc8b0315ba30a414a8c33030e2dda56ec4330212181c2b685f90ae22b72581c045197232f46608c2f18ca080c0bd80370e6e2e9c3a2906695cf05140a18cba8f3310cc1558ae51ebe0424303856d0bf215c44c2879915bb05ec5bb4a39806e00cc5d04985832e0aaa3fdc1f521d644c23ccc045188230bc6148209006e44943cc8301058606644b18c0688670aac5728f5f0212181c2b685f90ae628e49db842f2ae64e049b0806f010607442198045032e2b9c4c28c3d0ff62faa4c2ca790d3e1a3415e85f9021228e4ab9804121a603a4303842f05562b9496b817f0dee2b749ac898495cf4ea40bf938e88671a7c34682bd17ba2f845e68bbd178a12442194ae581a24f2256ec56f0ae61cdc898936d191926165de8bfd17f22ffc21a898494f300d401b8bee8ac7158c0844a019a2a4f3468049198e2a14da42acca106d232e2155c1090ac60aaa3dcc55f0a4719c439042ab8556148c0848a010aae2f92155c523021215b42b88bc328123bf462f87b91886080c01b804d008231541e98855285a315c1558c47171e034c48c93eb181203cc869808f20c9284e14990909233034c3f28c59285a315c2b685710a76384422c42ab98aa0aac0668b9f0b47023c87042ab8f7240fc06c8855012e0aac9318b9e855731140248c2718be31541e98c43040600dc2b6857101160aac39b87450b460e7a155d42d18ae051c09d8c4918124244155823b1899215662f8c5507a62fb49558b9f019a215448c813f028231249ef8c5692331ee4621903f188a012462f8203006e15b42b887370e8a45b46138e112829215695590650f733bf460a86010bf22e3c3a5c67304a119be10e90768b7714ec9ed4563a5562dfa291c1090ade148c84485bb27020f7c2b185571402042232ac55125c516ee2b7908918a610d43374523821215b429185bb26c2314a2ddc1091dfa04242b685712812246442a86070d3a182434f856d0ade1d646808bfd0e9628e42018177030a36bc2858ccd06661ee42dd865516111ee6581834314f116ee01a83d3018e01142dc85bb206a04d40a08c1919f233fc2a887b890ab15b49b08cf68a470424291866f1dfa215448cc1810e952156a8b8efd07462ffc34f856f0ae61a3456e936d1d36) (q (ReplayFast.packedGroup 6 0x564a4cac3890a42265251cc86b08774134807843a946f00fc020862f0b2d28c680590fc940301047b749fd8c6e435a4cad20921f640824c2c047158d25ce1fc93d091fb189c2c948f9869a10b2451c04722dd20d611c8f168f2f066c722442d885a51523a6ce8724ae38f2331c6cb252117661d584a08b531594874877b227d169e36980f1050244122c2c3892041136e359959488fb44d4984442d81e20a04a944385872210d485b40d5809201147248d8101aa16a4696842d0c5618bc8398e47070a136a216c0d525d210b4313847d0b0a39f40248e4901aa10b431390731c8e16a4696840f11f208dc2bc8e550cc63a0a2c2c0491c920354216862720e6391c2d48d2d0cd2136e11b8e54885b01146c092e9085a39f406d907a885b16a469692e90b0a3a0c21688fd09b617622c2c5a70b5234b406a80451b02012472482110b0a391c11b939f1ca917662d48d2d25d223f420792af1ce1169e2d48d2d0092392497490730b4e391c741842d12e623f42bc84db2b0e39c22d3c21107ba169c2ec45a9808a4aac6c044db87b20f5c73e840f1ce111f673883d72b0d03560228d8108fa035469680d91caa012472484db22a608dc72344db808a360423e80d71c8a036472a80491c9239a416883691cb511f60228d81009239249748c2308f910b621686531ca911f605c8029004e026404d85a929c20eea216c64f009239240228d81070b08349cf424da56a091a08fc1a9236501767ee84351fb5003621981090d3a1a7c2b685730d1a003402e8c09030205dc0c28c1f17d20414609849508fa2efc062811f181a3094a178c0b20ba15e49d6411f80ba031c0628c1b0bb6303202fcca9018a2f8202ec00d086602fc02e818100be315406392631785017e219800d00ba060402f817b184e09342b9856d285e04241c181810bb62b4c34f817b0c12061c1998c4d0bf21a3437b856f207e11f44c78e4b02222a64518834116f5017e006805d086606040c3856d0ae6311c0628bc308fa04440ea90b9188501760068433021201740bb817f17da316424a805f188e03149558bc280bf10cc6268bed02120e0c34f856d0ae61a34a17842d18860afc26d8bc280bb0034219869d0d3e041423e88350d3a1a7c082805d001a00ec02d80bf0c0e15b42b9868d030a36bc285805f018e031408f855b07ca0e14a1785db146e41743a6819b18791d3608483830ade1d345578403161a434c0298bf100a60424075849525ba22ac666829b18d90e160cd8c2c80bf1a7c304818506661a74303850b021236bc23e805b0ada15cc5de8be101d6125402f942f17964ebc2ad8aaf08064b744c2405f821211f45f08495030a2f446d7869f0d1a41741c28bc480bb003408486090d3e15b42b9868d00ba50bc2168797114606146d7905d0666017c5ee8bbd17a22f1424983858536280c1a18a1e80bf1a7c006805d085a1e5c45181850d1a15cc2b6942f20ba0424063811f0bb6017c68a8c0118e2334c687857905364e1a08fc19b1871017e2b9856d285e04244ca811f0bb6017c6018bef27323014247838480bf04241c1856d0926017c6808ccd18da2eec9d6405f81d6017a451c433106b093461347978ae615b4a17810907061a34219869f02ee05fc62b8bed18862f0c62682bf0926136e14d80c7143631542ed8ad2885b003405f869d0d3e11f48b5810480bb10cc02e8c4718ae2fb406980eb18aa263c629805f893e10b202ec00d0c0e1a7434f81771b5e142c082847d00ba017c5ee849f0f2d017e24e80c7018a3284652811f093e327202ec05f09b61e5c06380c51942265402e479797962f5c58193ae89b71a7402f86930746131c02e80c5177a03ac2168bdc88fb00ec2b9857108f910b602f8109092612fa02ec109070632945f98ab9195203ac5ab8b190a262c4a006c835019628e455d8995023e003464e8c0d194a127c08483830c0e17e42188b1f1951003655d8a39132a047c2168433017e04241c1856d0ade176c3cb800d0586228c82c8c0918ae317c7258c53093e2d1460a8e56801b40fc3cb8abb0bb628e44ca811f085a10cc02d805f00ba02fc08489fd20b2315c6228e4b18a60dcc24f83b109b61f2c00693dc93fb1e5c2168433017e41646044797957628e421684330f2e3a6445185db132a047c60a856d0ade296c52e8a5314f228023cbce9911461e5c4fe8794932b1a4c34e8995098d27f674c88a30bb602040a89389182a047c4fe8a4d02121a7c2b6868d183a30945f48c0b181e2b949754a4d949a293c08e8b16949f04242b68b93092630149cc8579168d293665d82c5190d27f6084856d0ade27f45c98b5f24fa296468a49fd8d3e1a3415e856d0ade293452789fd14f24dda5afc10909264e645294abb947210b441a80cb019a10cc05f81090d3e1a3462a8c1b1942340c81f8c8520b232e474c82c5035e05445ff8c15057a124c637829913f928e655d8835019a10cc62a8159085a28e252cc57914b12aee05f842d25c62aea572c109070615e46309373058a302a55dc3e5085a20d40658433017e311c3388470885b20d4219842d1576156c2a68c5c95770334219855d18a910b641a80cd08661a4c34e842d098e13144c7855718a910b641a80cb08660424572842d16e22aec5af8c090aaa308458f8c1e957704242b78c57194a15542ed903f1842) (ReplayFast.packedGroup 6 0x6bc77f48b58e061e441a1889f000e1df428e88ab1163120c47890391162057c1a09024916340e40b788d88efb227c00383430e061e44026804f0efa14d44268053089222fc45a9567115622c435490f32b9621f245fc44900a61aac45f88ff2ace23ec87991f910f922fe241804d009e18bca55903902fe05dc1a58e5e913f001c381804d009e147c220884d9cf6377c35bc06b00d2014c44f43438e06213431080070a3e1adc035806900a601340278343088239ec6ef889f835e2b6a1a1c8d7068628e4377484d8d6e1c0c3c8889f11ae23bc1fc8fe7109a243a44fc0070d6e1c0c3c8806b00d222fc24188cb0a3a23c481c815f113d232e0358069035e014c02681a91dee2b246ce489fa23a21f4861906f11b2188c97f46b7800e1e44469889f11de1adc45cc06b00d222e244fc9230e06001c28f87910efa1ade29a84830d6d1c0e2b680070f22013446580f129ee249c466828311a6242c22083ed113e02d46f087030a6a1aec88248d38f220fe40b78fe6919b001c46594f70ada1e44493806b00d2014c02681af0352223477185350b4e0d72465c8cb25622682465c92313420d4447488bd2aa24472447d225111d22fe29a88b98efa226444ec1af111911161f68445016610e23c8c04d009e14cc3c8889d129e2454450888d223a21f486f88b31b0206547b0892e9167014c0278199114f39dc21a8e7c914301ac03481ae913301340278898913b01ac03481af1142227448848a1913a06a4782850f121d2276026804f0efa223444cc53f112f37840cc8e7c911b014c02688879dfe367c21a8ef88f7b14ec77f47918a6625b44ae89290efa143c4a0477d80a601345944171802a08b40b842bd81e20af2362c4af23c117ee93a81ae8b2b03c416983088aa3035c82c44bd829a4f649608129025e12f497e44db802a504a17cc03305f110b62bc8493143510261b983c3071d0b1e10a86a305464b242c485df27ea192464b429d8066033439c428786e61254a06427182aa5452135c55109dd09a635e8b5c80ef1aa459040758d5643c2039cfc91b9610d47e8407184923cf2020cb2d0cb6276201fc0c50196349201ec0f1050e0afa01dc44d088629da00dc3671b7209247984019802a013c87140178072103c1e59184802b226400b88e50032088412b84db0692005489c8978802b00544358877209a40cc18b836b04e20bd48684019803200fc020801501e216542db92ef0c4e28dc110825709b60d2431180170daa237c469863b140248b4428867721861df413587910ddd006601f8041002a4bbc313825709b60d2431180190036539c37588cb10ee0a0481986c521a1006e01f8041002a4bbc31391ed09b5006601f8041002a03c42ca85b704ae136c1a4863b140248b4428867b2b11005e47c8015885a01c400a803f00ea01cc16380b9007609b401e85b7002e22744cb89251212296c12f807712fd005e01d890311320b1c00b863b0d56296200bc03d0b6e296c038807500e609b400a80b9058e005c00c801b007e27c44b88b3300ef071405a8da0807b01cc128803d058e10b44ce92cb25a900f603982c7085a227444b888d0d56401a01dc03b111a01cc48d863b085a249431082c708124b5412f88730fde1964226891306e2243201dc03b00e6225c31c82c7085a227435595ce807701cc01d844304a100ee038807300ea09a403b840308da005405c82c7007600f42fd82370f7a348a01ec625044201c4039807504d2191c1f68077080611b4163842d007a00fc6518e0b1e26327c14e829b06163e5442888730cb21bac4cb47bd807a00ec00c803f1a4e34f46a48299049228ea2fdc07300e201dc201846d002a02e401f80b51b450b1e03988b3110e097c038807504da102445f801501720b1c45380b50e1a36da163c887002a01c405c80731166097c03a826d1b6202d44534073917210244d2803f008217ec47e807500e60c4426d87bd131200640f7889912f2186c16388cd0f9e489c47247cf8d9a0d5c88547bd91320d1c5268979227221cc3c0944a8bf701d4039831109b622642db85fb0efe25e22fdc8990d56006401f804100ea189c5268597127207bc4c4868b0d2217ec46682eb06ae1c5447280070a3a216a26dc99d085b136c3e78711114210b401f807100ea09b459989790f7a22e2450c35306a2239444c84db12f2196c45c42fb84520bea3e7c40909b6260c4508921038a1f3a450c40909b6260c450835306a222fc32d88ec9243102445082571e6a00fc78783450f9f10b445f45a992ca1f3ca7a405d80ba3752204c5a904a256bc49084db12f22264440878108122394a2588b9069e10b2204c5a904a2226412f892109b625e4038807504da184c440887d204e1e042b2822927ce55ec45c842d066e1bd42048242924324844ce4a01807e01049f485950c225182452c4111ed9102e07890428387070c3bd440987d600ec0208431114a102c2048a00914b0d4c45245a98b5224844ce88b906a610b22d4cf351132095c110864512421b5c01f834514ba1af44ce86dd09b618a44bc89890c3e196c0e2856f0c9216a44728f0f1e220fac190860e94bb2264490942311021e04a25899d09b625e252dc03f008251ca52cc03b0082297c2154a4fa186350a490c921127129363138a4c92434704435900f223a2482526c03f0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c41a7951e862f09d419c831688f70ff423d472f8a921cbc3774ab983820bd415c4a9b9c3e0a647904a79a1962202202c6370446098419d93e512aa4a944278404872f1ac413a839694ef02048e9458fa0e6163c82b4a5fa9b626322c7c5c90b1d29769478a330d622caa52dc3790739203601980cb224917a62f585e910192966a0d840f25cd270613082571381293602881b512d9111e8d18446947754742234a39888e1bfc87e8811246d28de14082b8943700d409e80cf0e4d268e10982b88bdf1b0422388110dae143c23c84f50bd617bc37d95b710f9111e441844692ef0d4453e4955844618dc130953b28dd24de114833d0c76097c30a946b0f4621cc48fd4c50cf6350a472c6470bcd082e10594d09063044c15e45cf812602b20f4c1e90b9e4c8a2d2c5a520ad02a621280a907291076310841c904700cc01b8261047915feac68560877b0d344724245806e00d41de41c383860d243118987126e1aa487a89a303861b9438a95d3126d070e49b898713360dc40e1871704a1070e31e86bd038625542bf89770d66469448093ef066e20c41a888e283871c4c4d1863d104624040e192b112ee1c5c2bf8250838718940198037066e0d44471822303860912411c713134618f44118337106240dc4714831806e088c38b825127ca1dec4264823a64a252438989a325621c5c4bb88d11062247a2bfc57f10464ca22bfc6130afd20c641888648b73047487b904e883b00cc01c83ef0a3210722bfc037007216e42bf4a0188f252ca1dec7c10f1e52cc34382a0802b00541de49f1802a2dd24f4c01525ad105e00a8416934b00546af499d802a2d5218dc015063511ee00a847a8bdb00542f6428d802a0a324ccc0151e15265e00a950e872b00541ca4993802a516a4c4c0152a99260e00a955292ff0054a6a4979802a471a4bac015299d25c600a949492db0054a2e4967802a43024b2c0152119257600a9426927300549f14931802a4bda494c0152385249600a9344924300549b347a1802a1e8248dc015266d245e00a9016922b00549964913802a4842486c01524d1242600a9240920700548a248ff802a451a3eec0150fb923f600a90a89067005441948fb802a400a47cc01521b123be00a90d290df005443748ed802a41aa018c0150061021600a8084858304ec16048a591da22947ba840f1edd229620a88a491db352c6a4840d1a8d100604f840091cb005420b88a091c31b7ca9e424f849e20c6418915091bf0d3415c469b8d3a1a5434d868f2ab5235e0da942f241a189ca014701802a0f9438048d5884a4fca469c6491f610aae02582aa8bf7055c2fd48cd85062d82465c1510f29179e36a8966863f1aa418f42338bce08ca461c02b215d1f56354915c82e302740b846ad8ae627a224dc6ad0935187630e87d4917f187464948b581e2417a1d6c3c3075907760fb81dc8cc714ac33144818902264a1c9c62b072522c607894f2915703c48e848a181e246d244fc0f126052276078930e857303c415c42bf81e20afa15dc0f105751ae607886b881ab011c06a48998a562c9a445c0f12591216e078905c90a71aac42d484d8c324c82328c6d90ca11f66a5e8f688f2300e49fb477da77a042200bc6172981002e00a83e9043642a2000c40f27161d1c05380010016005a381c37928111ade07890868a970b5c8bd42ab81a20aaa2a2c2f305d603fca3144cd802a05bc99b94668827065c6bf43438d9e536a0f2c1e50a26143c49e41e5925a14744ad41b3934e001c2a283430f22008c03781e5089206cc1fc87031fce057c3be854b0d6e104c0b7839d099a10a428e862b1331104e02684128d6f001c2a281e50f220d0c22481b30e060fe4011806f0a7e447443e90c30d6e18ac92f46b7933246bc4ba454b8a9614fc35b477d82be05dc0b794ab0c5626644ba885311c11ade029804d009e35cc21a8e3e8a97014c026804f153639d20d9c1b3120d104e35b8d9c83cb104c2a281e5036602d4445441383ca15143be83430f22008c027806f07f23f9c209854b092a0e742158e6d02ee0664777454b86861e441fc8fe702de057c38184cd927a24c442988d888271e441fc8fe7004601bca588053009a013c0bd81771bde06646b441e58686008c026806f03ca0e746e841e58f2201342a28de10a6a120c0278d7b00a6375c3be81b30706079481c842b02f635b41cdc49501d604d496e41e5809a001c2a28de10a6a06cc3218791223a220444187db0e6210e42f983eb1fce07940af904b02de23520f2c0530906013c46186d3098e13342a541b3800e151432183430dae014c0288023009a01bc201844107da0e6c3be884d1bee37846eb8da917b237443ec87db0a6a104c1b983c30616220424e81b32406489487983b125f20792426c441009e213445081a91c812136220877d080601ac0348199111e213420a81af1ddd223e034801d015921360358069035e34d23bec04d009e21322a2c343000e008c03789170a8a249c38188ef07361df428d890e8efb01ac034888f035e1df2447c9170712243a3bec04d009e3bcc6e981991cdd1c0e3c8802300de0fe4318925e8a8b223c43e90c30a8a243a1a1c70306861df44549549111d1df61a180070e061e4444f877d0a3a22ac44c853f116201ac0348535113922663be800700d601a445a85351132) (ReplayFast.packedGroup 6 0x10ba340c6811d550fde1fb94b099c33c1474081991bcd2fce5f98db0964f0dcc1e183b093131f0c1d8483f907e365c71f819b1d1120fe41f8d87033238d241fc197032a35e23cbc797164e20fa2a2d54713110bee12f82fa819b053c9e04001819a00021e2c6a10a890e161e28384999b371477044478a1e111a3cbc15f0f2d33260719326848b1ac412244058c2e1012143c3c3050d33160fb92b291870d344614c278d9a309a2f1c6290bc533061fb954a9133052c3ca431b91320c6a4f8c04d13e125e61a6897899731acc8c642f981920be200dc36900350e16066838492bb18344ae496b809601146ec494f9e960a6478a41e583ca24bc4b58517129d0f6e1ed83ba996f34cc11b8eb8996b39dc741859b1c9132ce6de82991b49327664e8ff31ace103c7f04b9f973e3b5a651cc2f1f1d327e6a98411082a3e4a64ecc9d1ac210346b24c9d882210547ee4c9ba6aa466c1754c99a6020d8264bc0d101863782649c2850571323670e8e15052a380a643c13d1c2932169dd8ad0985345ac0c54bc197823c225eac25f17d12f0e5e18bd4854f44cc93241b9854e085c0dc4bd997b230a2641c931057d27ce27f89f286fb0df42464c8186f21232628c2d50e992f666288e05052a37fa5e1c0cf17852f2e1aa818c978b2f645e54b45968a32040cb8bc4990336240ca8d7a98ff07ec79d4c799d4a371c0cd8e6298834aac0c54c3782ca46525e9cc3703152d567298e97033636d25a2ce411b32066c745441398822d142098e4280e301c47b444ad8c9e12b427285590aba2bf46218c4504de2d540aa808507d20b545e9817d22d62fa47b28eff0ca63c225e9c2d50c9e09bc05d8bd296ab13946218afd188a2d540a7808507c21c4c2ae8559095a4fb4095812f2462009407f8c79015a0634569889d06a931e65aa93ed09ca15740c54b55988a2d548b584e5188a193c621826f0aba12b463bc26117d131d6191835897832f046f54b5589ca1574256864f03164aac6228c4304de31d4a1f8b55107d31d6272855d095a193c9558c45188609bc2ac8bd28123024405641bb86b208c414581ba81430fec0504ad38bf2181c21442b785762b4c15b41058d3e1a740824c6b92620aea632c0f32add318e19e8a0298a330a414d82971e19313e7668edf06c63b52626c3e106ed310e0418c4298930a1415e4c4580fa01e42754c4380fe13aa620cb451c712ebe0a78bae97a72f4c41f47d98fb23e3261bd2ab0e9901c60388dca986b49d444e8bc894970bdc525409b813602f2617cf6b06d23baa616c1b703a919de2898676855f5004157817298533c3c7a382991c0d309e1ab925497d73a545f58db29847529c32c4c19a6fe2e1a3ccc13d0f31305e0258049008a369a607c027181d304e0d48006981b06646e34c09805252925e9c79717a630343298c0897d32fa47674c0f805605ca430c5ff10c1041608288ee981b2f046c74c099d5e065473e4bd9819e2f625aacc0916a92f2e5e58bd8981706547554c0986d22aa25f4cbe91ca92f2e0698bca980f4d7c0184bfd806e15e41e7937497f70144106808497e73a4c0cd8e4c97e33484695819b1a5d2fbe3278b7f96fe001a5e9cbd30e1a2d525bcc3cb071d1d363a68b7897d7066c7284bd597aa36440608d308393072415e4be9833236da5dfcdfd177e35c25edcf7d0a7e3dda5aac79716a92f6694592871b652f5e5eb8f731ef12f5e2a0853d1ee92ef65de8d6a97ab03240618d2097a71d345aa4bd1835606b40424bcd8a261cba5e5c0c51b3117762ee8b0b01092f1e02983d701092f160cc8e36978703140658d1e8583011c1604bc183323a0a5dfc1991be12ef60cc8dec977706647354bb18ae617e434f920d05792ebe07d812c975b12ec0984bab8d9a0a041754ba58e1a1c725d1c2e102512e8676b8ecf173f0d8c7704b9d81e20a9c3514b9b97362e7410381f91e712e765cd8f2903fa3d3a5cdc1fb041208147974b99836a421252cc08914b12e5e14b829b1e312e4e17880ac971f12dc34d497f851225fa2dcc6bf0b71111e23c844696ff09442268449154d2df636784c696f338cc74381991b091d363a68197032a35da3cbc83f0f2e06546c0483f9d1e1e5c6cf46839aea10d472740018796000218ec50f063917a62f4920a8cef188c11086d507e2191c33b883f101e21cc8528679240919de341867726692dde0ab80e509b50c56311831496eb0d1c94a41e387aa08240f14b73836e073a4dac3e713692dc62c5907296c34bf499c44bf893e03ac25f4b5f81e247123cbc1970f2d2d566c18e85033238c242ecf231f1a0a6471246c788ee1b1c90047f58ace1b0c2678477075621743fa84a0968b045c72181950332362a599cd991d7a09247644a938b164c62536ca6d15262ccc14c8e2b082238ba599cfa308223e72549cf2508223c9a536cd291ab20a6469f42e9809e014417447f79032151a0b1c63902c50c760b287f7063929ae02882110109299625482ee906b357441a82350476353241ac8351a7d00ee01d8a6d152500ee01d8a6b08922992020ca2100822a22216c29b08592cb609f81471c592c9e71d81991b192c7e2bc83cf24ed2c4e0788283069e49ca373c5e50cf21b9c27a4b039e3a3dfc14c8e1695cb05bc47d833495a70a140e84ac989062382563c0bd0176009c03d81ec9577)) (q (ReplayFast.packedGroup 6 0x1df4290851715851146084838327462b4c2b78c5f1a2a342c6808433091e10341b98ab315560e2c1d587730fc611422b1c56f0ada175468c8563272937de2b7856d0baa322c6009395216215bc2b685d5191630049ca810907062b4c6858df1881a2ad204bc195033230f404b8be0991715bc2b685d50212343c68c8c0309264e5210ec21d251131a634f856d0ae6075462382ba98c3042401c8d1517ce01148244057821200e41c190490092015c6308c8a921727fc029804f021215b447988f7121628f25fcc1090ada31a49c38bf899bf335c65e8363195110b6084869f0ada15cca17818110b631cc2168c028583123c1604c0198020422634c10918d215e466f4def99ae32a46f6c23518e5379e08483c3079633da6f0c18716d937765f693e118a52fd609e814317e9376665e836519ad375e81f8adc9bab346429e8d149803123c24a8c0099b712ec0974c4782120e0c2fc8573042a48324a2c43318aa034c62348f3821215b4479892b07122512304c6090d3e0ccc66d8a078692281a002c1090096001467e8cf725ea33e26e9c10907960f346814dd1a76e4f122c7cc59187a065460f447380de01a423942b981e201442c789310571251e2cd89469b9f01bc03688569893454c62481ec9b9b192c31591ad013529d653a8c49046136a66d48af08137026c3074dc9a35a1d326c7cd8f05d92eee6e78bbb1dd914fe29f80709b7341b41dd4b7396e642ec0eb47bb87961eec22c4da79c123d2414c8f1098ff082463f4c879b4e050c6434da79daa04fc6fd4833a5e610bc41983349ae7369c7df4bc784c20942486c4c300a624325cbc68b0d1e13123aecd7307a63fea2e5cdb9143912c6029941f07ae0dd45e39089073a0e542e581cb0eb9129e25884a69497292c50a445188a20f441e583d31fbd0a565cb8e01052a383a0e7c217039d371e1e890489b8b0f4426e4dc19f7e127c7304db985ee29426dac2f714a50ba6036806b06220ba2611c2610c32308a6d9c44d18451b0e89690112845176636185d89847308c2a447f78fda1fda6d4c4cf15d1369e7dd85411dc1369667894c496bf11fc5af4da38d56288a320c64123f9368612b8221047d046e311811a9b37117c315842e88df13f4237911c9b330dc45764c45988a15826cbca2705ee2952675c56719d5306698a865901460facacd4b358e2e2cd2186c3f106190af614082bc971b30645c643198d522a12186c30d1eaa0c626c8c81110ea48f26c7d48505e53586a98944a8fcf188c37545c787a6171c3f3845886330c6487e4a9b95363e0a5d0cd6117410a3e116828f037d302e6058eea9ac335847c183691eb936360788d412ab5142e48d850a94ef3b546fd82991d7521064208b3693e729dc9824103820627ca690cd8b0a3e34826c5cd55157936266e58e6703363aa26c3ca670a3e2a1a6c2ca1d099e288a6c1d4e31dcd30264558c0918d535fe7538e65033637222e9c5d30ba202126a6cd4d1dcd35ee1ef91a89af30f7c1bb4d778bfa180c3394d6b81ca416249ecdcd1d56066c734490b9ad624f46b5851b1215351e6a38f7c99d318ac6744d7587c629aa6b9c3d507a23fd26b6c281057535ae28e851f11e1359e1e383d51f9935967c58ee706d23d9a6b0c36706ca3d326afc6710bad354e02480451b59302e6a98c0b1c6535762ff86050ce535562678ab49a3f347c76c4d53832a39a26a6cea7032e37226a5cdcd1cd20664775463f8c7e386c24784911c3132567118fc297af32540ce4b338056045229fcbd7166614fc29d8d9b04923afa6a4c47f07e24cf26a3cf7b0a7a3b3a692c0c9018634925ebcbd724da351c7644a7994f256ba599cb3317ae14f47a182491bb9351e29d8eca9a4f1aac3548a2096b7349c5ad853b0a7a3b926a0c0f1261934fe07080909a7b275426789da87030f7c1ec83808127183c0498a749a4f2d6c7e7853f1dcd348656f851b166d33be10795aa96b73f4c7e885411dd114d65ad8534973f1bdc38e45358a6a001a5afc637219e13f229ac71f0e3a14d469386292a3e2d7c36e868f0d1614c40d48f050f7a3c0c32e86710cd63b3c7848cef173e081c1ea859524ea391405b87971b3e059c06282a51bfa12444c247bd8f7a3482693c9290a6930fe61f8d26981f303c7e04d359dd63f5429e8fd69a63440458d8d2f899e2ce229ac53506be33ba696c33b150d0e1e31183869a570d7c7d74d279f7a3b7c2a08fb89a4334847824d238102564261fcc3f0a7a14fc7db4b1f84062c7a690cff30a823fe268fd08306c63b123decd1f0f7a3c0a68fc53d0a7e3fc22e7c0e10b9d202e1f8880b288531b640884fc987f3b7429d8eda981f3b8429e8fbe97fb197460745e1a01e10ec2f04be582122ff43c88c6c850b30fc62e819717c9072614281c89767042420a840d176533fe67f8b210a222ad267fc50f0a362b122f4c50f08f217a267ace81296a3ad2607c6650c1d2e4e0708b92980f303c60480fb180d2f6e5ed8ecc99e70fa41f2867292bf033c0648d4c925f04241e783c31a0123de497895f071223da678c6fd20e133be0d48eea99db06a47824cb79bce065c75a472f8c42147c220872e8ddf32dc762450d90f6143443e85eb21f91b9e37786e70dd933ae36b86bd22fe43ca674d2e10ce52d2e5a594f499cf1fb440c4ce3a61240a451c43f787ee) (ReplayFast.packedGroup 6 0x263c14282b30582133c249838918062d1c04b84c685830424002800726f23164687898f19fa0dcc025814508660f3c01c8383272a19c4654820700ce1ea41c78b81188e4dc2159c56d02120acc1c48b830bea26945ac42b3821200140ed800726f23164687898f19fa012c0a28433079e00e49ca86711952081c159849d24890ace0ed8109000a001c9bc8c591a1e263c67e8373079e012c219814500724e543388ca9040e019c3d4838f0aee210458b915f050f26945904285800a15bc2b6800726f23164687898f19fa012c0a28433021200e4349869d156a32146c58493098e300c58f909118e64e741598dd883b706c40028c5f1baa001a0d8c3a7000a4de400340058d261a7400281db043a15340d8421d8a7204242b68211043a117c483893b0a420e2438b8980843b08446e7805300a2013c08486930c02246410e9395091e49f452f421d925e003408480391a2a30941608d00842327fc6e7805300a2013c2b78d19191233f451e894683b7001429c86930d3a003c2a781b194562bf2007c10907062b4c6e78053125e013c0068051007227fc4798a3d120e103448c8d0319ee0b0460d400582120e0c2b685f90ade1a3400286f70e2e175400785530ab2345c68e9395180206c46f0810c83634e546008109091e10540c38bb4812f1084848400f800a1a3438b85f90dee003c2a7809703624e54084838315a604342068bb3092a061c5ff41b18ade15b42ea8d1c801f04241c18ad3000a15bc2b6868d0e2e17542fc86f7001e37ec084838315a64e54086848f0b39003e084838315a615bc2b685d51a0e3464645810d081e061c5db4005801e1564002400f800a15bc2b883db000a003c2a78c5c821b15bc2b68c85159e234456a400f83b606c4084800f081a3422007c5f90c02003c303869d03b614140d8810907062b4c68e8aab0ce615b42b7810d182a31bc81f85791d362b32086c10907062b4c0d8800f03b634742fc86010c0e1a742828aab0ce6375c3278433274614e401c810d0fca30543fd81a50e75076e2a78004801f00142a78c5d195600141f48857042207d403f856f0ada17542c0854f27ea193c0d8853915ba379c34e894502121a4c27584cb19f6003c24a81db030e00545d9808710aa042401c84590fca1f8c39d87450286506c5d3400f99f604241c18ad3001e061c5d98ab4801f2514084803917ea076c033873d0f321ea40079053071611545d941b1800a025e2a78d16800b114404b80050aa6117c4c792c3021206c410e848f1a25087658b82d5184106c60848c01162e2ad46108415036211545dc41b183164aac1424005812e114408483830c0217e45698561000a32bc04083dd0ce606c41de821d18ae2e3462a421d821208742478286877b32bc0408562850f30740cc819517ba45b461d421d82120e0c5698ab5176610340bd8c390ac6065460d41b18ac232bc03e810907062b4c600821d050e06c422d42878ade15c45c5421da2d647d20d8c10907062b4c55a840d2505015e612819917cd00162b0810907062b4c04b84510e2a193c29c86010ada17e414380050ce6305402b8c5718be315472b848f081a2ac202bc451050e17e430085390c9e1c5404b8561000a19cc0848c150866015c2478d031a2a33e4638840d06e615e43dd4057886614e4228864f0e2a025c2b08287000a17e430086731ba61a4c34e8609212230541de903f22620b5424e835f034a015c672410d881a1162002cdd3021215b42b793b9128a001462b8c5318aa123c1b9840d10020e2a002c9450b6e04246e9810d043a123c0a2860905aa127400281b0843b32941b3836919a6087465d428782120e0c569809718020a1c22dcdf118a90a1e0848383050e17e430084510ce6025c6008ad3134a158438a810d0a7210cc304845b093a27c40af89e901f61154a3a8bb3066e2adc8128a6693e3375c6008dd11ba604241c18ad3007215bc2b991f5182a4db448c8c6120922f942cec40d1a050a1e6e9809708a2193c29c81090ada15bc9dc89450b3a314c5f68c55050e1034400c7730fc611622cec56f0ada4ee44a285b7012e30046e8810907062b4c22885611ba61c54086853908b6127400281b11a0632942068367156e2ac44008ab28363042401c84d920921ff43e181b106e64bd41d88ca103f218d222dc9a50a6d06c6084838315a615bc67b859d081a2aca04bc0970aa6345a04bcc5902120e0c5698561036232bc03e808108b6025c60f856381e60ad222dcc590ac645ac5f08199183e03ec15a41b18ac231646878145021210cc2288715007218042fc8cfd08b618244b182c313e234643398c15207e31cc0d88c8893e315b42b793b919520da465e821d273a37b466b4609934a1a4c34e84c70a6d116e0848cfd06e6341c1c18ad31a1e0f3429c8c030926116c2b189f108aa2f8452c8bb68ac7316461e91f5032e2f8222dcd0f0212124c1e68c1f147a03ac5ab445188a2154c2b18df702120e0c303856d0bf215c4561845b161a05ec0c388ef02221822561c6070d3a14142b7856d0baa2aac68e44518ac615bc2b685d502120e0c569845115862aac6fdcd151a162e362478df09587181c2b7857120460efa228c10907062b4c2b1856f0ada175429c89a51556317c68a8d0b1a0211442478145081a0dcc24e92ec955715b42b78b8d272a))) (q (q (ReplayFast.packedGroup 6 0x1a0624f8f988ce7302c8c582108c1f1a441754609868e318a303c0f126a118064b19331057517e67ea8fc70926389a2f6c34d1155176e4138811110656ba2eac26113bd0eee6e08fb483d3120c23286d3265e13141dd812503d100160028b728b9f00146e6409b800a026a2d3c0051a09129e00284a68b3b0014a07458f800a2e722c0c0051b1915f600285ce8af300145fe4577800a3502049c005012515ce0028c068ae300145c9456f800a50422b6c0051869158e0028b608a9b001456444bd800a12f2163c005058d151600288e08a1700142d3428d800a0a32279c005220913a6002885e89cf00149af44c7800a41a225fc005114112e6002914e8547001415142cd800a0b32152c00505491176002874088b7001425c4455800a4bf2228c005113910ce002925c85e3001417840b7800a02da07bc00501ed10c6002908a885b00143074417800a1a8a207d0f3161107a60f4896687bb1cac86243db9a9a20f46c1437386e60ec21e2c00522b10ef6098812f004a01e405c43ad970e0eac5a643a79b920cd21cdc7c900210e2e014802f07fa21ba1adcbc90ec245ea162c0fb230e4cbc09542c1a44648f455a42b38c8618f44e54287a4c245da142d1cf1e05090630183ff127216ba10ec371163508463408eea840736d451141f18c8a36920edc15f1279074e28590a6836314e4698410d8d421512084c43f0eb904163898b34811f18ec84e405f8676255202bc6950789005620f8d78801f03c44bc400d878e12fa002c00d00de01ac00784ef001e003400281090706181c2b685f90d1a084400a86f71b5e060c0bc84311802441c48388f70a2224b200ac00d0422003c00281090706242c0f28b6d02ee441a007c0050aba14e4006821d001d003600281090706181c2fc800d002a015c6d784310361015e002805702b200349e089a5002a0034084838315a62aba02bc015001a001408483830c0e17e44d2805700be0054600800d050d017e4d28015001a0014084838306b5015e6d78007086233fa00ac00d002a015c00281590c0217e4277879519e5015e1208d19000e00140ac8109070615b427783e515a6341c086877d089a110457f4015800a04241c1805715a62db40c0818500be005202bc00d000a015c0c18181119640749ce8cde80af00340478d190212343c1e68c031916124c55a8057176e103c6838671195223040658985183e00140a5800d2609015e6878d19000a061402b8c691bdd025e0a59304811f00142b6856f011e060c0c08cd7176e4ee411c8ca8811f16dc68781090ada17e42b78c03092605040478bb7074e4ee46838ca9081e000455881d303fe10842be8ab6811f00140c2856f0ada4ee466f903d20b2001202fc5db16d6085c6f740159a3204241c18b6d15a6100c68780050c0e17e42b785711806322c24981411b7233f433882b300be023ca1d400d800a157400a800d134a001408485f90d1a025c08281db091e30045da818302ea105437b84170581076e006800503e22ad2082c5b7000a06ac006869f0ada15cc6d78181030a2aac6009009285e216c27993a91439025e00a8109012e3454247800503b6103468585551a39025e00a800d134a0014084856d0ade175438b810504060a140c18175082e025c24782c19876334c34c833d0a2e29a2142c015020a080c60081da840700140f8c55f1765076e0068ab4820b00540068005134a15bc2b685d50e2e04240c08177030a300420b8097081a157c00285571a11025e5338ab7155a0cf40b28c3280af00140c2842d19ad005600285571a2d003600281090706157c569400582120e0c2b6856f0ae60054036805100a6373c0028e4b18be25bc0e88e56800b00546e7806b00da01bc0028109070617e42b98057000e003429e920d09de373c0298051021215b42b78c7124fa15e44b7400d802a0014108800d093a139a02bc0151b9e013c0268056801b373c029892f009e00340288043021200e460f8c8919fa346409b81fd06e6166c4c48726802b00140848383002a076c56983e52762076c0848383161a005456983e516da100c04b80050bf215cc34681f123d613bc2db920d02b6053c5d8810513d205fc37b93a9140e2fe20f8c10923d613bc822814f180a30941cd8d1d21fe34020edc097000a06c61428006812f31642198015000a042427293fd23d612748228007012e02142f683e519fa341c68b804b06e6570c60f81370362012c0848d19079e00e41c18441081e0eb45db87c30e4e081c10189191952235c63941b18212346462c8433070617e42b9920d02120f3c01c8383170231cc1c682032305025e08490451a320f3c01c856f0ae604cc0aa815b029e300c65e8c1f01d6082445182c3058a07c46444015800a04241c185f90d1a001c04b8b6d002a06c428e850f18024dac8838b67030e1bda0d8c01502120e0c04b8b6d080600142b7856d03b6001c9bc81b10bf215cc2b8868d272a11741dd82c10dee1084586818703aa23bc6e880e9071610cc29e8cf90e6e1e421c5cddd02110b0600a8005050f2cdc2748286802b04241c1809716da100c00281db000e4de462c8d0f086605144c78cfd0566124c601936b161a00542c742b382124e543c88671040e32a204bc005000e025c142c9a519fd025e002856d03b6001c9bc81b102121a4c34e85f91a1e) (ReplayFast.packedGroup 6 0x13c41f4829809a013c3a68ba50f2d08767fc8829157e2c6c2878b3f043a4d1a414c51b1635087610e8b4311a22d44414956091a32c6c37295a68d3b18e4ac1467b87e219ec343869c9197063caba819291833b5c72d81951d4122f66db84351eed229e2e4942485ef0bdc00b48a181c202b242cd4af14051cb694a8006862f1cb43764301862e4144180484b867a4c441b5867b149e1eb21dfc05307160efa40fc6f90e2a57523e8c64b098d1cce40f90468847190c05a84228dd331440c646b78d6e105a32cc9630321133622486391845096630b8258888f190c1c3443ba2ae14646c842598c76097c6d94017802e289c12c8251088e28342668a410e221c5451f80070a32212c43a8731087513362238a0d002e289c51d8a1c888f09641288017144e111c52087110e2a28fc0038513222d111e12c8251099a1c5c0038447002e289c50e88a110fa437c8628a14899b1be4453871c888f005c88742599362096422380070c761864266873310b21f4432c44cd9362537450a4447888e1ba432784cd0e2628fc1a482610def099c7ad44cd802e289c52088a7141a176c50e44478c9e111c50286f7000e0d44266871a8def193c2238a050a720d4439046e9802e289c88d80070c9e133400b8a270e36230400b90a3144d111e00b8a27088e1ba48518a0c8dd3287422386f7147e005c513850f0dd2001a223c6f7147e005c5138447000e22f4460c6e9141922f637b8a3f088e001c38b82510e26101452044478dee28fc2238a4103521c441288017144e059450e9221223220642a487d188922852223c017144e05942238a1c8def0cf400b8a270dee001c052c51302ca0292266c6f909991bde00b8a272866133233cc3f10cf1029682a878d10d6219a00bc0a5000e005c266c3711439005e00b8a3f099a283431080a5000e22f437b8a051252532419b88ca8def005c51f84cd141a18840528007067a285432186f714461afc03a933a8def4cac0af906e899b02940038a1d114e0dc2052c017014a283450e8a3f2a8221d4398851f0877411c50a40a5802e22f429c843b014a281221dd1bf02de13345d29346814b14e400b8a3f0e3a06a419e950b144646cc50e4017802e1c445208717000e06a445e8997140a0cec21d87ab225a26c200bc8bd132e28141288017000e1c4c52088a7080a283200bc2510a721c7c00b8a0d2a1612b40d480a5270a28542248d851dce20ec7e740a5aac24d1c6c29168802f185c22680a50352005c37b8337152a26c200bc6b31466287450a83890a36411c3e88016914f229c38b8a3f0c460d24460886b201e2282465ca2321b621f486188c180ea1baa453c6f9014a22f4128871b11461ba45028997144d1ba605287170e26094452088a3140a0d449588a330db21ba450a48a38c6e1864130822327ca0cec02f884f183119e619e81650f1a21ac4338d430f4a19e463648a1a44a26c2374c3f111421ba44d848a1910256ba44ecee5181a398a32bc2050412195a437c1a91a3d216e0c6819101ba06ba36acec51b62065c7494455a396496c3658454896b1b5425a91e085f318dc17c90d68e0703ec8e5458f8b161c0c2c7412d81e604b49fc885a90c70ab49aa485f82aa0b544b180f3212241f4254857687670ad425d83b2818303040198b1d20cd216e25482a487cf0f9c5354857a49e419a42acdbf1f3a10d47cc46818d023e82426c8a71b0120067ce8d591b7e0e147cc47fb8a823e823fbc0c90182367a0f1c14703c51eee3dd8abd04fa1afc56f86ff067a21f4861929515691eee3dd87d710fa291c81387f70a1628349f389c28fef0cec56287bb10fa409c8aa47bba23a2a9a3ccc6230fa91e4620983231cbd037e06f93268ebb38a46948e2b070a35c2393c49109b11b5e2bb828114c91b5622a90aa895714a41dc449987ca264208dc6d5023512060278df88873192c9a042a7854e5312211c4390fb6410217cc40505f10e5e30c82610f021fbc211427f8b9244a49aa84aa84fb09f41cb8a4705120e5ca3c8abd0d7e126485f88810fde1e044fe85b7190a1b4413f80f1141a2b44a2589c284ff0d4436e86f70bee17fc431833302ce16b4924841684fb2af424c839728f209f423a847708fe09fc5658a0c84ff0a0ca978aac84fb2af435f8499217e220c3b2887d21be21fc39a88810fde18dc1cb86d70c322b2c506826113fa19641e98ad1156a492c48389971626057c13f827d158a24144808ad1156a2d7c24085bf23ce40b41fa872309a6069c39346a599320cc224cc397157a09441a886290dee1c5c34786910d4a001ca978d55156a2b1435f86ff10fe1f0423f850f2372111c24c81a329f90e5e53783970eba1e423cac62908411e46210862904a11df61a9952a8ebb29bc3ae8abd0d7e42fc442903310fa409c44087ef0f02241417c475d957a1afc85f88810fde27f217cc6370c320cec111805f04c246f4426836b0cb20dbc10083d302860be21cbca0d157a0ce41cb8ab48c0304c407e86008e830cec19f4737ab5e404419f472b88f21fda351d0272186247a04dd1ad01350cfe0d48b62847f21dc81988730f0208fc55c836a863b088c13a833f06391a7e32485c92b451a76289833d22c213d234cc26113ce2704220825713991a4e6a88d4506d234ca346cbc91741108e42681c11971107e211841f0859)) (q (ReplayFast.packedGroup 6 0x192c38784bf0872258c07f82b10bd9014e3fd8f9c809f1c1c90d87150d96001c272804f0e0e18ac306842f0f7a05dc90c404f80361c1c34a871508c6013c90d860d045e141490c817902ea4164604404f8e2a1c1c36584e5009b34d40034043a2ce113440440238e1a1d32010c64b0859007667385428037007400d85530042013402780230f2d007e450818a803b0084035801b260a01340278797003a010c010806b00364c14919801d0df201ac00f806d022a062c950888e8087007437c871c8043010c029802100d20174036c0c1003501a60b9802100a6007437c801b00d601a4036806f08e20c44474816f06a24c142998671174101760d9805c82e7010c0298173036705bc0f241738042014c021805d91ba23aa010c05300ba057c8de86fd110a0074879801b00422632060d4af084219942394053803a006c029804f0182156426181730d7e252a0b9c1730e2e08c40d9801d0dfe21f4813801702be49344ac816f11d108c600d806900de52bc23641b389e205cc06087170036157c035806900da01bc0d98351055d06ce036806b00de006c034846d295e0c44a3d8ba082e70304021801b036605cc118894c82e71f5c00d817304631564240417382be00744a1816f02e506ce0d9816f02be0074118826f11722442137c01d22a222043f7826f003610fc2f283f107da23d422f89532926224a137c01d22a221f486f801b087e4d0c21188928463256c6a489268367030400d804d009e08c46a58fe9036508c600e86f906bd06ce029804f1f9639a424f8fd482e7236c837894c80a352742e585171b2d010e021801b00d601a4949801d0df20134027805102de0d7ca15405180860144060c55300350146919801c808701340278ce10047006c035806918f9008602980510cd6173200ec9a70036008c010855f0aa60074034804d009e01b41368371126a2f54448402180ba007638a871100361974034801d004201bc021846b0462131a021c06b00d2007c00e81af02e620a2011c6df003601ac010806d008603040d98283069a09bc372805d0cca19c432e866b061e181c906834d00d601a40d7801b004601bc3da8399083e2bec0c781e506521f62137c01b00d201bc2388711134106ce02e8711134206cc0d1804304dd06ce00d805d00861c44585843f068606cc17483471192231c3118bcc868701ac034816f035e20a2174c1b30d560d1c31187e710e61e241748bcd12a2190444942e992c2190444a41b3915e22b445486771111017600d806900de11c2021c6cd06ae010a00dc05d03661b9400d871c80870a24746401b80ba010c00d806b00d206bc295870d00de13b45ad80068037010c0d9805d0e1a1c140358069035e014400f801d009a013c036874d02e60ba4132832506565144179830f10de014402688950036347a174c01d003e01ac03481af009a013c3a6817324360ba41d58343000d0eae036806b062201340278d9717bd0d0e0358069035e01340278513285509be036806b061e013402788cf05ee2f7a0d9c1b30086017438f870d000e09441378449124509be0358069009a013c0d7889c8367268438881b300bb09bc02e82510e2e268202ec26f00ba030487988810fde26841a194f7265225f21a1c64f0b320084036801728fe25f431686b3269d09be49180c10086017413790f310fa21ec49d426f8aae09bc4ac8525129509be879887d2186409c1d58959107e057c0b7886711d103061b8893a80bb248c02e898d1616014c02889a70c8603044d0871704a209bc2d985b1119e17dc2108acb002d09be128806d00de16dc2ef947911d2060e9f2884f13f9030658586e50e36234432488cf068604744a5405d8086153c029805100ba1c5c38a898d0b9a19242db85c90b6a1aec06084430c861bec440887d1056430c4d0897d1276186c353857b091e46ba02ec05d04a10306029804d009e39e46be84351ce501760348053009a013c036826f04c21a0c728404380ba1be4585875d00860dc44994043809a014c02e875d030601ac034806d0e2a01bc2ee8051008622f442b859b1bb63d047f281fd1166324409d8199033622347568177165203046b148b3809a014c02e875d030601ac034806d0e2a01bc2ee88570b36376c2ae88b31df122f60298051009e32d20c1c6f906e2243a02ec18300ba26844918053009a2ca43ebc517127501760c189a100d6014c027806f117a01742408941125a120c27784cb29921b4c46c87d71189017645e892300a6008c026806f128224b44959151165221f481390c311ae0e64478805d07da1034211889091af4d1c0af816f10ce236245ec92300a6013445e851d165122f6003892312b2110c026804f117a15743cb815f02de41bc47448bd80a60134594802300de1584648848f0922017489d839d0732060431794aa917313e4487459b80a201342cd8dad086a3d1242bc053009a3fb46f584351fed060e0c1875d924622e4003418380d201b438b81830aba09bc3ae8bc700a60134426c8bd1ee11d76034806d04de01340278c771239110e1b88940830714e42b08053009e130c4a58251124601a4029804d009e01b40378b291922213424f8fe50886060c95885df1fda194c1368f708307014c7f2804d1bb604ec0c281830eba358c075849110ad234602980510c92508241fc053009a) (q (ReplayFast.packedGroup 6 0x18c02d805900aa15ac2b4818119aa2ea40458963182204ec0778cd10e461d0c9ff80a7198e1044138855b199d03ce2b585650aed018e02d80610ad6159c161806319a2050409d814717ee3044658817501e60b5c16d8c3118f607843ba8745054915de14982ad0aed0a965ca818119aa2ea404580a727fe100c2088cc7199e35ec15240638586016402a80610ad615a42b38063182204d45fb869d18f607843ba81750ca11a760318c11027232c41688cc28ca330c40778725011618760c08ba88c3705d46184577838e319a031c2c300b20154030856b0ad2159c30d8bcf00c603a407d80f318622fdc046813f0e4a32c43ba82d703c231ea031c2c300c601840998b950ad615a42b39339258a41f424e84a9199615dc1d887cb0eee078430e461b80c601840998b950ad2159c06b876126724b1483e849d0952332c2bb83b10f961ddc30d861d98f60b5c6589091027e2fda30dc56b0ace078416180b9004a42aa309cbbd1be916a62ce835887eb14a484042cb841207f416543f3a23a4254a6e434b84460ceca934341816a097c31c84490d3a213c3c29121215a47ba082c34106e204121a0c007020a0d04278853319da15d48a681d71e4e071400b43418a1e001a119c7ab0e8104162ba84f1020a08cc5448a210682186c13a86af186d08ce51084f1069e2cec1a58aed07e2276411088e4820f0fcc1fa87228027004c9d9410584662cea020cae10aea041c02081050937071498d410795c204142788107069e2cec28c920910e61e04a2589d8820f04144ca81c50b0a22fc30e882d105e057c05187f30f06126ca25810713f60d440c84233869e0102082ca0f0b52288428a8389104e4c6c4078811219a21d41198651020a212452145a99442283c51785a914310d3e309834f01e248a435146ad88661b4c23a94d903c91a9e1b0907e8d470bb4128461393aa1a8c59c9479244a22043c0861316551a8e17686918e2209422eec89b00a50bb6176947916550bb62ee8b3905da1c4c003461393aa512c50e42ed8a72193c38f8b2104c2193c13389d50c76088430982ed0d220d4418485cb1e8e0d1400b46138c26159436c83ef28ca5602348d4af1569177659085dd07de18dc30985650db22754110901924491a16117816b06611a0e67893088cef1444003466f8a261b9a336c2d1146d19065f48aa906c63332318cb2109ca2cf42678fee8bef53d49df869c8bbf06a412c45a78a1e146c5054431850203c416a856f05b60aea029c0531dad10be8238b1087ef1b4c2bb42ed8e262ad400381a9085e193c130826705da418c76242ed84ce001c36694af0c621b748ee85fb05da0cdc3798179030a0fdc21885df0e12169c5f98563029612dc356930509b5177e7ff883b25c10fde0d4870d06de4d1c3d58b210f1a2a12176c267000e1b34a57863127de4ac434883f705da1c3441d8f7d1ef614ec7bb43f7a122052c42d81af02ee4c1403e83f6885f52bc327863106a20d5c0f487132852098413380070c1a177c2fd8177184e025c21745df83523b122eecab50bba177c31888a310b1177e54289d527ce1bf4442911d15d11776a3c8b2b0aca184c1fd8b2113aa5744574430b890a10020c1c63703050a9e1f680b50c8e08a436d82570c4a537415387870d0a0c2a2e9c33d0d45173603a8d428197257c76780cb1a7116ce30285ff016f036c05b446d829e11b20f8c275067207c22d8c4e50f7907a61a892528037006c0f4438b80360e2a2cdc01b16ed15ee00d88328ae7006c2e941d38036074a2a1c01b2ac514d600d853489db006c2b9410d8036043226dc01b28d9129e00d8c6a8903006c641447b80362f42239c01b15c902a600d80a888e3006c3ac4171803605c2236c01b0e01002e00d800a88c7006c26d4443803619ba21cc01b1339108e00d847a851b006c146441f803625d21fdc01b132d0e5600d839487b3006cab643b58036264a1d5c01b13050d1e00d897e801f006c0074343803625b2190c01b12cd0c3e00d895c85e3006c49842e9803624a215cc01b12490abe00d892084df006c3d042318036245a0f3c01b1229079600d89128367006c48441738036240a07bc01b11fd030600d88fc810b006c47d406b803623e2018c01b006101a600d8084809f006c38a804f0e1a1c1425f891b00bb14bc00d834d1199013e00d8715050603c432586df0872013c02e80691792498482c806b11fe001c07b951300de030207bd1eb2881030600d843900d2013c25f806b05061b7c07884870c9618ac47f842d11f21c540038bc9016e416402e80c10b6a52840df84a7136a19b41548d7317d20a1407b8541112d03de11c8d3881830a0c078915303ce0302035c64b009e1c3c36f843900d21c5402e806a81830d34940406d80362664263406b8c562f2482c80b700d612fc078806d0972406a037c2f10f7901ae194879680d30174027864b0e1e1c5436f8069097e03c4315809b0bda03dc036832900d60de40898861260a1e5a036c62b098e0dfc216406b80360a0c078822f045a0c8401880f7057501a600d805d009e192c25f84390e2a0a0c078862b0dbe23fc242842d07f601a446983b5073a406c1a685ed02f60ae4215866b294101a600385ed00d2544c261807d01020f640d787bc80d3006c14180f111fe0554138901b02f61264215405d809e) (ReplayFast.packedGroup 6 0xa92025c0370006331c3b982a500b6334201bcc4b00b203cc01b805912c62fdc0018cc700aa0f34249812d0ee61ea43ff875709b2025424e8134806f01644b18bf70006331c2b3803719a20f34249812d19b21edc3d487c30eae02540858c3101d243e45d6849d06e6332a01bc037199e14e4066403780b2043a001c059006e333c02580031896043e2a080f3828a3342001c10f186201644b18bf70006323c5ca814b24b6472c016802b004a048c66e80f3027232c4253876f276a1d4c094412380b2496c24e814b0006323c01b8ccf0ad2159c2b2820707a6194c2e088370f8633641d88cdb1995012e02c8963006e333c0018c8f0ace1594091814b24b6472c02587c90ede04e466e820707a6194c2e04139804a00ac0168bf7172a03cc65884a7040a071c9da8c668097016409191cb004a00ac016925b0296043c618896317ee2e543a9804b19ba03cc65884a7276a04a61238c6681e7121c139803d05461b3c16c404b8ea60164091925b021e30c44b18bf7006a000c6478037199e034c103804b01e63342091c10f186201644b18bf70006323c62581230ea626fc1b48293061232c2091c059028a1f1c02c8c4b006e333c0018c8f0ad2159c66883d10246332c1b483b1196212749984123806e333c66883d1021e01644b18123093a465a091c13d19a1043e02c896317ee00d40018c8f006e333c06980550e0645f49eb90f9189632c4668849d0a8208141e8820d100a200c3b88815055644940e3813f199601246338cdd18f606d42d5403780b200dc668810f18961c0c8558963005a1ed40c8410f806e334402c81a327ae42ac4b1802d0f6a062201bc3df0006323c0878c4b006e04a40a68122825301644b18069212603840c4412386d232c201bc1f500fe01ec0878c4b07be000c64780590ad615a4849812912c630c401280e917ee00dc01a8cb108e223b466e8c7b07aa012405c8a1b179e0234391410f87be000c647805900aa15ac2b4814b12ca1c0c07281f51862472c4b1802501d22fdc01a8037196211c44768cdd18f60f5402480b9179e03140468ffc806f2fdc01285670aca00dc66e821707ce319c63d829903be0924031c0b9179d00de5fb8c31027e20e43a780f28007016400183df021e32c40318c4b0296259413781f504263374633803719a204fc41c876b038e03064b18bf6806f00dca0340638006043c6588059018231945fb812319a211b45d781f5042630c40318c668247000c0878cb100b203046328bf719aa12440918c670ce204e440a813f258e337209cc05918ca2fdc3aa927b026b43e461841238402071c95a93688183000c0878cb1006e3344060853d19a900de0a7846d04de07d41098cdd006e319a087c2190271030600183df01822fdc24e810f041a0f5466e826f024604d2106c05503c31c9c66a413580b20f1c6658bad19b1043e0018805102a04fc9ae8cdc8183127407380550292150c1378069196233740fa821318ce00dc668800b87aa0e6c09f400383c232c400580c1026a12746258ccf19a215041e880d100b2258c668805517ee335401a84910e4e2d5c3ff880300061d3c89282fd021d04f66188bf727b6335209ac00b189604d45e7813d01f6065c618413d80b204c209ac1350b462ea209ac05918ca002c09880a3075d03060a783e1027a13aa031c24d038d002e0f08cb100b2083466883e10016030409a8cdd18fe084c63391e1006f00dc2b3856500c6012c57387ca841b038c0a581e11962333c02a83d1041a2fec0348c7b03ea086c109804919ba319c09f8037102e2054033829d018e2ea49318bce841b0f440a580590ad2159c1f183d719ba332c09f9439106d078602c8a08828b1b1466c405980b20b4c661413987be039c00c4059827231ec02c8cd1058615ac2b38cb103f607843ba8773028a2fdc1068cc7054b0f34096420d996204e463d81fb058615ac2b381e10eea1dac0a28bf7038e319c6b6805919a21de440b813f152633720e3c56b0aca0a640e3414580b2334465882c30ad6159c09c8c7b03f607843bc8817027e33745ca8145198e42440fbc3e3146e163c10b858b05c50516161856b0ace04e463d81e10eea1dcc02c8cd10ad215940a0c3cd071e123c66a413f8ace159410483d50b8504b62b4856509260e3a079d27b19a901660a7805901e631ec16b8cb1025a0824254943d19b903ce02c8b9503f607dc0fe80f31962319c66e86d3095212cc16783e9058d03ce0fd81fd196250fc66e4059827a03cc02c93ed031903ce079813d895e336209dd15b179d03ce161856b0ace04e463d81e10eea1d3c02c8bf7029e137c6188cd501e61254a188cc682730b84661405b80b604de24a8cd4826b0834060404b8966332c025805500c60f243e6412d972a07ec104820118f6337463382df05ce1ada079c0552579018e2b48567093a12cc66583c9076101860fc81fd191e002c66e405b8ad215941c78b7908120f046678ccb0ab612cc96d4059972a217a02ac56b0ace018402a8c4b027a050c09b8bf71962304402c82c305ae424463d92b701e5016602a8c4b026e304409e8bf7028632c40a28cd102662e54096405580c601543818c11026a05d45fb405580c60154658813f02722fdc4b18c1080ab30c402a8bf7026a30440a08cd100c62e5402c80f109690166031830880ab))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c20b804f0e22039445580f9091a0dfc014802101ce22840778715155d03be07687151a464c140c740ed865205d43ec40e5850603c4072804f0a8a1534365848501ee07943328401004103a637183f705060ccc83f866d037e05ac0b940e58dc603942bc8283066641fc07880e908be0d841fb84e9061503a633280f1173d039607380f1068e0d848fb822f045a05cc30680ed0506059c018838101de0394074806881df08bc11691f702ce00c40b780ed01e20d1c849803702e61834077845f064222842a994511eca03d410a8d1e81eb51447b286ee81e72e8410a883481df03bca57871c81df0e04299868d08d503a60ba88b5042a0aea073c28301ce03a413240ed80f20204075828301e21974335866501da054c07182bf0d4e053403f822d19de48348fd90890986154c5cf40ed822622aa075c28301d60aec0ad82bf042a10e2075c155093103a610c89a281c70c0c182806881c32dbc78d829b1f01036e2ae92e2819b03347e040cf8a42146459040cd9c5e0a5c7d140c18df202fe1b88ab4812b1c0c4b18192811b054c7cf40218dbe0082045c2cd06c10226045888121e602245a4408b905613242cf8b7b1662403456c4089a2a2103a043d58b1cc9019e218860080cb144c33d8a7a80c716d4a1b85ae80c303c41668d6c80b70fb436d822923d2191c891405986760a9a02ac6c12a71012e12f884a808f1b4c36b40398dbe115201bc60b0b6500d636c85e8805b0a5458140138d16183a000c41101920004a0287e304c61162005c2d50016258a008c2d7041e152c01581ec80170fdc848400380b2002c5fb801119a2012c6258cd50922000c5d48177011a30c2001c01119a2002c5fb8cd5092201640258c4b01ca000c60880eb006a011c02a856b0ad2004c043808900c5004601c8cc700b20f7c025805a8017002c0aa849900b1002e66880111752002c66a4011800630440c0817b00ca312a005c0590072331c051801118ce002c10a80668017028c0088c67012a00e4663800318222e542b58567196200b40058cdd257e162c017837906ea06e4ab2888b1996105c0fb83c700c216943e58c7b0eee25a2005c0cd006a0154005813f0a7a20dc01b8c4a805b00d401c8cc700063044023856b0ad200b407480f5257e30c466e808b0e5204fa04ac0590072331c0fa8067196208240fd8cdd16e231ea033c15325e203d4a1a818e802300e4663805907be00440ff8201191e32c407385428023004429e8c4b02ea02546184011819a01540338cdd07aa002c6588011006a00e4663805907be000c608804700aa449440680bf0a86323a033c03500b200e466380031822011c2b585690ace019c65880c1189603940a881751aea30c463d80ef0116530c66240c180960162033c0590b36019a04ac059000630440cd813a806b00e46638059006a2fdc0198ba9012a33442128567130e000c608935b1af6332c5be849f1291025607083df02aa2354034405980b2334401c8cc719b2030404a8bf70a9e09c204ac0952131030695580951896000c0608c10811b000c608804700aa15ac07780350ad2004c0468bcf010e50ea04ac039198e0164668815907c209ac66c40598006304402c8c4b012a03ac077861b17ed025602c8c4b019e333c1e880031822011c2b58569019a036c5fb80e3186203b45e780f3041a1ff43918089012903ce29d8cd481db333c02c8c4b019a038c9a48c3081c7036c5fb83d10b76335206dccd5019e0f4402a853b006e1ff426e40cf806a00cc30e8bf6812b05dc5d44059999e0f442a0809517ee00d402a8059100e03340f04095999e000c6088195186205ec5d48095019b00e466380031822127424f9197199502562a083d100aa00cc02c88071b8901862b48567093e0ec201cc06119a215942b480390281019e0258c4a80c3018466783e500ce016e625815900b5019e030804b199d01862b48565007201845fb813716f101960ca8c3080c300e42b4856502aa018466e83cf071a1264033406182aa0fa40328ccf04de323c0308cb106d2016c625406180ca333c2b48565007201841c6815508c6038466a8415175101962b2856900720184032838c80cf333c032c40d19a901860aa83cb0786333c665826f191e012c62580e514ae319c11b861c8097000c6088195033230c49e78bce807300e40018c110f7e1edc3bb804b189601841e08065079a0f2c1e78cd1199e337404a8bf700ce036c060c199179d02560018c11008e15ac2b480eb0e46066404392cd179d019e0018c110ad6159c0aa844314d632c44b48c7a80c3012c62587a9007201660018c11008e01540ca819918622f3c661916d191e033c033820503f2081c0ff8cb118f6337463381b505a24622025c7b70072012c02c8cd1092600dc5fb40598f7e1ddc02c87a90f6e00e40018c11008e01542b58569012a02fc07180d701ba019c6478bcf1752018410281ff011231ec6588c670e46218c0758bf6812b195466c405b8ab613ba02cc0031822159c1e683cb079e0f0c6688ccf19ba332c0ac80e507ce166c52b8c7b19623314633404b8f521d5c0018c1100961d245fb404b8f6e00e401bc0031822011c2b58569030205d45d48c31011603bc391400380b2030402c80370e0630c40768003198e01542b3925b093a012c3e28b27199612cc668849325ca) (ReplayFast.packedGroup 6 0x2c82050c71504a2028404886f906e21c5438995d5095a0cf430a89d50ba6097c31d87ad10a245d2050c001013b1be41b88a8481231be41b880010e2a1c4c2ab870d0a5202440508a8715060c64539809d0c2a0cdc37588730f1253744de40a18a4e14a40af80b7150e2a0c5908a731502182405085cc816f040c22840a190d60fc488c934281231be41b887150e26024437c95d4813b30ac37440918a4e09445748679164100de17a833706ca347a000c03700020bd461380910a520b5404e8715006e028400082f50f9e17b49aa801705ea099c6d3409d8e2a2f1a048c037246251340bc87150142099c6178000806f1c540508001012200dc04e83a704ce0a0c12882f71376097c84f409da2e61c540508267012200dc060809c806f024400080a10e2a00dc84990f900fe01e4294826d185d00de00087150e2600dc3828527171e12fc07940378002028438a8713214e00dc19a833105060cdc09440378122028436f86050e1e1a2c25a8561006e0842048c0a10aae0394050855700021c543898091218e03b40794091a4b224f2000c0a1012248640008091016e03b61a68175021502de04880010aae02da048c0010aae0244918817928990246000855701420244072d1cb24b61c0c07e86cb2b920cd2048c001061202842ab855d0abe024492c80ee81234d240ba876902ee05e49a981f301220394844842b1be6327455a40e5898603d442a8aef1e662922048c091098603d442a89c6812342246f989d48003028400087150122099c65140018e12154c2a780f90122028438a81371da614a4709923921f20b54040807f00f204cc2eb87cf01ca14e46dd8f8d1f123e2c7078f4907a212446a88411070a00047c38f8506ea12aa072d0f905120b540bf80e526a655143ee80ed10c104de07c8091014204d67698e9d032e36ea07cc091014203e4294883d22e602a207cc0a122e648c48ad856101f2138c33940f9a3c2302a07ac6811cb5032e03c811481533a744f78ed28123024493a80bb012202840548715108a032c13086d481971c5412840a981221c5442280a1015214a439f80cb013b1c54a2895bb013903b636686df232e463ca7885830b0e139c1e284b906f200c2065c091014202a4294873f0e2a2114060c26128a102a604880a10e2a211405482611ed502a638a88450df23dac1b8809d84ae274a048c0c122e6027404880c105061c5438980a911be03ec8bd80b7869a5132054c34d0195027604880c10142486c29480a10e2a0c948d6826708160b5404e409181820a0c05080f10e2a1b7c13380910ed21b2483085290a4e12e48b9921b064a0df44589239013b2f1ca2840918e2a0284060820b0152154c382852922e612fc02b90f9243603c436f84b9097e099c2ff809d064a08b4018809106f205ec156886101da327c4e094508153486c2ff8605064a08b49a0870f0d9643e404882ad155200dc622916a8123059c14185ed03262f2414382150122483405480b6818f01e484940c1a43202863868357018e028406080f9069a03d207cc30901f204b64b1818b25563a84087cdbf032e3b5a07cc309118103d60c7818d2556258c3cb40c185ea0284386871504ce03041a68ba081830d5c07a40a1a4b2157c06383570e0e1c3438a80a1018203e4141834d097e406c22792fb045e04440c0803106f21be405fcc9d017d03e6133830901f103061ab86f90182043c20f83710b95043e37c83711641030638a8bc70e2a0284060810f04a1030638a8267035a06ac2ae855f06ae1c1c38691cb24b6009481880ad283e2294060410f86ae03d4063871504ce157c5f582f501421c4c37c85ed03020dc43788beb17e22d542088517156902862ae855f018e0d5c383870d0e2a1c4c05080390b2a043a094c2511b2e52745258615063e172a091d0c30fcd043e0788267268e03cc07ccbc71e9903ce1288d97293a292c30a80f881434d1c1ab80a1030a0604085830901e603ba085c283089d03be7508dbf0336396a050c403035a06ac29c92f3014210ac80d8309021603bc015890d232e2002077c30901dd042e979901b268e03ce0288cf4818f0d5c386816f02d60c8c1938167018e157c0ba855d02ee06ac0d693490e06113c07a80f281f31f542e540f5ab76172a079c71504ce0c2438986f91f460dc40778ab51642146450f914b224d03be29c8403085620048cb8b970961031e36f87150e1a1c2c1ab816b06520c8c063871322e6032e1338ccd17d20d248a540c7812a4f5c2b88560818b031406580c6818b032c6cf80c50eb63b3a065d2ab1a721fdc80080ca818f325c77f80c71b3d03ae0828b8481cf16844c5404180822e12072c33502fe0cb2014c02901ca039c2a9871d07f614c2073c0e70ce2039407588ab05aa456c32040eb81d6119c23280e301ce19c40148283292203bc15f860702f603ca077c0e701d6117c23382ad0fb903ae01480e501ce03ac29a40e78cca00a4078855f173d00a601487072a1a00a436682830e0e47dc0738175089d039e01487070e0a19c438a804f0e2203ac0038aaf1a8e3e6c60740298dc603c414184170052079c244948102e2199428180208053199401440b783a2181a014c0e501e21b8c01480b7029a15ba05bc0290e22013c371864b0e2a2abc6b580e7016e3382073c0e50e2a14ba014c6e301e2)) (q (ReplayFast.packedGroup 6 0xec07e803b069e1c444de82591505054619d89f4828b1e341194143828605440a594af028905460a1803b02a2050c0a9803b16b22b14128844d164240148c987f10bd61fbc85e4153807600cc38887b11451054614980188287040c0a180e5807603945b44129825209420a1c143029752bc00b4143893a040c01d80331642133c5b48017158a139467f833b0e220d4c128844d04c218c44218f58820700ec0a5401d81e600ec00e81030286052ea3c8a90828751e435f8a850ebe29f2081c6bf0dfe21f4813810329ee007600e80330ef9007600b86bf003a554437f401d81e60074037c03b069e2a1200ec6bf0df2127401d80330dba133c23b86b1028609f40a5850f0e5600743f681a3087e1fac24b838310c210ac5b2852d09ca01ba0a5c293028b00ec00c414385261afc01d91a5003100de68f9083006e0da47a84103a612005a06bc5910b2e17441bb40c98d6618b4081403b8066001c01d801701920fec1a280e514fa1c44128844901ad039613a81290d21035e31c90bd084e0cfa064c033000e06a406492a102be0fec06b8aa126ca27e206bc03b002e0fec06b8a7d03e2273a06bc033000e06a401d801701924a840af83fb223a21f444190270eca49340cf80b5137903261fd803b0066035c07280070e2205040a18b3901922a120a1c033000e05040d483450a36051440c8143208e49442178af114fa0404341863d160d050e0198007028605060a08a6e828b41342f093091541050e28d8825103216148238b0082831eec57040e58076005a06bc25107f6035c0798a6f14fa185c1a089bc81af035c01d8033000e04a43a082750f5e1fbc88490bc81af00cc5bf403b8f2a00ec21085fd0a0a120c2848033295e11a4a2b94f7073e001c0a0914d01ca4d240bb95b90772035c4528f77109a2fbc55240d7993a270201dc0330f6214ac3ca80f100661b74386803b229a20eca5795b90e0a158c0a1811302ea06bc06b8c790d322fca0a1c03329ee0d4c8a682b702ae475c42d84ff08a100ee386879500660fec1a994af182611a476c8ee5067600ea0a0c0330b6104fe0d486c2827b147c28e8ab4827703c400b41398c9e030209bc44d014f06a4053413384ea04a6881911f0e81042e14486ac82071a7ca3b94ac82031b3c34f40fd869e2a22079c033000d03960198a9c814f14443e99164813b00cc359827f0e3d006604e8a9116b200644f08d61244900660198007014e2da436683570e220a24019835103d250a4a26935302d6059c4f085d504ce1c24616803101ca17ec653939724ea513c8b580191b1e16b41db852e803300cc00c801125b214fa072cc2721222f62053c0a716d21c341848d9706a21c440728267210503963888033229a56e46cb83090baa3d22053cd9706120d441a28f82813b029c189809c81930d2c57440a78cb6278204ec0e51449017e64f8d571f2d00ce019837100022ce2019c033013a239c471805f0e2e094430c826101e60cdc31b911d14622204442882b0f021fbc81990bd13fa32b432b836f087e0f4c06894c7034a1cec3a38353002e03f454b8397197208940e080a7047902761a880f280bf00cc4bb80f280671c5c12880f300661bd419b863704464f9420288a3072e4aa43bd884f120a1e8c17c403381e61bd419b871704a218dc04e822300be060c9f284050f4e228c95480330ef62414568836f06d644fc2de85bf02860324847409d8e2e2f1a025d32b0a4a027402540f381e61c5c12894af002e4ac420186370a7209841a290fd11022214518882b0f021fbc81982fd05fe208c85e89fd06de10fc1e981a701fa25eca4783f313d503f60e29021248e08f2079c0f301f32a9c1f989c281e71c5c12880f307f60bb42ed80f90832213a07cccad15ed03ce38b8251080a098430c871704a218dca638a7881df48e416a818a81cb2a3c98487a30f122774a6e8af481831c6c0008720816f3b6c4218ec28143142c00a409f8426326a04ec6a1051604041da4095812a196200ac0b70a4a00042af855920464caca2b80a112c645f400a94c906ba02740608f8e813b02dc2af85592046450c292945701420274338932b000253241ae866b212604cc03f801522fa258c04f86e10a72127407882f10576312422d958f02fe305c5cd81c3178617e46b28d67209102de29280b701ca15849eb908081cb14943819080816f02dc07280010e360fec1ae40e5816e1c54a64835c818317e42e540b7816e1494811932b28ae027c0ba80c101ca05e4292860d0bfa129c7d780ef24ce55a41968a0681df138423d40e5a65614940ba90230bfa53241a1817903923ebc503855d2ad103068eb8309042a05e424040b78a4a1b8481185fd0c06026c6a540a18a4a120cab884c32576158204ec525264a4cac38193d70afe424a048c6430619012e36984f2808f3e0c3868f7e80031be41b8804700021c54389825114a22a14aea804b13aa0bec597864d0d9224da047c3491a59012e542833d2ba9011e000809d0e2a094405086f906e21c4c05b804700961854913801680971c4c40f40478e261be41b88091014202dc36f84510a1611d4590804710f22baa023c33d0c2a174c02587870f5a214417a808f2b6a524c0ec81a3087e011c2b040b7816e142c4eb8b210cf2271205bc9ab13ae1aac30a8275067246540af816507ea) (q (ReplayFast.packedGroup 6 0x4e485a801683f3430c09c9295162d07de86f90c30cdd048e7cf819280730004003803903ee07e43668123099e29420fcc7050e0e3f520fbc6cb09c907d628981f38a3a2c8201cc7050e0e048c0d4811d0d9a1a2c73480391dd507c68d691730669048e09181ed8002001a091c6cb02721b2c0f68da30d9a080c1a4913702461eb20f6c6cb02720d341a487050e0e3eba025c04b002907a6ab9839483cf08fc9388b2083c33a048ea8ff883bf2ccc1a141d3869a52020e8c2a92aed07263a681c782fe21a2099c0e90065014619d83490265003e00780508113003c04441c5801e0eb20dcc00f1da106d600788408367003c6c341b1801e34820d7c00f140d069e0078522834b003c5e54195801e2e920c8c00f0f7106260078a2c8307003ca914173801e52720b8c00f1645058e007899a82b3003c4cf4153801e1c720a8c00f13c5052e00789b2828b003c53f4143801e2bca0a0c00f142d04fe0078b828277003c56f4139801e2d3209bc00f153d04ce0078a8c8253003c5b3411b801e2e1a08bc00f14c1041e00789f6820b003c5c84103801e2be2080c00f166d03f60078b1881e7003c54340ed801e2baa075c00f0d7103a607480eb1f8a124471040eb8926123c71240e9992a3f4a073c8b7060e06fa004c0850012074c19a83fd07fe0a4401840e59f5a3ea429d8faa81c349e416a8d6c8193003ca5140c1801e49ba05bc28b29a5029e07a84c31579027613d8016811f0384646406f8f2250aa021c3f1241221cc435868902350106007813880771b7c3cb82110d361c1c2c04033801e023a005c6f90016190c01d800f0a4a42040af801528ae120c36984c5022e00cc00d80c0806715840d18bd721f9002e00780150a4a420405094c9140e515c24186d3264a1be4370803300761304262801b283e002c2b081790c7e2ba201dc525068600aca6480a1264a521c2ae80350fba25c493a835f006d00d600783548067003c060401d801e2c3a00cc019003a351411a8d3a803b08ec11c8f1080333c747a882371ab5003e00780191672003c01d834f150a00ec590803301fa001a00cc00f00762c84ade806e801f00640198007001e52bc00b801d063a1c44a578017068a143c128861904c200d42fb8a7c806b0d4437b401d801e52bc00b80190066001c201801d006a03aca3c831d154100d62cc86b1068a001c287847919d61af431e90f30fda09e413b83dd110221fc43e877b1032132412290df01ce13d42f985e5020e20743f08737236e40bc26a8452803b006400794af002e00cc003801d068a00d4075850f19c60104019800701d6143c51c887d21be53d453e404186a23f040198104806b005c01994790e3e010401a809d02021b445a785ef14a500d63588b89153209d401a40418d7602745c49433153100660198007001e0074a578041007600cc59e801716d20064a3c8a910e3e11f40808b5c808352bc01d86f9002e00640728102801f00cc0038041003a010c00794f7007604dc3888a9100761b6c1118ac516b209440b18af6801f00740208033000e010c141835301e200ec59e8ac50352029c5b487110d9615142ea8267001e07940d98ac116b20d5c1c480ed1d8d029e019801d0082001c3be80438076010c50585a714221ccc4d64043807600cc1a28019167a2b140218a9106a2029c388825104c211340d482671eae27cc05b40a7807600641a280330e3e4a7c5ae80a7110a40cc0d4912d13c1029e8798b68808700ec021929f16ba11f43888b68808709d40944041819200cc00380430cee007402080a70e22276c2ef8250814f00cc272803b036214c410e404181e6029c06483510066001c021813306ae03a41499479008103a636983510512005c09d800f01ee2e1409f80e882671b4c144832f075606cc0af86b309f6204c8198017068a126c5c28711067e0942079c0430f66010c0798a3b154103ce079804308f204ca053c04308f203cc05381338e2204ca09fc1c12635029e053813781e200cc38c4133826e0942053c0a7019328ec02140a7802e010c24d862507de1b640538711170a298c0648b89233227e2053c25101e6010c2268479014d003e316800e8087010c019800702661be40a041338066001c5708a6f01fb1c4419d814504a1010e02180170066001c28780fc820b00ec29940fd850603c41a88033000e108455d9273255a18a4386835701da099c4e08bdb2136351a021c033000e03f4287804304a206a42668aa680870d1400e8abd06a204140018ad70086187c55395d113850416082871115c104161a286bd027e270a07eca6f00660c74003404385260404568401d81e6007402180fd0e2204cc1498105028504ce1a281430e220a4c5c29479154209d40998b890db249ac59c87f5162104ce149847f0db21274019869f0bc649ac59c8d2f09ca1aec36881c10a1e343414f8a6281fb03f4019871e81fb03cc00e8143008603f4128803b069e04cc54240fd893a00cc267850f09ca3fe43868fd28087005c079801d028603f428784cf02960d4c0a8871102a609440218fbd1ff20cec38692ad14dd010e28784cf0085054e24e803309c9054624e803309ca03cc07e84cf093a054401d80330a621e720a8c0f3003a050c07e814b0346143c267879f15c103f6079801d0296050c55a91670a22204c37e81a902a2) (ReplayFast.packedGroup 6 0x4c015826d03dd00ee0d181b51b520d243978d8b07f209747a98d3d04ca095c5f94023800614ac153870d000e008c00481571ad6416406e856d27b20a1c6c481b11afd008e00380030e1a14ac1538551004307a41ed80118362014a004c003004600ec001852b054e090436f82d5002200846a681b51b520d240d4872f1b1608f41fc94ef001206940c58093057900ee001802300061c34001852b05aa0a9c6a681b51b520d240d487050e5e362c14d94ef010a07ec0d240218e1a000e1538241000e000c1c58021009a00ec918810d008e1e5c1708051090645e418d8545035e03ac14a92bb006a35ca028c24100060084026803b008e1e5c17086cd268e0e2c00382a70dbe018c1df80511a4615bc347850680a736a46c587331a7901460d488871b523c0a023c2a70042001c36f80470f7900ee0018021000e0a9c01d831b001e0c24750805322b6043a01dc241000600840269347000e0a9c028879724f204bc69180530076003a028c0030042001c15386df00a2107c023800f0612014a028c24106b201369998fff18160ef41084047a2864b3404c82728043000c15385070a124d1c840848b07fe4ce4003943b19ea06c47598e7f03363792001c2a70482000c3878fff0d2e00e40108047009a05d422781af1f5d011e00381790f7a4f3c6a5402180060904a84860d0552001c15380fb09be04ac12487bc8007085c062817502de05b41a18179000606dc0de81bb057e17ea001c0c502ee085c0b7816d050a0a1c0bc914d02ea0aa400382a7008e17ec82c91d708a201f428191a9108e00843088003006601440f0851b0a3a0322001c0030c7e0eec55a89d115c6016c5404047818a085c0b7816d02f20d0c0ba9457094e06bc1558707016e003c02342ab9536005a142c241260a35ac12481bb8c1a56740dd424984be348a062c2170552001c15387bd034e351c3de825922b60a145e08ce1036a081c1ea853d0a3a0d240628e451dc226140be8bbe842f0aa400382a704821b7c26f82d524f248e487c808100f24d043de824909ce11ac14d8a75035e085a154c2a704821b7c99984830cc645e407d82a900fa01e48498ba30b3a03ac14a95968553090499982a70cc6120c8bc80070dbe29c4154816f2abe16a2154c3f92aba1ef2153c4e5090614ac12093330d964ff4153825f23ba0aa415582ad07fe108c05688ca855b3a4427242ab89ca407c19184e50906108c01a42a9aa6a1392153c4e50a56120c3068504854b00d43ee42a3a906062a14fd15b0f790a7612a8c4f06ce397a148c13b0a2a0402101d225020d06fe0b7835e82d30ff41fc860d032606343ee92ab02d214041578079199a3ebc9eb8ba305ba06fa0d9ca6f0a3606ca0b9c21901d5047e4a78e0c813b0734649839480db1a149a9806d05220e52036c62f2ae64d4c19781670729003e0368a4b02e60d242e58075001e537c6cb406d94960bdc0b98349053e172c04e8041053a0004003811f0352080c397852b266601b4523409d85ee172c0b9809d14890a7e00b829f2912172c0b98a4b05464474003887d21862dd2151c01702e60054101954922a10a7e6cb94890b9614340b9429d80820902128c86d04a1035e06b8250805300a4128429b8fa20942010c02104a10a66a768250809f013c128406d80da094214ac8a704a1006e00d82508517366c1284287a9ae09420f4c1e904a109fe58a825084fb25cc128427b8ae6094213ccd7704a109de674825084eb357412842738af20942138d32304a109be45d825084db540c128426ba95a0942133c3d904a1098e1c9825084c30e84128425f898e094212ed34b04a1096e2e4825084b319ac128424d8cd20942125c66704a109263328250848f198412842458cbe0942120c64b04a108fe3248250847b18ac128423b8c4e094211cc67104a108de22f8250846b119c1284233935e188c3f3933b10e6190c41589a924562722052c3490149035e31380d6844700046cc40e181c218020e9c16f03a5035606a8d5283d31b7c2e741cd8c5e07340f44205840a1ce4102879b04460c020fbc51d0d520d2437688750e6206a42a384d70a9221dc819836f06da081406981f6844f21f48619270823302d432186bf0df622043c4941d04a6092c1d283a9044e097412d8118830700040c1422f8d7e04e206ac22f01aa08cc117900101aa2b1c92c82e1194508ce16b835a845f49640248ec1200202f479680250092035479f82b106d23cda114c347263d023636885ac8033006401b818f011a064a0e8c1b5000d006600c81d1006d047e1a4811e844b107c10ec9f9020a349c1a487e710e61e24a6e8b108437422462682c4805f1834015802f28b2162412042198c06183436984cb098a13841bd8b410ff107de0fb881b0a920f4410c87670d524a542fa8b4b10e2114c3e087e514021cec9f580450341086640988770cdd084e1a4821323e5085e01a8c0e842721dc81985f0841f313c1b2949e841b118405584da8417065401b42018abe07fe65b8f0483f70a0436f80f103062eac25e82f283f340ac00b4139827207e45a781fb15160e1c0fc8b4f0c862bc20fcc001000e06a40fd8a8b02720cf40fc87ad06de095c4ed41fb93b607ec0d48139069244bc0fc87ac83f7001c0008b4f0272276c32281fb083e2cf4ad98b1683f7276c0038001169e)))) (q (q (ReplayFast.packedGroup 6 0x1040018a910f322a1201bc13b006e03e45704037956a01040008003000e07dc5624021a2e64aac0d78021031e00be9a4943b01321a92013c1d5039e08ec3a54021804e00840074027804e00042fd95a106920d140a582571e9206547a64027835e009c9298309001e00bc4b1818c805f000446081950151009e01081af02d6059c013935300620104000800300720904387852f090a45cc5a98309001e279404a9093175a01e4056823d00d6330421680eb065603da013c1af06ae003c184832902ce05ac0208001031209045a98195004e064c95585710bb9009e4b19487053e2aa2011d09313c9008616180108037153c00440198a4a002200ac2870017002c0048525045e153c2ab8553002a006437f888110fe1e2439a813b0272040400e816308ee190c01084a10036128c2dc83a3038a066408b823f2842041c0ec81190456094a010c101003a190c0048525027211dc1f6822f0dfe21fc39a88810fb612440108023087a066425240238012149400e822f0dfe21fc3c9888110560e8c0e2823f004e045c04685b704b6008a013c01d0012149409c82c9002e107c1a58136804300242928139003a08bc37f88830eca155c2a980210746127c0ce81a102be02bc21a8d6905aa2d12010c0090a4a08bc37f88810fb6007432183ed004210f2011d00d027d006e77d8411081a34dc77892ab232e3bd200cc3490012002c292822f0dfe21f48618019156a2ba431086430dd601d420f83871509006600485250692002c11782270dfd005600580090a4a08bc37f887d218600541a482c0802b00240058525045e1bfc43f87350f2622043ed882b0aa60054117813b0272040400e8159022e058c23b8643023a16e436382c9088a134c268811b002e03c400c82cb0b890066080813b201a04fc11d826d04b609ac5cc8590802b00240058525045e1bfc44084c91056155c2a986e1027604e4080801d002a4034432813f023608ec11f825b013600846f44015803a08bc2db8015047e09c404686b5020d005611786ff11021f6c00e8643088a04e423b83ed02c6056443f87350236071421b824f0bb2129421e83d103fa134c56d819924ee465c98b400b80022c445708225154201644fc40098dc200641a181ad0356515c013802b0002010400480370046005405084830da60a348119081035e045400d80eb0bfa05e4017827b0436164c0e5847b09c218fc0058b388047008c01bc04100320a640bb9346804700642ae834300564ce400480410002009ca1d94570046099c1cf835f127a05e41af893d1f5e05d4099402380320d0c015933900120004013943b035e34ac0bc835f1279002600c8343004e50ec01581ab035a53240b781d3299608c415c9339015a33d40ef855d0abe008c00780e70012465c42a80f5014e050c2908ae2804700641a181ab004e01040e994cb02de1424283868f0abe180c2fe869505d20cdc0d680ad0056532499c82310046076452681eb2a22035c13c826114ba16dc05f822f011218d464e82330c464cec3238aa280470a3c177831127a64cfa00cc0410031006e02590230686120c0b9801480330064811804b28ae53241a18001264a00543698483014203ac10c90910036158401190a1035e00d40b4835f1935008e03d82a4803700542ac801a803300041a18027003202f43cb81bf1a95007e000835c80330b5400c8343005651f42b0800106be0d0c013816f2996007a00cc2d5068600ac095813128fa05342b0802700f202e4108808128ae357c00c805723560e647e380e9156a00dc3ec817f082a1a4a00cd0c7149a0af40d780351f5d00460008019004604a40118007002206a400e8763020d008e0038023003200440528a55014a0d240d4845108ea2c8403b872d0a3a21c4435887510ee1f048268731206652cc1b6836f0a3a02941a481a915ee255c8d8854909ae135422582048047001c00880190046005c05289e103e6214a011c1290352008c0a587630281008e0b281a926261e943b2819f0043007405a81068023004400cc041000500460208011000e006401181a900762a440d4802100770d241ab800f2a0a07e2011c0190022001c0d483490082008c1ab804f027a57144dc872f136d008e008800700822a44010c1f7150900660088007069200640108a9114fa2d2c5424021807201740c140198022001c03a83491cb227844e78b4b13a900460038137003a041c08b80b503520d5c14481f11b2a568412b8db0801b01d437640099be6017c55a40038002000c004852b054e008400c817902ee00343868191000e0a1c00880e51fa60cec0d9400d854e000c00484ff0032008c003817702f214ac26f81750e1a00341a481d11ece0d8c7c5400d9f5a3eac00881b504fa14748cb8e171cba00347d340238ada416200cc009000614ac27f802100321b7c382802300061c340038009054e00645ad800702fe05f49e781a704b2184c043942b28a22f0c5dd853d09220f5410389851c79008e2c080348033000c00484ff004611442958601000e0a9c386803b22da4aac00c403b810e21a41a481b48047001c15380030a56002401081af187e1c349e7823910d21cfc105402182de0026001852b054e1c34003802300420022011d25900064534003870d0e0a14ac01182a70dbe00ec6bf856324b6226404b933901d6) (ReplayFast.packedGroup 6 0xcc889800c8043000c00280210046284c001403d996635ba016c04f1f59009601986ab0c42458c435911920ea004e02e8269242900160038041004a00c40018021001e0a4c800802d000a004c371948b27b2010c76a8f071e0236741048147008a3ba4170859d04e2070c01e80b30162273a021c00700820094016800300620a4c80080050026003ca4593d90dc600840218dbd1bd2378c83c82091b960b842ce82711b56070c024803d1a4a03446ef8237049a091c2be403d80820f5401e4043800e0104001800f006201140cb80c31d3e3adc7548eb10412051c1ea82e10b3a09c40e1803da4ee15d40754013806a06bc6e18ea3032e3b7a002c041000e009401690010006008414980130496091401e807f0292010c370800b07f200d4002808e808701040018021004a400401680130496091401e8149001e010c025403d80ea001c00180fb001e00c409582b5093a00644b5808d09da32fc5f18d1118b6346c06181c303c500b6003804104721582009c041000605bc0078031009612ec369827f096e10cc010803d002600b4116936c807b000c0108323007a05ec06f808e807b0c8c001800f02de012c0928293024500b6001816f001e012c369828900420a4c196809f02fa2172012c003001e0a4c0a78025024e045401680d9255630a2016c041000e000c01284b30062003c369827f095e00640ff815f0ab200cc5948af7044620840174025800651f407f80250056053c91c82d500420a4c07782a327f602ac81c8a770ec2012c65b4021852653a2001c0070006021c0038003004250ac2ab8fd68043001c001804f005a155c010402d809e00cc19190d480070a4c00192750175000e016800305264aac92c80bd0176062c01280ca805b45cc001c0030526008401a81af1cbd008602d806e8007001c0108557010e000c0ba80239992023a010c0070042155c010800319ea05d40664021882650aca4c829d0646013a007c29300a200f4011868500be00b40238403001e0c240108b25015a015c06389e48043003c184809513ca3e3401084111a9d011e003855700a900b600380550aae01040038037004600f40289353061e0a2c149804700da075400783091efe00b4010817b0269017e02880470526003c1848f8880af4aac09a4023807a014402a80470526003c18480311f1a3e2402b80750082001c7c48f9107a63e3401b802302fe061c0c28e9d1c1e3b4c06884590fca1d4493d854f1f15008e020823d04ee15ec8b9948b02f2008a02bc40308223544592817f030a04d201ec0510526003c18481af007901560288293001e0c247c740478082001c11b804700ae34fc02a405b869200ca02bc55f000d01560038553000e01040048047046e00dc11a8293001e0c24019823922d62aa404a8c75019e1f62023c051000e157c149800f0612011c0968c0a808f154c0034043a96e001a018c29300be01042db80310d7a010c08d825b027e1dfc0834043808200c435e85b7205621cc435882b201e48ac88e8b0704b62c02018c031242640aa00ec1c5003900f601a8f7e80770a5c71240298076010c0144033808e00c608383f30039000602a8047000205441f981028003000402a8047007a00c423c80ed01e600cc048403d8002015400e804702ca0fcc4de4031808e00c4ade814480630fc42374001808201540008291046e03c4371834d00ae01e443e90df00d200c401e815f09fa01ac1f58061045100f60208695069a0a0c11e80f12036079430292f310c20de46408077022200f2018c04101e20154000829100ae01a411e82372ae602f41a688b10dc610cc025806700d6057c0ed92fb00b60194018406b808e08bc405801c80d311d4219806a80c301040af8055051605ec0308475010a13f2018c04111860d34458823d046e55cc078820d00620c3c26d82630852296c0718069086617b4621804b0302158202bc34d050601e402b887d02be437c03e808587e2007203ec4fd08f2040203bc04101be4afc3a5400180aa03c403b807d05060d3403c887d21be4884042815f2432038404380011855021e209855719e90216910810b02be015a03ec04708f213dc09b40778202015602c80550a1a0a4c04289d480ab017403e8a5500ee015457b407d85020d2403e862313c2095c11081e6810b0d24042407d80b201f41a683372866143454240858c8a19f4311808510e6220437586752845021602080370442188c12b87810f123684121910d080e028c1c8828b0e8e0fac3b685e727a901f61a6807b80ba2a4418a89e080f3080c02340758a72001a035c4f102e211e407e4065913e0272031d2ab038d00be87e922505650006000802e80bf000410e405d80022da202dc0010115016600081b880af0004a484053800224fa028c00106c1013e000835e809b0004550404b800214da023c001020900ee0008b04807300044f64029800228d2008c0011671001e0008152800733840bc8cf4800300040208003025200040808001000e1e2c08394dd0039001e0f6850f00022044862801c800300040038041000607d401c803b0022013c1a68037005211041a48fb88023010400181f50022005a01dcae90082000c0fb8af680730104001803915ee2ba4a388a7c8023084c00840398072010400181f5007601dc0088349062e278201dc0650073)) (q (ReplayFast.packedGroup 5 0x1ec27c8a85088e2ba2001c0050002056c0aa85ed00ba0044a38804c8003000c00b8007001a06ac089830502ba04841408831116202040008041000e002c14c826f046e07340bf8a5b2071003600381ab000a044c007841f01820032007c00700020012006c041000e107c00c800b0532007ca77806317a5001600b8003868a000c02080070016006401986ab0c4640ac4398781000a097c3198059045e4cea002c007008208dc018821f25e640ec13a40038066000c815886b201e0012001c0590006145c85a89d4800b1f7c02e4003801e000c00682d3000a001c2a98fd6800b001c0208005001a000c00782cf05a600c413a801d04ee005401b8013066a057c0208031001e000c16b82710049004e020800d000a0a4c001803104ea003c1698035035e004a00ec04100ea00340028293000605341888215272e003c16982d700620b0c95580711ed23f647e88f3d1e460f4c06981dd0ef21fa422b807307663f5a006c0030526424400e8041000e003411a82370abe1f7200ec007001a001400e80210646154c003915b040100860078005001a00741448473001e0a4c42e935505d61b4c0258fd6803b001c0278f691f1a0da477485551fad003600e800d00763e3200ec041006200140068275001e004c00e8289066a05e43ec401d852600d2009d31f0059003600380410006003c16e8031000a09d4010804f001a0ccc0af82e905c21b8c1388279019a00942ab803704a2083c014400d800e010403a8031000a000c0108023009e1b8c00782e103822e6c13882dd04f20cdc1918027178a321c0c581ff0146153c009803704a242240148019237e12247958081073a15d4006801d1fd6171c7f1401d808200c4007827100390036149800d10d6403c017805880530e0c0e08003001e0a4c019804b001a364c092812710d61174807858d005e017401480388027010400382930806002c01980250d560034310887310e221ac866878f2232403c00986ab0062106c8a085f502c2042433f86870dfe0a84029873c804f010400383370062001400180210046003c1708b9b04e20b9414981ad0aae036c0c2800904ee00cc01b86ab001a1884439886b219a44640138633005610741f7843b00ea3e8c7be8ff31ff22cb406a9015007e371a015c03300ba09a499d40278082001c018800504ee00dc2ab81ad01b6000c149874b004e08ec01581d72672020c98e8c9c8047001c01181ad0175008e01192ab0325008e027832318810086002808f0042013c53b808f000a047c191818b255600f40cb83691d3d008600380410062155c0c2827714da00da002c0050526008419b81a304aa) (q (ReplayFast.packedGroup 1 0x3c002841f00020064004800b07f23cac14c92ab0aae000c06081c88007107c02740018066001c000801b000e000c002800102aa056c2f684e30272) (ReplayFast.packedGroup 0 0x41000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33394 : (runProg 6 (evenMask 217) (s33394,get4 s33394 0) p33394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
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
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h47 h60 h64 h78 h86 h87 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33394 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R Z5329 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1919 u103 103),Z6150,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7086 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3884,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),(R Z5542 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z6418,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),(R (R Z7287 u47 47) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4501 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u60 60),(R (R (R Z5740 u60 60) u103 103) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2336,Z6646,Z2336,Z2336⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7479 u110 110),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4688,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,Z5859,Z1706,Z1706⟩,⟨Z2585,(R Z6914 u47 47),Z2585,Z2585⟩,⟨Z3531,(R Z7693 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5381 u106 106),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1954,(R Z6222 u47 47),Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z7137 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,(R Z4250 u87 87),Z225,Z225⟩,⟨Z1313,(R (R Z5585 u60 60) u124 124),Z1313,Z1313⟩,⟨(R Z2210 u47 47),Z6470,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2944 121),(R Z7350 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z522,(R (R (R Z4542 u60 60) u103 103) u124 124),Z522,Z522⟩,⟨Z1475,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1475,Z1475⟩,⟨Z2365,Z6719,Z2365,Z2365⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z7528 u47 47),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z4724 u60 60) u124 124),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1764 u106 106),Z5974,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z6947,Z2639,Z2639⟩,⟨Z3593,(R Z7724 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1099 22),(R (R Z5416 u60 60) u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2032,Z6286,Z2032,Z2032⟩,⟨(R u53 Z2819 53),Z7196,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4312,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1340,Z5680,Z1340,Z1340⟩,⟨Z2236,Z6526,Z2236,Z2236⟩,⟨(R u57 Z3012 57),(R Z7420 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4588 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1507,(R (R Z5799 u60 60) u124 124),Z1507,Z1507⟩,⟨Z2472,Z6812,Z2472,Z2472⟩,⟨Z3359,(R Z7615 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z864,(R Z5254 u87 87),Z864,Z864⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨Z2689,(R Z6992 u31 31),Z2689,Z2689⟩,⟨Z3641,(R (R Z7763 u47 47) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3841,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R (R Z5506 u60 60) u124 124),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2071,Z6350,Z2071,Z2071⟩,⟨Z2895,(R Z7254 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z373 68),Z4408,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1384,(R (R Z5706 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2273,(R Z6570 u31 31),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7450 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4656,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5832 u60 60) u124 124),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R Z2502 u110 110),(R Z6860 u47 47),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3430,(R Z7652 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z941,(R (R (R Z5289 u60 60) u87 87) u124 124),Z941,Z941⟩,⟨(R u68 Z1859 68),(R Z6086 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),(R Z7024 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3689,(R (R Z7812 u47 47) u110 110),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z5339,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z6174,Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R Z7109 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4192 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),(R Z5550 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z6434 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z7300,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4506,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5745 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2345 u110 110),(R Z6662 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u128 Z3245 128),(R Z7486 u47 47),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4698 u60 60) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1729,(R (R Z5867 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2601,Z6926,Z2601,Z2601⟩,⟨Z3540,(R Z7699 u31 31),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z5396,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u110 110),Z6238,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2781 117),(R Z7155 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4272 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1325,(R Z5661 u103 103),Z1325,Z1325⟩,⟨Z2219,(R Z6478 u110 110),Z2219,Z2219⟩,⟨(R u57 Z2952 57),(R (R Z7366 u31 31) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4552 u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,(R Z5772 u106 106),Z1487,Z1487⟩,⟨Z2433,(R Z6745 u47 47),Z2433,Z2433⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5197 u87 87) u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1776,Z5989,Z1776,Z1776⟩,⟨Z2658,Z6965,Z2658,Z2658⟩,⟨Z3613,(R Z7735 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R Z5455 u103 103),Z1135,Z1135⟩,⟨Z2038,Z6306,Z2038,Z2038⟩,⟨(R u117 Z2833 117),(R Z7224 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4344,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1364 u31 31),(R (R Z5690 u60 60) u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2240,Z6538,Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z7428,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4609 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z5809,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6823,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3376,(R Z7634 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z892,(R (R Z5262 u87 87) u103 103),Z892,Z892⟩,⟨(R u4 Z1828 4),Z6053,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,(R Z7004 u31 31),Z2693,Z2693⟩,⟨Z3647,(R (R Z7778 u31 31) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z5524,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R Z2077 u103 103),Z6362,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2901,(R (R Z7262 u31 31) u47 47),Z2901,Z2901⟩⟩,⟨⟨Z387,(R (R Z4412 u60 60) u124 124),Z387,Z387⟩,⟨Z1388,(R (R (R (R Z5714 u60 60) u103 103) u106 106) u124 124),Z1388,Z1388⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6594 u31 31),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3179 u64 64),(R (R Z7457 u31 31) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4664 u60 60) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1623 32),(R (R Z5836 u60 60) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6886,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,(R (R Z7656 u31 31) u110 110),Z3488,Z3488⟩⟩,⟨⟨Z952,(R (R (R Z5295 u60 60) u87 87) u124 124),Z952,Z952⟩,⟨(R u68 Z1864 68),Z6102,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R Z7032 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3696,(R (R Z7827 u47 47) u110 110),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R Z5365 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z6193,Z1939,Z1939⟩,⟨Z2753,Z7120,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4216 u87 87) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),(R (R Z5563 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2149,Z6454,Z2149,Z2149⟩,⟨(R u121 Z2934 121),Z7333,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4524 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5751 u60 60) u103 103) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2350,(R Z6676 u110 110),Z2350,Z2350⟩,⟨(R u128 Z3292 128),(R Z7503 u31 31),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4708,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1738,(R (R Z5872 u60 60) u124 124),Z1738,Z1738⟩,⟨Z2608,Z6934,Z2608,Z2608⟩,⟨Z3570,(R Z7703 u31 31),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5403,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z1975 u110 110),Z6253,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2787 117),Z7176,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4296,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1330,(R Z5666 u106 106),Z1330,Z1330⟩,⟨Z2223,Z6493,Z2223,Z2223⟩,⟨(R u57 Z2956 57),(R Z7388 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4568 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1497,(R Z5781 u106 106),Z1497,Z1497⟩,⟨(R Z2450 u79 79),Z6781,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3337,Z7578,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5205 u60 60) u87 87) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨Z2662,(R Z6973 u31 31),Z2662,Z2662⟩,⟨Z3618,Z7743,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1154 u31 31),(R (R (R Z5470 u60 60) u106 106) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2052,Z6318,Z2052,Z2052⟩,⟨Z2865,Z7232,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z352 4),Z4368,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1372,(R (R Z5695 u60 60) u124 124),Z1372,Z1372⟩,⟨Z2244,Z6549,Z2244,Z2244⟩,⟨(R u121 Z3040 121),Z7434,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4632,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1536 78),Z5816,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2487,(R Z6830 u31 31),Z2487,Z2487⟩,⟨Z3415,(R Z7643 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5268 u87 87) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1836 4),Z6062,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z7010,Z2704,Z2704⟩,⟨Z3672,(R (R Z7783 u31 31) u110 110),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,Z5530,Z1235,Z1235⟩,⟨(R Z2081 u103 103),Z6382,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2905 128),(R Z7269 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4476 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1392,(R (R (R Z5722 u60 60) u103 103) u124 124),Z1392,Z1392⟩,⟨Z2295,(R Z6614 u110 110),Z2295,Z2295⟩,⟨Z3183,Z7463,Z3183,Z3183⟩⟩,⟨⟨Z644,Z4678,Z644,Z644⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5845,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6898 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R Z7670 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z967,(R (R (R Z5307 u60 60) u87 87) u124 124),Z967,Z967⟩,⟨(R u53 Z1885 53),Z6118,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),(R Z7050 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3712,(R Z7834 u47 47),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z5372 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,Z6206,Z1945,Z1945⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7129,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4242 u60 60) u87 87) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,(R (R Z5578 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2159,(R Z6458 u31 31),Z2159,Z2159⟩,⟨(R u121 Z2939 121),(R Z7340 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4536 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1470 u31 31),(R Z5759 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2356,(R Z6694 u110 110),Z2356,Z2356⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7513 u31 31),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4716,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1760 u106 106),Z5958,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z3585,(R Z7715 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3794,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1090 22),Z5411,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z2001 u47 47),Z6270,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2809 53),(R Z7184 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4302 u60 60) u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1336,(R Z5671 u106 106),Z1336,Z1336⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7402 u31 31),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1501 32),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2454,(R Z6790 u47 47),Z2454,Z2454⟩,⟨Z3352,Z7586,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5211 u87 87) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u103 103),(R Z6018 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2667,Z6982,Z2667,Z2667⟩,⟨Z3633,(R Z7755 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3832,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u22 Z1186 22),Z5494,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2056,(R Z6334 u110 110),Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R Z7239 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4384 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1376,Z5700,Z1376,Z1376⟩,⟨Z2264,(R Z6557 u47 47),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7444 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4640 u60 60) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5825 u60 60) u124 124),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u128 Z2497 128),(R Z6836 u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3422,Z7647,Z3422,Z3422⟩⟩,⟨⟨Z917,(R (R Z5276 u87 87) u106 106),Z917,Z917⟩,⟨(R u68 Z1851 68),Z6077,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,(R Z7018 u110 110),Z2715,Z2715⟩,⟨Z3682,(R (R Z7792 u31 31) u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1245 57),(R Z5536 u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z6406,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z7278,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4491,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1396,(R Z5730 u103 103),Z1396,Z1396⟩,⟨(R Z2319 u47 47),Z6634,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3211,(R Z7471 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4682 u60 60) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1694 65),(R (R Z5854 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6910,Z2576,Z2576⟩,⟨Z3506,(R Z7678 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5311 u60 60) u87 87) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z6130,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),Z7076,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3722,(R (R Z7843 u47 47) u110 110),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z5330 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,(R Z6154 u110 110),Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R Z7091 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3885,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R Z5547 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6422,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R Z7290 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4502 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1422,(R Z5741 u103 103),Z1422,Z1422⟩,⟨Z2339,Z6654,Z2339,Z2339⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7480 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u78 Z690 78),Z4690,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1712,(R (R Z5860 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2598,Z6920,Z2598,Z2598⟩,⟨Z3534,(R Z7694 u47 47),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R Z5387 u60 60) u124 124),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1962,(R Z6224 u47 47),Z1962,Z1962⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z7140 u31 31),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨Z228,(R Z4252 u87 87),Z228,Z228⟩,⟨Z1316,(R Z5658 u103 103),Z1316,Z1316⟩,⟨(R Z2212 u47 47),Z6471,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2945 121),(R Z7358 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z523,(R (R (R Z4544 u60 60) u103 103) u124 124),Z523,Z523⟩,⟨Z1476,(R Z5766 u106 106),Z1476,Z1476⟩,⟨(R Z2372 u14 14),Z6725,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3317,(R (R Z7535 u31 31) u110 110),Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R Z4725 u60 60) u124 124),Z758,Z758⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2647,Z6953,Z2647,Z2647⟩,⟨Z3594,(R (R Z7727 u47 47) u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3801,Z88,Z88⟩,⟨(R u22 Z1100 22),Z5417,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2033,Z6294,Z2033,Z2033⟩,⟨(R u53 Z2820 53),(R Z7198 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4324,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1341,Z5681,Z1341,Z1341⟩,⟨Z2237,(R Z6533 u31 31),Z2237,Z2237⟩,⟨(R u57 Z3013 57),Z7424,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4592,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u22 Z1509 22),Z5801,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6819,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩,⟨⟨(R u22 Z871 22),(R (R (R Z5255 u60 60) u87 87) u124 124),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u4 Z1822 4),Z6042,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2690 u60 60),(R Z6997 u110 110),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3642,(R Z7771 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3854,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1200 32),(R (R Z5507 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2072,Z6354,Z2072,Z2072⟩,⟨Z2898,(R Z7259 u31 31),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4409 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1385,(R (R Z5708 u103 103) u106 106),Z1385,Z1385⟩,⟨Z2275,(R Z6578 u31 31),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7454 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4661 u60 60) u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1617 32),Z5833,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2507,(R Z6866 u47 47),Z2507,Z2507⟩,⟨Z3462,(R Z7653 u31 31),Z3462,Z3462⟩⟩,⟨⟨Z942,(R Z5290 u87 87),Z942,Z942⟩,⟨(R u68 Z1860 68),(R Z6088 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z7027 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,(R Z7819 u110 110),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z5355,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1933,Z6178,Z1933,Z1933⟩,⟨(R u117 Z2750 117),Z7112,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4208 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),(R (R Z5556 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),Z7301,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4508,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5747 u60 60) u103 103) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),Z6666,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 Z3246 128),Z7490,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4699 u60 60) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1734,Z5868,Z1734,Z1734⟩,⟨Z2602,(R Z6928 u110 110),Z2602,Z2602⟩,⟨Z3542,(R Z7700 u31 31),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1039 53),(R (R Z5400 u60 60) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1972 u110 110),Z6245,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2782 117),(R Z7160 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4276 u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1326,(R Z5663 u106 106),Z1326,Z1326⟩,⟨Z2220,(R Z6481 u47 47),Z2220,Z2220⟩,⟨(R u57 Z2953 57),(R (R Z7367 u31 31) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4556 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1490,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1490,Z1490⟩,⟨Z2439,Z6752,Z2439,Z2439⟩,⟨Z3331,Z7568,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5198 u87 87) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1782,Z5990,Z1782,Z1782⟩,⟨Z2659,(R Z6967 u110 110),Z2659,Z2659⟩,⟨Z3614,(R Z7736 u31 31),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1150 u31 31),(R (R (R Z5461 u60 60) u103 103) u124 124),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2039,Z6309,Z2039,Z2039⟩,⟨(R u117 Z2834 117),Z7228,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4354,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1366 u31 31),Z5691,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2241,Z6541,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z7429,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4612 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u22 Z1518 22),(R (R Z5811 u60 60) u124 124),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6825 u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3380,(R Z7639 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z894,(R (R Z5263 u87 87) u103 103),Z894,Z894⟩,⟨(R u4 Z1831 4),Z6054,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,(R (R Z7005 u31 31) u110 110),Z2696,Z2696⟩,⟨Z3649,(R (R Z7779 u31 31) u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z5525,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R Z2078 u103 103),Z6370,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 Z2902 128),(R Z7263 u31 31),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5715 u103 103) u106 106),Z1389,Z1389⟩,⟨(R (R Z2292 u106 106) u124 124),Z6602,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),(R (R Z7458 u31 31) u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4668,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z5840 u60 60) u124 124),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6892 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,(R (R Z7657 u31 31) u47 47),Z3489,Z3489⟩⟩,⟨⟨Z958,(R (R (R Z5300 u60 60) u87 87) u124 124),Z958,Z958⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R Z7034 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3707,(R Z7828 u110 110),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z5368 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1941,Z6194,Z1941,Z1941⟩,⟨(R u53 Z2754 53),Z7123,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4224 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,Z5568,Z1288,Z1288⟩,⟨Z2151,Z6455,Z2151,Z2151⟩,⟨(R u121 Z2936 121),(R Z7334 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4526 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1447,(R Z5753 u106 106),Z1447,Z1447⟩,⟨Z2351,(R Z6678 u47 47),Z2351,Z2351⟩,⟨(R u128 Z3293 128),Z7506,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4710 u60 60) u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1739,Z5895,Z1739,Z1739⟩,⟨Z2609,Z6936,Z2609,Z2609⟩,⟨Z3575,Z7706,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1082 22),(R (R Z5405 u60 60) u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1976 u110 110),Z6254,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2806,(R Z7179 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z290 15),Z4298,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1331,(R Z5667 u106 106),Z1331,Z1331⟩,⟨Z2224,Z6494,Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R Z7389 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,(R Z4572 u106 106),Z546,Z546⟩,⟨Z1498,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1498,Z1498⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6784 u31 31),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3339,(R Z7579 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z823 1),(R Z5206 u87 87),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z6006,Z1790,Z1790⟩,⟨Z2663,Z6976,Z2663,Z2663⟩,⟨Z3619,(R Z7744 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z5478 u60 60) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2053,Z6322,Z2053,Z2053⟩,⟨Z2878,(R Z7234 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),Z4374,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1373,Z5697,Z1373,Z1373⟩,⟨Z2246,Z6550,Z2246,Z2246⟩,⟨(R u121 Z3041 121),(R Z7435 u31 31),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4636,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1545 78),Z5818,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u128 Z2488 128),Z6831,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3417,Z7644,Z3417,Z3417⟩⟩,⟨⟨Z914,(R (R Z5273 u87 87) u106 106),Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z6066 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,(R Z7012 u110 110),Z2705,Z2705⟩,⟨Z3675,(R (R Z7787 u31 31) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),(R (R Z5532 u103 103) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2082,(R Z6386 u110 110),Z2082,Z2082⟩,⟨Z2908,Z7273,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),Z4480,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5723 u103 103),Z1393,Z1393⟩,⟨Z2304,(R Z6618 u47 47),Z2304,Z2304⟩,⟨(R u128 Z3197 128),(R Z7464 u110 110),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4679,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5847 u60 60) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6902,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3498,Z7673,Z3498,Z3498⟩⟩,⟨⟨(R Z969 u87 87),(R Z5308 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u53 Z1888 53),Z6122,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),Z7070,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3713,(R (R Z7837 u47 47) u110 110),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5376 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z6210,Z1948,Z1948⟩,⟨(R u53 Z2758 53),Z7132,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4244 u60 60) u87 87) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1305,(R (R Z5581 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2161,Z6462,Z2161,Z2161⟩,⟨(R u121 Z2940 121),Z7343,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4538 u103 103),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1471 u31 31),(R Z5760 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2359,(R Z6696 u110 110),Z2359,Z2359⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z7518 u110 110),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4721 u60 60) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1761,Z5962,Z1761,Z1761⟩,⟨Z2623,Z6941,Z2623,Z2623⟩,⟨Z3586,(R Z7719 u110 110),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1093 22),(R (R Z5412 u60 60) u124 124),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2002 u47 47),Z6274,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2810 53),(R Z7185 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4303 u60 60) u124 124),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1337,Z5675,Z1337,Z1337⟩,⟨Z2233,Z6514,Z2233,Z2233⟩,⟨Z2999,(R Z7407 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z5788 u106 106),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨Z2465,(R Z6797 u31 31),Z2465,Z2465⟩,⟨Z3353,Z7595,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5219 u60 60) u87 87) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u103 103),Z6022,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2670,(R Z6983 u31 31),Z2670,Z2670⟩,⟨Z3635,(R Z7756 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1187 32),(R (R Z5496 u60 60) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2067,(R Z6336 u110 110),Z2067,Z2067⟩,⟨(R Z2885 u64 64),(R Z7245 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4388,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1377,(R (R Z5702 u60 60) u124 124),Z1377,Z1377⟩,⟨(R Z2266 u60 60),(R Z6558 u47 47),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7447,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4644,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5827,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2498,(R Z6839 u31 31),Z2498,Z2498⟩,⟨Z3424,(R Z7648 u110 110),Z3424,Z3424⟩⟩,⟨⟨Z935,(R (R (R Z5282 u60 60) u87 87) u124 124),Z935,Z935⟩,⟨(R u68 Z1853 68),Z6078,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2716 u124 124),(R Z7019 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3684,(R Z7800 u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R Z5538 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z6409,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2918 57),(R Z7279 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4496,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1400 32),(R Z5731 u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2320,(R Z6637 u110 110),Z2320,Z2320⟩,⟨(R (R Z3232 u47 47) u64 64),Z7474,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4683 u60 60) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6911,Z2581,Z2581⟩,⟨Z3527,(R Z7679 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z978 4),(R Z5312 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z6138,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),(R Z7078 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3724,(R Z7844 u110 110),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3730,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z5337 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1928,Z6162,Z1928,Z1928⟩,⟨(R u117 Z2745 117),Z7107,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3886,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z7295,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,(R (R Z4503 u60 60) u124 124),Z436,Z436⟩,⟨Z1423,(R Z5742 u103 103),Z1423,Z1423⟩,⟨(R Z2342 u110 110),(R Z6657 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3243 128),(R (R Z7483 u47 47) u110 110),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4692,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1724,(R (R Z5861 u60 60) u124 124),Z1724,Z1724⟩,⟨Z2599,(R Z6923 u31 31),Z2599,Z2599⟩,⟨Z3536,(R Z7697 u31 31),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 (R u22 Z1033 22) 53),Z5391,(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,⟨Z1963,Z6226,Z1963,Z1963⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z7141 u31 31) u110 110),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u22 Z238 22),Z4266,(R u22 Z238 22),(R u22 Z238 22)⟩,⟨Z1317,(R Z5659 u103 103),Z1317,Z1317⟩,⟨(R Z2215 u47 47),Z6474,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2946,(R Z7364 u31 31),Z2946,Z2946⟩⟩,⟨⟨Z529,(R Z4546 u103 103),Z529,Z529⟩,⟨Z1481,(R Z5769 u106 106),Z1481,Z1481⟩,⟨Z2428,(R Z6727 u110 110),Z2428,Z2428⟩,⟨Z3319,(R Z7554 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4726 u60 60) u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1770,Z5982,Z1770,Z1770⟩,⟨Z2648,(R Z6955 u110 110),Z2648,Z2648⟩,⟨Z3595,(R Z7733 u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 Z1101 22),(R (R Z5428 u60 60) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2034,Z6298,Z2034,Z2034⟩,⟨(R u53 Z2821 53),(R Z7199 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4332 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,(R (R Z5684 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2238,(R Z6534 u31 31),Z2238,Z2238⟩,⟨(R u57 Z3014 57),(R Z7425 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4600,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z5802,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R Z2476 u47 47),(R Z6820 u31 31),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3373,(R Z7620 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u22 Z882 22),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u4 Z1825 4),Z6046,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u60 60),(R Z6998 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3644,(R (R Z7772 u31 31) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5521 u103 103),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2073,Z6358,Z2073,Z2073⟩,⟨(R u128 Z2899 128),(R Z7260 u31 31),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4410 u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1386,(R (R Z5709 u103 103) u106 106),Z1386,Z1386⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6582 u31 31),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3158,(R Z7455 u31 31),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4662 u60 60) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1618 32),Z5834,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6871 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7654 u31 31),Z3465,Z3465⟩⟩,⟨⟨Z943,(R Z5291 u87 87),Z943,Z943⟩,⟨(R u68 Z1862 68),(R Z6090 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),(R Z7028 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z7820 u47 47),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5360 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z6186,Z1935,Z1935⟩,⟨(R u117 Z2751 117),(R Z7114 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4210 u87 87) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),Z5557,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u106 106),Z6450,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),(R Z7303 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,(R (R Z4514 u103 103) u106 106),Z464,Z464⟩,⟨(R Z1444 u124 124),(R Z5748 u103 103),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2347,(R Z6673 u110 110),Z2347,Z2347⟩,⟨(R u128 Z3247 128),Z7501,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4700 u60 60) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1735,(R (R Z5869 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2606,(R Z6929 u47 47),Z2606,Z2606⟩,⟨Z3543,(R (R Z7701 u31 31) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5401,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z6246,Z1973,Z1973⟩,⟨(R u117 Z2784 117),(R Z7164 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4284,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1328,(R Z5664 u106 106),Z1328,Z1328⟩,⟨Z2221,(R Z6482 u47 47),Z2221,Z2221⟩,⟨(R u57 Z2954 57),(R Z7380 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z543,(R Z4560 u106 106),Z543,Z543⟩,⟨Z1495,(R Z5778 u106 106),Z1495,Z1495⟩,⟨(R Z2448 u103 103),(R Z6761 u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3333,(R Z7575 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z799 78),(R Z5200 u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1787,(R Z5994 u31 31),Z1787,Z1787⟩,⟨Z2660,(R Z6968 u47 47),Z2660,Z2660⟩,⟨Z3615,(R (R Z7737 u31 31) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5467 u106 106),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2044,Z6310,Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R Z7229 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4358 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1368,Z5693,Z1368,Z1368⟩,⟨Z2242,Z6542,Z2242,Z2242⟩,⟨(R u121 Z3038 121),(R Z7430 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4616,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1532 78),(R (R Z5814 u60 60) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2485,(R Z6826 u47 47),Z2485,Z2485⟩,⟨Z3412,(R Z7640 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z899,(R (R Z5264 u87 87) u103 103),Z899,Z899⟩,⟨(R u4 Z1833 4),Z6058,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,(R (R Z7006 u31 31) u47 47),Z2698,Z2698⟩,⟨Z3651,(R Z7780 u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5528,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2079 u103 103),Z6374,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2903 128),Z7266,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4418,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R (R Z5716 u103 103) u106 106),Z1390,Z1390⟩,⟨(R Z2293 u124 124),Z6606,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3181 u64 64),(R Z7459 u31 31),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4672,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5842,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6895,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,Z7661,Z3491,Z3491⟩⟩,⟨⟨(R Z964 u87 87),(R Z5302 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1874 53),Z6110,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),(R Z7044 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3708,(R Z7830 u47 47),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3743,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5370 u60 60) u103 103) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,(R Z6197 u31 31),Z1942,Z1942⟩,⟨(R u53 Z2755 53),(R Z7124 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4228 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,(R (R Z5569 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2154,Z6456,Z2154,Z2154⟩,⟨(R u121 Z2937 121),Z7337,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4528 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1453,(R Z5755 u106 106),Z1453,Z1453⟩,⟨Z2353,Z6682,Z2353,Z2353⟩,⟨(R u128 Z3298 128),(R Z7508 u110 110),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4712 u60 60) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1744,Z5914,Z1744,Z1744⟩,⟨Z2610,(R Z6937 u31 31),Z2610,Z2610⟩,⟨Z3577,Z7707,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3792,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1087 22),Z5407,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1984,(R Z6258 u31 31),Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z7181,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4300,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1334,(R (R (R Z5669 u60 60) u106 106) u124 124),Z1334,Z1334⟩,⟨Z2225,(R Z6498 u31 31),Z2225,Z2225⟩,⟨(R u121 Z2979 121),(R (R Z7392 u47 47) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4576 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,(R Z5785 u106 106),Z1499,Z1499⟩,⟨(R (R Z2452 u79 79) u103 103),Z6787,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3341,Z7580,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R Z5207 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z6010,Z1799,Z1799⟩,⟨Z2665,(R Z6978 u110 110),Z2665,Z2665⟩,⟨Z3620,(R Z7751 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1182,(R (R Z5485 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2054,Z6326,Z2054,Z2054⟩,⟨(R Z2880 u64 64),(R Z7235 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4376,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1374,Z5698,Z1374,Z1374⟩,⟨Z2253,(R Z6553 u110 110),Z2253,Z2253⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7440 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4637 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5820 u60 60) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2489,Z6833,Z2489,Z2489⟩,⟨Z3418,Z7645,Z3418,Z3418⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R (R Z5274 u60 60) u87 87) u106 106) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1838 4),Z6070,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2713 u124 124),(R Z7013 u47 47),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3677,(R (R Z7788 u31 31) u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R Z5534 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z7274 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4484,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R Z5726 u103 103),Z1394,Z1394⟩,⟨(R Z2316 u47 47),Z6622,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 Z3199 128),Z7469,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4680,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R (R Z5850 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,⟨Z3500,(R Z7674 u110 110),Z3500,Z3500⟩⟩,⟨⟨Z970,(R Z5309 u87 87),Z970,Z970⟩,⟨(R u53 Z1891 53),Z6126,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),(R Z7073 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3718,(R Z7838 u110 110),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6214,Z1949,Z1949⟩,⟨(R u53 Z2759 53),(R Z7133 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4246 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1308,Z5582,Z1308,Z1308⟩,⟨Z2189,Z6466,Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7344 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4540 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1472,(R Z5761 u106 106),Z1472,Z1472⟩,⟨Z2360,(R Z6702 u47 47),Z2360,Z2360⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7522 u31 31),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z4722 u60 60) u124 124),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R Z1762 u106 106),Z5966,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,(R Z6942 u110 110),Z2634,Z2634⟩,⟨Z3589,(R Z7720 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1097 22),Z5414,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z2003 u47 47),(R Z6278 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2817 53),(R Z7193 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4304 u60 60) u124 124),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1338,(R (R Z5677 u60 60) u124 124),Z1338,Z1338⟩,⟨Z2234,(R Z6518 u110 110),Z2234,Z2234⟩,⟨(R u57 Z3010 57),Z7417,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4584 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1504 32),(R (R Z5793 u60 60) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2467,Z6800,Z2467,Z2467⟩,⟨Z3355,(R (R Z7601 u31 31) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨Z2678,(R Z6988 u110 110),Z2678,Z2678⟩,⟨Z3637,(R Z7759 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1190 32),(R (R Z5500 u60 60) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2068,(R Z6338 u47 47),Z2068,Z2068⟩,⟨(R u128 Z2893 128),(R Z7248 u31 31),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z371 68),Z4396,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1379,Z5704,Z1379,Z1379⟩,⟨(R Z2267 u60 60),Z6561,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7448,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z595,Z4648,Z595,Z595⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5829 u60 60) u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u128 Z2499 128),(R Z6845 u47 47),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3427,(R Z7649 u47 47),Z3427,Z3427⟩⟩,⟨⟨Z938,(R Z5286 u87 87),Z938,Z938⟩,⟨(R u68 Z1854 68),Z6082,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2717 u124 124),Z7022,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3686,(R Z7805 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5539 u60 60) u103 103) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),Z6410,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2920 57),(R Z7280 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4499,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1405 32),(R (R (R Z5735 u60 60) u103 103) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2321 u47 47),(R Z6638 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7475 u110 110),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4684 u60 60) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),Z5856,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6912,Z2582,Z2582⟩,⟨Z3528,(R (R Z7682 u47 47) u110 110),Z3528,Z3528⟩⟩,⟨⟨(R u4 Z980 4),(R Z5317 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z6142,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R Z7079 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5338,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,Z6170,Z1929,Z1929⟩,⟨(R u117 Z2747 117),Z7108,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,(R Z4190 u87 87),Z175,Z175⟩,⟨(R u121 Z1271 121),(R Z5549 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6430,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z7298 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,(R (R Z4504 u60 60) u124 124),Z440,Z440⟩,⟨(R Z1441 u96 96),(R (R (R Z5744 u60 60) u103 103) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2344 u110 110),(R Z6658 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3244 128),(R Z7484 u110 110),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4697 u60 60) u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1726,(R (R Z5866 u60 60) u124 124),Z1726,Z1726⟩,⟨Z2600,Z6925,Z2600,Z2600⟩,⟨Z3538,(R Z7698 u31 31),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),(R (R Z5394 u60 60) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1966,Z6234,Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R (R Z7142 u31 31) u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4270 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1322,(R (R (R Z5660 u60 60) u103 103) u124 124),Z1322,Z1322⟩,⟨Z2217,(R Z6477 u110 110),Z2217,Z2217⟩,⟨(R u57 Z2951 57),(R Z7365 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z535,(R Z4548 u103 103),Z535,Z535⟩,⟨Z1485,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1485,Z1485⟩,⟨Z2430,Z6742,Z2430,Z2430⟩,⟨Z3323,(R (R Z7561 u47 47) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4728 u60 60) u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1773,Z5986,Z1773,Z1773⟩,⟨Z2649,Z6964,Z2649,Z2649⟩,⟨Z3596,(R Z7734 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 Z1102 22),(R (R Z5451 u60 60) u124 124),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2035,Z6302,Z2035,Z2035⟩,⟨(R u53 Z2822 53),(R Z7212 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4340,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1363 u31 31),Z5685,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2239,Z6537,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z7426,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4604,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1513 32),(R (R Z5804 u60 60) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6821,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3375,Z7633,Z3375,Z3375⟩⟩,⟨⟨Z888,(R (R Z5259 u87 87) u103 103),Z888,Z888⟩,⟨(R u4 Z1827 4),Z6050,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u60 60),(R Z7003 u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3645,(R (R Z7773 u31 31) u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z5522 u106 106),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2076,Z6361,Z2076,Z2076⟩,⟨(R u128 Z2900 128),(R (R Z7261 u31 31) u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4411 u60 60) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1387,(R (R Z5712 u103 103) u106 106),Z1387,Z1387⟩,⟨(R Z2290 u106 106),(R (R Z6586 u31 31) u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3175,(R Z7456 u31 31),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4663 u60 60) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1620 32),(R (R Z5835 u60 60) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6878 u47 47) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,(R Z7655 u31 31),Z3467,Z3467⟩⟩,⟨⟨Z947,(R Z5294 u87 87),Z947,Z947⟩,⟨(R u68 Z1863 68),Z6094,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R (R Z7031 u47 47) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3694,(R Z7824 u47 47),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z5362,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z6190,Z1937,Z1937⟩,⟨(R u117 Z2752 117),(R Z7119 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4212 u87 87) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),Z5560,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2147,Z6453,Z2147,Z2147⟩,⟨(R u121 Z2933 121),(R Z7304 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4516 u103 103) u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5750 u60 60) u103 103) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2349,(R Z6674 u110 110),Z2349,Z2349⟩,⟨Z3263,Z7502,Z3263,Z3263⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4706,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1736,(R (R Z5870 u60 60) u124 124),Z1736,Z1736⟩,⟨Z2607,Z6930,Z2607,Z2607⟩,⟨Z3566,(R (R Z7702 u31 31) u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z5402,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),Z6250,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2785 117),(R (R Z7167 u47 47) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,Z4288,Z281,Z281⟩,⟨Z1329,(R Z5665 u106 106),Z1329,Z1329⟩,⟨Z2222,Z6486,Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z7385 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4564 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1496,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1496,Z1496⟩,⟨(R (R Z2449 u79 79) u103 103),Z6767,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3335,Z7576,Z3335,Z3335⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5202 u87 87),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1788,Z5998,Z1788,Z1788⟩,⟨Z2661,Z6972,Z2661,Z2661⟩,⟨Z3617,(R (R Z7738 u31 31) u47 47),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1153 u31 31),(R Z5468 u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2051,(R Z6314 u31 31),Z2051,Z2051⟩,⟨Z2859,Z7231,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4360 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1370,Z5694,Z1370,Z1370⟩,⟨Z2243,Z6545,Z2243,Z2243⟩,⟨(R u121 Z3039 121),(R Z7431 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4624,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1533,(R (R Z5815 u60 60) u124 124),Z1533,Z1533⟩,⟨(R u128 Z2486 128),Z6829,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3413,Z7641,Z3413,Z3413⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R (R Z5265 u60 60) u87 87) u103 103) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1834 4),Z6061,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,(R Z7007 u31 31),Z2699,Z2699⟩,⟨Z3671,(R Z7782 u31 31),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5529 u60 60) u124 124),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2080 u103 103),Z6378,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2904,(R Z7268 u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z398 1),(R Z4472 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5720 u103 103),Z1391,Z1391⟩,⟨(R (R Z2294 u106 106) u124 124),Z6610,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3182 u64 64),Z7462,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4676,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z5844 u60 60) u124 124),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6897 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,(R Z7663 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R Z966 u87 87),(R Z5305 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z7047,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3710,(R Z7833 u110 110),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z5371 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1944,Z6202,Z1944,Z1944⟩,⟨(R u53 Z2756 53),(R Z7128 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4238 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,(R (R Z5574 u60 60) u124 124),Z1300,Z1300⟩,⟨Z2157,(R Z6457 u31 31),Z2157,Z2157⟩,⟨(R u121 Z2938 121),(R Z7339 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,(R Z4532 u103 103),Z493,Z493⟩,⟨(R Z1469 u31 31),(R (R (R Z5758 u60 60) u106 106) u124 124),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2354,(R (R Z6690 u47 47) u110 110),Z2354,Z2354⟩,⟨(R u128 Z3304 128),(R Z7509 u47 47),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4714,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨Z2611,Z6939,Z2611,Z2611⟩,⟨Z3579,(R Z7708 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3793,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1088 22),(R (R Z5409 u60 60) u124 124),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1998 u47 47),Z6262,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2808 53),Z7182,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4301 u60 60) u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1335,(R Z5670 u106 106),Z1335,Z1335⟩,⟨Z2228,Z6502,Z2228,Z2228⟩,⟨(R u121 Z2981 121),(R Z7393 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1500,Z1500⟩,⟨(R (R Z2453 u79 79) u103 103),Z6788,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3351,(R Z7585 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R Z5210 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z6014 u110 110),Z1805,Z1805⟩,⟨Z2666,(R Z6979 u47 47),Z2666,Z2666⟩,⟨Z3632,Z7754,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3831,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R (R Z5491 u60 60) u124 124),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2055,Z6330,Z2055,Z2055⟩,⟨(R Z2881 u64 64),Z7238,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4380 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1375,(R (R Z5699 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2255,(R Z6554 u110 110),Z2255,Z2255⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7441 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4639 u60 60) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1592,Z5821,Z1592,Z1592⟩,⟨(R u128 Z2490 128),(R Z6835 u110 110),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3420,Z7646,Z3420,Z3420⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5275 u87 87) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1848 68),Z6074,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2714 u124 124),Z7016,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3680,(R (R (R Z7791 u31 31) u47 47) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3879,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1244 57),(R Z5535 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),Z6402,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),(R Z7275 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4488,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1395 32),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2318 u47 47),Z6630,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3209 u110 110),(R Z7470 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4681 u60 60) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R (R Z5851 u60 60) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2574,(R Z6908 u31 31),Z2574,Z2574⟩,⟨Z3505,(R Z7675 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5310 u60 60) u87 87) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z6129,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z7075,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R Z7840 u47 47),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5380 u106 106),Z1023,Z1023⟩,⟨Z1951,(R Z6218 u110 110),Z1951,Z1951⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z7134 u47 47),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4248 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1310,(R (R Z5584 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2198,Z6469,Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z7349 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,(R (R (R Z4541 u60 60) u103 103) u124 124),Z517,Z517⟩,⟨(R Z1473 u31 31),(R Z5763 u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2362,Z6716,Z2362,Z2362⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7527 u110 110),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z4723 u60 60) u124 124),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1763 u106 106),Z5970,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,(R Z6943 u47 47),Z2635,Z2635⟩,⟨Z3591,(R Z7723 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1098 22),(R (R Z5415 u60 60) u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2030,(R Z6282 u47 47),Z2030,Z2030⟩,⟨(R u53 Z2818 53),Z7195,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,Z4310,Z334,Z334⟩,⟨Z1339,Z5679,Z1339,Z1339⟩,⟨Z2235,(R Z6520 u110 110),Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z7418,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4587 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u22 Z1505 22),Z5795,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2469,(R Z6803 u47 47),Z2469,Z2469⟩,⟨Z3357,(R (R Z7602 u31 31) u47 47),Z3357,Z3357⟩⟩,⟨⟨Z859,(R Z5234 u87 87),Z859,Z859⟩,⟨(R Z1817 u103 103),Z6034,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2679,(R Z6989 u47 47),Z2679,Z2679⟩,⟨Z3639,(R Z7760 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1191 32),(R (R Z5503 u60 60) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2070,Z6342,Z2070,Z2070⟩,⟨(R u128 Z2894 128),(R Z7253 u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z372 68),Z4406,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1381,(R (R Z5705 u60 60) u124 124),Z1381,Z1381⟩,⟨(R Z2268 u60 60),Z6562,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7449 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5830,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u128 Z2500 128),(R Z6850 u31 31),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3428,Z7650,Z3428,Z3428⟩⟩,⟨⟨Z940,(R Z5288 u87 87),Z940,Z940⟩,⟨(R u68 Z1857 68),(R Z6085 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2718 u124 124),(R Z7023 u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3688,Z7810,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1251 57),(R Z5540 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),(R Z6414 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z7284 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4500,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1406 32),(R Z5739 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2334,(R Z6642 u47 47),Z2334,Z2334⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7476 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4686,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1703 65),(R (R Z5857 u60 60) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2583,(R Z6913 u110 110),Z2583,Z2583⟩,⟨Z3530,(R Z7688 u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5324 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z6146,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z7083,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33394 ok33394)
